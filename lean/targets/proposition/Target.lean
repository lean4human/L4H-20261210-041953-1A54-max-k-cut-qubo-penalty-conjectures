import Mathlib

open Finset
open scoped BigOperators

/-- Read a Boolean matrix entry as a real number. -/
noncomputable def harknessBit (b : Bool) : ℝ :=
  if b then 1 else 0

/-- `d⁺_v`: the sum of the positive weights at `v`. -/
noncomputable def harknessDplus {n : ℕ} (w : Fin n → Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ u ∈ univ.filter (fun u => u ≠ v ∧ 0 < w u v), w u v

/-- `d⁻_v`: the sum of the negative weights at `v`. -/
noncomputable def harknessDminus {n : ℕ} (w : Fin n → Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ u ∈ univ.filter (fun u => u ≠ v ∧ w u v < 0), w u v

/-- The BQO objective `g(x) = Σ_{u<v} w_uv (1 − Σ_j x_uj x_vj)`, the weight of the cut. -/
noncomputable def harknessCutValue {n k : ℕ} (w : Fin n → Fin n → ℝ) (x : Fin n → Fin k → Bool) : ℝ :=
  ∑ u, ∑ v ∈ univ.filter (fun v => u < v), w u v * (1 - ∑ j, harknessBit (x u j) * harknessBit (x v j))

/-- The QUBO objective `q(x) = g(x) − Σ_v c_v (Σ_j x_vj − 1)²`. -/
noncomputable def harknessQuboObjective {n k : ℕ} (w : Fin n → Fin n → ℝ) (c : Fin n → ℝ)
    (x : Fin n → Fin k → Bool) : ℝ :=
  harknessCutValue w x - ∑ v, c v * (∑ j, harknessBit (x v j) - 1) ^ 2

/-- The BQO constraint `Σ_j x_vj = 1` for every vertex. -/
def HarknessOneHot {n k : ℕ} (x : Fin n → Fin k → Bool) : Prop := ∀ v, ∑ j, harknessBit (x v j) = 1

/-- The R-BQO objective on `k − 1` columns,
`Σ_{u<v} w_uv (1 − Σ_j x_uj x_vj − (1 − Σ_j x_uj)(1 − Σ_j x_vj))`. -/
noncomputable def harknessReducedCutValue {n m : ℕ} (w : Fin n → Fin n → ℝ)
    (x : Fin n → Fin m → Bool) : ℝ :=
  ∑ u, ∑ v ∈ univ.filter (fun v => u < v), w u v *
    (1 - ∑ j, harknessBit (x u j) * harknessBit (x v j) - (1 - ∑ j, harknessBit (x u j)) * (1 - ∑ j, harknessBit (x v j)))

/-- The R-QUBO objective `q̄(x) = ḡ(x) − Σ_v c_v Σ_{i<j} x_vi x_vj`. -/
noncomputable def harknessReducedQuboObjective {n m : ℕ} (w : Fin n → Fin n → ℝ) (c : Fin n → ℝ)
    (x : Fin n → Fin m → Bool) : ℝ :=
  harknessReducedCutValue w x -
    ∑ v, c v * ∑ i, ∑ j ∈ univ.filter (fun j => i < j), harknessBit (x v i) * harknessBit (x v j)

/-- The R-BQO constraint `Σ_j x_vj ≤ 1` for every vertex. -/
def HarknessAtMostOneHot {n m : ℕ} (x : Fin n → Fin m → Bool) : Prop := ∀ v, ∑ j, harknessBit (x v j) ≤ 1

/-- Conjecture 1: for `k ≥ 3` and `c_v > max(d⁺_v / k, −d⁻_v / 2)`, every maximiser of the
QUBO objective is BQO-feasible and maximises the cut weight among feasible points. -/
def harknessQuboPenaltyConjecture : Prop :=
  ∀ (n k : ℕ) (w : Fin n → Fin n → ℝ) (c : Fin n → ℝ), 3 ≤ k → (∀ u v, w u v = w v u) →
    (∀ v, max (harknessDplus w v / k) (-harknessDminus w v / 2) < c v) →
    ∀ xh : Fin n → Fin k → Bool,
      (∀ x : Fin n → Fin k → Bool, harknessQuboObjective w c x ≤ harknessQuboObjective w c xh) →
      HarknessOneHot xh ∧ ∀ x : Fin n → Fin k → Bool, HarknessOneHot x → harknessCutValue w x ≤ harknessCutValue w xh

/-- Conjecture 2: for `k − 1 = m ≥ 2` columns and `c_v > d⁺_v − d⁻_v`, every maximiser of the
R-QUBO objective is R-BQO-feasible and maximises the R-BQO objective among feasible points. -/
def harknessReducedQuboPenaltyConjecture : Prop :=
  ∀ (n m : ℕ) (w : Fin n → Fin n → ℝ) (c : Fin n → ℝ), 2 ≤ m → (∀ u v, w u v = w v u) →
    (∀ v, harknessDplus w v - harknessDminus w v < c v) →
    ∀ xh : Fin n → Fin m → Bool,
      (∀ x : Fin n → Fin m → Bool, harknessReducedQuboObjective w c x ≤ harknessReducedQuboObjective w c xh) →
      HarknessAtMostOneHot xh ∧
        ∀ x : Fin n → Fin m → Bool, HarknessAtMostOneHot x → harknessReducedCutValue w x ≤ harknessReducedCutValue w xh

/-- Conjectures 1 and 2 of arXiv:2511.01108v3. -/
def wishpool_target_prop : Prop := harknessQuboPenaltyConjecture ∧ harknessReducedQuboPenaltyConjecture
