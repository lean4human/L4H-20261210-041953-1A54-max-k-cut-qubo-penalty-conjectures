-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Information.MaxKCutQuboPenalty

open D5.S3.Quantum.Information.MaxKCutQuboPenalty

theorem wishpool_solution : wishpool_target_prop := by
  have bit_eq (b : Bool) :
      harknessBit b = D5.S3.Quantum.Entanglement.PhaseHistoryBound.bit b := by
    cases b <;> norm_num [harknessBit, D5.S3.Quantum.Entanglement.PhaseHistoryBound.bit]
  simpa only [wishpool_target_prop, harknessQuboPenaltyConjecture, harknessReducedQuboPenaltyConjecture,
    harknessQuboObjective, harknessReducedQuboObjective, harknessCutValue, harknessReducedCutValue,
    HarknessOneHot, HarknessAtMostOneHot, harknessDplus, harknessDminus, bit_eq,
    claim, quboPenaltyConjecture, reducedQuboPenaltyConjecture,
    quboObjective, reducedQuboObjective, cutValue, reducedCutValue,
    OneHot, AtMostOneHot, dplus, dminus] using
    D5.S3.Quantum.Information.MaxKCutQuboPenalty.result
