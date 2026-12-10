# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Harkness et al.’s conjectures on max-k-cut QUBO penalties

## Original statement

    For a binary matrix $x$, write $s_v(x)=\sum_j x_{vj}$ for the sum of the displayed entries in row $v$.
    
    **Conjecture 1 (QUBO).** For matrices in $\{0,1\}^{n\times k}$, the cut and penalized objectives are
    $$g(x)=\sum_{\{u,v\}\in E}w_{uv}\left(1-\sum_{j=1}^{k}x_{uj}x_{vj}\right).$$
    $$q(x)=g(x)-\sum_{v\in V}c_v\bigl(s_v(x)-1\bigr)^2.$$
    If $c_v>\max\{d_v^+/k,-d_v^-/2\}$ for every vertex $v$, prove that every global maximizer of $q$ over $\{0,1\}^{n\times k}$ satisfies $s_v(x)=1$ for every vertex and maximizes $g$ among matrices satisfying these equalities.
    
    **Conjecture 2 (R-QUBO).** For matrices in $\{0,1\}^{n\times(k-1)}$, set
    $$\bar g(x)=\sum_{\{u,v\}\in E}w_{uv}\left[1-\sum_{j=1}^{k-1}x_{uj}x_{vj}-\bigl(1-s_u(x)\bigr)\bigl(1-s_v(x)\bigr)\right].$$
    $$\bar q(x)=\bar g(x)-\sum_{v\in V}c_v\sum_{1\le i<j\le k-1}x_{vi}x_{vj}.$$
    If $c_v>d_v^+-d_v^-$ for every vertex $v$, prove that every global maximizer of $\bar q$ over $\{0,1\}^{n\times(k-1)}$ satisfies $s_v(x)\le 1$ for every vertex and maximizes $\bar g$ among matrices satisfying these inequalities. The omitted binary entry is $1-s_v(x)$.

## Source or original work

    Adrian Harkness, Hamidreza Validi, Ramin Fakhimi, Illya V. Hicks, Samuel Stein, Tamás Terlaky, and Luis F. Zuluaga. Characterizing QUBO Reformulations of the Max-k-Cut Problem for Quantum Computing. arXiv:2511.01108v3, 10 September 2026. DOI 10.48550/arXiv.2511.01108. arXiv:2511.01108v3, §3.1 Conjecture 1 (p. 9) and §3.2 Conjecture 2 (p. 12).

## Definitions and assumptions

    Let $G=(V,E)$ be a finite undirected graph with $n=|V|$ and real edge weights $w_{uv}=w_{vu}$. Assign weight zero to missing edges and sum over each unordered edge once. Let $k\ge 3$, as in Remark 1. For each vertex $v$, put
    $$d_v^+=\sum_{\substack{u\ne v\\w_{uv}>0}}w_{uv},\qquad d_v^-=\sum_{\substack{u\ne v\\w_{uv}<0}}w_{uv}.$$
    In particular $d_v^-\le 0$. Let $c_v$ be a real penalty coefficient for each $v$. Each conjecture's strict bound implies $c_v>0$.
