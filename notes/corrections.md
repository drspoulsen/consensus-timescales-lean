# Formalization Notes, Errata, and Precision Audit

This document records all mathematical precision findings, clarified hypotheses, and minor printed
typos discovered while formalizing:

> **Dylan Poulsen, Michael Defoort, and Mohamed Djemai**,
> *Mean square consensus of double-integrator multi-agent systems under intermittent control:
> A stochastic time scale approach*,
> *Journal of the Franklin Institute*, Vol. 356, Issue 16 (2019), pp. 9076–9094.
> DOI: [10.1016/j.jfranklin.2019.07.011](https://doi.org/10.1016/j.jfranklin.2019.07.011)

---

## 1. Section 5 Numerical Precision Finding ($K = (1, 1)$ vs. $\alpha = 0.10$, pp. 9086–9087)

For the 9-follower directed graph in Fig. 2 (directed edges
$0 \to 5$, $0 \to 1$, $5 \to 4$, $1 \to 4$, $4 \to 6$, $6 \to 9$, $1 \to 2$, $2 \to 3$, $3 \to 1$,
$2 \to 7$, $2 \to 8$) under the eq. (4) intermittent graininess distribution
($h = 0.1$, $p = 5/6$, $g = \operatorname{Unif}\{0.2, 0.3, \dots, 1.1\}$):

- The 3-cycle block $H_{\mathrm{cyc}} = \begin{bsmallmatrix}2 & 0 & -1\\ -1 & 1 & 0\\ 0 & -1 & 1\end{bsmallmatrix}$
  on followers $\{1, 2, 3\}$ has characteristic polynomial $\lambda^3 - 4\lambda^2 + 5\lambda - 1 = 0$,
  with unique real eigenvalue $\lambda_0 \in (0.24512, 0.24513)$ and explicit eigenvector
  $v = ((1 - \lambda_0)^2,\, 1 - \lambda_0,\, 1,\, (1 - \lambda_0)^4,\, 0,\, (1 - \lambda_0)^3,\, 1,\, 1,\, (1 - \lambda_0)^2)^\top$.
- Recomputing all four stability contours in Fig. 3 (p. 9087) reproduces every contour to $0.01$:
  - $\alpha = 0$: $k_1 \in [0.01, 1.31]$, $k_2 \in [0.03, 1.90]$;
  - $\alpha = 0.05$: $k_1 \in [0.02, 1.20]$, $k_2 \in [0.41, 1.79]$;
  - $\alpha = 0.10$: $k_1 \in [0.08, 1.09]$ (rightmost tip at $k_2 \approx 1.06$), $k_2 \in [0.80, 1.68]$;
  - $\alpha = 0.15$: $k_1 \in [0.17, 0.74]$, $k_2 \in [1.18, 1.58]$.
- At the prose-selected gain $K = (1, 1)$ (p. 9086), the exact maximum mean-square exponential
  decay rate is $\alpha^* \approx 0.095226 < 0.10$. At $\alpha = 0.10$, the $2 \times 2$
  second-moment operator restricted to the $\lambda_0$-eigenspace has spectral radius
  $r \approx 1.001867 > 1$. Consistently, in Fig. 3 itself, the point $(k_1, k_2) = (1, 1)$ sits
  just outside the $\alpha = 0.1$ contour in the $\alpha = 0.05$ band, whereas the prose on p. 9086
  states "at least $\alpha = 0.1$".
- In `ConsensusTimeScale/Examples.lean`, we machine-verify all three complementary facts:
  1. `section5_consensus_k11_alpha_0_09`: $K = (1, 1)$ **does** achieve global mean-square
     exponential consensus with decay rate $> 0.09$ (and satisfies Corollary 1 eq. (11)).
  2. `section5_consensus_k11_alpha_0_10_false`: $K = (1, 1)$ **does not** achieve decay rate
     $> 0.10$, via a rigorous rational dual Perron witness on the $\lambda_0$-eigenspace.
  3. `section5_consensus_k1_11_alpha_0_10`: slightly increasing velocity gain to $K = (1, 1.1)$
     places the gain strictly inside the $\alpha = 0.1$ contour and **does** achieve decay rate
     $> 0.10$.

---

## 2. Section 6 Confirmed Exact ($K = (1, 1)$, $\alpha = 0.40$, pp. 9089–9091)

- For Fig. 8's 3-follower topology $H = \begin{bsmallmatrix}1 & 0 & 0\\ -1 & 1 & 0\\ 0 & -1 & 2\end{bsmallmatrix}$,
  the exact threshold at $K = (1, 1)$ is $\alpha^* \approx 0.420558 > 0.40$, certified in
  `section6_consensus_alpha_0_4`.
- At the worst-case deterministic step $\mu_{\max} = 1.1$, the $\lambda = 2$ block has real
  eigenvalue $(-141 - \sqrt{19481})/200 \approx -1.4029 < -7/5 < -1$, certified in
  `section6_deterministic_maxStep_unstable` (matching Fig. 9(b), p. 9091).

---

## 3. Clarified Hypotheses and Printed Typos (Sections 2–6)

| Location | Printed Text | Formalized Clarification / Repair |
| :--- | :--- | :--- |
| Sec. 2.1, p. 9078 | $(Hv)_i = \sum_j a_{ij}(v_i - v_j) + m_i v_i$ | Explicitly assumes loopless adjacency ($a_{ii} = 0$) in `consensusTopologyMatrix_mulVec_eq` and `eigenvalue_re_pos_of_hasDirectedSpanningTree`. |
| Sec. 2.2, p. 9079 | "discrete if $\sigma(t) > 0$" | Means $\mu(t) > 0$ (and $\sum_k \mu_k = \infty$ a.s., proved from SLLN in `ae_unbounded_stochasticTime_of_isIID`). |
| Sec. 2.2, p. 9080 | Scalar exponential writes $\xi_s$ | Means $\xi_{\mu(\tau)}$ inside the $\Delta$-integral. |
| Def. 1, p. 9080 | $\|x(t_m)\|_\Omega := \mathbb{E}[x(t_m)^T x(t_m)]$ | Squared $L^2$ norm (`StochTimeScale.meanSquareSize`). |
| Thm. 2 proof, p. 9083 | Takes $X(0) = x_0 x_0^T > 0$; missing `)` in $\Delta X(n)$ | Rank-1 $x_0 x_0^T$ cannot be positive definite when $2N \ge 2$. Repaired via `StochTimeScale.paper_theorem_2` (summing over a basis so $X(0) = I > 0$) with explicit finite fourth moment $\mathbb{E}[\mu^4] < \infty$ (`hasSquareIntegrable_consensusErrorMatrix_of_fourthMoment`). |
| Thm. 3 & Cor. 1, p. 9085 | Eq. (10) prints $\mathbb{R}^n$; exponential moment unstated | Corrected dimension to $\mathbb{R}^{2N}$. "Decay rate greater than $\alpha$" is formalized rigorously as weighted MSES $\mathbb{E}[e^{2\alpha(t_n - t_0)} \|e(t_n)\|^2] \le C \rho^n \|x_0\|^2$ (`IsMeanSquareExponentiallyStableWithRate`), which implies $\mathbb{E}[\|e(t_n)\|^2] \le C(\rho e^{-2\alpha h})^n \|x_0\|^2$ when $\mu_k \ge h$ a.s. (`meanSquareSize_le_of_rate_and_lowerBound`), and explicitly requires square-integrability of $\mu \mathcal{T}(\mu, K; \alpha)$ (automatic for bounded support via `hasSquareIntegrable_decayShifted_of_bounded`). |
| Sec. 6, p. 9091 | Prints $x_{1,2}(0) = 2$, $x_{2,2}(0) = 1.5$ for initial positions | Intended $x_{1,1}(0) = 2$, $x_{2,1}(0) = 1.5$ (velocity states are $0$). |
