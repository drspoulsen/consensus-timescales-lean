# Mean Square Consensus of Double-Integrator Multi-Agent Systems under Intermittent Control (Lean 4)

A complete, machine-checked Lean 4 / Mathlib formalization of:

> **Dylan Poulsen, Michael Defoort, and Mohamed Djemai**,
> *Mean square consensus of double-integrator multi-agent systems under intermittent control: A stochastic time scale approach*,
> *Journal of the Franklin Institute*, Vol. 356, Issue 16 (2019), pp. 9076–9094.
> DOI: [10.1016/j.jfranklin.2019.07.011](https://doi.org/10.1016/j.jfranklin.2019.07.011)

This repository is a standalone Tier 2 contribution to the **Archive of Formalized Time Scales (AFTS)**, building directly on:
- [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales) (`v0.5.0`) for core time-scale calculus (`TimeScale`, `HasDeltaDerivAt.mul`, `TimeScale.hilgerCylinderInv`), and
- [`drspoulsen/stochastic-timescales-lean`](https://github.com/drspoulsen/stochastic-timescales-lean) for discrete stochastic time scales (`sampleTimeScale`, `IsIIDGraininess`, `sampleHold_ode_discretization`, `abouKandil_perturbed_stein_iff`, `paper_theorem_2`, `posDef_exists_bounds`).

## Summary of Formalized Results

Every declaration compiles with **0 `sorry`s**, **0 `admit`s**, **0 custom axioms**, and depends strictly on the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| [`ConsensusTimeScale/GraphAndModel.lean`](ConsensusTimeScale/GraphAndModel.lean) | Sections 2–3 | Graph Laplacian `L`, pinning matrix `M`, `H = L + M`, directed spanning tree (`HasDirectedSpanningTree`), right half-plane spectrum & nonsingularity of `H` (`eigenvalue_re_pos_of_hasDirectedSpanningTree`, `det_ne_zero_of_hasDirectedSpanningTree`), Remarks 1–2, mixed intermittent graininess eq. (4) (`intermittentMeasure`, `intermittentPiMeasure`), exact ZOH discretization eq. (3) ⇒ eq. (5) (`doubleInt_zoh_exact`), decentralized control eq. (6), Kronecker error dynamics eq. (7) (`consensusErrorMatrix_mulVec_eq`, `consensus_error_oneStep_eq`), and automatic $L^2$-integrability from $\mathbb{E}[\mu^4] < \infty$. |
| [`ConsensusTimeScale/MainTheorems.lean`](ConsensusTimeScale/MainTheorems.lean) | Section 4 | **Theorem 1** (`theorem_1_abouKandil`), **Theorem 2 & Remark 4** (`theorem_2_general_linear`, `theorem_2_meanSquare_consensus`), pathwise time-scale product rule for $x(t) = e^{\alpha t} e(t)$ (`exp_scaled_deltaDeriv_eq`, `matrixEvolution_decayShifted_eq`), **Theorem 3** (`theorem_3_decay_rate`, `theorem_3_consensus_decay_rate`), **Corollary 1** (`corollary_1_consensus_decay_rate`, `consensus_decay_of_posDef_lyap`), plus reusable block-triangular decoupling (`exists_posDef_lyap_of_reindex`, `exists_posDef_lyap_fromBlocks_zero₁₂`, `exists_posDef_lyap_lowerTriangular_consensus`) and real-eigenvector instability reduction (`not_mses_with_rate_of_real_eigenvector_nondecay`). |
| [`ConsensusTimeScale/Examples.lean`](ConsensusTimeScale/Examples.lean) | Sections 5–6 | Exact 11-point intermittent distribution `franklinMeasure` / `franklinPiMeasure` ($h = 0.1$, $p = 5/6$, $g = \operatorname{Unif}\{0.2, \dots, 1.1\}$), rational Taylor moment reduction, **Section 6** 3-follower experiment (`section6_consensus_alpha_0_4` certifying $K = (1, 1)$ at $\alpha = 0.4$ + `section6_deterministic_maxStep_unstable` proving deterministic instability at $\mu_{\max} = 1.1$), and **Section 5** 9-follower simulation (`section5_consensus_k11_alpha_0_09`, precision refutation `section5_consensus_k11_alpha_0_10_false`, and repair `section5_consensus_k1_11_alpha_0_10`). |

## Formalization Audit Findings & Blue-Text Corrected Edition

Formalizing the paper end-to-end surfaced one notable numerical precision finding in Section 5 along with several minor printed typos and implicit hypotheses. All corrections are documented in [`notes/corrections.md`](notes/corrections.md) and presented inline in blue in the unformatted minimally corrected companion [`notes/19_franklin_consensus_corrected.pdf`](notes/19_franklin_consensus_corrected.pdf) ([LaTeX source](notes/19_franklin_consensus_corrected.tex)):

1. **Section 5 Precision Finding ($K = (1, 1)$ vs. $\alpha = 0.10$, pp. 9086–9087):**
   For the exact 9-follower directed graph of Fig. 2 and eq. (4) intermittent distribution ($h = 0.1$, $p = 5/6$, $g = \operatorname{Unif}\{0.2, \dots, 1.1\}$), the directed 3-cycle $\{1, 2, 3\}$ has real eigenvalue $\lambda_0 \in (0.24512, 0.24513)$ solving $\lambda^3 - 4\lambda^2 + 5\lambda - 1 = 0$. At $K = (1, 1)$, the exact maximum mean-square exponential decay rate is $\alpha^* \approx 0.09523 < 0.10$: at $\alpha = 0.10$, the $2 \times 2$ second-moment operator along the $\lambda_0$-eigenvector has spectral radius $\approx 1.00187 > 1$. This matches Fig. 3 (p. 9087), where $(1, 1)$ lies just outside the $\alpha = 0.1$ contour inside the $\alpha = 0.05$ band, whereas the prose on p. 9086 states "at least $\alpha = 0.1$". In `Examples.lean`, we prove all three complementary theorems:
   - `section5_consensus_k11_alpha_0_09`: $K = (1, 1)$ **does** achieve decay rate $> 0.09$.
   - `section5_consensus_k11_alpha_0_10_false`: $K = (1, 1)$ **does not** achieve decay rate $> 0.10$.
   - `section5_consensus_k1_11_alpha_0_10`: nudging $k_2$ slightly to $K = (1, 1.1)$ moves inside the $\alpha = 0.1$ contour and **does** achieve decay rate $> 0.10$.
2. **Section 6 Confirmed Exact ($K = (1, 1)$, $\alpha = 0.40$, pp. 9089–9091):**
   For Fig. 8's 3-follower topology $H = \left[\begin{smallmatrix}1 & 0 & 0\\ -1 & 1 & 0\\ 0 & -1 & 2\end{smallmatrix}\right]$, the exact threshold at $K = (1, 1)$ is $\alpha^* \approx 0.4206 > 0.40$, certified in `section6_consensus_alpha_0_4`, while the deterministic worst-case step $\mu_{\max} = 1.1$ has real eigenvalue $(-141 - \sqrt{19481})/200 \approx -1.4029 < -1$ (`section6_deterministic_maxStep_unstable`).
3. **Clarified Hypotheses and Minor Printed Typos (Sections 2–4):**
   - **Section 2.1:** The identity $(Hv)_i = \sum_j a_{ij}(v_i - v_j) + m_i v_i$ uses looplessness ($a_{ii} = 0$).
   - **Section 2.2:** "discrete if $\sigma(t) > 0$" means $\mu(t) > 0$ (and $\sum_k \mu_k = \infty$ a.s., formalized via SLLN in `ae_unbounded_stochasticTime_of_isIID`); Definition 1 writes $\|x(t_m)\|_\Omega := \mathbb{E}[x^T x]$ (squared $L^2$ norm).
   - **Theorem 2 proof (p. 9083):** The rank-1 initial covariance $x_0 x_0^T$ cannot be positive definite for $2N \ge 2$; our formalization reuses `StochTimeScale.paper_theorem_2`, which repairs the necessity direction by summing over a basis so $X(0) = I > 0$, and explicitly records the finite-fourth-moment hypothesis $\mathbb{E}[\mu^4] < \infty$.
   - **Theorem 3 & Corollary 1 (p. 9085):** Eq. (10) prints $\mathbb{R}^n$ instead of $\mathbb{R}^{2N}$. "Decay rate greater than $\alpha$" is formalized rigorously as weighted mean-square exponential stability $\mathbb{E}[e^{2\alpha(t_n - t_0)} \|e(t_n)\|^2] \le C \rho^n \|x_0\|^2$ (`IsMeanSquareExponentiallyStableWithRate`, which implies $\mathbb{E}[\|e(t_n)\|^2] \le C(\rho e^{-2\alpha h})^n \|x_0\|^2$ whenever $\mu_k \ge h$ a.s.), requiring square-integrability of $\mu \mathcal{T}(\mu, K; \alpha)$ (automatic for bounded-support distributions via `hasSquareIntegrable_decayShifted_of_bounded`).
   - **Section 6 prose (p. 9091):** Initial positions print $x_{1,2}(0) = 2$, $x_{2,2}(0) = 1.5$ where $x_{1,1}(0)$, $x_{2,1}(0)$ were intended.

## Building and Auditing Locally

Toolchain: Lean `v4.36.0` (matching `TimeScales v0.5.0` and `stochastic-timescales-lean`).

```bash
lake exe cache get
lake build
lake env lean scripts/audit_axioms.lean
```

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
