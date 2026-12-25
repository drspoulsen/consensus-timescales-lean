/-
Copyright (c) 2026 Dylan Poulsen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan Poulsen
-/
import ConsensusTimeScale.GraphAndModel

/-!
# Section 4: Main Stability Theorems, Decay Rate Transformation, and Block Decoupling

This module formalizes **Section 4** of:
> Dylan Poulsen, Michael Defoort, and Mohamed Djemai,
> *Mean square consensus of double-integrator multi-agent systems under intermittent control:
> A stochastic time scale approach*,
> *Journal of the Franklin Institute*, Vol. 356 (2019), pp. 9076–9094.

## Main results

1. **Theorem 1 (`theorem_1_abouKandil`)**: Abou-Kandil et al. (2003) perturbed discrete-time
   Lyapunov/Stein spectral radius characterization
   (reusing `StochTimeScale.abouKandil_perturbed_stein_iff`).
2. **Theorem 2 (`theorem_2_meanSquare_consensus` & `theorem_2_general_linear`)**:
   Necessary and sufficient spectral radius condition (eq. (8)) for global mean-square
   exponential consensus of the double-integrator multi-agent system (eq. (7)) — and general
   linear multi-agent systems (**Remark 4**) — reusing `StochTimeScale.paper_theorem_2`
   (which also repairs the printed rank-1 `x₀ x₀ᵀ > 0` slip in p. 9083's necessity proof).
3. **Theorem 3 (`theorem_3_decay_rate` & `exp_scaled_deltaDeriv_eq`)**:
   - Real inverse cylinder transformation `realInvCylinder μ α` reusing
     `TimeScale.hilgerCylinderInv`.
   - Pathwise time-scale product-rule derivation (`exp_scaled_deltaDeriv_eq`) of
     `x^Δ = 𝒯(μ, K; α) x` (eq. (10)) for `x(t) = exp(α t) e(t)`.
   - Exact sample-path identity `matrixEvolution_decayShifted_eq`:
     `x(t_n) = exp(α (t_n - t₀)) • e(t_n)` for all `n`.
   - Exact equivalence (`theorem_3_decay_rate`) between weighted mean-square exponential
     stability with decay rate greater than `α` (`IsMeanSquareExponentiallyStableWithRate`,
     valid for all `α ≥ 0`) and ordinary mean-square exponential stability of eq. (10),
     plus the uniform-step decay bound (`meanSquareSize_le_of_rate_and_lowerBound`) when `μ ≥ h`.
4. **Corollary 1 (`corollary_1_consensus_decay_rate`)**:
   Necessary and sufficient spectral radius condition (eq. (11)) for global mean-square
   exponential consensus with decay rate greater than `α ≥ 0`, with explicit exponential-moment
   integrability (`HasSquareIntegrableGraininessCoefficient`) and automatic discharge for
   bounded-support graininess distributions (`hasSquareIntegrable_decayShifted_of_bounded`).
5. **Block-Triangular Decoupling & Eigenvector Reduction Tools**:
   - `exists_posDef_lyap_of_reindex` (coordinate permutation invariance).
   - `exists_posDef_lyap_fromBlocks_zero₁₂` (2-block lower-triangular gluing via weighted
     block-diagonal Lyapunov matrix `diag(Q₁, w Q₂)`).
   - `exists_posDef_lyap_lowerTriangular_consensus` (reduces any lower-triangular topology `H`
     to `2 × 2` scalar-eigenvalue blocks).
   - `not_mses_of_real_eigenvector_instability` (reduces instability of `H` along a real
     eigenvector `H v = λ v` to a `2 × 2` positive-drift dual certificate `𝔼[Fᵀ P F] ≥ (1+ε) P`).
-/

namespace ConsensusTimeScale

open MeasureTheory ProbabilityTheory Filter Topology StochTimeScale TimeScale
open scoped Matrix ENNReal

/-! ### Theorem 1: Abou-Kandil et al. (2003) Perturbed Stein Criterion -/

section Theorem1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 1 (Abou-Kandil et al. [44], p. 9082)**:
For `A ∈ ℝ^{n×n}` and a positive linear operator `Π : H(n) → H(n)` on symmetric matrices,
there exists `X > 0` with `ℒ_A^d(X) - X + Π(X) < 0` (equivalently `X - (ℒ_A^d + Π)(X) > 0`)
if and only if all eigenvalues of `A` lie in the open unit disk and
`r((ℐ - ℒ_A^d)⁻¹ Π) < 1`. -/
theorem theorem_1_abouKandil
    (A : Matrix ι ι ℝ) {PiOp : SymMatrix ι →ₗ[ℝ] SymMatrix ι}
    (hPi : IsPosSymOp PiOp) :
    (∃ X : SymMatrix ι, X.val.PosDef ∧
        (X - (steinStepOp A + PiOp) X).val.PosDef) ↔
      (∃ hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), ‖z‖ < 1,
        spectralRadius ℂ (complexifySymOp
          ((neumannSymOp (steinStepOp A)
            (by
              rw [spectralRadius_steinStepOp_lt_one_iff A,
                spectralRadius_lt_one_iff_forall_spectrum_norm_lt_one,
                spectrum_matrixComplexCLM]
              exact hA)).comp PiOp)) < 1) := by
  have hLpos : IsPosSymOp (steinStepOp A) := steinStepOp_isPos A
  rw [abouKandil_perturbed_stein_iff hLpos hPi]
  constructor
  · rintro ⟨hLspec, hrad⟩
    have hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofReal), ‖z‖ < 1 := by
      rwa [spectralRadius_steinStepOp_lt_one_iff A,
        spectralRadius_lt_one_iff_forall_spectrum_norm_lt_one,
        spectrum_matrixComplexCLM] at hLspec
    exact ⟨hA, hrad⟩
  · rintro ⟨hA, hrad⟩
    have hLspec : spectralRadius ℂ (complexifySymOp (steinStepOp A)) < 1 := by
      rw [spectralRadius_steinStepOp_lt_one_iff A,
        spectralRadius_lt_one_iff_forall_spectrum_norm_lt_one,
        spectrum_matrixComplexCLM]
      exact hA
    exact ⟨hLspec, hrad⟩

end Theorem1

/-! ### Theorem 2 & Remark 4: Mean-Square Exponential Consensus (eq. (8)) -/

section Theorem2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Remark 4 / General Theorem 2 (p. 9084)**:
For any measurable, square-integrable `μ`-varying linear system `x^Δ = A(μ) x` on an i.i.d.
discrete stochastic time scale, global mean-square exponential stability is equivalent to:
all eigenvalues of `I + 𝔼[μ A(μ)]` lie in the open unit disk and
`r((ℐ - ℒ_{Ā})⁻¹ Π) < 1`, and also equivalent to existence of a strict Lyapunov matrix
`Q > 0` with `-S_{A(μ)}(Q) > 0`. -/
theorem theorem_2_general_linear
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    let Abar := meanScaledMatrix P graininess A
    let L := steinStepOp (1 + Abar)
    let PiOp := centeredNoiseSymOp P A hiid hA hL2
    IsMeanSquareExponentiallyStable P (matrixEvolution graininess A) ↔
      (∃ hAbar : ∀ z ∈ spectrum ℂ ((1 + Abar).map Complex.ofReal), ‖z‖ < 1,
        spectralRadius ℂ (complexifySymOp
          ((neumannSymOp L (spectralRadius_steinStepOp_lt_one_of_spectrum Abar hAbar)).comp
            PiOp)) < 1) := by
  intro Abar L PiOp
  have htfae := paper_theorem_2 P A hiid hA hL2
  exact htfae.out 2 6

/-- Equivalence between global mean-square exponential stability and existence of a strict
positive-definite Lyapunov solution `Q > 0` with `-S_{A(μ)}(Q) > 0` (used for rational
certification of Sections 5–6). -/
theorem mses_iff_exists_posDef_lyap
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A) :
    IsMeanSquareExponentiallyStable P (matrixEvolution graininess A) ↔
      ∃ Q : SymMatrix ι, Q.val.PosDef ∧ (-(lyapSymOp P A hiid hA hL2 Q)).val.PosDef := by
  have htfae := paper_theorem_2 P A hiid hA hL2
  exact htfae.out 2 4

/-- **Theorem 2 (Poulsen, Defoort & Djemai 2019, eq. (8), pp. 9082–9084)**:
For a fixed gain matrix `K ∈ ℝ^{1×2}`, topology matrix `H ∈ ℝ^{N×N}`, and an i.i.d. discrete
stochastic time scale with finite fourth graininess moment `𝔼[μ⁴] < ∞`, the consensus error
system `e^Δ = 𝒜(μ, K) e` (eq. (7)) is globally mean-square exponentially stable if and only if
all eigenvalues of `I + Ā(K)` lie in the open unit disk and
`r((ℐ - ℒ_{Ā(K)})⁻¹ Π_K) < 1`. -/
theorem theorem_2_meanSquare_consensus {N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    (hμ4 : Integrable (fun ω ↦ graininess ω 0 ^ 4) P)
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    let hA := measurable_consensusErrorMatrix H K
    let hL2 := hasSquareIntegrable_consensusErrorMatrix_of_fourthMoment P
      (fun ω ↦ graininess ω 0) (hiid.1 0) hμ4 H K
    let Abar := meanScaledMatrix P graininess (consensusErrorMatrix H K)
    let L := steinStepOp (1 + Abar)
    let PiOp := centeredNoiseSymOp P (consensusErrorMatrix H K) hiid hA hL2
    IsMeanSquareExponentiallyStable P
        (matrixEvolution graininess (consensusErrorMatrix H K)) ↔
      (∃ hAbar : ∀ z ∈ spectrum ℂ ((1 + Abar).map Complex.ofReal), ‖z‖ < 1,
        spectralRadius ℂ (complexifySymOp
          ((neumannSymOp L (spectralRadius_steinStepOp_lt_one_of_spectrum Abar hAbar)).comp
            PiOp)) < 1) :=
  theorem_2_general_linear P (consensusErrorMatrix H K) hiid
    (measurable_consensusErrorMatrix H K)
    (hasSquareIntegrable_consensusErrorMatrix_of_fourthMoment P
      (fun ω ↦ graininess ω 0) (hiid.1 0) hμ4 H K)

end Theorem2

/-! ### Theorem 3 & Corollary 1: Decay-Rate Transformation `𝒯(μ, K; α)` (eqs. (10)–(11)) -/

section Theorem3AndCorollary1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real inverse cylinder transformation `ξ_μ⁻¹(α)` defined directly via
`TimeScale.hilgerCylinderInv` from `TimeScales.HilgerPlane`:
equals `(exp(α μ) - 1) / μ` for `μ ≠ 0` and `α` for `μ = 0`. -/
noncomputable def realInvCylinder (μ α : ℝ) : ℝ :=
  (TimeScale.hilgerCylinderInv μ (α : ℂ)).re

lemma realInvCylinder_eq (μ α : ℝ) :
    realInvCylinder μ α = if μ = 0 then α else (Real.exp (α * μ) - 1) / μ := by
  unfold realInvCylinder
  by_cases hμ : μ = 0
  · subst hμ
    simp [TimeScale.hilgerCylinderInv]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hμ), TimeScale.hilgerCylinderInv_of_ne_zero hμ]
    have hmul : (μ : ℂ) * (α : ℂ) = ((α * μ : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, ← Complex.ofReal_exp]
    have hsub : (Real.exp (α * μ) : ℂ) - 1 = ((Real.exp (α * μ) - 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsub, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Fundamental identity `1 + μ · ξ_μ⁻¹(α) = exp(α μ)` for all `μ, α ∈ ℝ`. -/
theorem one_add_mul_realInvCylinder (μ α : ℝ) :
    1 + μ * realInvCylinder μ α = Real.exp (α * μ) := by
  have hC := TimeScale.one_add_mul_hilgerCylinderInv μ (α : ℂ)
  have hre := congrArg Complex.re hC
  have hmul : (μ : ℂ) * (α : ℂ) = ((α * μ : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, ← Complex.ofReal_exp, Complex.ofReal_re] at hre
  simpa [realInvCylinder] using hre

/-- At `α = 0`, `ξ_μ⁻¹(0) = 0`. -/
@[simp]
lemma realInvCylinder_zero (μ : ℝ) : realInvCylinder μ 0 = 0 := by
  rw [realInvCylinder_eq]
  split_ifs <;> simp

lemma measurable_realInvCylinder (α : ℝ) : Measurable fun μ : ℝ ↦ realInvCylinder μ α := by
  have heq : (fun μ : ℝ ↦ realInvCylinder μ α) =
      fun μ : ℝ ↦ if μ = 0 then α else (Real.exp (α * μ) - 1) / μ :=
    funext fun μ ↦ realInvCylinder_eq μ α
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).sub
      measurable_const).div measurable_id)

/-- Decay-rate shifted matrix `𝒯(μ; α) := ξ_μ⁻¹(α) I + exp(α μ) A(μ)` (eq. (10), p. 9085)
for an arbitrary `μ`-varying matrix `A`. -/
noncomputable def decayShiftedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (α μ : ℝ) : Matrix ι ι ℝ :=
  realInvCylinder μ α • (1 : Matrix ι ι ℝ) + Real.exp (α * μ) • A μ

/-- Specialized decay-rate shifted matrix `𝒯(μ, K; α)` for the multi-agent consensus error
system `𝒜(μ, K)` (Theorem 3 & Corollary 1, p. 9085). -/
noncomputable def consensusDecayMatrix {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (α μ : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  decayShiftedMatrix (consensusErrorMatrix H K) α μ

/-- Exact one-step amplification factorization:
`I + μ 𝒯(μ; α) = exp(α μ) (I + μ A(μ))`. -/
theorem one_add_smul_decayShiftedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (α μ : ℝ) :
    (1 : Matrix ι ι ℝ) + μ • decayShiftedMatrix A α μ =
      Real.exp (α * μ) • ((1 : Matrix ι ι ℝ) + μ • A μ) := by
  unfold decayShiftedMatrix
  rw [smul_add, smul_smul, smul_smul, smul_add, smul_smul, ← add_assoc]
  have h1 : (1 : Matrix ι ι ℝ) + (μ * realInvCylinder μ α) • (1 : Matrix ι ι ℝ) =
      (1 + μ * realInvCylinder μ α) • (1 : Matrix ι ι ℝ) := by
    rw [add_smul, one_smul]
  rw [h1, one_add_mul_realInvCylinder, mul_comm μ (Real.exp (α * μ))]

/-- At `α = 0`, `𝒯(μ; 0) = A(μ)`. -/
@[simp]
lemma decayShiftedMatrix_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (μ : ℝ) :
    decayShiftedMatrix A 0 μ = A μ := by
  simp [decayShiftedMatrix]

lemma measurable_decayShiftedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : ∀ i j, Measurable fun μ : ℝ ↦ A μ i j) (α : ℝ) :
    ∀ i j, Measurable fun μ : ℝ ↦ decayShiftedMatrix A α μ i j := by
  intro i j
  have hfun : (fun μ : ℝ ↦ decayShiftedMatrix A α μ i j) =
      fun μ : ℝ ↦ realInvCylinder μ α * (1 : Matrix ι ι ℝ) i j +
        Real.exp (α * μ) * A μ i j := by
    funext μ; simp [decayShiftedMatrix]
  rw [hfun]
  exact ((measurable_realInvCylinder α).mul measurable_const).add
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul (hA i j))

/-- **Pathwise Time-Scale Product Rule Derivation of eq. (10) (Theorem 3 proof, p. 9085)**:
On any discrete sample-path time scale `T = sampleTimeScale t₀ hpos hunb`, if each coordinate
of `e : ℝ → ι → ℝ` satisfies `e^Δ(t_n) = (A(μ_n) *ᵥ e(t_n))` at `t_n = gridPoint t₀ μ n`, then
`x(t) := exp(α t) • e(t)` has exact Hilger `Δ`-derivative
`x^Δ(t_n) = (𝒯(μ_n; α) *ᵥ x(t_n))` via `TimeScale.HasDeltaDerivAt.mul`. -/
theorem exp_scaled_deltaDeriv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t₀ α : ℝ) {μ : ℕ → ℝ} (hpos : ∀ n, 0 < μ n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ μ n)
    (A : ℝ → Matrix ι ι ℝ) (e : ℝ → ι → ℝ) (n : ℕ)
    (he : ∀ i : ι, (sampleTimeScale t₀ hpos hunb).HasDeltaDerivAt
      (fun t ↦ e t i) ((A (μ n) *ᵥ e (gridPoint t₀ μ n)) i) (gridPoint t₀ μ n)) :
    ∀ i : ι, (sampleTimeScale t₀ hpos hunb).HasDeltaDerivAt
      (fun t ↦ Real.exp (α * t) * e t i)
      ((decayShiftedMatrix A α (μ n) *ᵥ (Real.exp (α * gridPoint t₀ μ n) • e (gridPoint t₀ μ n))) i)
      (gridPoint t₀ μ n) := by
  let T := sampleTimeScale t₀ hpos hunb
  let tn := gridPoint t₀ μ n
  have htn_mem : tn ∈ T := ⟨n, rfl⟩
  have hσ : T.σ tn = tn + μ n := by
    change (sampleTimeScale t₀ hpos hunb).σ (gridPoint t₀ μ n) = gridPoint t₀ μ n + μ n
    rw [sampleTimeScale_sigma, gridPoint_succ]
  have hμ : T.μ tn = μ n := sampleTimeScale_mu t₀ hpos hunb n
  have hrs : T.IsRightScattered tn := ⟨htn_mem, by rw [hσ]; linarith [hpos n]⟩
  have hexp_deriv :
      T.HasDeltaDerivAt (fun t ↦ Real.exp (α * t))
        (realInvCylinder (μ n) α * Real.exp (α * tn)) tn := by
    rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs]
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt, ?_⟩
    rw [hμ, hσ, smul_eq_mul, realInvCylinder_eq,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (hpos n).ne')]
    have hadd : Real.exp (α * (tn + μ n)) = Real.exp (α * μ n) * Real.exp (α * tn) := by
      rw [mul_add, Real.exp_add, mul_comm]
    rw [hadd]
    field_simp [(hpos n).ne']
  intro i
  have hprod := hexp_deriv.mul (he i) htn_mem
  have hval :
      realInvCylinder (μ n) α * Real.exp (α * tn) * e tn i +
        Real.exp (α * T.σ tn) * (A (μ n) *ᵥ e tn) i =
      (decayShiftedMatrix A α (μ n) *ᵥ (Real.exp (α * tn) • e tn)) i := by
    rw [hσ]
    have hadd : Real.exp (α * (tn + μ n)) = Real.exp (α * μ n) * Real.exp (α * tn) := by
      rw [mul_add, Real.exp_add, mul_comm]
    rw [hadd]
    simp only [decayShiftedMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rwa [hval] at hprod

/-- **Exact step-by-step sample-path identity (Theorem 3 core identity)**:
For every `n : ℕ`, initial state `x₀`, and sample path `ω`, the evolution of the shifted
system `x^Δ = 𝒯(μ; α) x` equals `exp(α (t_n(ω) - t₀)) • e(t_n(ω))`. -/
theorem matrixEvolution_decayShifted_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t₀ : ℝ) (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) (α : ℝ)
    (n : ℕ) (x₀ : ι → ℝ) (ω : Ω) :
    matrixEvolution graininess (decayShiftedMatrix A α) n x₀ ω =
      Real.exp (α * (stochasticTime t₀ graininess ω n - t₀)) •
        matrixEvolution graininess A n x₀ ω := by
  induction n with
  | zero =>
    simp [matrixEvolution, stochasticTime]
  | succ n ih =>
    rw [matrixEvolution_succ, matrixEvolution_succ, ih,
      one_add_smul_decayShiftedMatrix, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      ← Real.exp_add]
    congr 2
    simp only [stochasticTime, Finset.sum_range_succ]
    ring

/-- **Weighted mean-square exponential stability with decay rate greater than `α` (Theorem 3,
p. 9085)**:
The solution `e(t_n)` of `e^Δ = A(μ) e` is mean-square exponentially stable with exponential
decay rate greater than `α` if there exist `C ≥ 0` and `ρ ∈ (0, 1)` such that
`𝔼[‖exp(α (t_n - t₀)) • e(t_n)‖²] ≤ C ρⁿ ‖x₀‖²` for all initial conditions `x₀` and steps `n`.
(Notice `‖exp(α (t_n - t₀)) • e(t_n)‖² = exp(2 α (t_n - t₀)) ‖e(t_n)‖²`.) -/
def IsMeanSquareExponentiallyStableWithRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) (α : ℝ) : Prop :=
  ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ x₀ n,
      meanSquareSize P (fun ω ↦
        Real.exp (α * (stochasticTime 0 graininess ω n)) •
          matrixEvolution graininess A n x₀ ω) ≤ C * ρ ^ n * ‖x₀‖ ^ 2

/-- At `α = 0`, `IsMeanSquareExponentiallyStableWithRate` reduces identically to
`IsMeanSquareExponentiallyStable`. -/
theorem isMeanSquareExponentiallyStableWithRate_zero_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) :
    IsMeanSquareExponentiallyStableWithRate P graininess A 0 ↔
      IsMeanSquareExponentiallyStable P (matrixEvolution graininess A) := by
  simp [IsMeanSquareExponentiallyStableWithRate, IsMeanSquareExponentiallyStable]

/-- When `μ_k ≥ h` almost surely (as in eq. (4) with `h > 0`) and `α ≥ 0`, mean-square
exponential stability with decay rate greater than `α` implies the explicit geometric bound
`𝔼[‖e(t_n)‖²] ≤ C (ρ · exp(-2 α h))ⁿ ‖x₀‖²` (strictly faster than `exp(-2 α n h)`). -/
theorem meanSquareSize_le_of_rate_and_lowerBound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} {A : ℝ → Matrix ι ι ℝ} {α h : ℝ}
    (hα : 0 ≤ α)
    (hmeas : ∀ k, Measurable fun ω ↦ graininess ω k)
    (hlb : ∀ k, ∀ᵐ ω ∂P, h ≤ graininess ω k)
    (hint : ∀ x₀ n, Integrable (fun ω ↦
      ‖Real.exp (α * stochasticTime 0 graininess ω n) •
        matrixEvolution graininess A n x₀ ω‖ ^ 2) P)
    (hstab : IsMeanSquareExponentiallyStableWithRate P graininess A α) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ x₀ n,
        meanSquareSize P (matrixEvolution graininess A n x₀) ≤
          C * (ρ * Real.exp (-(2 * α * h))) ^ n * ‖x₀‖ ^ 2 := by
  obtain ⟨C, ρ, hC, hρ0, hρ1, hbound⟩ := hstab
  refine ⟨C, ρ, hC, hρ0, hρ1, fun x₀ n ↦ ?_⟩
  have htime_ae : ∀ᵐ ω ∂P, (n : ℝ) * h ≤ stochasticTime 0 graininess ω n := by
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, h ≤ graininess ω k :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hlb k
    filter_upwards [hall] with ω hω
    unfold stochasticTime
    rw [zero_add]
    calc (n : ℝ) * h = ∑ _k ∈ Finset.range n, h := by simp
      _ ≤ ∑ k ∈ Finset.range n, graininess ω k := Finset.sum_le_sum hω
  have hle_ae : ∀ᵐ ω ∂P,
      Real.exp (2 * α * ((n : ℝ) * h)) * ‖matrixEvolution graininess A n x₀ ω‖ ^ 2 ≤
        ‖Real.exp (α * stochasticTime 0 graininess ω n) •
          matrixEvolution graininess A n x₀ ω‖ ^ 2 := by
    filter_upwards [htime_ae] with ω hω
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have hmul : (2 : ℕ) * (α * stochasticTime 0 graininess ω n) =
        2 * α * stochasticTime 0 graininess ω n := by push_cast; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hω (by linarith)
  have hint_unw : Integrable (fun ω ↦ ‖matrixEvolution graininess A n x₀ ω‖ ^ 2) P := by
    have hpos : 0 < Real.exp (2 * α * ((n : ℝ) * h)) := Real.exp_pos _
    have hdom : ∀ᵐ ω ∂P,
        ‖‖matrixEvolution graininess A n x₀ ω‖ ^ 2‖ ≤
          Real.exp (-(2 * α * ((n : ℝ) * h))) *
            ‖Real.exp (α * stochasticTime 0 graininess ω n) •
              matrixEvolution graininess A n x₀ ω‖ ^ 2 := by
      filter_upwards [hle_ae] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.exp_neg]
      have h1 := mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hpos.le)
      rwa [inv_mul_cancel_left₀ hpos.ne'] at h1
    have hmeas_unw :
        AEStronglyMeasurable (fun ω ↦ ‖matrixEvolution graininess A n x₀ ω‖ ^ 2) P := by
      have h1 := (hint x₀ n).aestronglyMeasurable
      have hfactor : ∀ ω, ‖matrixEvolution graininess A n x₀ ω‖ ^ 2 =
          Real.exp (-(2 * α * stochasticTime 0 graininess ω n)) *
            ‖Real.exp (α * stochasticTime 0 graininess ω n) •
              matrixEvolution graininess A n x₀ ω‖ ^ 2 := by
        intro ω
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
          ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
        have hzero : -(2 * α * stochasticTime 0 graininess ω n) +
            (2 : ℕ) * (α * stochasticTime 0 graininess ω n) = 0 := by push_cast; ring
        rw [hzero, Real.exp_zero, one_mul]
      have hst_meas : Measurable (fun ω ↦ stochasticTime 0 graininess ω n) :=
        measurable_const.add (Finset.measurable_sum (Finset.range n) fun k _ ↦ hmeas k)
      exact ((Real.continuous_exp.measurable.comp
        ((measurable_const.mul hst_meas).neg)).aestronglyMeasurable.mul
        h1).congr (Eventually.of_forall fun ω ↦ (hfactor ω).symm)
    exact ((hint x₀ n).const_mul _).mono' hmeas_unw hdom
  have hint_mul := integral_mono_ae (hint_unw.const_mul _) (hint x₀ n) hle_ae
  rw [integral_const_mul] at hint_mul
  have hpos : 0 < Real.exp (2 * α * ((n : ℝ) * h)) := Real.exp_pos _
  have hstep := le_trans hint_mul (hbound x₀ n)
  have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hpos.le)
  rw [inv_mul_cancel_left₀ hpos.ne'] at hdiv
  calc
    meanSquareSize P (matrixEvolution graininess A n x₀)
        ≤ (Real.exp (2 * α * ((n : ℝ) * h)))⁻¹ * (C * ρ ^ n * ‖x₀‖ ^ 2) := hdiv
    _ = C * (ρ * Real.exp (-(2 * α * h))) ^ n * ‖x₀‖ ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
        have heq : (n : ℕ) * -(2 * α * h) = -(2 * α * ((n : ℝ) * h)) := by ring
        rw [heq]
        ring

/-- **Theorem 3 (Poulsen, Defoort & Djemai 2019, eq. (10), p. 9085)**:
For any fixed `α : ℝ` (in particular any `α ≥ 0`), the system `e^Δ = A(μ) e` is mean-square
exponentially stable with decay rate greater than `α` if and only if the shifted system
`x^Δ = 𝒯(μ; α) x` is mean-square exponentially stable. -/
theorem theorem_3_decay_rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (A : ℝ → Matrix ι ι ℝ) (α : ℝ) :
    IsMeanSquareExponentiallyStableWithRate P graininess A α ↔
      IsMeanSquareExponentiallyStable P (matrixEvolution graininess (decayShiftedMatrix A α)) := by
  have heq : ∀ x₀ n,
      (fun ω ↦ Real.exp (α * stochasticTime 0 graininess ω n) •
          matrixEvolution graininess A n x₀ ω) =
        matrixEvolution graininess (decayShiftedMatrix A α) n x₀ := by
    intro x₀ n
    funext ω
    simpa only [sub_zero] using (matrixEvolution_decayShifted_eq 0 graininess A α n x₀ ω).symm
  simp only [IsMeanSquareExponentiallyStableWithRate, IsMeanSquareExponentiallyStable, heq]

/-- **Theorem 3 specialized to multi-agent consensus eq. (7)**:
`e^Δ = 𝒜(μ, K) e` achieves mean-square exponential consensus with decay rate greater than `α`
if and only if `x^Δ = 𝒯(μ, K; α) x` is mean-square exponentially stable. -/
theorem theorem_3_consensus_decay_rate {N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (graininess : Ω → ℕ → ℝ) (H : Matrix (Fin N) (Fin N) ℝ)
    (K : Matrix (Fin 1) (Fin 2) ℝ) (α : ℝ) :
    IsMeanSquareExponentiallyStableWithRate P graininess (consensusErrorMatrix H K) α ↔
      IsMeanSquareExponentiallyStable P
        (matrixEvolution graininess (consensusDecayMatrix H K α)) :=
  theorem_3_decay_rate P graininess (consensusErrorMatrix H K) α

/-- Automatic `HasSquareIntegrableGraininessCoefficient` for `𝒯(μ; α)` whenever `μ` is
almost surely bounded (`|μ| ≤ M`) and `A` is continuous (covers all bounded-support
intermittent distributions such as Sections 5–6). -/
theorem hasSquareIntegrable_decayShifted_of_bounded
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : Ω → ℝ} (hμ_meas : Measurable μ) {M : ℝ} (hM : ∀ᵐ ω ∂P, |μ ω| ≤ M)
    {A : ℝ → Matrix ι ι ℝ} (hA_cont : ∀ i j, Continuous fun r : ℝ ↦ A r i j) (α : ℝ) :
    HasSquareIntegrableGraininessCoefficient P μ (decayShiftedMatrix A α) := by
  intro i j
  have hcont : Continuous fun r : ℝ ↦ ((r • decayShiftedMatrix A α r) i j) ^ 2 := by
    have hfun : ∀ r : ℝ, (r • decayShiftedMatrix A α r) i j =
        (Real.exp (α * r) - 1) * (1 : Matrix ι ι ℝ) i j +
          r * Real.exp (α * r) * A r i j := by
      intro r
      have hstep :=
        congrArg (fun N : Matrix ι ι ℝ ↦ N i j) (one_add_smul_decayShiftedMatrix A α r)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hstep ⊢
      linarith
    simp_rw [hfun]
    have hexp : Continuous fun r : ℝ ↦ Real.exp (α * r) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact (((hexp.sub continuous_const).mul continuous_const).add
      ((continuous_id.mul hexp).mul (hA_cont i j))).pow 2
  have hcomp : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  have hmeas : AEStronglyMeasurable (fun ω ↦ ((μ ω • decayShiftedMatrix A α (μ ω)) i j) ^ 2) P :=
    (hcont.measurable.comp hμ_meas).aestronglyMeasurable
  refine (integrable_const C).mono' hmeas ?_
  filter_upwards [hM] with ω hω
  exact hC (μ ω) (abs_le.mp hω)

lemma continuous_consensusErrorMatrix {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    ∀ p q : Fin N × Fin 2, Continuous fun μ : ℝ ↦ consensusErrorMatrix H K μ p q := by
  intro ⟨i, r⟩ ⟨j, s⟩
  have hbd : Continuous fun μ : ℝ ↦ (doubleIntBd μ * K) r s := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases r
    · simp only [doubleIntBd, Matrix.of_apply]
      exact (continuous_id.div_const 2).mul continuous_const
    · simp only [doubleIntBd, Matrix.of_apply]
      exact continuous_const
  have hfun : (fun μ : ℝ ↦ consensusErrorMatrix H K μ (i, r) (j, s)) =
      fun μ : ℝ ↦ (if i = j then doubleIntAd r s else 0) -
        H i j * (doubleIntBd μ * K) r s := by
    funext μ; exact consensusErrorMatrix_apply H K μ (i, r) (j, s)
  rw [hfun]
  exact continuous_const.sub (continuous_const.mul hbd)

/-- **Corollary 1 (Poulsen, Defoort & Djemai 2019, eq. (11), p. 9085)**:
For any fixed gain `K ∈ ℝ^{1×2}`, topology matrix `H ∈ ℝ^{N×N}`, and decay rate `α ≥ 0`
(valid for any `α : ℝ` with square-integrable `μ 𝒯(μ, K; α)`), the multi-agent consensus
error system (7) achieves global mean-square exponential consensus with decay rate greater
than `α` if and only if all eigenvalues of `I + T̄(K; α)` lie in the open unit disk and
`r((ℐ - ℒ_{T̄(K; α)})⁻¹ Π_{K; α}) < 1`. -/
theorem corollary_1_consensus_decay_rate {N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (α : ℝ)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0)
      (consensusDecayMatrix H K α)) :
    let hT := measurable_decayShiftedMatrix (measurable_consensusErrorMatrix H K) α
    let Tbar := meanScaledMatrix P graininess (consensusDecayMatrix H K α)
    let L := steinStepOp (1 + Tbar)
    let PiOp := centeredNoiseSymOp P (consensusDecayMatrix H K α) hiid hT hL2
    IsMeanSquareExponentiallyStableWithRate P graininess (consensusErrorMatrix H K) α ↔
      (∃ hTbar : ∀ z ∈ spectrum ℂ ((1 + Tbar).map Complex.ofReal), ‖z‖ < 1,
        spectralRadius ℂ (complexifySymOp
          ((neumannSymOp L (spectralRadius_steinStepOp_lt_one_of_spectrum Tbar hTbar)).comp
            PiOp)) < 1) := by
  rw [theorem_3_consensus_decay_rate]
  exact theorem_2_general_linear P (consensusDecayMatrix H K α) hiid
    (measurable_decayShiftedMatrix (measurable_consensusErrorMatrix H K) α) hL2

/-- Direct Lyapunov certification bridge for Corollary 1: exhibiting ANY positive-definite
symmetric matrix `Q > 0` with `-S_{𝒯(μ, K; α)}(Q) > 0` simultaneously certifies both
mean-square exponential consensus with decay rate `> α` AND the spectral condition (11). -/
theorem consensus_decay_of_posDef_lyap {N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (α : ℝ)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0)
      (consensusDecayMatrix H K α))
    (hcert : ∃ Q : SymMatrix (Fin N × Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp P (consensusDecayMatrix H K α) hiid
          (measurable_decayShiftedMatrix (measurable_consensusErrorMatrix H K) α)
          hL2 Q)).val.PosDef) :
    IsMeanSquareExponentiallyStableWithRate P graininess (consensusErrorMatrix H K) α ∧
      (∃ hTbar : ∀ z ∈ spectrum ℂ
          ((1 + meanScaledMatrix P graininess (consensusDecayMatrix H K α)).map Complex.ofReal),
          ‖z‖ < 1,
        spectralRadius ℂ (complexifySymOp
          ((neumannSymOp
              (steinStepOp (1 + meanScaledMatrix P graininess (consensusDecayMatrix H K α)))
              (spectralRadius_steinStepOp_lt_one_of_spectrum _ hTbar)).comp
            (centeredNoiseSymOp P (consensusDecayMatrix H K α) hiid
              (measurable_decayShiftedMatrix (measurable_consensusErrorMatrix H K) α)
              hL2))) < 1) := by
  have hmses : IsMeanSquareExponentiallyStable P
      (matrixEvolution graininess (consensusDecayMatrix H K α)) :=
    (mses_iff_exists_posDef_lyap P (consensusDecayMatrix H K α) hiid
      (measurable_decayShiftedMatrix (measurable_consensusErrorMatrix H K) α) hL2).mpr hcert
  have hrate : IsMeanSquareExponentiallyStableWithRate P graininess (consensusErrorMatrix H K) α :=
    (theorem_3_consensus_decay_rate P graininess H K α).mpr hmses
  exact ⟨hrate, (corollary_1_consensus_decay_rate P hiid H K α hL2).mp hrate⟩

end Theorem3AndCorollary1

/-! ### Block-Triangular Decoupling and Eigenvector Reduction Tools -/

section BlockDecoupling

variable {Ω : Type*} [MeasurableSpace Ω]

lemma dotProduct_mulVec_bilin {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]
    (G : Matrix κ α ℝ) (Q : Matrix κ κ ℝ) (H' : Matrix κ β ℝ) (x : α → ℝ) (y : β → ℝ) :
    dotProduct (G *ᵥ x) (Q *ᵥ (H' *ᵥ y)) = dotProduct x ((Gᵀ * Q * H') *ᵥ y) := by
  symm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Quadratic-form formula for the symmetric Lyapunov operator `-S_A(Q)`:
`xᵀ (-S_A(Q)) x = xᵀ Q x - ∫ (F(μ) x)ᵀ Q (F(μ) x) dP` where `F(μ) = I + μ A(μ)`. -/
lemma neg_lyapSymOp_quadForm_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix ι ι ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (Q : SymMatrix ι) (x : ι → ℝ) :
    dotProduct x ((-(lyapSymOp P A hiid hA hL2 Q)).val *ᵥ x) =
      dotProduct x (Q.val *ᵥ x) -
        ∫ ω, dotProduct ((1 + (graininess ω 0) • A (graininess ω 0)) *ᵥ x)
          (Q.val *ᵥ ((1 + (graininess ω 0) • A (graininess ω 0)) *ᵥ x)) ∂P := by
  have hStepInt : ∀ i j, Integrable
      (fun ω ↦ ((1 + (graininess ω 0) • A (graininess ω 0)).transpose * Q.val *
        (1 + (graininess ω 0) • A (graininess ω 0))) i j) P := by
    intro i j
    have h1 := integrable_oneStepLyapunovIncrement_of_hL2 P A hiid hA hL2 0 Q.val i j
    have heq : ∀ ω,
        ((1 + (graininess ω 0) • A (graininess ω 0)).transpose * Q.val *
          (1 + (graininess ω 0) • A (graininess ω 0))) i j =
          Q.val i j +
            oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) Q.val i j := by
      intro ω
      have hmat :
          (1 + (graininess ω 0) • A (graininess ω 0)).transpose * Q.val *
            (1 + (graininess ω 0) • A (graininess ω 0)) =
            Q.val + oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) Q.val := by
        simp only [oneStepLyapunovIncrement, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      exact congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hmat
    exact ((integrable_const (Q.val i j)).add h1).congr (Eventually.of_forall fun ω ↦ (heq ω).symm)
  have hquad_pt : ∀ ω,
      dotProduct ((1 + (graininess ω 0) • A (graininess ω 0)) *ᵥ x)
        (Q.val *ᵥ ((1 + (graininess ω 0) • A (graininess ω 0)) *ᵥ x)) =
        ∑ i : ι, ∑ j : ι, x i *
          (((1 + (graininess ω 0) • A (graininess ω 0)).transpose * Q.val *
            (1 + (graininess ω 0) • A (graininess ω 0))) i j) * x j := by
    intro ω
    rw [dotProduct_mulVec_bilin]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hquad_pt]
  have hint_ij : ∀ i j : ι, Integrable
      (fun ω ↦ x i * (((1 + (graininess ω 0) • A (graininess ω 0)).transpose * Q.val *
        (1 + (graininess ω 0) • A (graininess ω 0))) i j) * x j) P := by
    intro i j
    exact ((hStepInt i j).const_mul (x i)).mul_const (x j)
  rw [integral_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j)]
  simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_ij _ j),
    integral_mul_const, integral_const_mul]
  -- Simplify LHS via the definition of `lyapSymOp`.
  have hS : ∀ i j : ι,
      (lyapSymOp P A hiid hA hL2 Q).val i j =
        (∫ ω, ((1 + (graininess ω 0) • A (graininess ω 0)).transpose * Q.val *
          (1 + (graininess ω 0) • A (graininess ω 0))) i j ∂P) - Q.val i j := by
    intro i j
    change ∫ ω, oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) Q.val i j ∂P = _
    have hpt : ∀ ω,
        oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) Q.val i j =
          ((1 + (graininess ω 0) • A (graininess ω 0)).transpose * Q.val *
            (1 + (graininess ω 0) • A (graininess ω 0))) i j - Q.val i j := by
      intro ω
      have hmat :
          (1 + (graininess ω 0) • A (graininess ω 0)).transpose * Q.val *
            (1 + (graininess ω 0) • A (graininess ω 0)) - Q.val =
            oneStepLyapunovIncrement ((graininess ω 0) • A (graininess ω 0)) Q.val := by
        simp only [oneStepLyapunovIncrement, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      exact (congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hmat).symm
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_sub (hStepInt i j) (integrable_const _), integral_const]
    simp
  simp only [SymMatrix.neg_val, Matrix.neg_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, hS]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinate reindexing invariance for strict Lyapunov certificates:
if `e : α ≃ β` and `A' μ = (A μ).reindex e e`, then existence of `Q > 0` with `-S_A(Q) > 0`
transfers directly to `A'`. -/
theorem exists_posDef_lyap_of_reindex
    {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (A : ℝ → Matrix α α ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A)
    (hcert : ∃ Q : SymMatrix α, Q.val.PosDef ∧ (-(lyapSymOp P A hiid hA hL2 Q)).val.PosDef) :
    let A' : ℝ → Matrix β β ℝ := fun r ↦ (A r).reindex e e
    let hA' : ∀ i j, Measurable fun r : ℝ ↦ A' r i j := fun i j ↦ hA (e.symm i) (e.symm j)
    let hL2' : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A' :=
      fun i j ↦ hL2 (e.symm i) (e.symm j)
    ∃ Q' : SymMatrix β, Q'.val.PosDef ∧ (-(lyapSymOp P A' hiid hA' hL2' Q')).val.PosDef := by
  classical
  intro A' hA' hL2'
  obtain ⟨Q, hQpos, hSpos⟩ := hcert
  have hQ'_herm : (Q.val.reindex e e).IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrArg (fun M : Matrix α α ℝ ↦ M (e.symm i) (e.symm j))
      ((isHermitian_iff_transpose_eq Q.val).mp Q.isHermitian)
  let Q' : SymMatrix β := ⟨Q.val.reindex e e, hQ'_herm⟩
  have hdot_reindex : ∀ (M : Matrix α α ℝ) (y : β → ℝ),
      dotProduct y ((M.reindex e e) *ᵥ y) = dotProduct (y ∘ e) (M *ᵥ (y ∘ e)) := by
    intro M y
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← Equiv.sum_comp e]
    simp
  have hQ'_pos : Q'.val.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Q'.isHermitian, fun y hy ↦ ?_⟩
    simp only [star_trivial]
    rw [hdot_reindex]
    have hye : y ∘ e ≠ 0 := fun h ↦ hy (funext fun b ↦ by
      have := congrFun h (e.symm b); simpa using this)
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hQpos).2 hye
  have hS'_pos : (-(lyapSymOp P A' hiid hA' hL2' Q')).val.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(-(lyapSymOp P A' hiid hA' hL2' Q')).isHermitian, fun y hy ↦ ?_⟩
    simp only [star_trivial]
    rw [neg_lyapSymOp_quadForm_eq]
    have hye : y ∘ e ≠ 0 := fun h ↦ hy (funext fun b ↦ by
      have := congrFun h (e.symm b); simpa using this)
    have hstep_eq : ∀ ω,
        dotProduct ((1 + (graininess ω 0) • A' (graininess ω 0)) *ᵥ y)
          (Q'.val *ᵥ ((1 + (graininess ω 0) • A' (graininess ω 0)) *ᵥ y)) =
        dotProduct ((1 + (graininess ω 0) • A (graininess ω 0)) *ᵥ (y ∘ e))
          (Q.val *ᵥ ((1 + (graininess ω 0) • A (graininess ω 0)) *ᵥ (y ∘ e))) := by
      intro ω
      rw [hdot_reindex]
      have hvec : ((1 + (graininess ω 0) • A' (graininess ω 0)) *ᵥ y) ∘ e =
          (1 + (graininess ω 0) • A (graininess ω 0)) *ᵥ (y ∘ e) := by
        funext a
        simp only [Function.comp_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [A', Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply]
        refine congrArg (y (e a) + graininess ω 0 * ·) ?_
        rw [← Equiv.sum_comp e]
        simp only [Equiv.symm_apply_apply]
        rfl
      rw [hvec]
    simp_rw [hstep_eq]
    rw [hdot_reindex, ← neg_lyapSymOp_quadForm_eq P A hiid hA hL2 Q (y ∘ e)]
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hSpos).2 hye
  exact ⟨Q', hQ'_pos, hS'_pos⟩

private lemma integrable_mul_transpose_mul_of_L2
    {ι₂ α β : Type*} [Fintype ι₂]
    (P : Measure Ω) (Q₂ : Matrix ι₂ ι₂ ℝ)
    {G : Ω → Matrix ι₂ α ℝ} {H' : Ω → Matrix ι₂ β ℝ}
    (hGm : ∀ i j, AEStronglyMeasurable (fun ω ↦ G ω i j) P)
    (hHm : ∀ i j, AEStronglyMeasurable (fun ω ↦ H' ω i j) P)
    (hG2 : ∀ i j, Integrable (fun ω ↦ (G ω i j) ^ 2) P)
    (hH2 : ∀ i j, Integrable (fun ω ↦ (H' ω i j) ^ 2) P)
    (a : α) (b : β) :
    Integrable (fun ω ↦ ((G ω)ᵀ * Q₂ * H' ω) a b) P := by
  have hpt : ∀ ω, ((G ω)ᵀ * Q₂ * H' ω) a b =
      ∑ k : ι₂, ∑ l : ι₂, Q₂ k l * (G ω k a * H' ω l b) := by
    intro ω
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hpt]
  refine integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ Integrable.const_mul ?_ (Q₂ k l)
  have hdom : Integrable (fun ω ↦ (G ω k a) ^ 2 + (H' ω l b) ^ 2) P :=
    (hG2 k a).add (hH2 l b)
  refine hdom.mono' ((hGm k a).mul (hHm l b)) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|G ω k a| - |H' ω l b|), sq_abs (G ω k a), sq_abs (H' ω l b)]

/-- **2-Block Lower-Triangular Gluing Theorem**:
If `A(μ) = fromBlocks (A₁₁ μ) 0 (A₂₁ μ) (A₂₂ μ)` is block lower-triangular on `ι₁ ⊕ ι₂`, and
each diagonal block `A₁₁`, `A₂₂` admits a strict positive-definite Lyapunov certificate, then
the coupled system `A` admits a block-diagonal strict positive-definite Lyapunov certificate
`diag(Q₁, w Q₂)` for sufficiently small `w > 0`. -/
theorem exists_posDef_lyap_fromBlocks_zero₁₂
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ}
    (A₁₁ : ℝ → Matrix ι₁ ι₁ ℝ) (A₂₁ : ℝ → Matrix ι₂ ι₁ ℝ) (A₂₂ : ℝ → Matrix ι₂ ι₂ ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hA₁₁ : ∀ i j, Measurable fun r : ℝ ↦ A₁₁ r i j)
    (hA₂₁ : ∀ i j, Measurable fun r : ℝ ↦ A₂₁ r i j)
    (hA₂₂ : ∀ i j, Measurable fun r : ℝ ↦ A₂₂ r i j)
    (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0)
      (fun r ↦ Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r)))
    (hcert₁ : ∃ Q₁ : SymMatrix ι₁, Q₁.val.PosDef ∧
      (-(lyapSymOp P A₁₁ hiid hA₁₁
          (fun i j ↦ hL2 (Sum.inl i) (Sum.inl j)) Q₁)).val.PosDef)
    (hcert₂ : ∃ Q₂ : SymMatrix ι₂, Q₂.val.PosDef ∧
      (-(lyapSymOp P A₂₂ hiid hA₂₂
          (fun i j ↦ hL2 (Sum.inr i) (Sum.inr j)) Q₂)).val.PosDef) :
    let A : ℝ → Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ :=
      fun r ↦ Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r)
    let hA : ∀ i j, Measurable fun r : ℝ ↦ A r i j := by
      rintro (i | i) (j | j)
      · exact hA₁₁ i j
      · exact measurable_const
      · exact hA₂₁ i j
      · exact hA₂₂ i j
    ∃ Q : SymMatrix (ι₁ ⊕ ι₂), Q.val.PosDef ∧ (-(lyapSymOp P A hiid hA hL2 Q)).val.PosDef := by
  classical
  intro A hA
  let hL2₁ : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A₁₁ :=
    fun i j ↦ hL2 (Sum.inl i) (Sum.inl j)
  let hL2₂ : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A₂₂ :=
    fun i j ↦ hL2 (Sum.inr i) (Sum.inr j)
  obtain ⟨Q₁, hQ₁, hS₁⟩ := hcert₁
  obtain ⟨Q₂, hQ₂, hS₂⟩ := hcert₂
  -- Positive lower bounds on `-S₁(Q₁)` and `-S₂(Q₂)` via `StochTimeScale.posDef_exists_bounds`.
  obtain ⟨c₁, _, hc₁, _, hlb₁, _⟩ := posDef_exists_bounds hS₁
  obtain ⟨c₂, _, hc₂, _, hlb₂, _⟩ := posDef_exists_bounds hS₂
  -- Expected Gram blocks for coupling `F₂₁ = μ A₂₁(μ)` and `F₂₂ = I + μ A₂₂(μ)`.
  let F₂₁ : Ω → Matrix ι₂ ι₁ ℝ := fun ω ↦ (graininess ω 0) • A₂₁ (graininess ω 0)
  let F₂₂ : Ω → Matrix ι₂ ι₂ ℝ := fun ω ↦ 1 + (graininess ω 0) • A₂₂ (graininess ω 0)
  -- Integrability of `F₂₁ᵀ Q₂ F₂₁` and `F₂₁ᵀ Q₂ F₂₂` entries directly from `hL2`.
  have hF₂₁_L2 : ∀ i j, Integrable (fun ω ↦ (F₂₁ ω i j) ^ 2) P := fun i j ↦ by
    simpa [F₂₁, A] using hL2 (Sum.inr i) (Sum.inl j)
  have hF₂₂_L2 : ∀ i j, Integrable (fun ω ↦ (F₂₂ ω i j) ^ 2) P := fun i j ↦ by
    have hsq : Integrable (fun ω ↦ ((graininess ω 0 • A₂₂ (graininess ω 0)) i j) ^ 2) P :=
      hL2₂ i j
    have hmeas : AEStronglyMeasurable (fun ω ↦ (F₂₂ ω i j) ^ 2) P :=
      ((measurable_const.add
        ((hiid.1 0).mul ((hA₂₂ i j).comp (hiid.1 0)))).pow_const 2).aestronglyMeasurable
    refine ((integrable_const (2 * ((1 : Matrix ι₂ ι₂ ℝ) i j) ^ 2)).add
        (hsq.const_mul 2)).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [F₂₂, Matrix.add_apply, Pi.add_apply]
    nlinarith [sq_nonneg
      ((1 : Matrix ι₂ ι₂ ℝ) i j - ((graininess ω 0) • A₂₂ (graininess ω 0)) i j)]
  have hF₂₁_m : ∀ i j, AEStronglyMeasurable (fun ω ↦ F₂₁ ω i j) P :=
    fun i j ↦ ((hiid.1 0).mul ((hA₂₁ i j).comp (hiid.1 0))).aestronglyMeasurable
  have hF₂₂_m : ∀ i j, AEStronglyMeasurable (fun ω ↦ F₂₂ ω i j) P := fun i j ↦
    (measurable_const.add ((hiid.1 0).mul ((hA₂₂ i j).comp (hiid.1 0)))).aestronglyMeasurable
  have hG11_int : ∀ a b, Integrable (fun ω ↦ ((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) a b) P :=
    integrable_mul_transpose_mul_of_L2 P Q₂.val hF₂₁_m hF₂₁_m hF₂₁_L2 hF₂₁_L2
  have hG12_int : ∀ a b, Integrable (fun ω ↦ ((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) a b) P :=
    integrable_mul_transpose_mul_of_L2 P Q₂.val hF₂₁_m hF₂₂_m hF₂₁_L2 hF₂₂_L2
  -- Define Frobenius bounds `M₁₁`, `M₁₂` for the expected coupling blocks.
  let G₁₁ : Matrix ι₁ ι₁ ℝ := Matrix.of fun a b ↦ ∫ ω, ((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) a b ∂P
  let G₁₂ : Matrix ι₁ ι₂ ℝ := Matrix.of fun a b ↦ ∫ ω, ((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) a b ∂P
  let M₁₁ : ℝ := ∑ a : ι₁, ∑ b : ι₁, |G₁₁ a b|
  let M₁₂ : ℝ := ∑ a : ι₁, ∑ b : ι₂, |G₁₂ a b|
  have hM₁₁_nn : 0 ≤ M₁₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hM₁₂_nn : 0 ≤ M₁₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  -- Bound bilinear forms via Cauchy–Schwarz: `|vᵀ G u| ≤ (∑ |G_{ab}|) ‖v‖₂ ‖u‖₂` (even simpler:
  -- `|v_a u_b| ≤ (v_a² + u_b²)/2` or `v_a² ≤ ∑ v²`!).
  have hG11_bound : ∀ v : ι₁ → ℝ,
      dotProduct v (G₁₁ *ᵥ v) ≤ M₁₁ * (∑ a : ι₁, v a ^ 2) := by
    intro v
    set S1 := ∑ a : ι₁, v a ^ 2
    have hv_le : ∀ a b : ι₁, |v a * v b| ≤ S1 := fun a b ↦ by
      have ha : v a ^ 2 ≤ S1 := Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ a)
      have hb : v b ^ 2 ≤ S1 := Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ b)
      rw [abs_mul]
      nlinarith [sq_nonneg (|v a| - |v b|), sq_abs (v a), sq_abs (v b)]
    calc dotProduct v (G₁₁ *ᵥ v)
        = ∑ a : ι₁, ∑ b : ι₁, G₁₁ a b * (v a * v b) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ ≤ ∑ a : ι₁, ∑ b : ι₁, |G₁₁ a b| * S1 := by
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
            calc G₁₁ a b * (v a * v b) ≤ |G₁₁ a b * (v a * v b)| := le_abs_self _
              _ = |G₁₁ a b| * |v a * v b| := abs_mul _ _
              _ ≤ |G₁₁ a b| * S1 := mul_le_mul_of_nonneg_left (hv_le a b) (abs_nonneg _)
      _ = M₁₁ * S1 := by
            simp only [M₁₁, Finset.sum_mul]
  have hG12_bound : ∀ (v : ι₁ → ℝ) (u : ι₂ → ℝ),
      2 * |dotProduct v (G₁₂ *ᵥ u)| ≤
        (2 * M₁₂ ^ 2 / c₂) * (∑ a : ι₁, v a ^ 2) + (c₂ / 2) * (∑ b : ι₂, u b ^ 2) := by
    intro v u
    set S1 := ∑ a : ι₁, v a ^ 2
    set S2 := ∑ b : ι₂, u b ^ 2
    have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs : |dotProduct v (G₁₂ *ᵥ u)| ≤ M₁₂ * Real.sqrt S1 * Real.sqrt S2 := by
      have hterm : ∀ a : ι₁, ∀ b : ι₂, |v a * u b| ≤ Real.sqrt S1 * Real.sqrt S2 := fun a b ↦ by
        rw [abs_mul]
        have ha : |v a| ≤ Real.sqrt S1 := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ a))
        have hb : |u b| ≤ Real.sqrt S2 := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k)) (Finset.mem_univ b))
        exact mul_le_mul ha hb (abs_nonneg _) (Real.sqrt_nonneg _)
      calc |dotProduct v (G₁₂ *ᵥ u)|
          = |∑ a : ι₁, ∑ b : ι₂, G₁₂ a b * (v a * u b)| := by
              congr 1
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        _ ≤ ∑ a : ι₁, ∑ b : ι₂, |G₁₂ a b * (v a * u b)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ a : ι₁, ∑ b : ι₂, |G₁₂ a b| * (Real.sqrt S1 * Real.sqrt S2) := by
              refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hterm a b) (abs_nonneg _)
        _ = M₁₂ * Real.sqrt S1 * Real.sqrt S2 := by
              simp only [M₁₂, Finset.sum_mul, mul_assoc]
    -- Apply Young's inequality `2 (M₁₂ √S1) (√S2) ≤ (2 M₁₂² / c₂) S1 + (c₂ / 2) S2`.
    have hyoung : 2 * (M₁₂ * Real.sqrt S1 * Real.sqrt S2) ≤
        (2 * M₁₂ ^ 2 / c₂) * S1 + (c₂ / 2) * S2 := by
      have hsq :
          0 ≤ (Real.sqrt (2 / c₂) * M₁₂ * Real.sqrt S1 - Real.sqrt (c₂ / 2) * Real.sqrt S2) ^ 2 :=
        sq_nonneg _
      have h1 : Real.sqrt (2 / c₂) ^ 2 = 2 / c₂ := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (c₂ / 2) ^ 2 = c₂ / 2 := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (2 / c₂) * Real.sqrt (c₂ / 2) = 1 := by
        rw [← Real.sqrt_mul (by positivity), show (2 / c₂) * (c₂ / 2) = 1 by field_simp [hc₂.ne'],
          Real.sqrt_one]
      have h4 : Real.sqrt S1 ^ 2 = S1 := Real.sq_sqrt hS1_nn
      have h5 : Real.sqrt S2 ^ 2 = S2 := Real.sq_sqrt hS2_nn
      have hexp :
          (Real.sqrt (2 / c₂) * M₁₂ * Real.sqrt S1 - Real.sqrt (c₂ / 2) * Real.sqrt S2) ^ 2 =
            (2 * M₁₂ ^ 2 / c₂) * S1 + (c₂ / 2) * S2 - 2 * (M₁₂ * Real.sqrt S1 * Real.sqrt S2) := by
        calc
          (Real.sqrt (2 / c₂) * M₁₂ * Real.sqrt S1 - Real.sqrt (c₂ / 2) * Real.sqrt S2) ^ 2
              = (Real.sqrt (2 / c₂) ^ 2) * M₁₂ ^ 2 * (Real.sqrt S1 ^ 2) +
                  (Real.sqrt (c₂ / 2) ^ 2) * (Real.sqrt S2 ^ 2) -
                  2 * (Real.sqrt (2 / c₂) * Real.sqrt (c₂ / 2)) *
                    (M₁₂ * Real.sqrt S1 * Real.sqrt S2) := by ring
          _ = (2 / c₂) * M₁₂ ^ 2 * S1 + (c₂ / 2) * S2 -
                2 * 1 * (M₁₂ * Real.sqrt S1 * Real.sqrt S2) := by
                rw [h1, h2, h3, h4, h5]
          _ = (2 * M₁₂ ^ 2 / c₂) * S1 + (c₂ / 2) * S2 -
                2 * (M₁₂ * Real.sqrt S1 * Real.sqrt S2) := by
                ring
      linarith
    linarith
  -- Choose `w > 0` small enough so `w * (M₁₁ + 2 M₁₂² / c₂) < c₁`.
  let K : ℝ := M₁₁ + 2 * M₁₂ ^ 2 / c₂ + 1
  have hK_pos : 0 < K := by positivity
  let w : ℝ := c₁ / (2 * K)
  have hw_pos : 0 < w := by positivity
  -- Build `Q = fromBlocks Q₁ 0 0 (w • Q₂)`.
  have hQ_herm : (Matrix.fromBlocks Q₁.val 0 0 (w • Q₂.val)).IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_smul,
      (isHermitian_iff_transpose_eq Q₁.val).mp Q₁.isHermitian,
      (isHermitian_iff_transpose_eq Q₂.val).mp Q₂.isHermitian]
  let Q : SymMatrix (ι₁ ⊕ ι₂) := ⟨Matrix.fromBlocks Q₁.val 0 0 (w • Q₂.val), hQ_herm⟩
  have hQ_pos : Q.val.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Q.isHermitian, fun x hx ↦ ?_⟩
    simp only [star_trivial]
    let x₁ : ι₁ → ℝ := x ∘ Sum.inl
    let x₂ : ι₂ → ℝ := x ∘ Sum.inr
    have hsplit : dotProduct x (Q.val *ᵥ x) =
        dotProduct x₁ (Q₁.val *ᵥ x₁) + w * dotProduct x₂ (Q₂.val *ᵥ x₂) := by
      simp only [Q, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, Finset.mul_sum, x₁, x₂, Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit]
    have h1_nn : 0 ≤ dotProduct x₁ (Q₁.val *ᵥ x₁) := by
      by_cases h1 : x₁ = 0
      · simp [h1]
      · exact le_of_lt (by simpa only [star_trivial] using
          (Matrix.posDef_iff_dotProduct_mulVec.mp hQ₁).2 h1)
    have h2_nn : 0 ≤ dotProduct x₂ (Q₂.val *ᵥ x₂) := by
      by_cases h2 : x₂ = 0
      · simp [h2]
      · exact le_of_lt (by simpa only [star_trivial] using
          (Matrix.posDef_iff_dotProduct_mulVec.mp hQ₂).2 h2)
    by_cases h1 : x₁ = 0
    · have h2 : x₂ ≠ 0 := by
        intro h2
        apply hx; funext s; cases s with
        | inl i => exact congrFun h1 i
        | inr j => exact congrFun h2 j
      have h2p : 0 < dotProduct x₂ (Q₂.val *ᵥ x₂) := by
        simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hQ₂).2 h2
      nlinarith
    · have h1p : 0 < dotProduct x₁ (Q₁.val *ᵥ x₁) := by
        simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hQ₁).2 h1
      nlinarith
  have hS_pos : (-(lyapSymOp P A hiid hA hL2 Q)).val.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(-(lyapSymOp P A hiid hA hL2 Q)).isHermitian, fun x hx ↦ ?_⟩
    simp only [star_trivial]
    rw [neg_lyapSymOp_quadForm_eq]
    let x₁ : ι₁ → ℝ := x ∘ Sum.inl
    let x₂ : ι₂ → ℝ := x ∘ Sum.inr
    let F₁₁ : Ω → Matrix ι₁ ι₁ ℝ := fun ω ↦ 1 + (graininess ω 0) • A₁₁ (graininess ω 0)
    have hQ_x : dotProduct x (Q.val *ᵥ x) =
        dotProduct x₁ (Q₁.val *ᵥ x₁) + w * dotProduct x₂ (Q₂.val *ᵥ x₂) := by
      simp only [Q, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, Finset.mul_sum, x₁, x₂, Function.comp_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hFx_pt : ∀ ω,
        dotProduct ((1 + (graininess ω 0) • A (graininess ω 0)) *ᵥ x)
          (Q.val *ᵥ ((1 + (graininess ω 0) • A (graininess ω 0)) *ᵥ x)) =
          dotProduct (F₁₁ ω *ᵥ x₁) (Q₁.val *ᵥ (F₁₁ ω *ᵥ x₁)) +
            w * (dotProduct (F₂₂ ω *ᵥ x₂) (Q₂.val *ᵥ (F₂₂ ω *ᵥ x₂)) +
              dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) *ᵥ x₁) +
              2 * dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) *ᵥ x₂)) := by
      intro ω
      let y := (1 + (graininess ω 0) • A (graininess ω 0)) *ᵥ x
      have hy1 : y ∘ Sum.inl = F₁₁ ω *ᵥ x₁ := by
        funext i
        simp only [y, F₁₁, x₁, Function.comp_apply, Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp only [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        rfl
      have hy2 : y ∘ Sum.inr = F₂₁ ω *ᵥ x₁ + F₂₂ ω *ᵥ x₂ := by
        funext i
        simp only [y, F₂₁, F₂₂, x₁, x₂, A, Function.comp_apply, Matrix.add_mulVec,
          Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂]
        ring
      have hy_split : dotProduct y (Q.val *ᵥ y) =
          dotProduct (y ∘ Sum.inl) (Q₁.val *ᵥ (y ∘ Sum.inl)) +
            w * dotProduct (y ∘ Sum.inr) (Q₂.val *ᵥ (y ∘ Sum.inr)) := by
        simp only [Q, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero,
          add_zero, zero_add, Finset.mul_sum, Function.comp_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hy_split, hy1, hy2]
      have hQ₂_sym : Q₂.valᵀ = Q₂.val :=
        (isHermitian_iff_transpose_eq Q₂.val).mp Q₂.isHermitian
      have hexp2 :
          dotProduct (F₂₁ ω *ᵥ x₁ + F₂₂ ω *ᵥ x₂) (Q₂.val *ᵥ (F₂₁ ω *ᵥ x₁ + F₂₂ ω *ᵥ x₂)) =
            dotProduct (F₂₂ ω *ᵥ x₂) (Q₂.val *ᵥ (F₂₂ ω *ᵥ x₂)) +
              dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) *ᵥ x₁) +
              2 * dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) *ᵥ x₂) := by
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
        have hcross : dotProduct (F₂₂ ω *ᵥ x₂) (Q₂.val *ᵥ (F₂₁ ω *ᵥ x₁)) =
            dotProduct (F₂₁ ω *ᵥ x₁) (Q₂.val *ᵥ (F₂₂ ω *ᵥ x₂)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ₂_sym, dotProduct_comm]
        have h11 : dotProduct (F₂₁ ω *ᵥ x₁) (Q₂.val *ᵥ (F₂₁ ω *ᵥ x₁)) =
            dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) *ᵥ x₁) :=
          dotProduct_mulVec_bilin (F₂₁ ω) Q₂.val (F₂₁ ω) x₁ x₁
        have h12 : dotProduct (F₂₁ ω *ᵥ x₁) (Q₂.val *ᵥ (F₂₂ ω *ᵥ x₂)) =
            dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) *ᵥ x₂) :=
          dotProduct_mulVec_bilin (F₂₁ ω) Q₂.val (F₂₂ ω) x₁ x₂
        rw [hcross, h11, h12]
        ring
      rw [hexp2]
    -- Integrability of each piece to split the integral cleanly.
    have hint_F11 : Integrable (fun ω ↦ dotProduct (F₁₁ ω *ᵥ x₁) (Q₁.val *ᵥ (F₁₁ ω *ᵥ x₁))) P := by
      have hF11_m : ∀ i j, AEStronglyMeasurable (fun ω ↦ F₁₁ ω i j) P := fun i j ↦
        (measurable_const.add ((hiid.1 0).mul ((hA₁₁ i j).comp (hiid.1 0)))).aestronglyMeasurable
      have hF11_L2 : ∀ i j, Integrable (fun ω ↦ (F₁₁ ω i j) ^ 2) P := fun i j ↦ by
        have hsq : Integrable (fun ω ↦ ((graininess ω 0 • A₁₁ (graininess ω 0)) i j) ^ 2) P :=
          hL2₁ i j
        have hmeas : AEStronglyMeasurable (fun ω ↦ (F₁₁ ω i j) ^ 2) P :=
          ((measurable_const.add
            ((hiid.1 0).mul ((hA₁₁ i j).comp (hiid.1 0)))).pow_const 2).aestronglyMeasurable
        refine ((integrable_const (2 * ((1 : Matrix ι₁ ι₁ ℝ) i j) ^ 2)).add
            (hsq.const_mul 2)).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simp only [F₁₁, Matrix.add_apply, Pi.add_apply]
        nlinarith [sq_nonneg
          ((1 : Matrix ι₁ ι₁ ℝ) i j - ((graininess ω 0) • A₁₁ (graininess ω 0)) i j)]
      have hpt : ∀ ω, dotProduct (F₁₁ ω *ᵥ x₁) (Q₁.val *ᵥ (F₁₁ ω *ᵥ x₁)) =
          ∑ a : ι₁, ∑ b : ι₁, (x₁ a * x₁ b) * (((F₁₁ ω)ᵀ * Q₁.val * F₁₁ ω) a b) := by
        intro ω
        rw [dotProduct_mulVec_bilin]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hpt]
      have hG11' := integrable_mul_transpose_mul_of_L2 P Q₁.val hF11_m hF11_m hF11_L2 hF11_L2
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hG11' a b).const_mul _
    have hint_F22 : Integrable (fun ω ↦ dotProduct (F₂₂ ω *ᵥ x₂) (Q₂.val *ᵥ (F₂₂ ω *ᵥ x₂))) P := by
      have hpt : ∀ ω, dotProduct (F₂₂ ω *ᵥ x₂) (Q₂.val *ᵥ (F₂₂ ω *ᵥ x₂)) =
          ∑ a : ι₂, ∑ b : ι₂, (x₂ a * x₂ b) * (((F₂₂ ω)ᵀ * Q₂.val * F₂₂ ω) a b) := by
        intro ω
        rw [dotProduct_mulVec_bilin]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hpt]
      have hG22 := integrable_mul_transpose_mul_of_L2 P Q₂.val hF₂₂_m hF₂₂_m hF₂₂_L2 hF₂₂_L2
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hG22 a b).const_mul _
    have hint_G11 : Integrable (fun ω ↦ dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) *ᵥ x₁)) P := by
      have hpt : ∀ ω, dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) *ᵥ x₁) =
          ∑ a : ι₁, ∑ b : ι₁, (x₁ a * x₁ b) * (((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) a b) := by
        intro ω
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hpt]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hG11_int a b).const_mul _
    have hint_G12 : Integrable (fun ω ↦ dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) *ᵥ x₂)) P := by
      have hpt : ∀ ω, dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) *ᵥ x₂) =
          ∑ a : ι₁, ∑ b : ι₂, (x₁ a * x₂ b) * (((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) a b) := by
        intro ω
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hpt]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hG12_int a b).const_mul _
    have hint_eq_G11 :
        (∫ ω, dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) *ᵥ x₁) ∂P) =
          dotProduct x₁ (G₁₁ *ᵥ x₁) := by
      have hpt : ∀ ω, dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) *ᵥ x₁) =
          ∑ a : ι₁, ∑ b : ι₁, (x₁ a * x₁ b) * (((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) a b) := by
        intro ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hpt]
      rw [integral_finsetSum Finset.univ (fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hG11_int a b).const_mul _)]
      simp_rw [integral_finsetSum Finset.univ (fun b _ ↦ (hG11_int _ b).const_mul _),
        integral_const_mul]
      simp only [G₁₁, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hint_eq_G12 :
        (∫ ω, dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) *ᵥ x₂) ∂P) =
          dotProduct x₁ (G₁₂ *ᵥ x₂) := by
      have hpt : ∀ ω, dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) *ᵥ x₂) =
          ∑ a : ι₁, ∑ b : ι₂, (x₁ a * x₂ b) * (((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) a b) := by
        intro ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hpt]
      rw [integral_finsetSum Finset.univ (fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hG12_int a b).const_mul _)]
      simp_rw [integral_finsetSum Finset.univ (fun b _ ↦ (hG12_int _ b).const_mul _),
        integral_const_mul]
      simp only [G₁₂, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hFx_pt]
    have hint_2211 : Integrable (fun ω ↦
        dotProduct (F₂₂ ω *ᵥ x₂) (Q₂.val *ᵥ (F₂₂ ω *ᵥ x₂)) +
          dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) *ᵥ x₁)) P :=
      hint_F22.add hint_G11
    have hint_inner : Integrable (fun ω ↦
        dotProduct (F₂₂ ω *ᵥ x₂) (Q₂.val *ᵥ (F₂₂ ω *ᵥ x₂)) +
          dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₁ ω) *ᵥ x₁) +
          2 * dotProduct x₁ (((F₂₁ ω)ᵀ * Q₂.val * F₂₂ ω) *ᵥ x₂)) P :=
      hint_2211.add (hint_G12.const_mul 2)
    rw [hQ_x, integral_add hint_F11 (hint_inner.const_mul w), integral_const_mul,
      integral_add hint_2211 (hint_G12.const_mul 2), integral_add hint_F22 hint_G11,
      integral_const_mul, hint_eq_G11, hint_eq_G12]
    have hS1_eq := neg_lyapSymOp_quadForm_eq P A₁₁ hiid hA₁₁ hL2₁ Q₁ x₁
    have hS2_eq := neg_lyapSymOp_quadForm_eq P A₂₂ hiid hA₂₂ hL2₂ Q₂ x₂
    have hb1 : c₁ * (∑ i : ι₁, x₁ i ^ 2) ≤
        dotProduct x₁ (Q₁.val *ᵥ x₁) -
          ∫ ω, dotProduct (F₁₁ ω *ᵥ x₁) (Q₁.val *ᵥ (F₁₁ ω *ᵥ x₁)) ∂P := by
      rw [← hS1_eq]; exact hlb₁ x₁
    have hb2 : c₂ * (∑ i : ι₂, x₂ i ^ 2) ≤
        dotProduct x₂ (Q₂.val *ᵥ x₂) -
          ∫ ω, dotProduct (F₂₂ ω *ᵥ x₂) (Q₂.val *ᵥ (F₂₂ ω *ᵥ x₂)) ∂P := by
      rw [← hS2_eq]; exact hlb₂ x₂
    have hg11 := hG11_bound x₁
    have hg12 := hG12_bound x₁ x₂
    have habs12 : 2 * dotProduct x₁ (G₁₂ *ᵥ x₂) ≤ 2 * |dotProduct x₁ (G₁₂ *ᵥ x₂)| := by
      linarith [le_abs_self (dotProduct x₁ (G₁₂ *ᵥ x₂))]
    set S1 := ∑ i : ι₁, x₁ i ^ 2
    set S2 := ∑ i : ι₂, x₂ i ^ 2
    have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS_pos_sum : 0 < S1 + S2 := by
      by_contra hle
      push Not at hle
      have hS10 : S1 = 0 := by linarith
      have hS20 : S2 = 0 := by linarith
      apply hx; funext s; cases s with
      | inl i =>
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (x₁ k))).mp hS10 i
          (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      | inr j =>
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (x₂ k))).mp hS20 j
          (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hj
    have hwK : w * (M₁₁ + 2 * M₁₂ ^ 2 / c₂) ≤ c₁ / 2 := by
      dsimp [w, K]
      have h1 : M₁₁ + 2 * M₁₂ ^ 2 / c₂ ≤ M₁₁ + 2 * M₁₂ ^ 2 / c₂ + 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hc₁.le (by positivity : (0 : ℝ) ≤ 2 * K))
      have h3 : c₁ / (2 * K) * K = c₁ / 2 := by field_simp [hK_pos.ne']
      linarith
    have hmain :
        (c₁ / 2) * S1 + (w * c₂ / 2) * S2 ≤
          dotProduct x₁ (Q₁.val *ᵥ x₁) + w * dotProduct x₂ (Q₂.val *ᵥ x₂) -
            ((∫ ω, dotProduct (F₁₁ ω *ᵥ x₁) (Q₁.val *ᵥ (F₁₁ ω *ᵥ x₁)) ∂P) +
              w * ((∫ ω, dotProduct (F₂₂ ω *ᵥ x₂) (Q₂.val *ᵥ (F₂₂ ω *ᵥ x₂)) ∂P) +
                dotProduct x₁ (G₁₁ *ᵥ x₁) + 2 * dotProduct x₁ (G₁₂ *ᵥ x₂))) := by
      have hcoef : (c₁ - w * (M₁₁ + 2 * M₁₂ ^ 2 / c₂)) * S1 ≥ (c₁ / 2) * S1 := by
        nlinarith
      nlinarith
    have hpos_rhs : 0 < (c₁ / 2) * S1 + (w * c₂ / 2) * S2 := by
      have hm : 0 < min (c₁ / 2) (w * c₂ / 2) := lt_min (by positivity) (by positivity)
      nlinarith [min_le_left (c₁ / 2) (w * c₂ / 2), min_le_right (c₁ / 2) (w * c₂ / 2)]
    linarith
  exact ⟨Q, hQ_pos, hS_pos⟩

/-- The `2 × 2` scalar-eigenvalue block `A_d - λ B_d(μ) K` for a real scalar `λ`. -/
noncomputable def scalarBlockMatrix (lam : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (μ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  doubleIntAd - lam • (doubleIntBd μ * K)

/-- The `2 × 2` decay-shifted scalar-eigenvalue block `𝒯_λ(μ, K; α)`. -/
noncomputable def scalarBlockDecayMatrix (lam : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (α μ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  decayShiftedMatrix (scalarBlockMatrix lam K) α μ

lemma measurable_scalarBlockMatrix (lam : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    ∀ i j : Fin 2, Measurable fun μ : ℝ ↦ scalarBlockMatrix lam K μ i j := by
  intro i j
  have h1 := measurable_consensusErrorMatrix (!![lam] : Matrix (Fin 1) (Fin 1) ℝ) K (0, i) (0, j)
  have heq : (fun μ ↦ consensusErrorMatrix (!![lam] : Matrix (Fin 1) (Fin 1) ℝ) K μ (0, i) (0, j)) =
      fun μ ↦ scalarBlockMatrix lam K μ i j := by
    funext μ
    simp [consensusErrorMatrix_apply, scalarBlockMatrix]
  rwa [heq] at h1

/-- **Lower-Triangular Topology Decoupling Theorem**:
If `H : Matrix (Fin N) (Fin N) ℝ` is lower-triangular (`∀ i j, i < j → H i j = 0`), and for
every diagonal entry `H i i` the `2 × 2` shifted block `scalarBlockDecayMatrix (H i i) K α`
admits a strict Lyapunov certificate, then the full `2N × 2N` consensus decay system
`consensusDecayMatrix H K α` admits a strict Lyapunov certificate. -/
theorem exists_posDef_lyap_lowerTriangular_consensus
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    (K : Matrix (Fin 1) (Fin 2) ℝ) (α : ℝ) :
    ∀ {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ),
      (∀ i j : Fin N, i < j → H i j = 0) →
      (hL2 : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0)
        (consensusDecayMatrix H K α)) →
      (∀ i : Fin N,
        ∃ Q : SymMatrix (Fin 2), Q.val.PosDef ∧
          (-(lyapSymOp P (scalarBlockDecayMatrix (H i i) K α) hiid
              (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix (H i i) K) α)
              (fun a b ↦ by
                have h := hL2 (i, a) (i, b)
                have hpt : ∀ r : ℝ,
                    (r • consensusDecayMatrix H K α r) (i, a) (i, b) =
                      (r • scalarBlockDecayMatrix (H i i) K α r) a b := fun r ↦ by
                  simp [consensusDecayMatrix, scalarBlockDecayMatrix, decayShiftedMatrix,
                    consensusErrorMatrix_apply, scalarBlockMatrix, Matrix.one_apply]
                simpa only [hpt] using h) Q)).val.PosDef) →
      ∃ Q : SymMatrix (Fin N × Fin 2), Q.val.PosDef ∧
        (-(lyapSymOp P (consensusDecayMatrix H K α) hiid
            (measurable_decayShiftedMatrix (measurable_consensusErrorMatrix H K) α)
            hL2 Q)).val.PosDef := by
  intro N
  induction N with
  | zero =>
    intro H _ hL2 _
    refine ⟨⟨0, by simp [Matrix.IsHermitian]⟩, ?_, ?_⟩
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      exact ⟨by simp [Matrix.IsHermitian], fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      exact ⟨(-(lyapSymOp P _ hiid _ hL2 _)).isHermitian,
        fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  | succ N ih =>
    intro H htri hL2 hdiag_certs
    -- Split `Fin (N + 1) × Fin 2` via `e : (Fin 2) ⊕ (Fin N × Fin 2) ≃ Fin (N + 1) × Fin 2`
    -- isolating row `0` (upper-left `2 × 2` block) and tail `Fin N` (lower-right `2N × 2N` block).
    let e : Fin 2 ⊕ (Fin N × Fin 2) ≃ Fin (N + 1) × Fin 2 :=
      { toFun := fun s ↦ match s with | Sum.inl a => (0, a) | Sum.inr p => (p.1.succ, p.2)
        invFun := fun p ↦ Fin.cases (fun a ↦ Sum.inl a) (fun j a ↦ Sum.inr (j, a)) p.1 p.2
        left_inv := fun s ↦ by cases s with | inl a => rfl | inr p => rfl
        right_inv := fun ⟨i, a⟩ ↦ by revert a; refine Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i }
    let Htail : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ H i.succ j.succ
    have htri_tail : ∀ i j : Fin N, i < j → Htail i j = 0 :=
      fun i j hij ↦ htri i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    let A₁₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := scalarBlockDecayMatrix (H 0 0) K α
    let A₂₂ : ℝ → Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := consensusDecayMatrix Htail K α
    let A₂₁ : ℝ → Matrix (Fin N × Fin 2) (Fin 2) ℝ :=
      fun r ↦ Matrix.of fun p a ↦ consensusDecayMatrix H K α r (p.1.succ, p.2) (0, a)
    have hblock_eq : ∀ r : ℝ,
        consensusDecayMatrix H K α r =
          (Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r)).reindex e e := by
      intro r
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          simp [e, A₁₁, consensusDecayMatrix, scalarBlockDecayMatrix, decayShiftedMatrix,
            consensusErrorMatrix_apply, scalarBlockMatrix, Matrix.one_apply]
        | succ j' =>
          have h0j : H 0 j'.succ = 0 := htri 0 j'.succ (Fin.succ_pos j')
          simp [e, consensusDecayMatrix, decayShiftedMatrix, consensusErrorMatrix_apply,
            (Fin.succ_ne_zero j').symm, h0j]
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp [e, A₂₁]
        | succ j' =>
          simp [e, A₂₂, Htail, consensusDecayMatrix, decayShiftedMatrix, consensusErrorMatrix_apply,
            Matrix.one_apply]
    have hL2_blk : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0)
        (fun r ↦ Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r)) := by
      intro s t
      have h := hL2 (e s) (e t)
      have hpt : ∀ r : ℝ,
          (r • Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r)) s t =
            (r • consensusDecayMatrix H K α r) (e s) (e t) := by
        intro r
        rw [hblock_eq r]
        simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      simpa only [hpt] using h
    have hA₁₁_m : ∀ a b, Measurable fun r ↦ A₁₁ r a b :=
      measurable_decayShiftedMatrix (measurable_scalarBlockMatrix (H 0 0) K) α
    have hA₂₂_m : ∀ p q, Measurable fun r ↦ A₂₂ r p q :=
      measurable_decayShiftedMatrix (measurable_consensusErrorMatrix Htail K) α
    have hA₂₁_m : ∀ p a, Measurable fun r ↦ A₂₁ r p a :=
      fun p a ↦ measurable_decayShiftedMatrix (measurable_consensusErrorMatrix H K) α
        (p.1.succ, p.2) (0, a)
    have hcert₁ : ∃ Q₁ : SymMatrix (Fin 2), Q₁.val.PosDef ∧
        (-(lyapSymOp P A₁₁ hiid hA₁₁_m
            (fun a b ↦ hL2_blk (Sum.inl a) (Sum.inl b)) Q₁)).val.PosDef := by
      simpa only [A₁₁] using hdiag_certs 0
    have hL2_tail : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0) A₂₂ :=
      fun p q ↦ hL2_blk (Sum.inr p) (Sum.inr q)
    have hcert₂ := ih Htail htri_tail hL2_tail (fun i ↦ by
      simpa only [Htail, Matrix.of_apply] using hdiag_certs i.succ)
    have hblk_cert := exists_posDef_lyap_fromBlocks_zero₁₂ P A₁₁ A₂₁ A₂₂ hiid
      hA₁₁_m hA₂₁_m hA₂₂_m hL2_blk hcert₁ hcert₂
    let hA_blk : ∀ s t, Measurable fun r ↦ Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r) s t := by
      rintro (a | p) (b | q)
      · exact hA₁₁_m a b
      · exact measurable_const
      · exact hA₂₁_m p b
      · exact hA₂₂_m p q
    have hre := exists_posDef_lyap_of_reindex e P
      (fun r ↦ Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r)) hiid hA_blk hL2_blk hblk_cert
    obtain ⟨Q', hQ'pos, hS'pos⟩ := hre
    refine ⟨Q', hQ'pos, ?_⟩
    have hmat_eq :
        (-(lyapSymOp P (consensusDecayMatrix H K α) hiid
            (measurable_decayShiftedMatrix (measurable_consensusErrorMatrix H K) α) hL2 Q')).val =
        (-(lyapSymOp P (fun r ↦ (Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r)).reindex e e) hiid
            (fun p q ↦ hA_blk (e.symm p) (e.symm q))
            (fun p q ↦ hL2_blk (e.symm p) (e.symm q)) Q')).val := by
      ext p q
      simp only [SymMatrix.neg_val, Matrix.neg_apply, lyapSymOp, LinearMap.coe_mk, AddHom.coe_mk,
        stochasticLyapunovOperator, Matrix.of_apply]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hblock_eq (graininess ω 0)]
    rw [hmat_eq]
    exact hS'pos

/-- **Eigenvector Invariance for Consensus Dynamics**:
If `H *ᵥ v = lam • v` (real eigenvector `v` with real eigenvalue `lam`), then on vectors of the
form `v ⊗ y`, the full `2N × 2N` shifted evolution `consensusDecayMatrix H K α` reduces exactly
to `v ⊗ (scalarBlockDecayMatrix lam K α evolution of y)`. -/
theorem matrixEvolution_consensusDecay_kronecker_eigenvector {N : ℕ}
    (graininess : Ω → ℕ → ℝ) (H : Matrix (Fin N) (Fin N) ℝ)
    (K : Matrix (Fin 1) (Fin 2) ℝ) (α lam : ℝ) (v : Fin N → ℝ)
    (hv : H *ᵥ v = lam • v) (y₀ : Fin 2 → ℝ) (n : ℕ) (ω : Ω) :
    matrixEvolution graininess (consensusDecayMatrix H K α) n (fun p ↦ v p.1 * y₀ p.2) ω =
      fun p ↦ v p.1 * matrixEvolution graininess (scalarBlockDecayMatrix lam K α) n y₀ ω p.2 := by
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    ext ⟨i, a⟩
    rw [matrixEvolution_succ, matrixEvolution_succ, ih]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, consensusDecayMatrix, scalarBlockDecayMatrix, decayShiftedMatrix]
    -- Show `(consensusErrorMatrix H K μ *ᵥ (v ⊗ y)) (i, a) = v i * (scalarBlockMatrix …) a`.
    have herr : ∀ (μ : ℝ) (y : Fin 2 → ℝ),
        (consensusErrorMatrix H K μ *ᵥ (fun p : Fin N × Fin 2 ↦ v p.1 * y p.2)) (i, a) =
          v i * (scalarBlockMatrix lam K μ *ᵥ y) a := by
      intro μ y
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, consensusErrorMatrix_apply,
        sub_mul, Finset.sum_sub_distrib, scalarBlockMatrix, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      have h1 :
          (∑ j : Fin N, ∑ b : Fin 2, (if i = j then doubleIntAd a b else 0) * (v j * y b)) =
            v i * ∑ b : Fin 2, doubleIntAd a b * y b := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hterm : ∀ j : Fin N,
            (if i = j then doubleIntAd a b else 0) * (v j * y b) =
              if j = i then v i * (doubleIntAd a b * y b) else 0 := by
          intro j
          by_cases h : j = i
          · subst h; simp [mul_left_comm, mul_comm]
          · have hne : i ≠ j := Ne.symm h
            simp [h, hne]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 :
          (∑ j : Fin N, ∑ b : Fin 2, H i j * (doubleIntBd μ * K) a b * (v j * y b)) =
            v i * ∑ b : Fin 2, (lam * (doubleIntBd μ * K) a b) * y b := by
        have hHv : ∑ j : Fin N, H i j * v j = lam * v i := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hv i
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hfac :
            (∑ j : Fin N, H i j * (doubleIntBd μ * K) a b * (v j * y b)) =
              (∑ j : Fin N, H i j * v j) * ((doubleIntBd μ * K) a b * y b) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hfac, hHv]
        ring
      rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
    have hstep := herr (graininess ω n)
      (matrixEvolution graininess (scalarBlockDecayMatrix lam K α) n y₀ ω)
    rw [hstep]
    ring

/-- **Dual Instability Certificate along a Real Eigenvector**:
If `H *ᵥ v = lam • v` with `v ≠ 0`, and there exists a `2 × 2` symmetric matrix `P_mat > 0`
such that `𝔼[F_λ(μ)ᵀ P_mat F_λ(μ)] ≥ P_mat` (equivalently `S_{𝒯_λ}(P_mat) ≥ 0`, or even
`𝔼[(F_λ x)ᵀ P_mat (F_λ x)] ≥ xᵀ P_mat x` for all `x`), then the consensus system is **NOT**
mean-square exponentially stable with decay rate `> α`!
(In fact, `𝔼[y_nᵀ P_mat y_n] ≥ y₀ᵀ P_mat y₀ > 0` for all `n`, preventing decay to `0`.) -/
theorem not_mses_with_rate_of_real_eigenvector_nondecay {N : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (hiid : IsIIDGraininess P graininess)
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (α lam : ℝ)
    (v : Fin N → ℝ) (hv_ne : v ≠ 0) (hv : H *ᵥ v = lam • v)
    (hL2_lam : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ graininess ω 0)
      (scalarBlockDecayMatrix lam K α))
    (Q : SymMatrix (Fin 2)) (hQ_pos : Q.val.PosDef)
    (hS_nonneg : (lyapSymOp P (scalarBlockDecayMatrix lam K α) hiid
      (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix lam K) α)
      hL2_lam Q).val.PosSemidef) :
    ¬ IsMeanSquareExponentiallyStableWithRate P graininess (consensusErrorMatrix H K) α := by
  intro hrate
  have hmses := (theorem_3_consensus_decay_rate P graininess H K α).mp hrate
  obtain ⟨C, ρ, hC, hρ0, hρ1, hbound⟩ := hmses
  -- Show `𝔼[y_nᵀ Q y_n] ≥ y₀ᵀ Q y₀` for all `n` along the `2 × 2` block evolution!
  let A_lam := scalarBlockDecayMatrix lam K α
  have hA_m := measurable_decayShiftedMatrix (measurable_scalarBlockMatrix lam K) α
  let y₀ : Fin 2 → ℝ := ![1, 0]
  have hy₀_ne : y₀ ≠ 0 := by intro h; have := congrFun h 0; norm_num [y₀] at this
  have hQ0_pos : 0 < dotProduct y₀ (Q.val *ᵥ y₀) := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hQ_pos).2 hy₀_ne
  -- Step-by-step lower bound `expectedQuadraticEnergy ≥ y₀ᵀ Q y₀`.
  have hmono : ∀ n : ℕ,
      dotProduct y₀ (Q.val *ᵥ y₀) ≤
        expectedQuadraticEnergy P (matrixEvolution graininess A_lam) Q.val n y₀ := by
    intro n
    induction n with
    | zero =>
      simp only [expectedQuadraticEnergy, quadraticEnergyIntegrand, matrixEvolution_zero,
        integral_const, probReal_univ, one_smul]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    | succ n ih =>
      refine ih.trans ?_
      -- Rewrite `E[y_{n+1}ᵀ Q y_{n+1}] - E[y_nᵀ Q y_n] = tr(S_{A_lam}(Q) * X(n)) ≥ 0`
      -- or directly using `expectedQuadraticEnergy_succ_sub_eq`!
      have hind := indepFun_step_matrixEvolution_of_isIIDGraininess P A_lam hiid hA_m n y₀
      have hquad_step :
          expectedQuadraticEnergy P (matrixEvolution graininess A_lam) Q.val (n + 1) y₀ -
            expectedQuadraticEnergy P (matrixEvolution graininess A_lam) Q.val n y₀ =
            ∑ i : Fin 2, ∑ j : Fin 2,
              (lyapSymOp P A_lam hiid hA_m hL2_lam Q).val i j *
                matrixEvolutionSecondMoment P (matrixEvolution graininess A_lam) n y₀ i j := by
        -- Expand both sides via `matrixEvolution_succ` and independence of `μ_n` from `y_n`.
        let F : Ω → Matrix (Fin 2) (Fin 2) ℝ :=
          fun ω ↦ 1 + (graininess ω n) • A_lam (graininess ω n)
        let Inc : Ω → Matrix (Fin 2) (Fin 2) ℝ :=
          fun ω ↦ oneStepLyapunovIncrement ((graininess ω n) • A_lam (graininess ω n)) Q.val
        have hdiff_pt : ∀ ω,
            quadraticEnergyIntegrand (matrixEvolution graininess A_lam) Q.val (n + 1) y₀ ω -
              quadraticEnergyIntegrand (matrixEvolution graininess A_lam) Q.val n y₀ ω =
              ∑ i : Fin 2, ∑ j : Fin 2,
                Inc ω i j *
                  (matrixEvolution graininess A_lam n y₀ ω i *
                    matrixEvolution graininess A_lam n y₀ ω j) := by
          intro ω
          have h1 : ∀ u : Fin 2 → ℝ, ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
              ∑ i : Fin 2, ∑ j : Fin 2, u i * M i j * u j = dotProduct u (M *ᵥ u) := fun u M ↦ by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          simp only [quadraticEnergyIntegrand, matrixEvolution_succ, h1]
          have hmat : (F ω)ᵀ * Q.val * F ω - Q.val = Inc ω := by
            simp only [F, Inc, oneStepLyapunovIncrement, Matrix.transpose_add, Matrix.transpose_one,
              Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
            abel
          have hsub : dotProduct (F ω *ᵥ matrixEvolution graininess A_lam n y₀ ω)
                (Q.val *ᵥ (F ω *ᵥ matrixEvolution graininess A_lam n y₀ ω)) -
              dotProduct (matrixEvolution graininess A_lam n y₀ ω)
                (Q.val *ᵥ matrixEvolution graininess A_lam n y₀ ω) =
              dotProduct (matrixEvolution graininess A_lam n y₀ ω)
                (Inc ω *ᵥ matrixEvolution graininess A_lam n y₀ ω) := by
            rw [← hmat, Matrix.sub_mulVec, dotProduct_sub]
            congr 1
            exact dotProduct_mulVec_bilin (F ω) Q.val (F ω) _ _
          rw [hsub, ← h1]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hint_n : Integrable
            (quadraticEnergyIntegrand (matrixEvolution graininess A_lam) Q.val n y₀) P := by
          unfold quadraticEnergyIntegrand
          refine integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ ?_
          have hp := integrable_matrixEvolution_pair_of_hL2 P A_lam hiid hA_m hL2_lam n y₀ i j
          exact (hp.const_mul (Q.val i j)).congr (Eventually.of_forall fun ω ↦ by ring)
        have hint_succ : Integrable
            (quadraticEnergyIntegrand (matrixEvolution graininess A_lam) Q.val (n + 1) y₀) P := by
          unfold quadraticEnergyIntegrand
          refine integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ ?_
          have hp := integrable_matrixEvolution_pair_of_hL2 P A_lam hiid hA_m hL2_lam (n + 1) y₀ i j
          exact (hp.const_mul (Q.val i j)).congr (Eventually.of_forall fun ω ↦ by ring)
        have hInc_int : ∀ i j, Integrable (fun ω ↦ Inc ω i j) P :=
          integrable_oneStepLyapunovIncrement_of_hL2 P A_lam hiid hA_m hL2_lam n Q.val
        have hInc_meas : ∀ i j, Measurable fun r : ℝ ↦
            oneStepLyapunovIncrement (r • A_lam r) Q.val i j := by
          intro i j
          simp only [oneStepLyapunovIncrement, Matrix.add_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
          have h1 : Measurable fun r : ℝ ↦ ∑ k : Fin 2, r * A_lam r k i * Q.val k j :=
            Finset.measurable_sum Finset.univ fun k _ ↦
              (measurable_id.mul (hA_m k i)).mul measurable_const
          have h2 : Measurable fun r : ℝ ↦ ∑ k : Fin 2, Q.val i k * (r * A_lam r k j) :=
            Finset.measurable_sum Finset.univ fun k _ ↦
              measurable_const.mul (measurable_id.mul (hA_m k j))
          have h3 : Measurable fun r : ℝ ↦
              ∑ k : Fin 2, (∑ l : Fin 2, r * A_lam r l i * Q.val l k) * (r * A_lam r k j) :=
            Finset.measurable_sum Finset.univ fun k _ ↦
              (Finset.measurable_sum Finset.univ fun l _ ↦
                (measurable_id.mul (hA_m l i)).mul measurable_const).mul
                (measurable_id.mul (hA_m k j))
          exact (h1.add h2).add h3
        have hind_ij : ∀ i j,
            IndepFun (fun ω ↦ Inc ω i j)
              (fun ω ↦ matrixEvolution graininess A_lam n y₀ ω i *
                matrixEvolution graininess A_lam n y₀ ω j) P :=
          fun i j ↦ hind.comp (hInc_meas i j) ((measurable_pi_apply i).mul (measurable_pi_apply j))
        have hprod_ij : ∀ i j, Integrable (fun ω ↦ Inc ω i j *
            (matrixEvolution graininess A_lam n y₀ ω i *
              matrixEvolution graininess A_lam n y₀ ω j)) P := fun i j ↦
          (hind_ij i j).integrable_mul (hInc_int i j)
            (integrable_matrixEvolution_pair_of_hL2 P A_lam hiid hA_m hL2_lam n y₀ i j)
        rw [expectedQuadraticEnergy, expectedQuadraticEnergy, ← integral_sub hint_succ hint_n,
          integral_congr_ae (Eventually.of_forall hdiff_pt),
          integral_finsetSum Finset.univ (fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hprod_ij i j)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ (fun j _ ↦ hprod_ij i j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [(hind_ij i j).integral_fun_mul_eq_mul_integral
          (hInc_int i j).aestronglyMeasurable
          (integrable_matrixEvolution_pair_of_hL2 P A_lam hiid hA_m hL2_lam n y₀ i
            j).aestronglyMeasurable]
        refine congrArg₂ (· * ·) ?_ rfl
        -- Identical distribution equates `∫ Inc_n` with `∫ Inc_0 = lyapSymOp ... Q`.
        have hmap := map_eq_of_isIIDGraininess P hiid n
        change ∫ ω, (fun r ↦ oneStepLyapunovIncrement (r • A_lam r) Q.val i j) (graininess ω n) ∂P =
          ∫ ω, (fun r ↦ oneStepLyapunovIncrement (r • A_lam r) Q.val i j) (graininess ω 0) ∂P
        rw [← integral_map (hiid.1 n).aemeasurable (hInc_meas i j).aestronglyMeasurable,
          ← integral_map (hiid.1 0).aemeasurable (hInc_meas i j).aestronglyMeasurable, hmap]
      -- Now `∑ i j, S_{ij} X(n)_{ij} = ∫ y_nᵀ S y_n dP ≥ 0` since `S` is PSD!
      have hnonneg : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
          (lyapSymOp P A_lam hiid hA_m hL2_lam Q).val i j *
            matrixEvolutionSecondMoment P (matrixEvolution graininess A_lam) n y₀ i j := by
        let Smat := (lyapSymOp P A_lam hiid hA_m hL2_lam Q).val
        have hsum_eq :
            (∑ i : Fin 2, ∑ j : Fin 2,
                Smat i j *
                  matrixEvolutionSecondMoment P (matrixEvolution graininess A_lam) n y₀ i j) =
              ∫ ω, dotProduct (matrixEvolution graininess A_lam n y₀ ω)
                (Smat *ᵥ matrixEvolution graininess A_lam n y₀ ω) ∂P := by
          have hpt : ∀ ω,
              dotProduct (matrixEvolution graininess A_lam n y₀ ω)
                (Smat *ᵥ matrixEvolution graininess A_lam n y₀ ω) =
                ∑ i : Fin 2, ∑ j : Fin 2,
                  Smat i j * (matrixEvolution graininess A_lam n y₀ ω i *
                    matrixEvolution graininess A_lam n y₀ ω j) := by
            intro ω
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          simp_rw [hpt]
          symm
          have hpair : ∀ i j : Fin 2, Integrable (fun ω ↦ Smat i j *
              (matrixEvolution graininess A_lam n y₀ ω i *
                matrixEvolution graininess A_lam n y₀ ω j)) P := fun i j ↦
            (integrable_matrixEvolution_pair_of_hL2 P A_lam hiid hA_m hL2_lam n y₀ i
              j).const_mul (Smat i j)
          rw [integral_finsetSum Finset.univ (fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hpair i j)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum Finset.univ (fun j _ ↦ hpair i j)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul]
          rfl
        rw [hsum_eq]
        refine integral_nonneg fun ω ↦ ?_
        change 0 ≤ dotProduct (matrixEvolution graininess A_lam n y₀ ω)
          (Smat *ᵥ matrixEvolution graininess A_lam n y₀ ω)
        simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS_nonneg).2 _
      have hstep_ge :
          0 ≤ expectedQuadraticEnergy P (matrixEvolution graininess A_lam) Q.val (n + 1) y₀ -
            expectedQuadraticEnergy P (matrixEvolution graininess A_lam) Q.val n y₀ := by
        rw [hquad_step]
        exact hnonneg
      linarith [hstep_ge]
  -- Upper bound `expectedQuadraticEnergy` by `M_Q * meanSquareSize` of `x₀ = v ⊗ y₀`, which → 0!
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  let x₀ : Fin N × Fin 2 → ℝ := fun p ↦ v p.1 * y₀ p.2
  let M_Q : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, |Q.val i j|
  have hM_Q_nn : 0 ≤ M_Q := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hv_sq_pos : 0 < (v i₀) ^ 2 := sq_pos_of_ne_zero hi₀
  have hupper : ∀ n : ℕ,
      expectedQuadraticEnergy P (matrixEvolution graininess A_lam) Q.val n y₀ ≤
        (M_Q / (v i₀) ^ 2) * (C * ρ ^ n * ‖x₀‖ ^ 2) := by
    intro n
    have hpt : ∀ ω,
        quadraticEnergyIntegrand (matrixEvolution graininess A_lam) Q.val n y₀ ω ≤
          (M_Q / (v i₀) ^ 2) *
            ‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ ^ 2 := by
      intro ω
      let y := matrixEvolution graininess A_lam n y₀ ω
      have hnorm_y : ∀ a : Fin 2, |y a| ≤
          ‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ / |v i₀| := by
        intro a
        have hcomp := congrFun (matrixEvolution_consensusDecay_kronecker_eigenvector
          graininess H K α lam v hv y₀ n ω) (i₀, a)
        have hle : |v i₀ * y a| ≤
            ‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ := by
          rw [← hcomp]
          simpa [Real.norm_eq_abs] using norm_le_pi_norm
            (matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω) (i₀, a)
        rw [abs_mul] at hle
        exact (le_div_iff₀' (abs_pos.mpr hi₀)).mpr hle
      have hsq_le : ∀ a b : Fin 2, |y a * y b| ≤
          ‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ ^ 2 / (v i₀) ^ 2 := by
        intro a b
        rw [abs_mul]
        calc |y a| * |y b|
            ≤ (‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ / |v i₀|) *
                (‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ / |v i₀|) :=
              mul_le_mul (hnorm_y a) (hnorm_y b) (abs_nonneg _) (by positivity)
          _ = ‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ ^ 2 /
                (v i₀) ^ 2 := by
              rw [div_mul_div_comm, ← sq, ← sq, sq_abs]
      calc quadraticEnergyIntegrand (matrixEvolution graininess A_lam) Q.val n y₀ ω
          = ∑ i : Fin 2, ∑ j : Fin 2, Q.val i j * (y i * y j) := by
              unfold quadraticEnergyIntegrand
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, |Q.val i j| *
              (‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ ^ 2 /
                (v i₀) ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              calc Q.val i j * (y i * y j) ≤ |Q.val i j * (y i * y j)| := le_abs_self _
                _ = |Q.val i j| * |y i * y j| := abs_mul _ _
                _ ≤ |Q.val i j| * _ := mul_le_mul_of_nonneg_left (hsq_le i j) (abs_nonneg _)
        _ = (M_Q / (v i₀) ^ 2) *
              ‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ ^ 2 := by
              simp_rw [← Finset.sum_mul]
              simp only [M_Q]
              ring
    have hint_lhs :
        Integrable (quadraticEnergyIntegrand (matrixEvolution graininess A_lam) Q.val n y₀) P := by
      unfold quadraticEnergyIntegrand
      refine integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ ?_
      exact ((integrable_matrixEvolution_pair_of_hL2 P A_lam hiid hA_m hL2_lam n y₀ i
        j).const_mul _).congr (Eventually.of_forall fun ω ↦ by ring)
    have hint_rhs : Integrable (fun ω ↦
        ‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ ^ 2) P := by
      -- Since `x_n = v ⊗ y_n`, `‖x_n‖² ≤ (‖v‖² * (y_n 0² + y_n 1²))`, integrable from `hL2_lam`!
      have hdom_pt : ∀ ω,
          ‖‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ ^ 2‖ ≤
            ‖v‖ ^ 2 * (matrixEvolution graininess A_lam n y₀ ω 0 ^ 2 +
              matrixEvolution graininess A_lam n y₀ ω 1 ^ 2) := by
        intro ω
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hpi : ‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ ≤
            ‖v‖ * ‖matrixEvolution graininess A_lam n y₀ ω‖ := by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          rintro ⟨i, a⟩
          rw [congrFun (matrixEvolution_consensusDecay_kronecker_eigenvector
            graininess H K α lam v hv y₀ n ω) (i, a), Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm _ a)
            (abs_nonneg _) (norm_nonneg _)
        have hyn : ‖matrixEvolution graininess A_lam n y₀ ω‖ ^ 2 ≤
            matrixEvolution graininess A_lam n y₀ ω 0 ^ 2 +
              matrixEvolution graininess A_lam n y₀ ω 1 ^ 2 := by
          have h0 : ‖matrixEvolution graininess A_lam n y₀ ω‖ ≤
              Real.sqrt (matrixEvolution graininess A_lam n y₀ ω 0 ^ 2 +
                matrixEvolution graininess A_lam n y₀ ω 1 ^ 2) := by
            rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
            intro a; fin_cases a
            · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by
                change matrixEvolution graininess A_lam n y₀ ω 0 ^ 2 ≤ _
                linarith [sq_nonneg (matrixEvolution graininess A_lam n y₀ ω 1)])
            · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by
                change matrixEvolution graininess A_lam n y₀ ω 1 ^ 2 ≤ _
                linarith [sq_nonneg (matrixEvolution graininess A_lam n y₀ ω 0)])
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h0 2
          rwa [Real.sq_sqrt (by positivity)] at hsq
        calc ‖matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω‖ ^ 2
            ≤ (‖v‖ * ‖matrixEvolution graininess A_lam n y₀ ω‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hpi 2
          _ = ‖v‖ ^ 2 * ‖matrixEvolution graininess A_lam n y₀ ω‖ ^ 2 := mul_pow _ _ _
          _ ≤ ‖v‖ ^ 2 * _ := mul_le_mul_of_nonneg_left hyn (sq_nonneg _)
      have hmeas_x :
          Measurable (fun ω ↦ matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω) := by
        have hfun : (fun ω ↦ matrixEvolution graininess (consensusDecayMatrix H K α) n x₀ ω) =
            fun ω p ↦ v p.1 * matrixEvolution graininess A_lam n y₀ ω p.2 :=
          funext fun ω ↦
            matrixEvolution_consensusDecay_kronecker_eigenvector graininess H K α lam v hv y₀ n ω
        rw [hfun, measurable_pi_iff]
        intro ⟨i, a⟩
        exact measurable_const.mul ((measurable_pi_apply a).comp
          (measurable_matrixEvolution P A_lam hiid hA_m n y₀))
      have hdom : Integrable (fun ω ↦ ‖v‖ ^ 2 * (matrixEvolution graininess A_lam n y₀ ω 0 ^ 2 +
          matrixEvolution graininess A_lam n y₀ ω 1 ^ 2)) P :=
        ((integrable_matrixEvolution_pair_of_hL2 P A_lam hiid hA_m hL2_lam n y₀ 0 0).congr
          (Eventually.of_forall fun ω ↦ (sq _).symm) |>.add
          ((integrable_matrixEvolution_pair_of_hL2 P A_lam hiid hA_m hL2_lam n y₀ 1 1).congr
            (Eventually.of_forall fun ω ↦ (sq _).symm))).const_mul _
      exact hdom.mono' (hmeas_x.norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall hdom_pt)
    have hint_le := integral_mono hint_lhs (hint_rhs.const_mul (M_Q / (v i₀) ^ 2)) hpt
    rw [integral_const_mul] at hint_le
    exact hint_le.trans (mul_le_mul_of_nonneg_left (hbound x₀ n) (div_nonneg hM_Q_nn hv_sq_pos.le))
  -- Take `n → ∞`: LHS stays `≥ y₀ᵀ Q y₀ > 0`, while RHS → `0`, contradiction!
  have htend : Tendsto (fun n : ℕ ↦ (M_Q / (v i₀) ^ 2) * (C * ρ ^ n * ‖x₀‖ ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((M_Q / (v i₀) ^ 2) * C * ‖x₀‖ ^ 2) * ρ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul _
    exact h0.congr fun n ↦ by ring
  have hev := htend.eventually (Iio_mem_nhds hQ0_pos)
  obtain ⟨n, hn⟩ := hev.exists
  linarith [hmono n, hupper n]

end BlockDecoupling

end ConsensusTimeScale
