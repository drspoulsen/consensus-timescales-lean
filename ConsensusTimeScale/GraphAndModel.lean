/-
Copyright (c) 2026 Dylan Poulsen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan Poulsen
-/
import TimeScales
import StochTimeScale

/-!
# Sections 2–3: Graph Topology, Stochastic Time Scale, and Multi-Agent Error Dynamics

This module formalizes **Sections 2 and 3** of:
> Dylan Poulsen, Michael Defoort, and Mohamed Djemai,
> *Mean square consensus of double-integrator multi-agent systems under intermittent control:
> A stochastic time scale approach*,
> *Journal of the Franklin Institute*, Vol. 356 (2019), pp. 9076–9094.

## Main definitions and results

1. **Section 2.1 (Graph theory):**
   - `graphLaplacian` (`L`), `leaderPinningMatrix` (`M`), `consensusTopologyMatrix` (`H = L + M`).
   - `LeaderReachable` and `HasDirectedSpanningTree`: directed spanning tree rooted at leader `0`.
   - `eigenvalue_re_pos_of_hasDirectedSpanningTree` and `det_ne_zero_of_hasDirectedSpanningTree`:
     every eigenvalue of `H` lies in the open right half-plane (so `H` is nonsingular) whenever
     `Ḡ` has a directed spanning tree with nonnegative weights.
2. **Section 2.2 (Discrete stochastic time scales & mixed distribution eq. (4)):**
   - Reuses `TimeScale`, `StochTimeScale.sampleTimeScale`, `StochTimeScale.IsIIDGraininess`, and
     `StochTimeScale.IsMeanSquareExponentiallyStable`.
   - `ae_samplePath_unbounded_of_isIID` (**Remark 2**): almost every realization of an i.i.d.
     positive graininess sequence with positive mean diverges to `+∞` and yields a discrete
     `TimeScale` on which every function is rd-continuous (**Remark 1**).
   - `intermittentMeasure` (**eq. (4)**): `p · δ_h + (1 - p) · g`, proved to be a probability
     measure with exact expectation `p · f h + (1 - p) · ∫ f ∂g` and i.i.d. product space
     `intermittentPiMeasure`.
3. **Section 3 (Double-integrator dynamics, ZOH eq. (5), protocol eq. (6), error eq. (7)):**
   - `doubleIntA`, `doubleIntB` (**eq. (3)**) and `doubleIntAd`, `doubleIntBd` (**eq. (5)**).
   - `doubleInt_sampleHoldA_eq`, `doubleInt_sampleHoldB_eq`, `doubleInt_zoh_exact`: proves that
     eq. (5) is the exact zero-order-hold discretization of eq. (3) via
     `StochTimeScale.sampleHold_ode_discretization`.
   - `consensusControl` (**eq. (6)**), `trackingError`, and `consensusErrorMatrix`
     `𝒜(μ, K) = (I_N ⊗ A_d) - (H ⊗ B_d(μ) K)` (**eq. (7)**).
   - `consensusErrorMatrix_mulVec_eq` and `consensus_error_oneStep_eq`: exact algebraic
     derivation of eq. (7) from eqs. (5)–(6).
   - `measurable_consensusErrorMatrix` and
     `hasSquareIntegrable_consensusErrorMatrix_of_fourthMoment`: automatic measurability and
     `L²`-coefficient integrability from a finite fourth graininess moment `𝔼[μ⁴] < ∞`.
-/

namespace ConsensusTimeScale

open MeasureTheory ProbabilityTheory Filter Topology StochTimeScale
open scoped Matrix ENNReal

/-! ### Section 2.1: Graph Theory and Topology Matrix `H = L + M` -/

section GraphTheory

variable {N : ℕ}

/-- Graph Laplacian `L = [l_{ij}]` of the follower graph `𝒢` (Section 2.1, p. 9078):
`l_{ii} = ∑_j a_{ij}` and `l_{ij} = -a_{ij}` for `i ≠ j`. -/
def graphLaplacian (adj : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k : Fin N, adj i k else -adj i j

/-- Leader–follower pinning matrix `M = diag(m₁, …, m_N)` (Section 2.1, p. 9078). -/
def leaderPinningMatrix (m : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal m

/-- Combined communication topology matrix `H = L + M` for `𝒢̄` (Section 2.1, p. 9078). -/
def consensusTopologyMatrix (adj : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  graphLaplacian adj + leaderPinningMatrix m

@[simp]
lemma graphLaplacian_apply_same (adj : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    graphLaplacian adj i i = ∑ k : Fin N, adj i k := by
  simp [graphLaplacian]

@[simp]
lemma graphLaplacian_apply_ne (adj : Matrix (Fin N) (Fin N) ℝ) {i j : Fin N} (hij : i ≠ j) :
    graphLaplacian adj i j = -adj i j := by
  simp [graphLaplacian, hij]

lemma consensusTopologyMatrix_apply_same (adj : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ)
    (i : Fin N) :
    consensusTopologyMatrix adj m i i = (∑ k : Fin N, adj i k) + m i := by
  simp [consensusTopologyMatrix, graphLaplacian, leaderPinningMatrix]

lemma consensusTopologyMatrix_apply_ne (adj : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) :
    consensusTopologyMatrix adj m i j = -adj i j := by
  simp [consensusTopologyMatrix, graphLaplacian, leaderPinningMatrix, hij]

/-- Action of `H = L + M` on a follower-indexed vector of differences:
for loopless adjacency (`a_{ii} = 0`),
`(H *ᵥ v)_i = ∑_j a_{ij} (v_i - v_j) + m_i v_i`. -/
theorem consensusTopologyMatrix_mulVec_eq
    (adj : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ)
    (hdiag : ∀ i, adj i i = 0) (v : Fin N → ℝ) (i : Fin N) :
    (consensusTopologyMatrix adj m *ᵥ v) i =
      ∑ j : Fin N, adj i j * (v i - v j) + m i * v i := by
  simp only [Matrix.mulVec, dotProduct, consensusTopologyMatrix, Matrix.add_apply,
    leaderPinningMatrix, Matrix.diagonal_apply, graphLaplacian, Matrix.of_apply]
  have hL :
      (∑ j : Fin N, (if i = j then ∑ k : Fin N, adj i k else -adj i j) * v j) =
        ∑ j : Fin N, adj i j * (v i - v j) := by
    have hsplit :
        ∀ j : Fin N,
          (if i = j then ∑ k : Fin N, adj i k else -adj i j) * v j =
            (if j = i then (∑ k : Fin N, adj i k) * v i else 0) +
              (if j = i then 0 else -(adj i j * v j)) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdiag0 : -(adj i i * v i) = 0 := by simp [hdiag i]
    have hrest :
        (∑ j : Fin N, if j = i then (0 : ℝ) else -(adj i j * v j)) =
          ∑ j : Fin N, -(adj i j * v j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [hdiag0]
      · simp [hji]
    rw [hrest, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hM :
      (∑ j : Fin N, (if i = j then m i else 0) * v j) = m i * v i := by
    have : ∀ j : Fin N, (if i = j then m i else 0) * v j = if j = i then m i * v i else 0 := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · have hne : i ≠ j := Ne.symm h
        simp [h, hne]
    simp_rw [this]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hL, hM]

/-- Reachability of follower `i` from the leader `0` along directed edges of positive weight:
either `m_i > 0` (direct edge `0 → i`) or there is a leader-reachable follower `j` with
`a_{ij} > 0` (directed edge `j → i`, meaning follower `i` receives information from `j`). -/
inductive LeaderReachable (adj : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ) : Fin N → Prop
  | direct {i : Fin N} (hm : 0 < m i) : LeaderReachable adj m i
  | edge {i j : Fin N} (hj : LeaderReachable adj m j) (ha : 0 < adj i j) :
      LeaderReachable adj m i

/-- The leader–follower graph `𝒢̄` contains a directed spanning tree rooted at leader `0`
if every follower is reachable from the leader along directed edges of positive weight
(Section 2.1, p. 9078). -/
def HasDirectedSpanningTree (adj : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, LeaderReachable adj m i

/-- **Spectral positivity of `H = L + M` under a directed spanning tree**:
If `adj` has nonnegative entries and zero diagonal, `m` is nonnegative, and `𝒢̄` has a directed
spanning tree rooted at the leader, then every complex eigenvalue `z` of `H = L + M` has
strictly positive real part (`0 < z.re`). -/
theorem eigenvalue_re_pos_of_hasDirectedSpanningTree
    (adj : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ)
    (hadj_nn : ∀ i j, 0 ≤ adj i j) (hdiag : ∀ i, adj i i = 0)
    (hm_nn : ∀ i, 0 ≤ m i)
    (htree : HasDirectedSpanningTree adj m)
    {z : ℂ} (hz : z ∈ spectrum ℂ ((consensusTopologyMatrix adj m).map Complex.ofReal)) :
    0 < z.re := by
  by_contra hle
  push Not at hle
  -- Extract a nonzero complex eigenvector `v` for `H *ᵥ v = z • v`.
  have hdet0 : (z • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (consensusTopologyMatrix adj m).map Complex.ofReal).det = 0 := by
    rwa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have heig : ((consensusTopologyMatrix adj m).map Complex.ofReal) *ᵥ v = z • v := by
    have hsub : z • v - ((consensusTopologyMatrix adj m).map Complex.ofReal) *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv_ker
    exact (sub_eq_zero.mp hsub).symm
  -- Since `v ≠ 0`, `Fin N` is nonempty and `Mmax = max_i ‖v i‖ > 0`.
  have hne_i : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne_i
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let Mmax : ℝ := Finset.univ.sup' huniv fun i ↦ ‖v i‖
  have hMmax_pos : 0 < Mmax :=
    lt_of_lt_of_le (norm_pos_iff.mpr hi₀) (Finset.le_sup' (fun i ↦ ‖v i‖) (Finset.mem_univ i₀))
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' huniv (fun i ↦ ‖v i‖)
  -- At any maximizing index `i` (`‖v i‖ = Mmax`), we get `m i = 0` and every `j` with `a_{ij} > 0`
  -- also achieves `‖v j‖ = Mmax`.
  have hmax_prop : ∀ i : Fin N, ‖v i‖ = Mmax →
      m i = 0 ∧ ∀ j : Fin N, 0 < adj i j → ‖v j‖ = Mmax := by
    intro i hi
    have hrow := congrFun heig i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
    -- Isolate the diagonal term `(∑_k a_{ik} + m_i - z) v_i = ∑_{j ≠ i} a_{ij} v_j`.
    have hdecomp :
        (((∑ k : Fin N, adj i k) + m i : ℝ) : ℂ) * v i -
          ∑ j : Fin N, (adj i j : ℂ) * v j = z * v i := by
      rw [← hrow]
      have hterm :
          ∀ j : Fin N,
            ((consensusTopologyMatrix adj m i j : ℝ) : ℂ) * v j =
              (if j = i then (((∑ k : Fin N, adj i k) + m i : ℝ) : ℂ) * v i else 0) -
                (adj i j : ℂ) * v j := by
        intro j
        by_cases hji : j = i
        · subst hji
          rw [consensusTopologyMatrix_apply_same, hdiag j]
          simp
        · rw [consensusTopologyMatrix_apply_ne adj m (Ne.symm hji)]
          simp [hji]
      simp_rw [hterm, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hbal :
        ((((∑ k : Fin N, adj i k) + m i : ℝ) : ℂ) - z) * v i =
          ∑ j : Fin N, (adj i j : ℂ) * v j := by
      linear_combination hdecomp
    set S_i : ℝ := ∑ k : Fin N, adj i k
    have hS_nn : 0 ≤ S_i := Finset.sum_nonneg fun k _ ↦ hadj_nn i k
    have hre_ge : S_i + m i ≤ ((((S_i + m i : ℝ) : ℂ) - z)).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith
    have hnorm_ge : S_i + m i ≤ ‖(((S_i + m i : ℝ) : ℂ) - z)‖ :=
      hre_ge.trans (Complex.re_le_norm _)
    have hnorm_lhs :
        (S_i + m i) * Mmax ≤ ‖((((S_i + m i : ℝ) : ℂ) - z) * v i)‖ := by
      rw [norm_mul, hi]
      exact mul_le_mul_of_nonneg_right hnorm_ge hMmax_pos.le
    have hnorm_rhs :
        ‖∑ j : Fin N, (adj i j : ℂ) * v j‖ ≤ ∑ j : Fin N, adj i j * ‖v j‖ := by
      calc
        ‖∑ j : Fin N, (adj i j : ℂ) * v j‖
            ≤ ∑ j : Fin N, ‖(adj i j : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, adj i j * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hadj_nn i j)]
    have hsum_le : ∑ j : Fin N, adj i j * ‖v j‖ ≤ S_i * Mmax := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ ‖v k‖) (Finset.mem_univ j)) (hadj_nn i j)
    have hchain : (S_i + m i) * Mmax ≤ S_i * Mmax := by
      calc (S_i + m i) * Mmax
          ≤ ‖((((S_i + m i : ℝ) : ℂ) - z) * v i)‖ := hnorm_lhs
        _ = ‖∑ j : Fin N, (adj i j : ℂ) * v j‖ := by rw [hbal]
        _ ≤ ∑ j : Fin N, adj i j * ‖v j‖ := hnorm_rhs
        _ ≤ S_i * Mmax := hsum_le
    have hmi0 : m i = 0 := by
      have : m i * Mmax ≤ 0 := by linarith
      nlinarith [hm_nn i, hMmax_pos]
    have hsum_eq : ∑ j : Fin N, adj i j * ‖v j‖ = ∑ j : Fin N, adj i j * Mmax := by
      have hge : S_i * Mmax ≤ ∑ j : Fin N, adj i j * ‖v j‖ := by
        have h1 : (S_i + m i) * Mmax ≤ ∑ j : Fin N, adj i j * ‖v j‖ :=
          hnorm_lhs.trans (hbal ▸ hnorm_rhs)
        rw [hmi0, add_zero] at h1
        exact h1
      have heq : ∑ j : Fin N, adj i j * ‖v j‖ = S_i * Mmax := le_antisymm hsum_le hge
      simpa [S_i, Finset.sum_mul] using heq
    refine ⟨hmi0, fun j hij_pos ↦ ?_⟩
    by_contra hne_j
    have hlt_j : ‖v j‖ < Mmax :=
      lt_of_le_of_ne (Finset.le_sup' (fun k ↦ ‖v k‖) (Finset.mem_univ j)) hne_j
    have hstrict :
        ∑ k : Fin N, adj i k * ‖v k‖ < ∑ k : Fin N, adj i k * Mmax :=
      Finset.sum_lt_sum
        (fun k _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun l ↦ ‖v l‖) (Finset.mem_univ k)) (hadj_nn i k))
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hlt_j hij_pos⟩
    linarith
  -- By induction on `LeaderReachable`, no leader-reachable follower can achieve `‖v i‖ = Mmax`.
  have hnot_max : ∀ i : Fin N, LeaderReachable adj m i → ‖v i‖ ≠ Mmax := by
    intro i hreach
    induction hreach with
    | direct hm =>
      intro hi
      exact hm.ne' (hmax_prop _ hi).1
    | edge _ ha ih =>
      intro hi
      exact ih ((hmax_prop _ hi).2 _ ha)
  exact hnot_max i_max (htree i_max) hi_max.symm

/-- Corollary: `H = L + M` is invertible whenever `𝒢̄` has a directed spanning tree. -/
theorem det_ne_zero_of_hasDirectedSpanningTree
    (adj : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ)
    (hadj_nn : ∀ i j, 0 ≤ adj i j) (hdiag : ∀ i, adj i i = 0)
    (hm_nn : ∀ i, 0 ≤ m i)
    (htree : HasDirectedSpanningTree adj m) :
    (consensusTopologyMatrix adj m).det ≠ 0 := by
  intro hdet0
  have h0mem : (0 : ℂ) ∈ spectrum ℂ ((consensusTopologyMatrix adj m).map Complex.ofReal) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, zero_smul, zero_sub, Matrix.det_neg,
      show (consensusTopologyMatrix adj m).map Complex.ofReal =
        Complex.ofRealHom.mapMatrix (consensusTopologyMatrix adj m) from rfl,
      ← RingHom.map_det, hdet0, map_zero, mul_zero]
  have hpos := eigenvalue_re_pos_of_hasDirectedSpanningTree adj m hadj_nn hdiag hm_nn htree h0mem
  simp at hpos

end GraphTheory

/-! ### Section 2.2: Discrete Stochastic Time Scale and Intermittent Distribution (eq. (4)) -/

section StochasticTimeScaleModel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Remark 1 (p. 9079)**: Every function on a purely discrete sample-path time scale is
rd-continuous (direct reuse of `StochTimeScale.sampleTimeScale_isRdContinuous`). -/
theorem sampleTimeScale_every_fun_isRdContinuous {α : Type*} [TopologicalSpace α]
    (t₀ : ℝ) {μ : ℕ → ℝ} (hpos : ∀ n, 0 < μ n)
    (hunb : ∀ B : ℝ, ∃ n : ℕ, B < gridPoint t₀ μ n) (f : ℝ → α) :
    (sampleTimeScale t₀ hpos hunb).IsRdContinuous f :=
  sampleTimeScale_isRdContinuous t₀ hpos hunb f

/-- **Remark 2 (p. 9080)**: Almost every realization of an i.i.d. positive graininess sequence
with finite positive mean diverges to `+∞` (and therefore realizes a genuine unbounded-above
discrete `TimeScale` via `StochTimeScale.sampleTimeScale`). -/
theorem ae_unbounded_stochasticTime_of_isIID
    (P : Measure Ω) [IsProbabilityMeasure P]
    {graininess : Ω → ℕ → ℝ} (t₀ : ℝ)
    (hiid : IsIIDGraininess P graininess)
    (hint : Integrable (fun ω ↦ graininess ω 0) P)
    (hmean_pos : 0 < ∫ ω, graininess ω 0 ∂P) :
    ∀ᵐ ω ∂P, ∀ B : ℝ, ∃ n : ℕ, B < stochasticTime t₀ graininess ω n := by
  have hslln := graininess_slln P hiid hint
  filter_upwards [hslln] with ω hω B
  set μbar : ℝ := ∫ ω', graininess ω' 0 ∂P
  have hlt : μbar / 2 < μbar := half_lt_self hmean_pos
  have hev : ∀ᶠ n : ℕ in atTop, μbar / 2 < (∑ k ∈ Finset.range n, graininess ω k) / (n : ℝ) :=
    hω.eventually (Ioi_mem_nhds hlt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((max 0 (B - t₀)) / (μbar / 2))
  let n : ℕ := max (max N₀ N₁) 1
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have hn_ge0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_ge1 : N₁ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have havg := hN₀ n hn_ge0
  have hsum_gt : (μbar / 2) * (n : ℝ) < ∑ k ∈ Finset.range n, graininess ω k :=
    (lt_div_iff₀ hn_pos).mp havg
  have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge1
  have hhalf_pos : 0 < μbar / 2 := half_pos hmean_pos
  have hbound : B - t₀ < (μbar / 2) * (n : ℝ) := by
    have h1 : max 0 (B - t₀) < (μbar / 2) * (N₁ : ℝ) := by
      have hdiv := (div_lt_iff₀ hhalf_pos).mp hN₁
      linarith
    have h2 : (μbar / 2) * (N₁ : ℝ) ≤ (μbar / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hN1_le hhalf_pos.le
    linarith [le_max_right (0 : ℝ) (B - t₀)]
  exact ⟨n, by unfold stochasticTime; linarith⟩

/-- The mixed intermittent communication graininess distribution **eq. (4)** (p. 9081):
with probability `p` the uninterrupted step `h` occurs, and with probability `1 - p`
an interruption step is drawn from the probability measure `g` supported on `(h, ∞)`. -/
noncomputable def intermittentMeasure (h p : ℝ) (g : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac h + ENNReal.ofReal (1 - p) • g

/-- `intermittentMeasure h p g` is a probability measure whenever `p ∈ [0, 1]` and `g` is a
probability measure. -/
theorem isProbabilityMeasure_intermittentMeasure
    {h p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Measure ℝ) [IsProbabilityMeasure g] :
    IsProbabilityMeasure (intermittentMeasure h p g) := by
  constructor
  simp only [intermittentMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  simp

/-- If `g` is supported on `(h, ∞)`, then `h ≤ μ` almost surely under `intermittentMeasure h p g`
(and hence `0 < μ` almost surely whenever `0 < h`). -/
theorem ae_le_intermittentMeasure
    {h p : ℝ} (g : Measure ℝ) (hg : ∀ᵐ x ∂g, h < x) :
    ∀ᵐ x ∂(intermittentMeasure h p g), h ≤ x := by
  rw [intermittentMeasure, ae_add_measure_iff]
  constructor
  · rw [ae_iff]
    simp only [smul_apply, smul_eq_mul]
    have hd : Measure.dirac h {x : ℝ | ¬ h ≤ x} = 0 := by
      rw [← ae_iff]
      simp
    rw [hd, mul_zero]
  · rw [ae_iff]
    simp only [smul_apply, smul_eq_mul]
    have hg' : g {x : ℝ | ¬ h ≤ x} = 0 := by
      rw [← ae_iff]
      exact hg.mono fun _ hx ↦ hx.le
    rw [hg', mul_zero]

/-- Integrability under `intermittentMeasure h p g` reduces to integrability under `g`. -/
theorem integrable_intermittentMeasure {E : Type*} [NormedAddCommGroup E]
    {h p : ℝ} {g : Measure ℝ} {f : ℝ → E}
    (hf_g : Integrable f g) :
    Integrable f (intermittentMeasure h p g) := by
  unfold intermittentMeasure
  exact ((integrable_dirac (a := h) (f := f) (by simp)).smul_measure
    ENNReal.ofReal_ne_top).add_measure (hf_g.smul_measure ENNReal.ofReal_ne_top)

/-- Exact expectation formula for eq. (4):
`∫ f(μ) d(intermittentMeasure h p g) = p · f(h) + (1 - p) · ∫ f(μ) dg`. -/
theorem integral_intermittentMeasure
    {h p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g : Measure ℝ} {f : ℝ → ℝ}
    (hf_g : Integrable f g) :
    ∫ x, f x ∂(intermittentMeasure h p g) = p * f h + (1 - p) * ∫ x, f x ∂g := by
  unfold intermittentMeasure
  have h1 : Integrable f (ENNReal.ofReal p • Measure.dirac h) :=
    (integrable_dirac (a := h) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 - p) • g) :=
    hf_g.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac (a := h) f, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (by linarith)]
  simp [smul_eq_mul]

/-- The i.i.d. product probability measure on sample paths `ℕ → ℝ` generated by eq. (4). -/
noncomputable def intermittentPiMeasure (h p : ℝ) (g : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ intermittentMeasure h p g)

theorem isProbabilityMeasure_intermittentPi
    {h p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Measure ℝ) [IsProbabilityMeasure g] :
    IsProbabilityMeasure (intermittentPiMeasure h p g) := by
  have : IsProbabilityMeasure (intermittentMeasure h p g) :=
    isProbabilityMeasure_intermittentMeasure hp0 hp1 g
  unfold intermittentPiMeasure
  infer_instance

theorem isIIDGraininess_intermittentPi
    {h p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Measure ℝ) [IsProbabilityMeasure g] :
    letI : IsProbabilityMeasure (intermittentPiMeasure h p g) :=
      isProbabilityMeasure_intermittentPi hp0 hp1 g
    IsIIDGraininess (intermittentPiMeasure h p g) (fun ω n ↦ ω n) := by
  have : IsProbabilityMeasure (intermittentMeasure h p g) :=
    isProbabilityMeasure_intermittentMeasure hp0 hp1 g
  exact isIIDGraininess_infinitePi (intermittentMeasure h p g)

end StochasticTimeScaleModel

/-! ### Section 3: Double-Integrator Multi-Agent Model, ZOH (eq. 5), and Error Dynamics (eq. 7) -/

section DoubleIntegratorConsensus

/-- Continuous-time double-integrator state matrix `A = [[0, 1], [0, 0]]` (eq. (3), p. 9080). -/
def doubleIntA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

/-- Continuous-time double-integrator input matrix `B = [[0], [1]]` (eq. (3), p. 9080). -/
def doubleIntB : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; 1]

/-- Discrete-time double-integrator state matrix `A_d = [[0, 1], [0, 0]]` (eq. (5), p. 9081). -/
def doubleIntAd : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

/-- Discrete-time double-integrator input matrix `B_d(μ) = [[μ / 2], [1]]` (eq. (5), p. 9081). -/
noncomputable def doubleIntBd (μ : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![μ / 2; 1]

/-- Nilpotency `A² = 0` of the double integrator. -/
lemma doubleIntA_sq : doubleIntA ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubleIntA, Matrix.mul_apply]

lemma doubleIntA_pow_eq_zero {k : ℕ} (hk : 2 ≤ k) : doubleIntA ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, doubleIntA_sq, zero_mul]

/-- Exact closed form `expc (μ • A) = I + (μ / 2) • A` for the double integrator. -/
theorem expc_doubleIntA (μ : ℝ) :
    expc (μ • doubleIntA) = (1 : Matrix (Fin 2) (Fin 2) ℝ) + (μ / 2) • doubleIntA := by
  ext i j
  rw [expc_apply]
  have hzero : ∀ k : ℕ, k ∉ ({0, 1} : Finset ℕ) →
      (((k + 1).factorial : ℝ)⁻¹) * ((μ • doubleIntA) ^ k) i j = 0 := by
    intro k hk
    have hk2 : 2 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      omega
    rw [smul_pow, doubleIntA_pow_eq_zero hk2, smul_zero, Matrix.zero_apply, mul_zero]
  rw [tsum_eq_sum hzero]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
    Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_mul,
    pow_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The zero-order-hold state matrix `sampleHoldA doubleIntA μ` equals `A_d` (eq. (5)). -/
theorem doubleInt_sampleHoldA_eq (μ : ℝ) :
    sampleHoldA doubleIntA μ = doubleIntAd := by
  unfold sampleHoldA
  rw [expc_doubleIntA, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hsq : doubleIntA * doubleIntA = 0 := by simpa [sq] using doubleIntA_sq
  rw [hsq, smul_zero, add_zero]
  rfl

/-- The zero-order-hold input matrix `sampleHoldB doubleIntA doubleIntB μ` equals `B_d(μ)`
(eq. (5), p. 9081). -/
theorem doubleInt_sampleHoldB_eq (μ : ℝ) :
    sampleHoldB doubleIntA doubleIntB μ = doubleIntBd μ := by
  unfold sampleHoldB
  rw [expc_doubleIntA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [doubleIntA, doubleIntB, doubleIntBd, Matrix.mul_apply, div_eq_mul_inv]

/-- **Exact zero-order-hold discretization (eq. (3) ⇒ eq. (5), p. 9081)**:
Reusing `StochTimeScale.sampleHold_ode_discretization`, the continuous-time double-integrator
ODE `x'(t) = A x(t) + B u` with constant input `u` on `[t₀, t₀ + μ]` satisfies the exact
Hilger difference quotient `(x(t₀ + μ) - x(t₀)) / μ = A_d x(t₀) + B_d(μ) u`. -/
theorem doubleInt_zoh_exact (t₀ : ℝ) (x₀ : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    let x := sampleHoldTrajectory doubleIntA doubleIntB t₀ x₀ u
    x t₀ = x₀ ∧
    (∀ t : ℝ, HasDerivAt x (doubleIntA *ᵥ x t + doubleIntB *ᵥ u) t) ∧
    (∀ μ : ℝ, x (t₀ + μ) = (1 + μ • doubleIntAd) *ᵥ x₀ + μ • (doubleIntBd μ *ᵥ u)) ∧
    (∀ {μ : ℝ}, μ ≠ 0 →
      μ⁻¹ • (x (t₀ + μ) - x t₀) = doubleIntAd *ᵥ x₀ + doubleIntBd μ *ᵥ u) := by
  have h := sampleHold_ode_discretization doubleIntA doubleIntB t₀ x₀ u
  simpa only [doubleInt_sampleHoldA_eq, doubleInt_sampleHoldB_eq] using h

/-- Construct a `1 × 2` feedback gain row `K = [k₁, k₂]`. -/
def gainRow (k₁ k₂ : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  !![k₁, k₂]

/-- Decentralized consensus control law **eq. (6)** (p. 9081) for follower `i`:
`u_i(t) = K (∑_j a_{ij} (x_j(t) - x_i(t)) + m_i (x_0(t) - x_i(t)))`. -/
def consensusControl {N : ℕ}
    (adj : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ)
    (K : Matrix (Fin 1) (Fin 2) ℝ)
    (x₀ : Fin 2 → ℝ) (x : Fin N → Fin 2 → ℝ) (i : Fin N) : Fin 1 → ℝ :=
  K *ᵥ (∑ j : Fin N, adj i j • (x j - x i) + m i • (x₀ - x i))

/-- Stacked tracking error `e = (e₁ᵀ, …, e_Nᵀ)ᵀ` with `e_i = x_i - x_0` (p. 9082),
indexed by `Fin N × Fin 2`. -/
def trackingError {N : ℕ} (x₀ : Fin 2 → ℝ) (x : Fin N → Fin 2 → ℝ) : Fin N × Fin 2 → ℝ :=
  fun p ↦ x p.1 p.2 - x₀ p.2

/-- Kronecker product `A ⊗ B` of two real matrices. -/
def kron {m n p q : Type*} (A : Matrix m n ℝ) (B : Matrix p q ℝ) :
    Matrix (m × p) (n × q) ℝ :=
  Matrix.of fun x y ↦ A x.1 y.1 * B x.2 y.2

@[simp]
lemma kron_apply {m n p q : Type*} (A : Matrix m n ℝ) (B : Matrix p q ℝ)
    (x : m × p) (y : n × q) :
    kron A B x y = A x.1 y.1 * B x.2 y.2 := rfl

/-- Compact error-dynamics matrix **eq. (7)** (p. 9082):
`𝒜(μ, K) := (I_N ⊗ A_d) - (H ⊗ B_d(μ) K)` on `Fin N × Fin 2`. -/
noncomputable def consensusErrorMatrix {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (μ : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  kron (1 : Matrix (Fin N) (Fin N) ℝ) doubleIntAd - kron H (doubleIntBd μ * K)

/-- Entrywise formula for `consensusErrorMatrix H K μ`. -/
lemma consensusErrorMatrix_apply {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (μ : ℝ)
    (p q : Fin N × Fin 2) :
    consensusErrorMatrix H K μ p q =
      (if p.1 = q.1 then doubleIntAd p.2 q.2 else 0) -
        H p.1 q.1 * (doubleIntBd μ * K) p.2 q.2 := by
  simp only [consensusErrorMatrix, Matrix.sub_apply, kron_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **Exact algebraic derivation of eq. (7) from eqs. (5)–(6) (p. 9082)**:
For loopless adjacency (`a_{ii} = 0`) and `H = L + M`, applying `𝒜(μ, K)` to the stacked
tracking error `e` equals the componentwise error Hilger derivative
`e_i^Δ = A_d e_i + B_d(μ) u_i`. -/
theorem consensusErrorMatrix_mulVec_eq {N : ℕ}
    (adj : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ)
    (hdiag : ∀ i, adj i i = 0)
    (K : Matrix (Fin 1) (Fin 2) ℝ) (μ : ℝ)
    (x₀ : Fin 2 → ℝ) (x : Fin N → Fin 2 → ℝ) (i : Fin N) (r : Fin 2) :
    (consensusErrorMatrix (consensusTopologyMatrix adj m) K μ *ᵥ trackingError x₀ x) (i, r) =
      (doubleIntAd *ᵥ (x i - x₀) +
        doubleIntBd μ *ᵥ consensusControl adj m K x₀ x i) r := by
  let H := consensusTopologyMatrix adj m
  let e := trackingError x₀ x
  -- Rewrite the Kronecker action on `(i, r)` as `A_d e_i - ∑_j H_{ij} (B_d(μ) K e_j)`.
  have hlhs :
      (consensusErrorMatrix H K μ *ᵥ e) (i, r) =
        (doubleIntAd *ᵥ (x i - x₀)) r -
          ∑ j : Fin N, H i j * ((doubleIntBd μ * K) *ᵥ (x j - x₀)) r := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, consensusErrorMatrix_apply,
      sub_mul, Finset.sum_sub_distrib]
    congr 1
    · have h1 :
          (∑ j : Fin N, ∑ s : Fin 2, (if i = j then doubleIntAd r s else 0) * e (j, s)) =
            ∑ s : Fin 2, doubleIntAd r s * e (i, s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have : ∀ j : Fin N,
            (if i = j then doubleIntAd r s else 0) * e (j, s) =
              if j = i then doubleIntAd r s * e (i, s) else 0 := by
          intro j
          by_cases h : j = i
          · subst h; simp
          · have hne : i ≠ j := Ne.symm h
            simp [h, hne]
        simp_rw [this]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1]
      rfl
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [e, trackingError, mul_assoc]
  rw [hlhs]
  -- Simplify the control term using `consensusTopologyMatrix_mulVec_eq`.
  have hctrl :
      ∑ j : Fin N, adj i j • (x j - x i) + m i • (x₀ - x i) =
        -(∑ j : Fin N, H i j • (x j - x₀)) := by
    ext s
    have hH := consensusTopologyMatrix_mulVec_eq adj m hdiag (fun j ↦ x j s - x₀ s) i
    simp only [Matrix.mulVec, dotProduct] at hH
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    rw [show ∑ j : Fin N, H i j * (x j s - x₀ s) =
        ∑ j : Fin N, adj i j * ((x i s - x₀ s) - (x j s - x₀ s)) +
          m i * (x i s - x₀ s) from hH]
    rw [neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  -- Expand `(B_d(μ) *ᵥ (K *ᵥ v))` and pull `-∑_j H_{ij}` through linearity of `B_d(μ) * K`.
  have hBK :
      (doubleIntBd μ *ᵥ consensusControl adj m K x₀ x i) r =
        -(∑ j : Fin N, H i j * ((doubleIntBd μ * K) *ᵥ (x j - x₀)) r) := by
    unfold consensusControl
    rw [hctrl, Matrix.mulVec_mulVec, Matrix.mulVec_neg, Pi.neg_apply]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ s : Fin 2, (doubleIntBd μ * K) r s * ∑ j : Fin N, H i j * (x j s - x₀ s)
          = ∑ s : Fin 2, ∑ j : Fin N, H i j * ((doubleIntBd μ * K) r s * (x j s - x₀ s)) := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin N, H i j * ∑ s : Fin 2, (doubleIntBd μ * K) r s * (x j s - x₀ s) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  simp only [Pi.add_apply, hBK, sub_eq_add_neg]

/-- **One-step consensus error evolution (eqs. (5)–(7))**:
Advancing each follower and the leader by one step of size `μ` under eq. (5) and eq. (6)
produces the exact tracking error `(I + μ 𝒜(μ, K)) e`. -/
theorem consensus_error_oneStep_eq {N : ℕ}
    (adj : Matrix (Fin N) (Fin N) ℝ) (m : Fin N → ℝ)
    (hdiag : ∀ i, adj i i = 0)
    (K : Matrix (Fin 1) (Fin 2) ℝ) (μ : ℝ)
    (x₀ : Fin 2 → ℝ) (x : Fin N → Fin 2 → ℝ) :
    let x₀' : Fin 2 → ℝ := (1 + μ • doubleIntAd) *ᵥ x₀
    let x' : Fin N → Fin 2 → ℝ := fun i ↦
      (1 + μ • doubleIntAd) *ᵥ x i + μ • (doubleIntBd μ *ᵥ consensusControl adj m K x₀ x i)
    trackingError x₀' x' =
      (1 + μ • consensusErrorMatrix (consensusTopologyMatrix adj m) K μ) *ᵥ
        trackingError x₀ x := by
  intro x₀' x'
  ext ⟨i, r⟩
  have herr := consensusErrorMatrix_mulVec_eq adj m hdiag K μ x₀ x i r
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, herr]
  simp only [x₀', x', trackingError, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin : (doubleIntAd *ᵥ (x i - x₀)) r = (doubleIntAd *ᵥ x i) r - (doubleIntAd *ᵥ x₀) r := by
    rw [Matrix.mulVec_sub, Pi.sub_apply]
  rw [hlin]
  ring

/-- Every entry of `μ ↦ 𝒜(μ, K)` is affine in `μ`, hence continuous and measurable. -/
theorem measurable_consensusErrorMatrix {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    ∀ p q : Fin N × Fin 2, Measurable fun μ : ℝ ↦ consensusErrorMatrix H K μ p q := by
  intro ⟨i, r⟩ ⟨j, s⟩
  have hbd : Measurable fun μ : ℝ ↦ (doubleIntBd μ * K) r s := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases r
    · simp only [doubleIntBd, Matrix.of_apply]
      exact (measurable_id.div_const 2).mul_const _
    · simp only [doubleIntBd, Matrix.of_apply]
      exact measurable_const
  have hfun : (fun μ : ℝ ↦ consensusErrorMatrix H K μ (i, r) (j, s)) =
      fun μ : ℝ ↦ (if i = j then doubleIntAd r s else 0) -
        H i j * (doubleIntBd μ * K) r s := by
    funext μ; exact consensusErrorMatrix_apply H K μ (i, r) (j, s)
  rw [hfun]
  exact measurable_const.sub (measurable_const.mul hbd)

/-- Helper: every entry of `μ • 𝒜(μ, K)` is quadratic in `μ`, so a finite fourth moment
`𝔼[μ⁴] < ∞` guarantees `HasSquareIntegrableGraininessCoefficient`. -/
theorem hasSquareIntegrable_consensusErrorMatrix_of_fourthMoment {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Ω → ℝ) (hμ_meas : Measurable μ)
    (hμ4 : Integrable (fun ω ↦ μ ω ^ 4) P)
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) :
    HasSquareIntegrableGraininessCoefficient P μ (consensusErrorMatrix H K) := by
  intro ⟨i, r⟩ ⟨j, s⟩
  -- Expand `(μ • 𝒜(μ, K))_{p,q} = c₁ * μ + c₂ * μ²` for constants `c₁, c₂`.
  have hquad : ∃ c₁ c₂ : ℝ, ∀ t : ℝ,
      (t • consensusErrorMatrix H K t) (i, r) (j, s) = c₁ * t + c₂ * t ^ 2 := by
    have hbd_lin : ∃ a b : ℝ, ∀ t : ℝ, (doubleIntBd t * K) r s = a + b * t := by
      fin_cases r
      · refine ⟨0, K 0 s / 2, fun t ↦ ?_⟩
        simp only [Matrix.mul_apply, Fin.sum_univ_one, doubleIntBd, Fin.isValue]
        change (t / 2) * K 0 s = 0 + K 0 s / 2 * t
        ring
      · refine ⟨K 0 s, 0, fun t ↦ ?_⟩
        simp only [Matrix.mul_apply, Fin.sum_univ_one, doubleIntBd, Fin.isValue]
        change (1 : ℝ) * K 0 s = K 0 s + 0 * t
        ring
    obtain ⟨a, b, hab⟩ := hbd_lin
    refine ⟨(if i = j then doubleIntAd r s else 0) - H i j * a, -(H i j * b),
      fun t ↦ ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, consensusErrorMatrix_apply, hab]
    ring
  obtain ⟨c₁, c₂, hc⟩ := hquad
  have hbound : ∀ ω : Ω,
      ‖((μ ω • consensusErrorMatrix H K (μ ω)) (i, r) (j, s)) ^ 2‖ ≤
        2 * c₁ ^ 2 * (1 + μ ω ^ 4) + 2 * c₂ ^ 2 * μ ω ^ 4 := by
    intro ω
    rw [hc (μ ω), Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : (c₁ * μ ω + c₂ * μ ω ^ 2) ^ 2 ≤ 2 * (c₁ * μ ω) ^ 2 + 2 * (c₂ * μ ω ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (c₁ * μ ω - c₂ * μ ω ^ 2)]
    have h2 : μ ω ^ 2 ≤ 1 + μ ω ^ 4 := by
      nlinarith [sq_nonneg (μ ω ^ 2 - 1)]
    have h3 : (c₁ * μ ω) ^ 2 ≤ c₁ ^ 2 * (1 + μ ω ^ 4) := by
      calc (c₁ * μ ω) ^ 2 = c₁ ^ 2 * μ ω ^ 2 := by ring
        _ ≤ c₁ ^ 2 * (1 + μ ω ^ 4) := mul_le_mul_of_nonneg_left h2 (sq_nonneg c₁)
    have h4 : (c₂ * μ ω ^ 2) ^ 2 = c₂ ^ 2 * μ ω ^ 4 := by ring
    linarith
  have hdom : Integrable (fun ω ↦ 2 * c₁ ^ 2 * (1 + μ ω ^ 4) + 2 * c₂ ^ 2 * μ ω ^ 4) P :=
    (((integrable_const (1 : ℝ)).add hμ4).const_mul (2 * c₁ ^ 2)).add (hμ4.const_mul (2 * c₂ ^ 2))
  have hmeas :
      AEStronglyMeasurable (fun ω ↦ ((μ ω • consensusErrorMatrix H K (μ ω)) (i, r) (j, s)) ^ 2) P :=
    ((hμ_meas.mul ((measurable_consensusErrorMatrix H K (i, r) (j, s)).comp hμ_meas)).pow_const
      2).aestronglyMeasurable
  exact hdom.mono' hmeas (Filter.Eventually.of_forall hbound)

end DoubleIntegratorConsensus

end ConsensusTimeScale
