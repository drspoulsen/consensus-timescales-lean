/-
Copyright (c) 2026 Dylan Poulsen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan Poulsen
-/
import ConsensusTimeScale.MainTheorems

/-!
# Sections 5–6: Worked Multi-Agent Consensus Examples and Deterministic Instability Contrast

This module formalizes the concrete numerical and experimental multi-agent consensus systems
from **Sections 5 and 6** of:
> Dylan Poulsen, Michael Defoort, and Mohamed Djemai,
> *Mean square consensus of double-integrator multi-agent systems under intermittent control:
> A stochastic time scale approach*,
> *Journal of the Franklin Institute*, Vol. 356 (2019), pp. 9076–9094.

## Main results

1. **Exact 11-point intermittent distribution (`franklinMeasure`, `franklinPiMeasure`)**:
   Eq. (4) with `h = 0.1`, `p = 5/6`, and `g(μ)` uniform on `{0.2, 0.3, …, 1.1}` (pp. 9086, 9089),
   realized as an i.i.d. product probability space `Measure.infinitePi`.
2. **Section 6 (3-follower experiment, Fig. 8–9, pp. 9089–9091)**:
   - `section6H_eq`: exact recovery of `H = !![1, 0, 0; -1, 1, 0; 0, -1, 2]` from Fig. 8's graph.
   - `section6_hasDirectedSpanningTree`: verifies Fig. 8 has a directed spanning tree.
   - `section6_consensus_alpha_0_4`: certifies global mean-square exponential consensus at
     `K = (1, 1)` with decay rate greater than `α = 0.4` (and Corollary 1 eq. (11)).
   - `section6_deterministic_maxStep_unstable`: certifies that at the worst-case deterministic
     step `μ_max = 1.1`, `K = (1, 1)` fails Schur stability (real eigenvalue `< -7/5 < -1`),
     verifying Fig. 9(b) and p. 9091.
3. **Section 5 (9-follower simulation, Fig. 2–3, pp. 9085–9088)**:
   - `section5H` from Fig. 2's 9-follower directed graph (`section5_hasDirectedSpanningTree`).
   - `section5_consensus_k11_alpha_0_09`: certifies global mean-square exponential consensus at
     `K = (1, 1)` with decay rate greater than `α = 0.09` (and Corollary 1 eq. (11)).
   - `section5_consensus_k11_alpha_0_10_false`: **machine-verified precision finding** — proves
     that at `K = (1, 1)` on Fig. 2's graph with eq. (4), decay rate `α = 0.10` is *not* achieved
     (the exact threshold at `(1, 1)` is `α* ≈ 0.0952 < 0.10`, governed by the real eigenvalue
     `λ₀ ∈ (0.24512, 0.24513)` of the 3-cycle `{1, 2, 3}`, matching Fig. 3 where `(1, 1)` sits
     just outside the `α = 0.1` contour in the `α = 0.05` band).
   - `section5_consensus_k1_11_alpha_0_10`: certifies that increasing `k₂` slightly to
     `K = (1, 1.1)` achieves global mean-square exponential consensus with decay rate `> 0.10`.
-/

namespace ConsensusTimeScale

open MeasureTheory ProbabilityTheory Filter Topology StochTimeScale
open scoped Matrix ENNReal

/-! ### Elementary Exponential Taylor Bounds & Positive-Definiteness Certificates -/

section CertificateTools

/-- Degree-4 Taylor lower bound for `exp`: for `t ≥ 0`,
`1 + t + t² / 2 + t³ / 6 + t⁴ / 24 ≤ exp(t)`. -/
noncomputable def expTaylorLo4 (t : ℝ) : ℝ :=
  1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24

/-- Degree-6 Taylor upper bound for `exp` on `[0, 1]`:
`exp(t) ≤ 1 + t + t² / 2 + t³ / 6 + t⁴ / 24 + t⁵ / 120 + t⁶ / 240`. -/
noncomputable def expTaylorHi6 (t : ℝ) : ℝ :=
  1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 240

lemma expTaylorLo4_le_exp {t : ℝ} (ht : 0 ≤ t) : expTaylorLo4 t ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at h
  have h3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  have h4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  rw [h3, h4] at h
  unfold expTaylorLo4
  linarith

lemma exp_le_expTaylorHi6 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Real.exp t ≤ expTaylorHi6 t := by
  have htabs : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  have h := Real.exp_bound htabs (n := 6) (by norm_num)
  have hle := (abs_sub_le_iff.mp h).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one, abs_of_nonneg ht0] at hle
  have h3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  have h4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  have h5 : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num
  have h6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num
  rw [h3, h4, h5, h6] at hle
  have hrem : t ^ 6 * (((6 : ℕ).succ : ℝ) / (720 * 6)) ≤ t ^ 6 / 240 := by
    have ht6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
    have hc : (((6 : ℕ).succ : ℝ) / (720 * 6)) ≤ 1 / 240 := by norm_num
    calc t ^ 6 * (((6 : ℕ).succ : ℝ) / (720 * 6)) ≤ t ^ 6 * (1 / 240) :=
          mul_le_mul_of_nonneg_left hc ht6
      _ = t ^ 6 / 240 := by ring
  unfold expTaylorHi6
  linarith

/-- Completing-the-square positive-definiteness criterion for `2 × 2` symmetric matrices. -/
lemma posDef_two_by_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M.IsHermitian) (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) :
    M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  have hm10 : M 1 0 = M 0 1 := by
    have h := (isHermitian_iff_transpose_eq M).mp hsym
    simpa [Matrix.transpose_apply] using
      (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 0) h).symm
  have hdot : dotProduct x (M *ᵥ x) =
      M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hm10]
    ring
  rw [hdot]
  have hsq : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by ring
  have hpos_prod : 0 < (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0; apply hx; ext i; fin_cases i <;> [exact h0; exact hx1]
      have hne : M 0 0 * x 0 + M 0 1 * x 1 ≠ 0 := by
        rw [hx1, mul_zero, add_zero]; exact mul_ne_zero h00.ne' hx0
      positivity
    · have h1 : 0 < (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 :=
        mul_pos hdet (sq_pos_of_ne_zero hx1)
      linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1)]
  nlinarith

/-- Strictly diagonally dominant real symmetric matrices are positive definite. -/
lemma posDef_of_strictDiagDominant {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hsym : R.IsHermitian)
    (hdom : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R i j|) < R i i) :
    R.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  have hsym' : ∀ i j, R j i = R i j := fun i j ↦ by
    have h := (isHermitian_iff_transpose_eq R).mp hsym
    simpa [Matrix.transpose_apply] using congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) h
  have hdot : dotProduct x (R *ᵥ x) =
      ∑ i : Fin n, R i i * x i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, R i j * x i * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hoff :
      -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, R i j * x i * x j) ≤
        ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R i j|) * x i ^ 2 := by
    have h1 :
        -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, R i j * x i * x j) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have habs : -(R i j * x i * x j) ≤ |R i j| * |x i * x j| := by
        calc -(R i j * x i * x j) ≤ |R i j * (x i * x j)| := by
              rw [show R i j * x i * x j = R i j * (x i * x j) by ring]; exact neg_le_abs _
          _ = |R i j| * |x i * x j| := abs_mul _ _
      have ham : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      exact habs.trans (mul_le_mul_of_nonneg_left ham (abs_nonneg _))
    have h2 :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * ((x i ^ 2 + x j ^ 2) / 2)) =
          ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R i j|) * x i ^ 2 := by
      have hsplit : ∀ i : Fin n,
          (∑ j ∈ Finset.univ.erase i, |R i j| * ((x i ^ 2 + x j ^ 2) / 2)) =
            (∑ j ∈ Finset.univ.erase i, |R i j| * (x i ^ 2 / 2)) +
              (∑ j ∈ Finset.univ.erase i, |R i j| * (x j ^ 2 / 2)) := fun i ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * (x j ^ 2 / 2)) =
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |R i j| * (x i ^ 2 / 2) := by
        have hite : ∀ i : Fin n,
            (∑ j ∈ Finset.univ.erase i, |R i j| * (x j ^ 2 / 2)) =
              ∑ j : Fin n, if j = i then 0 else |R i j| * (x j ^ 2 / 2) := fun i ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        have hite2 : ∀ i : Fin n,
            (∑ j ∈ Finset.univ.erase i, |R i j| * (x i ^ 2 / 2)) =
              ∑ j : Fin n, if j = i then 0 else |R i j| * (x i ^ 2 / 2) := fun i ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        simp_rw [hite, hite2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h, hsym' i j]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    exact h1.trans_eq h2
  have hne : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  have hstrict :
      (∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |R i j|) * x i ^ 2) <
        ∑ i : Fin n, R i i * x i ^ 2 :=
    Finset.sum_lt_sum
      (fun i _ ↦ mul_le_mul_of_nonneg_right (hdom i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hdom i₀) (sq_pos_of_ne_zero hi₀)⟩
  linarith

/-- Any `L * diag(d) * Lᵀ` with `d ≥ 0` is positive semidefinite. -/
lemma posSemidef_ldlt {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    (L * Matrix.diagonal d * Lᵀ).PosSemidef := by
  have hsym : (L * Matrix.diagonal d * Lᵀ).IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun x ↦ ?_⟩
  simp only [star_trivial]
  have hdot : dotProduct x ((L * Matrix.diagonal d * Lᵀ) *ᵥ x) =
      ∑ i : Fin n, d i * ((Lᵀ *ᵥ x) i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)

/-- Any `L * diag(d) * Lᵀ` with `L` unit lower-triangular and `d > 0` is positive definite. -/
lemma posDef_ldlt_unitLowerTri {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i : Fin n, L i i = 1)
    (hlo : ∀ i j : Fin n, i < j → L i j = 0)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    (L * Matrix.diagonal d * Lᵀ).PosDef := by
  have hsym : (L * Matrix.diagonal d * Lᵀ).IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  have hdot : dotProduct x ((L * Matrix.diagonal d * Lᵀ) *ᵥ x) =
      ∑ i : Fin n, d i * ((Lᵀ *ᵥ x) i) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot]
  -- If `Lᵀ *ᵥ x = 0`, backward induction shows `x = 0`, contradicting `hx`.
  have hne : ∃ i₀ : Fin n, (Lᵀ *ᵥ x) i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hx0 : ∀ k : ℕ, ∀ i : Fin n, n - 1 - i.1 ≤ k → x i = 0 := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have hsum := hall i
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hsum
        have honly : (∑ j : Fin n, L j i * x j) = x i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, one_mul]
          have hrest : (∑ j ∈ Finset.univ.erase i, L j i * x j) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hne_ji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hlt : j < i := by
              have : j.1 < i.1 := by omega
              exact this
            rw [hlo j i hlt, zero_mul]
          rw [hrest, add_zero]
        linarith
      | succ k ih =>
        intro i hi
        have hsum := hall i
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hsum
        have honly : (∑ j : Fin n, L j i * x j) = x i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i, one_mul]
          have hrest : (∑ j ∈ Finset.univ.erase i, L j i * x j) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hne_ji : j ≠ i := (Finset.mem_erase.mp hj).1
            rcases lt_or_gt_of_ne hne_ji with hlt | hgt
            · rw [hlo j i hlt, zero_mul]
            · have hxj : x j = 0 := ih j (by have : i.1 < j.1 := hgt; omega)
              rw [hxj, mul_zero]
          rw [hrest, add_zero]
        linarith
    exact hx (funext fun i ↦ hx0 (n - 1 - i.1) i le_rfl)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- **Combined `LDLᵀ + Diagonal Dominance` Certificate**:
If `M` is symmetric, `d ≥ 0`, and the residual `R = M - L * diag(d) * Lᵀ` is strictly
diagonally dominant, then `M` is positive definite. -/
lemma posDef_of_ldlt_add_diagDominant {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hsym : M.IsHermitian)
    (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hdom : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, |(M - L * Matrix.diagonal d * Lᵀ) i j|) <
        (M - L * Matrix.diagonal d * Lᵀ) i i) :
    M.PosDef := by
  have hP := posSemidef_ldlt L d hd
  have hR_sym : (M - L * Matrix.diagonal d * Lᵀ).IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    rw [Matrix.transpose_sub, (isHermitian_iff_transpose_eq M).mp hsym,
      (isHermitian_iff_transpose_eq _).mp hP.isHermitian]
  have hR := posDef_of_strictDiagDominant hR_sym hdom
  have heq : M = (M - L * Matrix.diagonal d * Lᵀ) + L * Matrix.diagonal d * Lᵀ := by abel
  rw [heq]
  exact hR.add_posSemidef hP

end CertificateTools

/-! ### Exact 11-Point Intermittent Distribution (Sections 5 & 6, pp. 9086, 9089) -/

section FranklinDistribution

/-- The 11 possible graininess steps `{0.1, 0.2, …, 1.1}` of eq. (4) in Sections 5–6. -/
noncomputable def franklinStep (k : Fin 11) : ℝ := ((k.1 + 1 : ℕ) : ℝ) / 10

/-- The 11 probability weights: `5/6` at `h = 0.1` and `(1/6) / 10 = 1/60` on `{0.2, …, 1.1}`. -/
noncomputable def franklinWeight (k : Fin 11) : ℝ :=
  if k.1 = 0 then 5 / 6 else 1 / 60

lemma franklinStep_bounds (k : Fin 11) :
    (1 / 10 : ℝ) ≤ franklinStep k ∧ franklinStep k ≤ 11 / 10 := by
  unfold franklinStep
  have hk1 : (1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k.1
  have hk2 : ((k.1 + 1 : ℕ) : ℝ) ≤ 11 := by exact_mod_cast k.2
  constructor <;> linarith

lemma franklinWeight_nonneg (k : Fin 11) : 0 ≤ franklinWeight k := by
  unfold franklinWeight; split_ifs <;> norm_num

private lemma finset_sum_measure_apply {ι : Type*}
    (s : Finset ι) (μ : ι → Measure ℝ) (A : Set ℝ) :
    (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma integrable_finset_sum_measure_of {ι E : Type*}
    [NormedAddCommGroup E] (s : Finset ι) (μ : ι → Measure ℝ) {f : ℝ → E}
    (hf : ∀ j ∈ s, Integrable f (μ j)) :
    Integrable f (∑ j ∈ s, μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure_of {ι : Type*}
    (s : Finset ι) (μ : ι → Measure ℝ) {f : ℝ → ℝ}
    (hf : ∀ j ∈ s, Integrable f (μ j)) :
    ∫ x, f x ∂(∑ j ∈ s, μ j) = ∑ j ∈ s, ∫ x, f x ∂(μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure_of s μ fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma ae_finset_sum_measure_of {ι : Type*}
    (s : Finset ι) (μ : ι → Measure ℝ) {p : ℝ → Prop}
    (hp : ∀ j ∈ s, ∀ᵐ x ∂(μ j), p x) :
    ∀ᵐ x ∂(∑ j ∈ s, μ j), p x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ae_add_measure_iff]
    exact ⟨hp a (Finset.mem_insert_self a s), ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)⟩

/-- Discrete uniform interruption distribution `g(μ)` on `{0.2, 0.3, …, 1.1}`. -/
noncomputable def franklinGapMeasure : Measure ℝ :=
  ∑ j : Fin 10, ENNReal.ofReal (1 / 10 : ℝ) • Measure.dirac (((j.1 + 2 : ℕ) : ℝ) / 10)

lemma isProbabilityMeasure_franklinGapMeasure : IsProbabilityMeasure franklinGapMeasure := by
  constructor
  unfold franklinGapMeasure
  rw [finset_sum_measure_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The exact eq. (4) intermittent graininess measure with `h = 0.1`, `p = 5/6`, and
`g = Unif{0.2, …, 1.1}`. -/
noncomputable def franklinMeasure : Measure ℝ :=
  intermittentMeasure (1 / 10) (5 / 6) franklinGapMeasure

instance instIsProbabilityMeasureFranklinMeasure : IsProbabilityMeasure franklinMeasure := by
  have : IsProbabilityMeasure franklinGapMeasure := isProbabilityMeasure_franklinGapMeasure
  exact isProbabilityMeasure_intermittentMeasure (by norm_num) (by norm_num) franklinGapMeasure

/-- The i.i.d. product probability measure on sample paths `ℕ → ℝ` for Sections 5–6. -/
noncomputable def franklinPiMeasure : Measure (ℕ → ℝ) :=
  intermittentPiMeasure (1 / 10) (5 / 6) franklinGapMeasure

instance instIsProbabilityMeasureFranklinPi : IsProbabilityMeasure franklinPiMeasure := by
  have : IsProbabilityMeasure franklinGapMeasure := isProbabilityMeasure_franklinGapMeasure
  exact isProbabilityMeasure_intermittentPi (by norm_num) (by norm_num) franklinGapMeasure

theorem isIIDGraininess_franklinPi :
    IsIIDGraininess franklinPiMeasure (fun ω n ↦ ω n) := by
  have : IsProbabilityMeasure franklinGapMeasure := isProbabilityMeasure_franklinGapMeasure
  exact isIIDGraininess_intermittentPi (by norm_num) (by norm_num) franklinGapMeasure

lemma integrable_franklinGapMeasure {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f franklinGapMeasure := by
  unfold franklinGapMeasure
  refine integrable_finset_sum_measure_of Finset.univ _ fun j _ ↦ ?_
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma integrable_franklinMeasure {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f franklinMeasure :=
  integrable_intermittentMeasure (integrable_franklinGapMeasure f)

/-- Exact 11-term finite-sum expectation formula under `franklinMeasure`. -/
theorem integral_franklinMeasure_eq_sum (f : ℝ → ℝ) :
    ∫ m, f m ∂franklinMeasure = ∑ k : Fin 11, franklinWeight k * f (franklinStep k) := by
  unfold franklinMeasure
  rw [integral_intermittentMeasure (by norm_num) (by norm_num) (integrable_franklinGapMeasure f)]
  have hgap :
      ∫ m, f m ∂franklinGapMeasure =
        ∑ j : Fin 10, (1 / 10 : ℝ) * f (((j.1 + 2 : ℕ) : ℝ) / 10) := by
    unfold franklinGapMeasure
    rw [integral_finset_sum_measure_of Finset.univ _ fun j _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, integral_dirac (a := _) f, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul]
  rw [hgap]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [franklinWeight, franklinStep, Fin.val_zero, Fin.val_succ, ↓reduceIte,
    Nat.succ_ne_zero]
  rw [show (((0 + 1 : ℕ) : ℝ) / 10) = (1 / 10 : ℝ) by norm_num, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : ((j.1 + 1 + 1 : ℕ) : ℝ) = ((j.1 + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  ring

/-- Almost-sure bounds `1/10 ≤ ω 0 ≤ 11/10` on `franklinPiMeasure`. -/
lemma franklinMeasure_ae_bounds :
    ∀ᵐ m ∂franklinMeasure, (1 / 10 : ℝ) ≤ m ∧ m ≤ 11 / 10 := by
  have hsmul : ∀ {c : ℝ≥0∞} {μ : Measure ℝ} {p : ℝ → Prop},
      (∀ᵐ x ∂μ, p x) → ∀ᵐ x ∂(c • μ), p x := fun {c μ p} h ↦ by
    rw [ae_iff] at h ⊢
    simp only [smul_apply, smul_eq_mul, h, mul_zero]
  unfold franklinMeasure intermittentMeasure
  rw [ae_add_measure_iff]
  constructor
  · refine hsmul ?_
    rw [ae_dirac_iff (by measurability)]
    norm_num
  · refine hsmul ?_
    unfold franklinGapMeasure
    refine ae_finset_sum_measure_of Finset.univ _ fun j _ ↦ ?_
    refine hsmul ?_
    rw [ae_dirac_iff (by measurability)]
    have hj1 : (2 : ℝ) ≤ ((j.1 + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 j.1
    have hj2 : ((j.1 + 2 : ℕ) : ℝ) ≤ 11 := by
      exact_mod_cast (show j.1 + 2 ≤ 11 by omega)
    constructor <;> linarith

lemma franklinPi_ae_abs_le :
    ∀ᵐ ω : ℕ → ℝ ∂franklinPiMeasure, |ω 0| ≤ (11 / 10 : ℝ) := by
  have hmap := map_eval_zero_infinitePi franklinMeasure
  have hae : ∀ᵐ m ∂(franklinPiMeasure.map fun ω : ℕ → ℝ ↦ ω 0), |m| ≤ (11 / 10 : ℝ) := by
    rw [show franklinPiMeasure = Measure.infinitePi (fun _ : ℕ ↦ franklinMeasure) from rfl, hmap]
    filter_upwards [franklinMeasure_ae_bounds] with m ⟨hm1, hm2⟩
    rw [abs_of_nonneg (by linarith)]
    exact hm2
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hae

lemma franklinPi_hasSquareIntegrable_consensus {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (α : ℝ) :
    HasSquareIntegrableGraininessCoefficient franklinPiMeasure (fun ω ↦ ω 0)
      (consensusDecayMatrix H K α) :=
  hasSquareIntegrable_decayShifted_of_bounded franklinPiMeasure (measurable_pi_apply 0)
    franklinPi_ae_abs_le (continuous_consensusErrorMatrix H K) α

lemma franklinPi_hasSquareIntegrable_scalarBlock
    (lam : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (α : ℝ) :
    HasSquareIntegrableGraininessCoefficient franklinPiMeasure (fun ω ↦ ω 0)
      (scalarBlockDecayMatrix lam K α) := by
  have hcont : ∀ i j : Fin 2, Continuous fun μ : ℝ ↦ scalarBlockMatrix lam K μ i j := by
    intro i j
    have h1 := continuous_consensusErrorMatrix (!![lam] : Matrix (Fin 1) (Fin 1) ℝ) K (0, i) (0, j)
    have heq :
        (fun μ ↦ consensusErrorMatrix (!![lam] : Matrix (Fin 1) (Fin 1) ℝ) K μ (0, i) (0, j)) =
          fun μ ↦ scalarBlockMatrix lam K μ i j := by
      funext μ; simp [consensusErrorMatrix_apply, scalarBlockMatrix]
    rwa [heq] at h1
  exact hasSquareIntegrable_decayShifted_of_bounded franklinPiMeasure (measurable_pi_apply 0)
    franklinPi_ae_abs_le hcont α

/-- Weighted scalar upper-bound moments `U_r(α) = ∑_{k=0}^{10} p_k · expTaylorHi6(2 α μ_k) · μ_k^r`
for `r = 0, 1, 2, 3, 4`. -/
noncomputable def franklinUpperMoment (α : ℝ) (r : ℕ) : ℝ :=
  ∑ k : Fin 11, franklinWeight k * expTaylorHi6 (2 * α * franklinStep k) * franklinStep k ^ r

/-- Weighted scalar lower-bound moments
`L_r(α) = ∑_{k=0}^{10} p_k · expTaylorLo4(2 α μ_k) · μ_k^r`. -/
noncomputable def franklinLowerMoment (α : ℝ) (r : ℕ) : ℝ :=
  ∑ k : Fin 11, franklinWeight k * expTaylorLo4 (2 * α * franklinStep k) * franklinStep k ^ r

/-- Collapse the `3 × 3` symmetric moment sum for `G = ![1, G₁, G₂]` and symmetric `Q` into
five scalar-moment matrix terms `M 0..4`. -/
private lemma sum_fin3_moment_quad {n : Type*} [Fintype n] [DecidableEq n]
    (M : ℕ → ℝ) (Q G₁ G₂ : Matrix n n ℝ) (hQ : Qᵀ = Q) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      M (a.1 + b.1) • ((![(1 : Matrix n n ℝ), G₁, G₂] a)ᵀ * Q *
        (![(1 : Matrix n n ℝ), G₁, G₂] b))) =
    M 0 • Q +
    M 1 • (Q * G₁ + (Q * G₁)ᵀ) +
    M 2 • (Q * G₂ + (Q * G₂)ᵀ + G₁ᵀ * (Q * G₁)) +
    M 3 • (G₁ᵀ * (Q * G₂) + (G₁ᵀ * (Q * G₂))ᵀ) +
    M 4 • (G₂ᵀ * (Q * G₂)) := by
  simp only [Fin.sum_univ_three]
  change
    (M 0 • ((1 : Matrix n n ℝ)ᵀ * Q * 1) + M 1 • ((1 : Matrix n n ℝ)ᵀ * Q * G₁) +
      M 2 • ((1 : Matrix n n ℝ)ᵀ * Q * G₂)) +
    (M 1 • (G₁ᵀ * Q * 1) + M 2 • (G₁ᵀ * Q * G₁) + M 3 • (G₁ᵀ * Q * G₂)) +
    (M 2 • (G₂ᵀ * Q * 1) + M 3 • (G₂ᵀ * Q * G₁) + M 4 • (G₂ᵀ * Q * G₂)) = _
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.transpose_mul, Matrix.transpose_transpose, hQ, Matrix.mul_assoc, smul_add]
  abel

private lemma isHermitian_quad5 {n : Type*} [Fintype n]
    (M : ℕ → ℝ) (Q G₁ G₂ : Matrix n n ℝ) (hQ : Qᵀ = Q) :
    (Q - (M 0 • Q +
      M 1 • (Q * G₁ + (Q * G₁)ᵀ) +
      M 2 • (Q * G₂ + (Q * G₂)ᵀ + G₁ᵀ * (Q * G₁)) +
      M 3 • (G₁ᵀ * (Q * G₂) + (G₁ᵀ * (Q * G₂))ᵀ) +
      M 4 • (G₂ᵀ * (Q * G₂)))).IsHermitian := by
  rw [isHermitian_iff_transpose_eq]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hQ, Matrix.mul_assoc, smul_add]
  abel

private lemma reindex_sub_quad5 {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : ℕ → ℝ) (Q G₁ G₂ : Matrix α α ℝ) :
    (Q - (M 0 • Q +
      M 1 • (Q * G₁ + (Q * G₁)ᵀ) +
      M 2 • (Q * G₂ + (Q * G₂)ᵀ + G₁ᵀ * (Q * G₁)) +
      M 3 • (G₁ᵀ * (Q * G₂) + (G₁ᵀ * (Q * G₂))ᵀ) +
      M 4 • (G₂ᵀ * (Q * G₂)))).reindex e e =
    let Q' := Q.reindex e e
    let G₁' := G₁.reindex e e
    let G₂' := G₂.reindex e e
    Q' - (M 0 • Q' +
      M 1 • (Q' * G₁' + (Q' * G₁')ᵀ) +
      M 2 • (Q' * G₂' + (Q' * G₂')ᵀ + G₁'ᵀ * (Q' * G₁')) +
      M 3 • (G₁'ᵀ * (Q' * G₂') + (G₁'ᵀ * (Q' * G₂'))ᵀ) +
      M 4 • (G₂'ᵀ * (Q' * G₂'))) := by
  have hsub : ∀ A B : Matrix α α ℝ, (A - B).reindex e e = A.reindex e e - B.reindex e e :=
    fun _ _ ↦ by ext i j; rfl
  have hadd : ∀ A B : Matrix α α ℝ, (A + B).reindex e e = A.reindex e e + B.reindex e e :=
    fun _ _ ↦ by ext i j; rfl
  have hsmul : ∀ (c : ℝ) (A : Matrix α α ℝ), (c • A).reindex e e = c • A.reindex e e :=
    fun _ _ ↦ by ext i j; rfl
  have htr : ∀ A : Matrix α α ℝ, Aᵀ.reindex e e = (A.reindex e e)ᵀ :=
    fun _ ↦ by ext i j; rfl
  have hmul : ∀ A B : Matrix α α ℝ, (A * B).reindex e e = A.reindex e e * B.reindex e e :=
    fun A B ↦ by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact (Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * B k (e.symm j)).symm
  dsimp only
  simp only [hsub, hadd, hsmul, htr, hmul]

private lemma ldlt_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (i j : Fin n) :
    (L * Matrix.diagonal d * Lᵀ) i j = ∑ k : Fin n, L i k * d k * L j k := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma scalarBlock_G1_eq (lam k1 k2 : ℝ) :
    doubleIntAd - lam • (!![(0 : ℝ); 1] * gainRow k1 k2) =
      !![(0 : ℝ), 1; -(lam * k1), -(lam * k2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [doubleIntAd, gainRow, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.mk_zero, Fin.mk_one, Fin.isValue]; ring)

private lemma scalarBlock_G2_eq (lam k1 k2 : ℝ) :
    -(lam • (!![(1 / 2 : ℝ); 0] * gainRow k1 k2)) =
      !![-(lam * k1 / 2), -(lam * k2 / 2); 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [gainRow, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.mk_zero, Fin.mk_one, Fin.isValue]; ring)

private lemma posDef_neg_lyapSymOp_congr {d : Type*} [Fintype d]
    {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    {A₁ A₂ : ℝ → Matrix d d ℝ} (hAeq : ∀ r, A₁ r = A₂ r)
    (hiid : IsIIDGraininess P (fun ω n ↦ ω n))
    {hA₁ : ∀ i j, Measurable fun r ↦ A₁ r i j}
    {hA₂ : ∀ i j, Measurable fun r ↦ A₂ r i j}
    {hL2₁ : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ ω 0) A₁}
    {hL2₂ : HasSquareIntegrableGraininessCoefficient P (fun ω ↦ ω 0) A₂}
    {Q : SymMatrix d}
    (h : (-(lyapSymOp P A₂ hiid hA₂ hL2₂ Q)).val.PosDef) :
    (-(lyapSymOp P A₁ hiid hA₁ hL2₁ Q)).val.PosDef := by
  have heq : A₁ = A₂ := funext hAeq
  subst heq
  exact h

-- Precomputed exact rational moments for `α = 0.4`, `0.09`, and `0.10`.
private lemma franklinUpperMoment_04_0 :
    franklinUpperMoment (4 / 10) 0 = 8720059127 / 7324218750 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_04_1 :
    franklinUpperMoment (4 / 10) 1 = 130156163791 / 439453125000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_04_2 :
    franklinUpperMoment (4 / 10) 2 = 1313363953309 / 7324218750000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_04_3 :
    franklinUpperMoment (4 / 10) 3 = 1351735167113 / 8789062500000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_04_4 :
    franklinUpperMoment (4 / 10) 4 = 1409292298603 / 9765625000000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_009_0 :
    franklinUpperMoment (9 / 100) 0 = 5180364438832412147 / 5000000000000000000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_009_1 :
    franklinUpperMoment (9 / 100) 1 = 31436061817295670763 / 150000000000000000000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_009_2 :
    franklinUpperMoment (9 / 100) 2 = 267150835570704284887 / 2500000000000000000000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_009_3 :
    franklinUpperMoment (9 / 100) 3 = 259555087963738304183 / 3000000000000000000000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_009_4 :
    franklinUpperMoment (9 / 100) 4 = 792390119199816428487 / 10000000000000000000000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_010_0 :
    franklinUpperMoment (1 / 10) 0 = 5201429278167 / 5000000000000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_010_1 :
    franklinUpperMoment (1 / 10) 1 = 95277765138829 / 450000000000000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_010_2 :
    franklinUpperMoment (1 / 10) 2 = 814549921409921 / 7500000000000000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_010_3 :
    franklinUpperMoment (1 / 10) 3 = 793066006296161 / 9000000000000000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinUpperMoment_010_4 :
    franklinUpperMoment (1 / 10) 4 = 2423212810781521 / 30000000000000000 := by
  unfold franklinUpperMoment franklinWeight franklinStep expTaylorHi6
  norm_num [Fin.sum_univ_succ]

private lemma franklinLowerMoment_010_0 :
    franklinLowerMoment (1 / 10) 0 = 9362571023 / 9000000000 := by
  unfold franklinLowerMoment franklinWeight franklinStep expTaylorLo4
  norm_num [Fin.sum_univ_succ]

private lemma franklinLowerMoment_010_1 :
    franklinLowerMoment (1 / 10) 1 = 762221461 / 3600000000 := by
  unfold franklinLowerMoment franklinWeight franklinStep expTaylorLo4
  norm_num [Fin.sum_univ_succ]

private lemma franklinLowerMoment_010_2 :
    franklinLowerMoment (1 / 10) 2 = 19549165003 / 180000000000 := by
  unfold franklinLowerMoment franklinWeight franklinStep expTaylorLo4
  norm_num [Fin.sum_univ_succ]

private lemma franklinLowerMoment_010_3 :
    franklinLowerMoment (1 / 10) 3 = 158612864129 / 1800000000000 := by
  unfold franklinLowerMoment franklinWeight franklinStep expTaylorLo4
  norm_num [Fin.sum_univ_succ]

private lemma franklinLowerMoment_010_4 :
    franklinLowerMoment (1 / 10) 4 = 7269621069263 / 90000000000000 := by
  unfold franklinLowerMoment franklinWeight franklinStep expTaylorLo4
  norm_num [Fin.sum_univ_succ]

/-- **Polynomial Moment Upper-Bound Reduction for `2 × 2` Scalar Blocks**:
Decompose `I + μ (A_d - λ B_d(μ) K) = G₀ + μ G₁ + μ² G₂` and replace `exp(2 α μ_k)` by
`expTaylorHi6(2 α μ_k)` (valid for `0 ≤ α ≤ 5/11`). Any positive-definite `2 × 2` `Q` whose
pure-rational moment matrix `M_rat` is `PosDef` certifies `-S_{𝒯_λ}(Q) > 0`! -/
theorem scalarBlock_negLyap_posDef_of_rational
    (lam : ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : 2 * α * (11 / 10 : ℝ) ≤ 1)
    (Q : SymMatrix (Fin 2)) (hQ : Q.val.PosDef)
    (hM_pos :
      let G : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![
        (1 : Matrix (Fin 2) (Fin 2) ℝ),
        doubleIntAd - lam • (!![(0 : ℝ); 1] * K),
        -(lam • (!![(1 / 2 : ℝ); 0] * K))]
      (Q.val - ∑ a : Fin 3, ∑ b : Fin 3,
        franklinUpperMoment α (a.1 + b.1) • ((G a)ᵀ * Q.val * G b)).PosDef) :
    (-(lyapSymOp franklinPiMeasure (scalarBlockDecayMatrix lam K α)
        isIIDGraininess_franklinPi
        (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix lam K) α)
        (franklinPi_hasSquareIntegrable_scalarBlock lam K α) Q)).val.PosDef := by
  let G : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![
    (1 : Matrix (Fin 2) (Fin 2) ℝ),
    doubleIntAd - lam • (!![(0 : ℝ); 1] * K),
    -(lam • (!![(1 / 2 : ℝ); 0] * K))]
  have hG_eq : ∀ μ : ℝ,
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + μ • scalarBlockMatrix lam K μ =
        G 0 + μ • G 1 + (μ ^ 2) • G 2 := by
    intro μ
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [G, scalarBlockMatrix, doubleIntAd, doubleIntBd, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply,
        Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.mk_zero, Fin.mk_one, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero]; ring)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(-(lyapSymOp _ _ _ _ _ Q)).isHermitian, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  have hquad := neg_lyapSymOp_quadForm_eq franklinPiMeasure
    (scalarBlockDecayMatrix lam K α) isIIDGraininess_franklinPi
    (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix lam K) α)
    (franklinPi_hasSquareIntegrable_scalarBlock lam K α) Q x
  rw [hquad]
  -- Evaluate the integral over `franklinPiMeasure` as the 11-term finite sum.
  let φ : ℝ → ℝ := fun μ ↦
    dotProduct ((1 + μ • scalarBlockDecayMatrix lam K α μ) *ᵥ x)
      (Q.val *ᵥ ((1 + μ • scalarBlockDecayMatrix lam K α μ) *ᵥ x))
  have hint_eq :
      (∫ ω, dotProduct ((1 + ω 0 • scalarBlockDecayMatrix lam K α (ω 0)) *ᵥ x)
          (Q.val *ᵥ ((1 + ω 0 • scalarBlockDecayMatrix lam K α (ω 0)) *ᵥ x))
          ∂franklinPiMeasure) =
        ∑ k : Fin 11, franklinWeight k * φ (franklinStep k) := by
    have h1 := integral_eval_zero_infinitePi franklinMeasure (g := φ)
      (integrable_franklinMeasure φ).aestronglyMeasurable
    change ∫ ω, φ (ω 0) ∂(Measure.infinitePi (fun _ : ℕ ↦ franklinMeasure)) = _
    rw [h1, integral_franklinMeasure_eq_sum]
  rw [hint_eq]
  -- Bound each term using `exp(2 α μ_k) ≤ expTaylorHi6(2 α μ_k)`.
  have hterm_le : ∀ k : Fin 11,
      franklinWeight k * φ (franklinStep k) ≤
        franklinWeight k * expTaylorHi6 (2 * α * franklinStep k) *
          dotProduct (((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x))
            (Q.val *ᵥ ((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x)) := by
    intro k
    set μ := franklinStep k
    have hμb := franklinStep_bounds k
    have ht0 : 0 ≤ 2 * α * μ := by nlinarith
    have ht1 : 2 * α * μ ≤ 1 := by nlinarith
    have hφ_eq : φ μ = Real.exp (2 * α * μ) *
        dotProduct ((G 0 + μ • G 1 + μ ^ 2 • G 2) *ᵥ x)
          (Q.val *ᵥ ((G 0 + μ • G 1 + μ ^ 2 • G 2) *ᵥ x)) := by
      dsimp only [φ]
      rw [scalarBlockDecayMatrix, one_add_smul_decayShiftedMatrix, hG_eq μ, Matrix.smul_mulVec,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hφ_eq, mul_assoc (franklinWeight k)]
    refine mul_le_mul_of_nonneg_left ?_ (franklinWeight_nonneg k)
    refine mul_le_mul_of_nonneg_right (exp_le_expTaylorHi6 ht0 ht1) ?_
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ.posSemidef).2 _
  have hsum_le :
      (∑ k : Fin 11, franklinWeight k * φ (franklinStep k)) ≤
        dotProduct x ((∑ a : Fin 3, ∑ b : Fin 3,
          franklinUpperMoment α (a.1 + b.1) • ((G a)ᵀ * Q.val * G b)) *ᵥ x) := by
    refine (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq ?_
    have hexp_k : ∀ k : Fin 11,
        dotProduct ((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x)
          (Q.val *ᵥ ((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x)) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          franklinStep k ^ (a.1 + b.1) * dotProduct x (((G a)ᵀ * Q.val * G b) *ᵥ x) := by
      intro k
      set μ := franklinStep k
      have hvec : (G 0 + μ • G 1 + μ ^ 2 • G 2) *ᵥ x =
          ∑ a : Fin 3, (μ ^ a.1) • (G a *ᵥ x) := by
        simp [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [hvec, Matrix.mulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        pow_add]
      have hdot : dotProduct (G a *ᵥ x) (Q.val *ᵥ (G b *ᵥ x)) =
          dotProduct x (((G a)ᵀ * Q.val * G b) *ᵥ x) := by
        symm
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [hdot]; ring
    simp_rw [hexp_k, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11)))]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [franklinUpperMoment, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpos : 0 < dotProduct x ((Q.val - ∑ a : Fin 3, ∑ b : Fin 3,
      franklinUpperMoment α (a.1 + b.1) • ((G a)ᵀ * Q.val * G b)) *ᵥ x) := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pos).2 hx
  rw [Matrix.sub_mulVec, dotProduct_sub] at hpos
  linarith

/-- **Polynomial Moment Upper-Bound Reduction for General `N`-Node Consensus Blocks**
(used for the `3`-node cycle block `H_cyc`, dimension `6 × 6`):
replaces `exp(2 α μ_k)` by `expTaylorHi6(2 α μ_k)` and reduces `-S(Q) > 0` to `M_rat.PosDef`
expressed via the 5 scalar moments `franklinUpperMoment α 0..4`. -/
theorem consensusBlock_negLyap_posDef_of_rational {N : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : 2 * α * (11 / 10 : ℝ) ≤ 1)
    (Q : SymMatrix (Fin N × Fin 2)) (hQ : Q.val.PosDef)
    (hM_pos :
      let G : Fin 3 → Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := ![
        (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ),
        kron (1 : Matrix (Fin N) (Fin N) ℝ) doubleIntAd -
          kron H (!![(0 : ℝ); 1] * K),
        -(kron H (!![(1 / 2 : ℝ); 0] * K))]
      (Q.val - ∑ a : Fin 3, ∑ b : Fin 3,
        franklinUpperMoment α (a.1 + b.1) • ((G a)ᵀ * Q.val * G b)).PosDef) :
    (-(lyapSymOp franklinPiMeasure (consensusDecayMatrix H K α)
        isIIDGraininess_franklinPi
        (measurable_decayShiftedMatrix (measurable_consensusErrorMatrix H K) α)
        (franklinPi_hasSquareIntegrable_consensus H K α) Q)).val.PosDef := by
  let G : Fin 3 → Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ := ![
    (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ),
    kron (1 : Matrix (Fin N) (Fin N) ℝ) doubleIntAd -
      kron H (!![(0 : ℝ); 1] * K),
    -(kron H (!![(1 / 2 : ℝ); 0] * K))]
  have hG_eq : ∀ μ : ℝ,
      (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ) + μ • consensusErrorMatrix H K μ =
        G 0 + μ • G 1 + (μ ^ 2) • G 2 := by
    intro μ
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [G, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply,
      smul_eq_mul, consensusErrorMatrix_apply, kron_apply, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    fin_cases a <;> fin_cases b <;>
      (simp only [doubleIntAd, doubleIntBd, Matrix.mul_apply, Fin.sum_univ_one,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.mk_zero, Fin.mk_one, Fin.isValue, Prod.mk.injEq, and_true, and_false,
        ↓reduceIte, zero_ne_one, one_ne_zero, ite_self]; ring)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(-(lyapSymOp _ _ _ _ _ Q)).isHermitian, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  have hquad := neg_lyapSymOp_quadForm_eq franklinPiMeasure
    (consensusDecayMatrix H K α) isIIDGraininess_franklinPi
    (measurable_decayShiftedMatrix (measurable_consensusErrorMatrix H K) α)
    (franklinPi_hasSquareIntegrable_consensus H K α) Q x
  rw [hquad]
  let φ : ℝ → ℝ := fun μ ↦
    dotProduct ((1 + μ • consensusDecayMatrix H K α μ) *ᵥ x)
      (Q.val *ᵥ ((1 + μ • consensusDecayMatrix H K α μ) *ᵥ x))
  have hint_eq :
      (∫ ω, dotProduct ((1 + ω 0 • consensusDecayMatrix H K α (ω 0)) *ᵥ x)
          (Q.val *ᵥ ((1 + ω 0 • consensusDecayMatrix H K α (ω 0)) *ᵥ x))
          ∂franklinPiMeasure) =
        ∑ k : Fin 11, franklinWeight k * φ (franklinStep k) := by
    have h1 := integral_eval_zero_infinitePi franklinMeasure (g := φ)
      (integrable_franklinMeasure φ).aestronglyMeasurable
    change ∫ ω, φ (ω 0) ∂(Measure.infinitePi (fun _ : ℕ ↦ franklinMeasure)) = _
    rw [h1, integral_franklinMeasure_eq_sum]
  rw [hint_eq]
  have hterm_le : ∀ k : Fin 11,
      franklinWeight k * φ (franklinStep k) ≤
        franklinWeight k * expTaylorHi6 (2 * α * franklinStep k) *
          dotProduct (((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x))
            (Q.val *ᵥ ((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x)) := by
    intro k
    set μ := franklinStep k
    have hμb := franklinStep_bounds k
    have ht0 : 0 ≤ 2 * α * μ := by nlinarith
    have ht1 : 2 * α * μ ≤ 1 := by nlinarith
    have hφ_eq : φ μ = Real.exp (2 * α * μ) *
        dotProduct ((G 0 + μ • G 1 + μ ^ 2 • G 2) *ᵥ x)
          (Q.val *ᵥ ((G 0 + μ • G 1 + μ ^ 2 • G 2) *ᵥ x)) := by
      dsimp only [φ]
      rw [consensusDecayMatrix, one_add_smul_decayShiftedMatrix, hG_eq μ, Matrix.smul_mulVec,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hφ_eq, mul_assoc (franklinWeight k)]
    refine mul_le_mul_of_nonneg_left ?_ (franklinWeight_nonneg k)
    refine mul_le_mul_of_nonneg_right (exp_le_expTaylorHi6 ht0 ht1) ?_
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ.posSemidef).2 _
  have hsum_le :
      (∑ k : Fin 11, franklinWeight k * φ (franklinStep k)) ≤
        dotProduct x ((∑ a : Fin 3, ∑ b : Fin 3,
          franklinUpperMoment α (a.1 + b.1) • ((G a)ᵀ * Q.val * G b)) *ᵥ x) := by
    refine (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq ?_
    have hexp_k : ∀ k : Fin 11,
        dotProduct ((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x)
          (Q.val *ᵥ ((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x)) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          franklinStep k ^ (a.1 + b.1) * dotProduct x (((G a)ᵀ * Q.val * G b) *ᵥ x) := by
      intro k
      set μ := franklinStep k
      have hvec : (G 0 + μ • G 1 + μ ^ 2 • G 2) *ᵥ x =
          ∑ a : Fin 3, (μ ^ a.1) • (G a *ᵥ x) := by
        simp [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [hvec, Matrix.mulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        pow_add]
      have hdot : dotProduct (G a *ᵥ x) (Q.val *ᵥ (G b *ᵥ x)) =
          dotProduct x (((G a)ᵀ * Q.val * G b) *ᵥ x) := by
        symm
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [hdot]; ring
    simp_rw [hexp_k, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11)))]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [franklinUpperMoment, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpos : 0 < dotProduct x ((Q.val - ∑ a : Fin 3, ∑ b : Fin 3,
      franklinUpperMoment α (a.1 + b.1) • ((G a)ᵀ * Q.val * G b)) *ᵥ x) := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM_pos).2 hx
  rw [Matrix.sub_mulVec, dotProduct_sub] at hpos
  linarith

private lemma scalarBlock_cert_congr_lam {lam₁ lam₂ : ℝ} (hlam : lam₁ = lam₂)
    (K : Matrix (Fin 1) (Fin 2) ℝ) (α : ℝ)
    {hL2₁ : HasSquareIntegrableGraininessCoefficient franklinPiMeasure (fun ω ↦ ω 0)
      (scalarBlockDecayMatrix lam₁ K α)}
    {hL2₂ : HasSquareIntegrableGraininessCoefficient franklinPiMeasure (fun ω ↦ ω 0)
      (scalarBlockDecayMatrix lam₂ K α)}
    (hcert : ∃ Q : SymMatrix (Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (scalarBlockDecayMatrix lam₁ K α)
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix lam₁ K) α)
          hL2₁ Q)).val.PosDef) :
    ∃ Q : SymMatrix (Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (scalarBlockDecayMatrix lam₂ K α)
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix lam₂ K) α)
          hL2₂ Q)).val.PosDef := by
  subst hlam
  exact hcert

end FranklinDistribution

/-! ### Section 6: 3-Follower Experiment (`H`, `k = (1, 1)`, `α = 0.4`, & `μ = 1.1` Contrast) -/

section Section6Example

/-- Adjacency matrix of Fig. 8 (p. 9089): directed edges `1 → 2` and `2 → 3`. -/
def section6Adj : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
     1, 0, 0;
     0, 1, 0]

/-- Leader pinning vector of Fig. 8 (p. 9089): leader `0` connects to followers `1` and `3`. -/
def section6Pinning : Fin 3 → ℝ := ![1, 0, 1]

/-- Topology matrix `H = L + M` for Section 6 (p. 9089). -/
def section6H : Matrix (Fin 3) (Fin 3) ℝ :=
  consensusTopologyMatrix section6Adj section6Pinning

/-- Exact agreement with the printed matrix `H = !![1, 0, 0; -1, 1, 0; 0, -1, 2]` (p. 9089). -/
theorem section6H_eq :
    section6H = !![(1 : ℝ), 0, 0; -1, 1, 0; 0, -1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [section6H, consensusTopologyMatrix, graphLaplacian, leaderPinningMatrix,
      section6Adj, section6Pinning, Matrix.add_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.sum_univ_three]; norm_num)

/-- Fig. 8 contains a directed spanning tree rooted at leader `0`. -/
theorem section6_hasDirectedSpanningTree :
    HasDirectedSpanningTree section6Adj section6Pinning := by
  intro i
  fin_cases i
  · exact LeaderReachable.direct (by simp [section6Pinning])
  · exact LeaderReachable.edge (j := 0) (LeaderReachable.direct (by simp [section6Pinning]))
      (by simp [section6Adj])
  · exact LeaderReachable.direct (by simp [section6Pinning])

/-- Exact `2 × 2` Lyapunov certificate for `λ = 1`, `K = (1, 1)`, `α = 0.4`. -/
private lemma scalarBlock_cert_lam1_k11_a04 :
    ∃ Q : SymMatrix (Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (scalarBlockDecayMatrix 1 (gainRow 1 1) (4 / 10))
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix 1 (gainRow 1 1)) (4 / 10))
          (franklinPi_hasSquareIntegrable_scalarBlock 1 (gainRow 1 1) (4 / 10)) Q)).val.PosDef := by
  let Qm : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 2 / 5; 2 / 5, 67 / 100]
  have hQsym : Qm.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qm]
  have hQpos : Qm.PosDef := posDef_two_by_two hQsym (by norm_num [Qm]) (by norm_num [Qm])
  let Q : SymMatrix (Fin 2) := ⟨Qm, hQsym⟩
  refine ⟨Q, hQpos, scalarBlock_negLyap_posDef_of_rational 1 (gainRow 1 1) (4 / 10)
    (by norm_num) (by norm_num) Q hQpos ?_⟩
  have hQt : Qmᵀ = Qm := (isHermitian_iff_transpose_eq Qm).mp hQsym
  dsimp only [Q]
  rw [sum_fin3_moment_quad _ _ _ _ hQt, scalarBlock_G1_eq, scalarBlock_G2_eq]
  apply posDef_two_by_two (isHermitian_quad5 _ _ _ _ hQt)
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_04_0, franklinUpperMoment_04_1, franklinUpperMoment_04_2,
      franklinUpperMoment_04_3, franklinUpperMoment_04_4]
    norm_num
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_04_0, franklinUpperMoment_04_1, franklinUpperMoment_04_2,
      franklinUpperMoment_04_3, franklinUpperMoment_04_4]
    norm_num

/-- Exact `2 × 2` Lyapunov certificate for `λ = 2`, `K = (1, 1)`, `α = 0.4`. -/
private lemma scalarBlock_cert_lam2_k11_a04 :
    ∃ Q : SymMatrix (Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (scalarBlockDecayMatrix 2 (gainRow 1 1) (4 / 10))
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix 2 (gainRow 1 1)) (4 / 10))
          (franklinPi_hasSquareIntegrable_scalarBlock 2 (gainRow 1 1) (4 / 10)) Q)).val.PosDef := by
  let Qm : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1 / 2; 1 / 2, 2 / 5]
  have hQsym : Qm.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qm]
  have hQpos : Qm.PosDef := posDef_two_by_two hQsym (by norm_num [Qm]) (by norm_num [Qm])
  let Q : SymMatrix (Fin 2) := ⟨Qm, hQsym⟩
  refine ⟨Q, hQpos, scalarBlock_negLyap_posDef_of_rational 2 (gainRow 1 1) (4 / 10)
    (by norm_num) (by norm_num) Q hQpos ?_⟩
  have hQt : Qmᵀ = Qm := (isHermitian_iff_transpose_eq Qm).mp hQsym
  dsimp only [Q]
  rw [sum_fin3_moment_quad _ _ _ _ hQt, scalarBlock_G1_eq, scalarBlock_G2_eq]
  apply posDef_two_by_two (isHermitian_quad5 _ _ _ _ hQt)
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_04_0, franklinUpperMoment_04_1, franklinUpperMoment_04_2,
      franklinUpperMoment_04_3, franklinUpperMoment_04_4]
    norm_num
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_04_0, franklinUpperMoment_04_1, franklinUpperMoment_04_2,
      franklinUpperMoment_04_3, franklinUpperMoment_04_4]
    norm_num

/-- **Section 6 Main Certification (pp. 9089–9090, Fig. 9(a))**:
On the 3-follower experimental topology `section6H` with the eq. (4) intermittent distribution
(`h = 0.1`, `p = 5/6`, `g = Unif{0.2, …, 1.1}`), the gain `K = (1, 1)` achieves global
mean-square exponential consensus with decay rate greater than `α = 0.4`, and satisfies
Corollary 1's spectral radius condition (eq. (11)). -/
theorem section6_consensus_alpha_0_4 :
    IsMeanSquareExponentiallyStableWithRate franklinPiMeasure (fun ω n ↦ ω n)
        (consensusErrorMatrix section6H (gainRow 1 1)) (4 / 10) ∧
      (∃ hTbar : ∀ z ∈ spectrum ℂ
          ((1 + meanScaledMatrix franklinPiMeasure (fun ω n ↦ ω n)
            (consensusDecayMatrix section6H (gainRow 1 1) (4 / 10))).map Complex.ofReal),
          ‖z‖ < 1,
        spectralRadius ℂ (complexifySymOp
          ((neumannSymOp
              (steinStepOp (1 + meanScaledMatrix franklinPiMeasure (fun ω n ↦ ω n)
                (consensusDecayMatrix section6H (gainRow 1 1) (4 / 10))))
              (spectralRadius_steinStepOp_lt_one_of_spectrum _ hTbar)).comp
            (centeredNoiseSymOp franklinPiMeasure
              (consensusDecayMatrix section6H (gainRow 1 1) (4 / 10))
              isIIDGraininess_franklinPi
              (measurable_decayShiftedMatrix
                (measurable_consensusErrorMatrix section6H (gainRow 1 1)) (4 / 10))
              (franklinPi_hasSquareIntegrable_consensus section6H
                (gainRow 1 1) (4 / 10))))) < 1) := by
  apply consensus_decay_of_posDef_lyap franklinPiMeasure isIIDGraininess_franklinPi
    section6H (gainRow 1 1) (4 / 10)
    (franklinPi_hasSquareIntegrable_consensus section6H (gainRow 1 1) (4 / 10))
  apply exists_posDef_lyap_lowerTriangular_consensus franklinPiMeasure isIIDGraininess_franklinPi
    (gainRow 1 1) (4 / 10) section6H
  · intro i j hij
    rw [section6H_eq]
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · have h0 : (1 : ℝ) = section6H 0 0 := by rw [section6H_eq]; norm_num
      exact scalarBlock_cert_congr_lam h0 (gainRow 1 1) (4 / 10) scalarBlock_cert_lam1_k11_a04
    · have h1 : (1 : ℝ) = section6H 1 1 := by rw [section6H_eq]; norm_num
      exact scalarBlock_cert_congr_lam h1 (gainRow 1 1) (4 / 10) scalarBlock_cert_lam1_k11_a04
    · have h2 : (2 : ℝ) = section6H 2 2 := by rw [section6H_eq]; norm_num
      exact scalarBlock_cert_congr_lam h2 (gainRow 1 1) (4 / 10) scalarBlock_cert_lam2_k11_a04

/-- **Section 6 Deterministic Worst-Case Instability Contrast (Fig. 9(b), p. 9091)**:
At the maximum communication interruption step `μ_max = 1.1`, the constant-step closed-loop
transition matrix `F = I + 1.1 · 𝒜(1.1, (1, 1))` for `section6H` has a real eigenvalue
`λ < -7/5` (outside the open unit disk), proving that `K = (1, 1)` is NOT a stabilizing gain
in the deterministic worst-case framework [22]. -/
theorem section6_deterministic_maxStep_unstable :
    ∃ lam : ℝ, lam < -(7 / 5 : ℝ) ∧
      (lam : ℂ) ∈ spectrum ℂ
        (((1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) +
          (11 / 10 : ℝ) • consensusErrorMatrix section6H (gainRow 1 1) (11 / 10)).map
          Complex.ofReal) := by
  -- For `λ_H = 2`, the `(2, ·)` decoupled block of `F = I + 1.1 𝒜(1.1, (1,1))` is
  -- `F₂ = !![-21/100, -11/100; -22/10, -12/10]` with `charpoly(z) = z² + 141/100 z + 1/100`.
  -- Its root `lam = (-141 - √19481) / 200 < -7/5` is an eigenvalue of `F` with eigenvector
  -- supported on follower `2` (`(0, 0, y)` since column `2` of `section6H` is `(0, 0, 2)`!).
  let lam : ℝ := (-141 - Real.sqrt 19481) / 200
  have hsqrt : (139 : ℝ) < Real.sqrt 19481 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlam_lt : lam < -(7 / 5 : ℝ) := by dsimp [lam]; linarith
  have hquad : lam ^ 2 + (141 / 100 : ℝ) * lam + (1 / 100 : ℝ) = 0 := by
    dsimp [lam]
    have hsq : Real.sqrt 19481 ^ 2 = 19481 := Real.sq_sqrt (by norm_num)
    nlinarith
  refine ⟨lam, hlam_lt, ?_⟩
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  -- Explicit nonzero complex eigenvector supported on follower index `2` (row 3 of `section6H`):
  -- `y = (11/100, -(lam + 21/100))` satisfies `F₂ *ᵥ y = lam • y`.
  let v : Fin 3 × Fin 2 → ℂ := fun p ↦
    if p.1 = 2 then
      if p.2 = 0 then ((11 / 100 : ℝ) : ℂ) else ((-(lam + 21 / 100) : ℝ) : ℂ)
    else 0
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 := congrFun h (2, 0)
    simp [v] at h0
  have hC : (lam : ℂ) ^ 2 + (141 / 100 : ℂ) * (lam : ℂ) + (1 / 100 : ℂ) = 0 := by
    have h := congrArg Complex.ofReal hquad
    push_cast at h
    exact h
  refine ⟨v, hv_ne, ?_⟩
  ext ⟨i, a⟩
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, section6H_eq]
  fin_cases i <;> fin_cases a <;>
    (dsimp only
     simp [v, Fin.sum_univ_two, consensusErrorMatrix_apply, doubleIntAd, doubleIntBd, gainRow,
       Matrix.mul_apply, Matrix.one_apply])
  · ring
  · linear_combination -hC

end Section6Example

/-! ### Section 5: 9-Follower Simulation System (Fig. 2–3, pp. 9085–9088) -/

section Section5Example

/-- Adjacency matrix of Fig. 2 (p. 9086, 1-indexed agents `1..9` mapped to `Fin 9` indices `0..8`):
directed follower edges `1→2`, `2→3`, `3→1`, `5→4`, `1→4`, `4→6`, `6→9`, `2→7`, `2→8`
(`adj i j = 1` iff follower `i` receives from `j`, i.e., arrow `j → i`). -/
def section5Adj : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 = 1 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 1) ∨ (i.1 = 0 ∧ j.1 = 2) ∨
       (i.1 = 3 ∧ j.1 = 4) ∨ (i.1 = 3 ∧ j.1 = 0) ∨ (i.1 = 5 ∧ j.1 = 3) ∨
       (i.1 = 8 ∧ j.1 = 5) ∨ (i.1 = 6 ∧ j.1 = 1) ∨ (i.1 = 7 ∧ j.1 = 1)
    then 1 else 0

/-- Leader pinning vector of Fig. 2 (p. 9086): leader `0` connects to followers `1` and `5`
(`Fin 9` indices `0` and `4`). -/
def section5Pinning : Fin 9 → ℝ := fun i ↦ if i.1 = 0 ∨ i.1 = 4 then 1 else 0

/-- Topology matrix `H = L + M` for Section 5 (Fig. 2, p. 9086). -/
def section5H : Matrix (Fin 9) (Fin 9) ℝ :=
  consensusTopologyMatrix section5Adj section5Pinning

/-- Fig. 2 contains a directed spanning tree rooted at leader `0`. -/
theorem section5_hasDirectedSpanningTree :
    HasDirectedSpanningTree section5Adj section5Pinning := by
  have r0 : LeaderReachable section5Adj section5Pinning 0 :=
    LeaderReachable.direct (by simp [section5Pinning])
  have r4 : LeaderReachable section5Adj section5Pinning 4 :=
    LeaderReachable.direct (by simp [section5Pinning])
  have r1 : LeaderReachable section5Adj section5Pinning 1 :=
    LeaderReachable.edge r0 (by simp [section5Adj])
  have r2 : LeaderReachable section5Adj section5Pinning 2 :=
    LeaderReachable.edge r1 (by simp [section5Adj])
  have r3 : LeaderReachable section5Adj section5Pinning 3 :=
    LeaderReachable.edge r0 (by simp [section5Adj])
  have r5 : LeaderReachable section5Adj section5Pinning 5 :=
    LeaderReachable.edge r3 (by simp [section5Adj])
  have r6 : LeaderReachable section5Adj section5Pinning 6 :=
    LeaderReachable.edge r1 (by simp [section5Adj])
  have r7 : LeaderReachable section5Adj section5Pinning 7 :=
    LeaderReachable.edge r1 (by simp [section5Adj])
  have r8 : LeaderReachable section5Adj section5Pinning 8 :=
    LeaderReachable.edge r5 (by simp [section5Adj])
  intro i; fin_cases i <;> assumption

/-- The `3 × 3` directed 3-cycle block `H_cyc` on followers `{1, 2, 3}` in Fig. 2. -/
def section5HCyc : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2 : ℝ), 0, -1;
     -1, 1, 0;
     0, -1, 1]

/-- The `6 × 6` lower-triangular acyclic tail block on followers `(5, 4, 6, 9, 7, 8)` in Fig. 2. -/
def section5HTail : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(1 : ℝ), 0, 0, 0, 0, 0;
     -1, 2, 0, 0, 0, 0;
     0, -1, 1, 0, 0, 0;
     0, 0, -1, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

/-- Topological ordering equivalence `Fin 3 ⊕ Fin 6 ≃ Fin 9` placing the 3-cycle `{1, 2, 3}`
first (`0, 1, 2`) and the acyclic tail `(5, 4, 6, 9, 7, 8)` (`4, 3, 5, 8, 6, 7`) second. -/
def section5Order : Fin 3 ⊕ Fin 6 ≃ Fin 9 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inl 2 => 2
    | Sum.inr 0 => 4
    | Sum.inr 1 => 3
    | Sum.inr 2 => 5
    | Sum.inr 3 => 8
    | Sum.inr 4 => 6
    | Sum.inr 5 => 7
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inl 2
    | 3 => Sum.inr 1
    | 4 => Sum.inr 0
    | 5 => Sum.inr 2
    | 6 => Sum.inr 4
    | 7 => Sum.inr 5
    | 8 => Sum.inr 3
  left_inv s := by
    rcases s with (i | j)
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Under `section5Order`, `section5H` is block lower-triangular with upper-left `section5HCyc`
and lower-right `section5HTail`. -/
lemma section5H_block_decomp :
    (∀ i : Fin 3, ∀ j : Fin 3, section5H (section5Order (Sum.inl i)) (section5Order (Sum.inl j)) =
      section5HCyc i j) ∧
    (∀ i : Fin 3, ∀ j : Fin 6,
      section5H (section5Order (Sum.inl i)) (section5Order (Sum.inr j)) = 0) ∧
    (∀ i : Fin 6, ∀ j : Fin 6, section5H (section5Order (Sum.inr i)) (section5Order (Sum.inr j)) =
      section5HTail i j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [section5H, consensusTopologyMatrix, graphLaplacian, leaderPinningMatrix,
        section5Adj, section5Pinning, section5Order, section5HCyc, Matrix.add_apply,
        Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero]; norm_num)
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [section5H, consensusTopologyMatrix, graphLaplacian, leaderPinningMatrix,
        section5Adj, section5Order]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [section5H, consensusTopologyMatrix, graphLaplacian, leaderPinningMatrix,
        section5Adj, section5Pinning, section5Order, section5HTail, Matrix.add_apply,
        Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero]; norm_num)

/-- Helper: reindex `Fin 3 × Fin 2` to `Fin 6` for compact `6 × 6` matrix notation. -/
private def prod32Equiv : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv

private lemma prod32_symm_mk (k : ℕ) (hk : k < 6) :
    prod32Equiv.symm ⟨k, hk⟩ = (⟨k / 2, by omega⟩, ⟨k % 2, by omega⟩) := rfl

/-- Gluing lemma for `section5H`: given Lyapunov certificates for `section5HCyc` and the two
scalar eigenvalues `λ = 1, 2`, the full `18 × 18` Section 5 consensus system admits a strict
Lyapunov certificate! -/
private lemma section5_posDef_lyap_of_blocks
    (K : Matrix (Fin 1) (Fin 2) ℝ) (α : ℝ)
    (hcyc : ∃ Q : SymMatrix (Fin 3 × Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (consensusDecayMatrix section5HCyc K α)
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix (measurable_consensusErrorMatrix section5HCyc K) α)
          (franklinPi_hasSquareIntegrable_consensus section5HCyc K α) Q)).val.PosDef)
    (hlam1 : ∃ Q : SymMatrix (Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (scalarBlockDecayMatrix 1 K α)
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix 1 K) α)
          (franklinPi_hasSquareIntegrable_scalarBlock 1 K α) Q)).val.PosDef)
    (hlam2 : ∃ Q : SymMatrix (Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (scalarBlockDecayMatrix 2 K α)
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix 2 K) α)
          (franklinPi_hasSquareIntegrable_scalarBlock 2 K α) Q)).val.PosDef) :
    ∃ Q : SymMatrix (Fin 9 × Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (consensusDecayMatrix section5H K α)
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix (measurable_consensusErrorMatrix section5H K) α)
          (franklinPi_hasSquareIntegrable_consensus section5H K α) Q)).val.PosDef := by
  -- First certify the `6 × 6` lower-triangular tail `section5HTail` (diagonal `1, 2, 1, 1, 1, 1`).
  have htail : ∃ Q : SymMatrix (Fin 6 × Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (consensusDecayMatrix section5HTail K α)
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix (measurable_consensusErrorMatrix section5HTail K) α)
          (franklinPi_hasSquareIntegrable_consensus section5HTail K α) Q)).val.PosDef := by
    apply exists_posDef_lyap_lowerTriangular_consensus franklinPiMeasure isIIDGraininess_franklinPi
      K α section5HTail
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [section5HTail]
    · intro i
      fin_cases i
      · exact scalarBlock_cert_congr_lam (by norm_num [section5HTail]) K α hlam1
      · exact scalarBlock_cert_congr_lam (by norm_num [section5HTail]) K α hlam2
      · exact scalarBlock_cert_congr_lam (by norm_num [section5HTail]) K α hlam1
      · exact scalarBlock_cert_congr_lam (by norm_num [section5HTail]) K α hlam1
      · exact scalarBlock_cert_congr_lam (by norm_num [section5HTail]) K α hlam1
      · exact scalarBlock_cert_congr_lam (by norm_num [section5HTail]) K α hlam1
  -- Glue `section5HCyc` (upper-left `3 × 2`) and `section5HTail` (lower-right `6 × 2`).
  let e : (Fin 3 × Fin 2) ⊕ (Fin 6 × Fin 2) ≃ Fin 9 × Fin 2 :=
    { toFun := fun s ↦ match s with
        | Sum.inl p => (section5Order (Sum.inl p.1), p.2)
        | Sum.inr p => (section5Order (Sum.inr p.1), p.2)
      invFun := fun q ↦ match section5Order.symm q.1 with
        | Sum.inl i => Sum.inl (i, q.2)
        | Sum.inr i => Sum.inr (i, q.2)
      left_inv := fun s ↦ by rcases s with ⟨i, a⟩ | ⟨i, a⟩ <;> simp
      right_inv := fun ⟨i, a⟩ ↦ by
        cases h : section5Order.symm i with
        | inl j =>
          have hj : section5Order (Sum.inl j) = i := by rw [← h, Equiv.apply_symm_apply]
          simp [h, hj]
        | inr j =>
          have hj : section5Order (Sum.inr j) = i := by rw [← h, Equiv.apply_symm_apply]
          simp [h, hj] }
  let A₁₁ := consensusDecayMatrix section5HCyc K α
  let A₂₂ := consensusDecayMatrix section5HTail K α
  let A₂₁ : ℝ → Matrix (Fin 6 × Fin 2) (Fin 3 × Fin 2) ℝ :=
    fun r ↦ Matrix.of fun p q ↦
      consensusDecayMatrix section5H K α r (e (Sum.inr p)) (e (Sum.inl q))
  have hblk_eq : ∀ r : ℝ,
      consensusDecayMatrix section5H K α r =
        (Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r)).reindex e e := by
    intro r
    have ⟨h11, h12, h22⟩ := section5H_block_decomp
    ext p q
    obtain ⟨p', rfl⟩ := e.surjective p
    obtain ⟨q', rfl⟩ := e.surjective q
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
    rcases p' with ⟨i, a⟩ | ⟨i, a⟩ <;> rcases q' with ⟨j, b⟩ | ⟨j, b⟩
    · simp only [Matrix.fromBlocks_apply₁₁, A₁₁, consensusDecayMatrix, decayShiftedMatrix,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, consensusErrorMatrix_apply,
        Matrix.one_apply, e, Equiv.coe_fn_mk]
      have hinj : (section5Order (Sum.inl i) = section5Order (Sum.inl j)) ↔ i = j := by
        simp [section5Order.injective.eq_iff]
      have hinj2 : ((section5Order (Sum.inl i), a) = (section5Order (Sum.inl j), b)) ↔
          (i, a) = (j, b) := by simp [hinj]
      simp [hinj, hinj2, h11 i j]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, consensusDecayMatrix,
        decayShiftedMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        consensusErrorMatrix_apply, Matrix.one_apply, e, Equiv.coe_fn_mk]
      have hne : section5Order (Sum.inl i) ≠ section5Order (Sum.inr j) :=
        fun h ↦ by cases section5Order.injective h
      have hne2 : (section5Order (Sum.inl i), a) ≠ (section5Order (Sum.inr j), b) :=
        fun h ↦ hne (congrArg Prod.fst h)
      simp [hne, hne2, h12 i j]
    · simp [Matrix.fromBlocks_apply₂₁, A₂₁]
    · simp only [Matrix.fromBlocks_apply₂₂, A₂₂, consensusDecayMatrix, decayShiftedMatrix,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, consensusErrorMatrix_apply,
        Matrix.one_apply, e, Equiv.coe_fn_mk]
      have hinj : (section5Order (Sum.inr i) = section5Order (Sum.inr j)) ↔ i = j := by
        simp [section5Order.injective.eq_iff]
      have hinj2 : ((section5Order (Sum.inr i), a) = (section5Order (Sum.inr j), b)) ↔
          (i, a) = (j, b) := by simp [hinj]
      simp [hinj, hinj2, h22 i j]
  have hL2_blk : HasSquareIntegrableGraininessCoefficient franklinPiMeasure (fun ω ↦ ω 0)
      (fun r ↦ Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r)) := by
    intro s t
    have h := franklinPi_hasSquareIntegrable_consensus section5H K α (e s) (e t)
    have hpt : ∀ r : ℝ,
        (r • Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r)) s t =
          (r • consensusDecayMatrix section5H K α r) (e s) (e t) := fun r ↦ by
      rw [hblk_eq r]; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    simpa only [hpt] using h
  have hA₁₁_m := measurable_decayShiftedMatrix (measurable_consensusErrorMatrix section5HCyc K) α
  have hA₂₂_m := measurable_decayShiftedMatrix (measurable_consensusErrorMatrix section5HTail K) α
  have hA₂₁_m : ∀ p q, Measurable fun r ↦ A₂₁ r p q := fun p q ↦
    measurable_decayShiftedMatrix (measurable_consensusErrorMatrix section5H K) α
      (e (Sum.inr p)) (e (Sum.inl q))
  have hblk_cert := exists_posDef_lyap_fromBlocks_zero₁₂ franklinPiMeasure A₁₁ A₂₁ A₂₂
    isIIDGraininess_franklinPi hA₁₁_m hA₂₁_m hA₂₂_m hL2_blk hcyc htail
  let hA_blk : ∀ s t, Measurable fun r ↦ Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r) s t := by
    rintro (p | p) (q | q)
    · exact hA₁₁_m p q
    · exact measurable_const
    · exact hA₂₁_m p q
    · exact hA₂₂_m p q
  have hre := exists_posDef_lyap_of_reindex e franklinPiMeasure
    (fun r ↦ Matrix.fromBlocks (A₁₁ r) 0 (A₂₁ r) (A₂₂ r)) isIIDGraininess_franklinPi
    hA_blk hL2_blk hblk_cert
  obtain ⟨Q', hQ'pos, hS'pos⟩ := hre
  exact ⟨Q', hQ'pos, posDef_neg_lyapSymOp_congr hblk_eq isIIDGraininess_franklinPi hS'pos⟩

/-- Helper: lift `PosDef` on `Fin 6` across `prod32Equiv` to `Fin 3 × Fin 2`. -/
private lemma posDef_reindex_prod32 {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : M.PosDef) :
    (M.reindex prod32Equiv.symm prod32Equiv.symm).PosDef := by
  have hsym : (M.reindex prod32Equiv.symm prod32Equiv.symm).IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext p q
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.transpose_apply,
      Matrix.submatrix_apply]
    exact congrArg (fun A : Matrix (Fin 6) (Fin 6) ℝ ↦ A (prod32Equiv p) (prod32Equiv q))
      ((isHermitian_iff_transpose_eq M).mp hM.isHermitian)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  have hdot : dotProduct x ((M.reindex prod32Equiv.symm prod32Equiv.symm) *ᵥ x) =
      dotProduct (x ∘ prod32Equiv.symm) (M *ᵥ (x ∘ prod32Equiv.symm)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp prod32Equiv.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← Equiv.sum_comp prod32Equiv.symm]
    simp
  rw [hdot]
  have hne : x ∘ prod32Equiv.symm ≠ 0 := fun h ↦ hx (funext fun p ↦ by
    have := congrFun h (prod32Equiv p); simpa using this)
  simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hne

/-- `2 × 2` certificates for `λ = 1, 2` at `K = (1, 1)`, `α = 0.09`. -/
private lemma scalarBlock_cert_lam1_k11_a009 :
    ∃ Q : SymMatrix (Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (scalarBlockDecayMatrix 1 (gainRow 1 1) (9 / 100))
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix 1 (gainRow 1 1)) (9 / 100))
          (franklinPi_hasSquareIntegrable_scalarBlock 1 (gainRow 1 1)
            (9 / 100)) Q)).val.PosDef := by
  let Qm : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 2 / 5; 2 / 5, 67 / 100]
  have hQsym : Qm.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qm]
  have hQpos : Qm.PosDef := posDef_two_by_two hQsym (by norm_num [Qm]) (by norm_num [Qm])
  let Q : SymMatrix (Fin 2) := ⟨Qm, hQsym⟩
  refine ⟨Q, hQpos, scalarBlock_negLyap_posDef_of_rational 1 (gainRow 1 1) (9 / 100)
    (by norm_num) (by norm_num) Q hQpos ?_⟩
  have hQt : Qmᵀ = Qm := (isHermitian_iff_transpose_eq Qm).mp hQsym
  dsimp only [Q]
  rw [sum_fin3_moment_quad _ _ _ _ hQt, scalarBlock_G1_eq, scalarBlock_G2_eq]
  apply posDef_two_by_two (isHermitian_quad5 _ _ _ _ hQt)
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_009_0, franklinUpperMoment_009_1, franklinUpperMoment_009_2,
      franklinUpperMoment_009_3, franklinUpperMoment_009_4]
    norm_num
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_009_0, franklinUpperMoment_009_1, franklinUpperMoment_009_2,
      franklinUpperMoment_009_3, franklinUpperMoment_009_4]
    norm_num

private lemma scalarBlock_cert_lam2_k11_a009 :
    ∃ Q : SymMatrix (Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (scalarBlockDecayMatrix 2 (gainRow 1 1) (9 / 100))
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix 2 (gainRow 1 1)) (9 / 100))
          (franklinPi_hasSquareIntegrable_scalarBlock 2 (gainRow 1 1)
            (9 / 100)) Q)).val.PosDef := by
  let Qm : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1 / 2; 1 / 2, 2 / 5]
  have hQsym : Qm.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qm]
  have hQpos : Qm.PosDef := posDef_two_by_two hQsym (by norm_num [Qm]) (by norm_num [Qm])
  let Q : SymMatrix (Fin 2) := ⟨Qm, hQsym⟩
  refine ⟨Q, hQpos, scalarBlock_negLyap_posDef_of_rational 2 (gainRow 1 1) (9 / 100)
    (by norm_num) (by norm_num) Q hQpos ?_⟩
  have hQt : Qmᵀ = Qm := (isHermitian_iff_transpose_eq Qm).mp hQsym
  dsimp only [Q]
  rw [sum_fin3_moment_quad _ _ _ _ hQt, scalarBlock_G1_eq, scalarBlock_G2_eq]
  apply posDef_two_by_two (isHermitian_quad5 _ _ _ _ hQt)
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_009_0, franklinUpperMoment_009_1, franklinUpperMoment_009_2,
      franklinUpperMoment_009_3, franklinUpperMoment_009_4]
    norm_num
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_009_0, franklinUpperMoment_009_1, franklinUpperMoment_009_2,
      franklinUpperMoment_009_3, franklinUpperMoment_009_4]
    norm_num

-- Factored exact `6 × 6` rational certificate data for `section5HCyc` at `K = (1, 1)`, `α = 0.09`.
private noncomputable def cyc1Lq : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(1 : ℝ), 0, 0, 0, 0, 0;
     47 / 100, 1, 0, 0, 0, 0;
     111 / 100, -3 / 50, 1, 0, 0, 0;
     13 / 25, 167 / 100, 59 / 100, 1, 0, 0;
     61 / 100, -3 / 100, 16 / 25, -13 / 25, 1, 0;
     7 / 50, 5 / 4, 57 / 100, 2 / 5, 57 / 100, 1]

private noncomputable def cyc1Dq : Fin 6 → ℝ :=
  ![1, 233 / 100, 23 / 25, 27 / 100, 27 / 50, 9 / 100]

private noncomputable def cyc1Lm : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(1 : ℝ), 0, 0, 0, 0, 0;
     -7 / 25, 1, 0, 0, 0, 0;
     -6 / 25, -4 / 25, 1, 0, 0, 0;
     -6 / 25, 0, 9 / 50, 1, 0, 0;
     -7 / 50, -3 / 25, 0, 1 / 50, 1, 0;
     3 / 50, -1 / 50, 14 / 25, 6 / 25, 9 / 50, 1]

private noncomputable def cyc1Dm : Fin 6 → ℝ :=
  ![3 / 500, 3 / 500, 1 / 125, 13 / 1000, 1 / 125, 3 / 500]

private noncomputable def cyc1Q6 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(1 : ℝ), (47 / 100), (111 / 100), (13 / 25), (61 / 100), (7 / 50);
     (47 / 100), (25509 / 10000), (3819 / 10000), (8271 / 2000), (271 / 1250),
       (29783 / 10000);
     (111 / 100), (3819 / 10000), (270061 / 125000), (443267 / 500000), (635047 / 500000),
       (10101 / 20000);
     (13 / 25), (8271 / 2000), (443267 / 500000), (7358789 / 1000000), (407459 / 1000000),
       (5354071 / 1000000);
     (61 / 100), (271 / 1250), (635047 / 500000), (407459 / 1000000), (1364037 / 1000000),
       (585281 / 1000000);
     (7 / 50), (29783 / 10000), (10101 / 20000), (5354071 / 1000000), (585281 / 1000000),
       (4267779 / 1000000)]

private noncomputable def cyc1G1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(0 : ℝ), 1, 0, 0, 0, 0;
     -2, -2, 0, 0, 1, 1;
     0, 0, 0, 1, 0, 0;
     1, 1, -1, -1, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 1, 1, -1, -1]

private noncomputable def cyc1G2 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(-1 : ℝ), -1, 0, 0, (1 / 2), (1 / 2);
     0, 0, 0, 0, 0, 0;
     (1 / 2), (1 / 2), (-1 / 2), (-1 / 2), 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, (1 / 2), (1 / 2), (-1 / 2), (-1 / 2);
     0, 0, 0, 0, 0, 0]

private noncomputable def cyc1QG1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((-21 / 50) : ℝ), (29 / 50), (-19 / 50), (73 / 100), (33 / 100), (47 / 50);
     (-9663 / 10000), (-4963 / 10000), (-2893 / 2500), (-7753 / 10000), (-2137 / 5000),
       (-1053 / 5000);
     (61367 / 500000), (616367 / 500000), (-95371 / 250000), (444751 / 250000),
       (-2463 / 20000), (17921 / 15625);
     (-912211 / 1000000), (-392211 / 1000000), (-1002359 / 500000), (-139773 / 125000),
       (-1218571 / 1000000), (-101389 / 125000);
     (-26141 / 1000000), (583859 / 1000000), (88911 / 500000), (361979 / 250000),
       (-368481 / 1000000), (248889 / 250000);
     (-602529 / 1000000), (-462529 / 1000000), (-271573 / 250000), (-290621 / 500000),
       (-1289479 / 1000000), (-352099 / 500000)]

private noncomputable def cyc1QG2 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((-89 / 200) : ℝ), (-89 / 200), (-1 / 4), (-1 / 4), (39 / 200), (39 / 200);
     (-5581 / 20000), (-5581 / 20000), (-1651 / 20000), (-1651 / 20000), (633 / 5000),
       (633 / 5000);
     (-7439 / 250000), (-7439 / 250000), (-445197 / 1000000), (-445197 / 1000000),
       (-80047 / 1000000), (-80047 / 1000000);
     (-76733 / 1000000), (-76733 / 1000000), (-19163 / 80000), (-19163 / 80000),
       (112541 / 2000000), (112541 / 2000000);
     (25047 / 1000000), (25047 / 1000000), (93943 / 2000000), (93943 / 2000000),
       (-754037 / 2000000), (-754037 / 2000000);
     (4501 / 40000), (4501 / 40000), (80231 / 2000000), (80231 / 2000000),
       (-445281 / 2000000), (-445281 / 2000000)]

private noncomputable def cyc1C1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((-21 / 25) : ℝ), (-3863 / 10000), (-128633 / 500000), (-182211 / 1000000),
       (303859 / 1000000), (337471 / 1000000);
     (-3863 / 10000), (-4963 / 5000), (37767 / 500000), (-1167511 / 1000000),
       (156459 / 1000000), (-673129 / 1000000);
     (-128633 / 500000), (37767 / 500000), (-95371 / 125000), (-112857 / 500000),
       (3417 / 62500), (15163 / 250000);
     (-182211 / 1000000), (-1167511 / 1000000), (-112857 / 500000), (-139773 / 62500),
       (45869 / 200000), (-696177 / 500000);
     (303859 / 1000000), (156459 / 1000000), (3417 / 62500), (45869 / 200000),
       (-368481 / 500000), (-293923 / 1000000);
     (337471 / 1000000), (-673129 / 1000000), (15163 / 250000), (-696177 / 500000),
       (-293923 / 1000000), (-352099 / 250000)]

private noncomputable def cyc1C2 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((130389 / 1000000) : ℝ), (-123661 / 1000000), (14963 / 500000), (105683 / 1000000),
       (-35931 / 250000), (-82387 / 1000000);
     (-123661 / 1000000), (622289 / 1000000), (-5707 / 31250), (1003133 / 1000000),
       (29469 / 250000), (789213 / 1000000);
     (14963 / 500000), (-5707 / 31250), (438 / 15625), (-59117 / 400000), (-207967 / 2000000),
       (26793 / 400000);
     (105683 / 1000000), (1003133 / 1000000), (-59117 / 400000), (1836871 / 1000000),
       (-1419 / 15625), (337561 / 250000);
     (-35931 / 250000), (29469 / 250000), (-207967 / 2000000), (-1419 / 15625),
       (54021 / 500000), (-106061 / 1000000);
     (-82387 / 1000000), (789213 / 1000000), (26793 / 400000), (337561 / 250000),
       (-106061 / 1000000), (1043873 / 1000000)]

private noncomputable def cyc1C3 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((481367 / 500000) : ℝ), (258867 / 500000), (229641 / 2000000), (170129 / 2000000),
       (-1177009 / 2000000), (-225383 / 400000);
     (258867 / 500000), (36367 / 500000), (-270359 / 2000000), (-329871 / 2000000),
       (-787009 / 2000000), (-147383 / 400000);
     (229641 / 2000000), (-270359 / 2000000), (279653 / 500000), (114109 / 1000000),
       (-803153 / 2000000), (-70921 / 200000);
     (170129 / 2000000), (-329871 / 2000000), (114109 / 1000000), (-20693 / 62500),
       (-963247 / 2000000), (-108663 / 250000);
     (-1177009 / 2000000), (-787009 / 2000000), (-803153 / 2000000), (-963247 / 2000000),
       (698481 / 1000000), (25717 / 80000);
     (-225383 / 400000), (-147383 / 400000), (-70921 / 200000), (-108663 / 250000),
       (25717 / 80000), (-13889 / 250000)]

private noncomputable def cyc1C4 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((215061 / 500000) : ℝ), (215061 / 500000), (54803 / 2000000), (54803 / 2000000),
       (-470047 / 2000000), (-470047 / 2000000);
     (215061 / 500000), (215061 / 500000), (54803 / 2000000), (54803 / 2000000),
       (-470047 / 2000000), (-470047 / 2000000);
     (54803 / 2000000), (54803 / 2000000), (984337 / 4000000), (984337 / 4000000),
       (-593943 / 4000000), (-593943 / 4000000);
     (54803 / 2000000), (54803 / 2000000), (984337 / 4000000), (984337 / 4000000),
       (-593943 / 4000000), (-593943 / 4000000);
     (-470047 / 2000000), (-470047 / 2000000), (-593943 / 4000000), (-593943 / 4000000),
       (1144037 / 4000000), (1144037 / 4000000);
     (-470047 / 2000000), (-470047 / 2000000), (-593943 / 4000000), (-593943 / 4000000),
       (1144037 / 4000000), (1144037 / 4000000)]

private noncomputable def cyc1Lmd : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((3 / 500) : ℝ), (-21 / 12500), (-9 / 6250), (-9 / 6250), (-21 / 25000), (9 / 25000);
     (-21 / 12500), (1011 / 156250), (-87 / 156250), (63 / 156250), (-303 / 625000),
       (-69 / 312500);
     (-9 / 6250), (-87 / 156250), (664 / 78125), (279 / 156250), (99 / 312500),
       (1379 / 312500);
     (-9 / 6250), (63 / 156250), (279 / 156250), (8503 / 625000), (577 / 1250000),
       (12 / 3125);
     (-21 / 25000), (-303 / 625000), (99 / 312500), (577 / 1250000), (20523 / 2500000),
       (1833 / 1250000);
     (9 / 25000), (-69 / 312500), (1379 / 312500), (12 / 3125), (1833 / 1250000),
       (5963 / 625000)]

private lemma cyc1_Q6_eq : cyc1Lq * Matrix.diagonal cyc1Dq * cyc1Lqᵀ = cyc1Q6 := by
  ext i j
  rw [ldlt_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [cyc1Lq, cyc1Dq, cyc1Q6, Fin.sum_univ_six]; norm_num)

private lemma cyc1_G1_eq :
    (kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
      kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 1)).reindex prod32Equiv prod32Equiv =
      cyc1G1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, prod32_symm_mk, Matrix.sub_apply,
      kron_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_one, section5HCyc, doubleIntAd,
      gainRow, cyc1G1]; norm_num)

private lemma cyc1_G2_eq :
    (-(kron section5HCyc (!![(1 / 2 : ℝ); 0] * gainRow 1 1))).reindex prod32Equiv prod32Equiv =
      cyc1G2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, prod32_symm_mk, Matrix.neg_apply,
      kron_apply, Matrix.mul_apply, Fin.sum_univ_one, section5HCyc, gainRow, cyc1G2]; norm_num)

private lemma cyc1_QG1_eq : cyc1Q6 * cyc1G1 = cyc1QG1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_six, cyc1Q6, cyc1G1, cyc1QG1]; norm_num)

private lemma cyc1_QG2_eq : cyc1Q6 * cyc1G2 = cyc1QG2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_six, cyc1Q6, cyc1G2, cyc1QG2]; norm_num)

private lemma cyc1_C1_eq : cyc1QG1 + cyc1QG1ᵀ = cyc1C1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.transpose_apply, cyc1QG1, cyc1C1]; norm_num)

private lemma cyc1_C2_eq : cyc1QG2 + cyc1QG2ᵀ + cyc1G1ᵀ * cyc1QG1 = cyc1C2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
      cyc1QG2, cyc1G1, cyc1QG1, cyc1C2]; norm_num)

private lemma cyc1_C3_eq : cyc1G1ᵀ * cyc1QG2 + (cyc1G1ᵀ * cyc1QG2)ᵀ = cyc1C3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
      cyc1G1, cyc1QG2, cyc1C3]; norm_num)

private lemma cyc1_C4_eq : cyc1G2ᵀ * cyc1QG2 = cyc1C4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
      cyc1G2, cyc1QG2, cyc1C4]; norm_num)

private lemma cyc1_Lmd_eq : cyc1Lm * Matrix.diagonal cyc1Dm * cyc1Lmᵀ = cyc1Lmd := by
  ext i j
  rw [ldlt_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [cyc1Lm, cyc1Dm, cyc1Lmd, Fin.sum_univ_six]; norm_num)

private lemma cyc1_diagDom (i : Fin 6) :
    let R := cyc1Q6 - (franklinUpperMoment (9 / 100) 0 • cyc1Q6 +
      franklinUpperMoment (9 / 100) 1 • cyc1C1 + franklinUpperMoment (9 / 100) 2 • cyc1C2 +
      franklinUpperMoment (9 / 100) 3 • cyc1C3 + franklinUpperMoment (9 / 100) 4 • cyc1C4) -
      cyc1Lmd
    (∑ j ∈ Finset.univ.erase i, |R i j|) < R i i := by
  dsimp only
  rw [franklinUpperMoment_009_0, franklinUpperMoment_009_1, franklinUpperMoment_009_2,
    franklinUpperMoment_009_3, franklinUpperMoment_009_4]
  fin_cases i <;>
    (rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
     simp only [Fin.sum_univ_six, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
       smul_eq_mul, cyc1Q6, cyc1C1, cyc1C2, cyc1C3, cyc1C4, cyc1Lmd]
     norm_num)

/-- Exact `6 × 6` `LDLᵀ + diagonal-dominance` certificate for `section5HCyc` at
`K = (1, 1)`, `α = 0.09`. -/
private lemma section5HCyc_cert_k11_a009 :
    ∃ Q : SymMatrix (Fin 3 × Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (consensusDecayMatrix section5HCyc (gainRow 1 1) (9 / 100))
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix
            (measurable_consensusErrorMatrix section5HCyc (gainRow 1 1)) (9 / 100))
          (franklinPi_hasSquareIntegrable_consensus section5HCyc (gainRow 1 1)
            (9 / 100)) Q)).val.PosDef := by
  have hQ6pos : cyc1Q6.PosDef := by
    rw [← cyc1_Q6_eq]
    exact posDef_ldlt_unitLowerTri cyc1Lq
      (fun i ↦ by fin_cases i <;> norm_num [cyc1Lq])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [cyc1Lq])
      cyc1Dq (fun i ↦ by fin_cases i <;> norm_num [cyc1Dq])
  let Qm : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
    cyc1Q6.reindex prod32Equiv.symm prod32Equiv.symm
  have hQpos : Qm.PosDef := posDef_reindex_prod32 hQ6pos
  let Q : SymMatrix (Fin 3 × Fin 2) := ⟨Qm, hQpos.isHermitian⟩
  refine ⟨Q, hQpos, consensusBlock_negLyap_posDef_of_rational section5HCyc (gainRow 1 1) (9 / 100)
    (by norm_num) (by norm_num) Q hQpos ?_⟩
  dsimp only
  have hQsym : Q.valᵀ = Q.val := (isHermitian_iff_transpose_eq Q.val).mp Q.isHermitian
  rw [sum_fin3_moment_quad _ _ _ _ hQsym]
  set Mrat := Q.val - (franklinUpperMoment (9 / 100) 0 • Q.val +
    franklinUpperMoment (9 / 100) 1 • (Q.val * (kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
      kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 1)) +
      (Q.val * (kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
        kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 1)))ᵀ) +
    franklinUpperMoment (9 / 100) 2 • (Q.val * (-(kron section5HCyc
      (!![(1 / 2 : ℝ); 0] * gainRow 1 1))) +
      (Q.val * (-(kron section5HCyc (!![(1 / 2 : ℝ); 0] * gainRow 1 1))))ᵀ +
      (kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
        kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 1))ᵀ *
      (Q.val * (kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
        kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 1)))) +
    franklinUpperMoment (9 / 100) 3 • ((kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
        kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 1))ᵀ *
      (Q.val * (-(kron section5HCyc (!![(1 / 2 : ℝ); 0] * gainRow 1 1)))) +
      ((kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
        kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 1))ᵀ *
      (Q.val * (-(kron section5HCyc (!![(1 / 2 : ℝ); 0] * gainRow 1 1)))))ᵀ) +
    franklinUpperMoment (9 / 100) 4 • ((-(kron section5HCyc
      (!![(1 / 2 : ℝ); 0] * gainRow 1 1)))ᵀ *
      (Q.val * (-(kron section5HCyc (!![(1 / 2 : ℝ); 0] * gainRow 1 1))))))
  suffices hM6 : (Mrat.reindex prod32Equiv prod32Equiv).PosDef by
    have hre := posDef_reindex_prod32 hM6
    have heq : (Mrat.reindex prod32Equiv prod32Equiv).reindex prod32Equiv.symm prod32Equiv.symm =
        Mrat := by
      ext p q; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rwa [heq] at hre
  have hQ6re : Q.val.reindex prod32Equiv prod32Equiv = cyc1Q6 := by
    ext i j; simp [Q, Qm, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hM6_eq : Mrat.reindex prod32Equiv prod32Equiv =
      cyc1Q6 - (franklinUpperMoment (9 / 100) 0 • cyc1Q6 +
        franklinUpperMoment (9 / 100) 1 • cyc1C1 + franklinUpperMoment (9 / 100) 2 • cyc1C2 +
        franklinUpperMoment (9 / 100) 3 • cyc1C3 + franklinUpperMoment (9 / 100) 4 • cyc1C4) := by
    dsimp only [Mrat]
    rw [reindex_sub_quad5 prod32Equiv]
    dsimp only
    rw [hQ6re, cyc1_G1_eq, cyc1_G2_eq, cyc1_QG1_eq, cyc1_QG2_eq, cyc1_C1_eq, cyc1_C2_eq,
      cyc1_C3_eq, cyc1_C4_eq]
  have hM6_sym : (Mrat.reindex prod32Equiv prod32Equiv).IsHermitian := by
    dsimp only [Mrat]
    rw [reindex_sub_quad5 prod32Equiv]
    dsimp only
    rw [hQ6re]
    exact isHermitian_quad5 _ _ _ _ ((isHermitian_iff_transpose_eq cyc1Q6).mp hQ6pos.isHermitian)
  apply posDef_of_ldlt_add_diagDominant hM6_sym cyc1Lm cyc1Dm
    (fun i ↦ by fin_cases i <;> norm_num [cyc1Dm])
  intro i
  rw [hM6_eq, cyc1_Lmd_eq]
  exact cyc1_diagDom i

/-- **Section 5 Positive Certification (`K = (1, 1)`, `α = 0.09`)**:
On the 9-follower directed graph of Fig. 2 with the eq. (4) intermittent distribution, the gain
`K = (1, 1)` achieves global mean-square exponential consensus with decay rate greater than
`α = 0.09` (and satisfies Corollary 1 eq. (11)). -/
theorem section5_consensus_k11_alpha_0_09 :
    IsMeanSquareExponentiallyStableWithRate franklinPiMeasure (fun ω n ↦ ω n)
        (consensusErrorMatrix section5H (gainRow 1 1)) (9 / 100) ∧
      (∃ hTbar : ∀ z ∈ spectrum ℂ
          ((1 + meanScaledMatrix franklinPiMeasure (fun ω n ↦ ω n)
            (consensusDecayMatrix section5H (gainRow 1 1) (9 / 100))).map Complex.ofReal),
          ‖z‖ < 1,
        spectralRadius ℂ (complexifySymOp
          ((neumannSymOp
              (steinStepOp (1 + meanScaledMatrix franklinPiMeasure (fun ω n ↦ ω n)
                (consensusDecayMatrix section5H (gainRow 1 1) (9 / 100))))
              (spectralRadius_steinStepOp_lt_one_of_spectrum _ hTbar)).comp
            (centeredNoiseSymOp franklinPiMeasure
              (consensusDecayMatrix section5H (gainRow 1 1) (9 / 100))
              isIIDGraininess_franklinPi
              (measurable_decayShiftedMatrix
                (measurable_consensusErrorMatrix section5H (gainRow 1 1)) (9 / 100))
              (franklinPi_hasSquareIntegrable_consensus section5H (gainRow 1 1)
                (9 / 100))))) < 1) :=
  consensus_decay_of_posDef_lyap franklinPiMeasure isIIDGraininess_franklinPi
    section5H (gainRow 1 1) (9 / 100)
    (franklinPi_hasSquareIntegrable_consensus section5H (gainRow 1 1) (9 / 100))
    (section5_posDef_lyap_of_blocks (gainRow 1 1) (9 / 100)
      section5HCyc_cert_k11_a009 scalarBlock_cert_lam1_k11_a009 scalarBlock_cert_lam2_k11_a009)

/-- **Section 5 Precision Refutation (`K = (1, 1)` does NOT achieve `α = 0.10`)**:
For the exact 9-follower graph of Fig. 2 and eq. (4) distribution, the 3-cycle `{1, 2, 3}` has
a real eigenvalue `λ₀ ∈ (0.24512, 0.24513)` (root of `λ³ - 4 λ² + 5 λ - 1 = 0`) whose `2 × 2`
moment operator at `K = (1, 1)` and `α = 0.10` has Perron eigenvalue `≈ 1.00187 > 1`.
Consequently, `K = (1, 1)` does NOT achieve mean-square exponential consensus with decay rate
greater than `α = 0.10` (matching Fig. 3, where `(1, 1)` lies just outside the `α = 0.1`
contour; the exact threshold is `α* ≈ 0.0952`). -/
theorem section5_consensus_k11_alpha_0_10_false :
    ¬ IsMeanSquareExponentiallyStableWithRate franklinPiMeasure (fun ω n ↦ ω n)
        (consensusErrorMatrix section5H (gainRow 1 1)) (1 / 10) := by
  -- Step 1: Locate the real root `λ₀ ∈ (24512/100000, 24513/100000)` of `p(λ) = λ³ - 4λ² + 5λ - 1`.
  let p : ℝ → ℝ := fun x ↦ x ^ 3 - 4 * x ^ 2 + 5 * x - 1
  have hp_cont : ContinuousOn p (Set.Icc (24512 / 100000 : ℝ) (24513 / 100000)) :=
    (by fun_prop : Continuous p).continuousOn
  have hp_lo : p (24512 / 100000) < 0 := by norm_num [p]
  have hp_hi : 0 < p (24513 / 100000) := by norm_num [p]
  obtain ⟨lam, hlam_mem, hlam_root⟩ :=
    intermediate_value_Icc (by norm_num : (24512 / 100000 : ℝ) ≤ 24513 / 100000)
      hp_cont ⟨hp_lo.le, hp_hi.le⟩
  have hlam_poly : lam ^ 3 - 4 * lam ^ 2 + 5 * lam - 1 = 0 := hlam_root
  -- Step 2: Explicit polynomial eigenvector `v ∈ ℝ⁹` with `section5H *ᵥ v = lam • v`, `v 2 = 1`.
  let d : ℝ := 1 - lam
  let v : Fin 9 → ℝ := ![d ^ 2, d, 1, d ^ 4, 0, d ^ 3, 1, 1, d ^ 2]
  have hv_ne : v ≠ 0 := by
    intro h; have := congrFun h 2; norm_num [v] at this
  have hv_eig : section5H *ᵥ v = lam • v := by
    ext i
    fin_cases i <;>
      (simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, section5H,
        consensusTopologyMatrix, graphLaplacian, leaderPinningMatrix, section5Adj,
        Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply,
        section5Pinning, v, Fin.sum_univ_succ, Fin.sum_univ_zero]
       norm_num)
    · dsimp only [d]; linear_combination -hlam_poly
    · dsimp only [d]; ring
    · dsimp only [d]; ring
    · dsimp only [d]; linear_combination -(1 - lam) ^ 2 * hlam_poly
    · dsimp only [d]; ring
    · dsimp only [d]; ring
    · dsimp only [d]; ring
    · dsimp only [d]; ring
  -- Step 3: Apply `not_mses_with_rate_of_real_eigenvector_nondecay` with the primal Perron witness
  -- `Pm = !![1, 381/1000; 381/1000, 1879/500]`.
  let Pm : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 381 / 1000; 381 / 1000, 1879 / 500]
  have hPsym : Pm.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pm]
  have hPpos : Pm.PosDef := posDef_two_by_two hPsym (by norm_num [Pm]) (by norm_num [Pm])
  let Pmat : SymMatrix (Fin 2) := ⟨Pm, hPsym⟩
  refine not_mses_with_rate_of_real_eigenvector_nondecay franklinPiMeasure
    isIIDGraininess_franklinPi section5H (gainRow 1 1) (1 / 10) lam v hv_ne hv_eig
    (franklinPi_hasSquareIntegrable_scalarBlock lam (gainRow 1 1) (1 / 10)) Pmat hPpos ?_
  -- Show `lyapSymOp ... Pmat` is positive semidefinite (in fact positive definite) using
  -- `expTaylorLo4(0.2 μ_k) ≤ exp(0.2 μ_k)` and `lam ∈ [24512/10^5, 24513/10^5]`.
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(lyapSymOp _ _ _ _ _ Pmat).isHermitian, fun x ↦ ?_⟩
  simp only [star_trivial]
  have hquad := neg_lyapSymOp_quadForm_eq franklinPiMeasure
    (scalarBlockDecayMatrix lam (gainRow 1 1) (1 / 10)) isIIDGraininess_franklinPi
    (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix lam (gainRow 1 1)) (1 / 10))
    (franklinPi_hasSquareIntegrable_scalarBlock lam (gainRow 1 1) (1 / 10)) Pmat x
  have hneg : dotProduct x ((lyapSymOp franklinPiMeasure
      (scalarBlockDecayMatrix lam (gainRow 1 1) (1 / 10)) isIIDGraininess_franklinPi
      (measurable_decayShiftedMatrix (measurable_scalarBlockMatrix lam (gainRow 1 1)) (1 / 10))
      (franklinPi_hasSquareIntegrable_scalarBlock lam (gainRow 1 1) (1 / 10)) Pmat).val *ᵥ x) =
      (∫ ω, dotProduct ((1 + ω 0 • scalarBlockDecayMatrix lam (gainRow 1 1) (1 / 10) (ω 0)) *ᵥ x)
        (Pm *ᵥ ((1 + ω 0 • scalarBlockDecayMatrix lam (gainRow 1 1) (1 / 10) (ω 0)) *ᵥ x))
        ∂franklinPiMeasure) - dotProduct x (Pm *ᵥ x) := by
    simp only [SymMatrix.neg_val, Matrix.neg_mulVec, dotProduct_neg] at hquad
    linarith
  rw [hneg]
  let φ : ℝ → ℝ := fun μ ↦
    dotProduct ((1 + μ • scalarBlockDecayMatrix lam (gainRow 1 1) (1 / 10) μ) *ᵥ x)
      (Pm *ᵥ ((1 + μ • scalarBlockDecayMatrix lam (gainRow 1 1) (1 / 10) μ) *ᵥ x))
  have hint_eq :
      (∫ ω, φ (ω 0) ∂franklinPiMeasure) = ∑ k : Fin 11, franklinWeight k * φ (franklinStep k) := by
    have h1 := integral_eval_zero_infinitePi franklinMeasure (g := φ)
      (integrable_franklinMeasure φ).aestronglyMeasurable
    change ∫ ω, φ (ω 0) ∂(Measure.infinitePi (fun _ : ℕ ↦ franklinMeasure)) = _
    rw [h1, integral_franklinMeasure_eq_sum]
  rw [hint_eq]
  -- Lower bound each term by `franklinWeight k * expTaylorLo4(0.2 * μ_k) * (G_k x)ᵀ Pm (G_k x)`.
  let G : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![
    (1 : Matrix (Fin 2) (Fin 2) ℝ),
    doubleIntAd - lam • (!![(0 : ℝ); 1] * gainRow 1 1),
    -(lam • (!![(1 / 2 : ℝ); 0] * gainRow 1 1))]
  have hG_eq : ∀ μ : ℝ,
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + μ • scalarBlockMatrix lam (gainRow 1 1) μ =
        G 0 + μ • G 1 + (μ ^ 2) • G 2 := fun μ ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [G, scalarBlockMatrix, doubleIntAd, doubleIntBd, gainRow, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply,
        Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.mk_zero, Fin.mk_one, Fin.isValue,
        ↓reduceIte, zero_ne_one, one_ne_zero]; ring)
  have hterm_ge : ∀ k : Fin 11,
      franklinWeight k * expTaylorLo4 (2 * (1 / 10 : ℝ) * franklinStep k) *
          dotProduct (((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x))
            (Pm *ᵥ ((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x)) ≤
        franklinWeight k * φ (franklinStep k) := by
    intro k
    set μ := franklinStep k
    have hμb := franklinStep_bounds k
    have hφ_eq : φ μ = Real.exp (2 * (1 / 10 : ℝ) * μ) *
        dotProduct ((G 0 + μ • G 1 + μ ^ 2 • G 2) *ᵥ x)
          (Pm *ᵥ ((G 0 + μ • G 1 + μ ^ 2 • G 2) *ᵥ x)) := by
      dsimp only [φ]
      rw [scalarBlockDecayMatrix, one_add_smul_decayShiftedMatrix, hG_eq μ, Matrix.smul_mulVec,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hφ_eq, mul_assoc (franklinWeight k)]
    refine mul_le_mul_of_nonneg_left ?_ (franklinWeight_nonneg k)
    refine mul_le_mul_of_nonneg_right (expTaylorLo4_le_exp (by nlinarith)) ?_
    simpa only [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPpos.posSemidef).2 _
  have hsum_ge :
      dotProduct x ((∑ a : Fin 3, ∑ b : Fin 3,
          franklinLowerMoment (1 / 10) (a.1 + b.1) • ((G a)ᵀ * Pm * G b)) *ᵥ x) ≤
        ∑ k : Fin 11, franklinWeight k * φ (franklinStep k) := by
    refine le_trans ?_ (Finset.sum_le_sum fun k _ ↦ hterm_ge k)
    apply le_of_eq
    have hexp_k : ∀ k : Fin 11,
        dotProduct ((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x)
          (Pm *ᵥ ((G 0 + franklinStep k • G 1 + franklinStep k ^ 2 • G 2) *ᵥ x)) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          franklinStep k ^ (a.1 + b.1) * dotProduct x (((G a)ᵀ * Pm * G b) *ᵥ x) := by
      intro k
      set μ := franklinStep k
      have hvec : (G 0 + μ • G 1 + μ ^ 2 • G 2) *ᵥ x =
          ∑ a : Fin 3, (μ ^ a.1) • (G a *ᵥ x) := by
        simp [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [hvec, Matrix.mulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, pow_add]
      have hdot : dotProduct (G a *ᵥ x) (Pm *ᵥ (G b *ᵥ x)) =
          dotProduct x (((G a)ᵀ * Pm * G b) *ᵥ x) := by
        symm
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [hdot]; ring
    symm
    simp_rw [hexp_k, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 11)))]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [franklinLowerMoment, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  -- Prove the `2 × 2` lower-bound quadratic form is `≥ 0` for `lam ∈ [24512/10^5, 24513/10^5]`.
  let S2 : Matrix (Fin 2) (Fin 2) ℝ :=
    (∑ a : Fin 3, ∑ b : Fin 3, franklinLowerMoment (1 / 10) (a.1 + b.1) • ((G a)ᵀ * Pm * G b)) - Pm
  have hPt : Pmᵀ = Pm := (isHermitian_iff_transpose_eq Pm).mp hPsym
  have hS2_eq : S2 =
      (franklinLowerMoment (1 / 10) 0 • Pm +
        franklinLowerMoment (1 / 10) 1 •
          (Pm * !![(0 : ℝ), 1; -(lam * 1), -(lam * 1)] +
            (Pm * !![(0 : ℝ), 1; -(lam * 1), -(lam * 1)])ᵀ) +
        franklinLowerMoment (1 / 10) 2 •
          (Pm * !![-(lam * 1 / 2), -(lam * 1 / 2); 0, 0] +
            (Pm * !![-(lam * 1 / 2), -(lam * 1 / 2); 0, 0])ᵀ +
            !![(0 : ℝ), 1; -(lam * 1), -(lam * 1)]ᵀ *
              (Pm * !![(0 : ℝ), 1; -(lam * 1), -(lam * 1)])) +
        franklinLowerMoment (1 / 10) 3 •
          (!![(0 : ℝ), 1; -(lam * 1), -(lam * 1)]ᵀ *
              (Pm * !![-(lam * 1 / 2), -(lam * 1 / 2); 0, 0]) +
            (!![(0 : ℝ), 1; -(lam * 1), -(lam * 1)]ᵀ *
              (Pm * !![-(lam * 1 / 2), -(lam * 1 / 2); 0, 0]))ᵀ) +
        franklinLowerMoment (1 / 10) 4 •
          (!![-(lam * 1 / 2), -(lam * 1 / 2); 0, 0]ᵀ *
            (Pm * !![-(lam * 1 / 2), -(lam * 1 / 2); 0, 0]))) - Pm := by
    dsimp only [S2, G]
    rw [sum_fin3_moment_quad _ _ _ _ hPt, scalarBlock_G1_eq, scalarBlock_G2_eq]
  have hS2_sym : S2.IsHermitian := by
    rw [isHermitian_iff_transpose_eq, hS2_eq]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPt, Matrix.mul_assoc, smul_add]
    abel
  have hS2_pos : S2.PosDef := by
    have h00 : S2 0 0 =
        (franklinLowerMoment (1 / 10) 0 - 1) -
          (2 * (381 / 1000) * franklinLowerMoment (1 / 10) 1 + franklinLowerMoment (1 / 10) 2) *
            lam +
          ((1879 / 500) * franklinLowerMoment (1 / 10) 2 +
            (381 / 1000) * franklinLowerMoment (1 / 10) 3 +
            (1 / 4) * franklinLowerMoment (1 / 10) 4) * lam ^ 2 := by
      rw [hS2_eq]
      simp only [Pm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have h01 : S2 0 1 =
        (381 / 1000) * (franklinLowerMoment (1 / 10) 0 - 1) + franklinLowerMoment (1 / 10) 1 -
          ((4139 / 1000) * franklinLowerMoment (1 / 10) 1 +
            (2143 / 2000) * franklinLowerMoment (1 / 10) 2 +
            (1 / 2) * franklinLowerMoment (1 / 10) 3) * lam +
          ((1879 / 500) * franklinLowerMoment (1 / 10) 2 +
            (381 / 1000) * franklinLowerMoment (1 / 10) 3 +
            (1 / 4) * franklinLowerMoment (1 / 10) 4) * lam ^ 2 := by
      rw [hS2_eq]
      simp only [Pm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have h11 : S2 1 1 =
        (1879 / 500) * (franklinLowerMoment (1 / 10) 0 - 1) +
          2 * (381 / 1000) * franklinLowerMoment (1 / 10) 1 + franklinLowerMoment (1 / 10) 2 -
          (2 * (1879 / 500) * franklinLowerMoment (1 / 10) 1 +
            3 * (381 / 1000) * franklinLowerMoment (1 / 10) 2 +
            franklinLowerMoment (1 / 10) 3) * lam +
          ((1879 / 500) * franklinLowerMoment (1 / 10) 2 +
            (381 / 1000) * franklinLowerMoment (1 / 10) 3 +
            (1 / 4) * franklinLowerMoment (1 / 10) 4) * lam ^ 2 := by
      rw [hS2_eq]
      simp only [Pm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    apply posDef_two_by_two hS2_sym
    · rw [h00, franklinLowerMoment_010_0, franklinLowerMoment_010_1, franklinLowerMoment_010_2,
        franklinLowerMoment_010_3, franklinLowerMoment_010_4]
      nlinarith only [hlam_mem.1, hlam_mem.2]
    · have h1 : (18 / 10000 : ℝ) < S2 0 0 := by
        rw [h00, franklinLowerMoment_010_0, franklinLowerMoment_010_1, franklinLowerMoment_010_2,
          franklinLowerMoment_010_3, franklinLowerMoment_010_4]
        nlinarith only [hlam_mem.1, hlam_mem.2]
      have h2 : (66 / 10000 : ℝ) < S2 1 1 := by
        rw [h11, franklinLowerMoment_010_0, franklinLowerMoment_010_1, franklinLowerMoment_010_2,
          franklinLowerMoment_010_3, franklinLowerMoment_010_4]
        nlinarith only [hlam_mem.1, hlam_mem.2]
      have h3 : |S2 0 1| < (10 / 10000 : ℝ) := by
        rw [abs_lt, h01, franklinLowerMoment_010_0, franklinLowerMoment_010_1,
          franklinLowerMoment_010_2, franklinLowerMoment_010_3, franklinLowerMoment_010_4]
        constructor <;> nlinarith only [hlam_mem.1, hlam_mem.2]
      have h3sq : S2 0 1 ^ 2 < (10 / 10000 : ℝ) ^ 2 := by
        nlinarith only [abs_lt.mp h3]
      nlinarith only [h1, h2, h3sq]
  have hS2_nn : 0 ≤ dotProduct x (S2 *ᵥ x) := by
    simpa only [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS2_pos.posSemidef).2 x
  rw [Matrix.sub_mulVec, dotProduct_sub] at hS2_nn
  linarith

/-- `2 × 2` certificates for `λ = 1, 2` at `K = (1, 1.1)`, `α = 0.10`. -/
private lemma scalarBlock_cert_lam1_k1_11_a010 :
    ∃ Q : SymMatrix (Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (scalarBlockDecayMatrix 1 (gainRow 1 (11 / 10)) (1 / 10))
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix
            (measurable_scalarBlockMatrix 1 (gainRow 1 (11 / 10))) (1 / 10))
          (franklinPi_hasSquareIntegrable_scalarBlock 1 (gainRow 1 (11 / 10))
            (1 / 10)) Q)).val.PosDef := by
  let Qm : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 3 / 10; 3 / 10, 3 / 5]
  have hQsym : Qm.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qm]
  have hQpos : Qm.PosDef := posDef_two_by_two hQsym (by norm_num [Qm]) (by norm_num [Qm])
  let Q : SymMatrix (Fin 2) := ⟨Qm, hQsym⟩
  refine ⟨Q, hQpos, scalarBlock_negLyap_posDef_of_rational 1 (gainRow 1 (11 / 10)) (1 / 10)
    (by norm_num) (by norm_num) Q hQpos ?_⟩
  have hQt : Qmᵀ = Qm := (isHermitian_iff_transpose_eq Qm).mp hQsym
  dsimp only [Q]
  rw [sum_fin3_moment_quad _ _ _ _ hQt, scalarBlock_G1_eq, scalarBlock_G2_eq]
  apply posDef_two_by_two (isHermitian_quad5 _ _ _ _ hQt)
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_010_0, franklinUpperMoment_010_1, franklinUpperMoment_010_2,
      franklinUpperMoment_010_3, franklinUpperMoment_010_4]
    norm_num
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_010_0, franklinUpperMoment_010_1, franklinUpperMoment_010_2,
      franklinUpperMoment_010_3, franklinUpperMoment_010_4]
    norm_num

private lemma scalarBlock_cert_lam2_k1_11_a010 :
    ∃ Q : SymMatrix (Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure (scalarBlockDecayMatrix 2 (gainRow 1 (11 / 10)) (1 / 10))
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix
            (measurable_scalarBlockMatrix 2 (gainRow 1 (11 / 10))) (1 / 10))
          (franklinPi_hasSquareIntegrable_scalarBlock 2 (gainRow 1 (11 / 10))
            (1 / 10)) Q)).val.PosDef := by
  let Qm : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 3 / 10; 3 / 10, 2 / 5]
  have hQsym : Qm.IsHermitian := by
    rw [isHermitian_iff_transpose_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qm]
  have hQpos : Qm.PosDef := posDef_two_by_two hQsym (by norm_num [Qm]) (by norm_num [Qm])
  let Q : SymMatrix (Fin 2) := ⟨Qm, hQsym⟩
  refine ⟨Q, hQpos, scalarBlock_negLyap_posDef_of_rational 2 (gainRow 1 (11 / 10)) (1 / 10)
    (by norm_num) (by norm_num) Q hQpos ?_⟩
  have hQt : Qmᵀ = Qm := (isHermitian_iff_transpose_eq Qm).mp hQsym
  dsimp only [Q]
  rw [sum_fin3_moment_quad _ _ _ _ hQt, scalarBlock_G1_eq, scalarBlock_G2_eq]
  apply posDef_two_by_two (isHermitian_quad5 _ _ _ _ hQt)
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_010_0, franklinUpperMoment_010_1, franklinUpperMoment_010_2,
      franklinUpperMoment_010_3, franklinUpperMoment_010_4]
    norm_num
  · simp only [Qm, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two,
      franklinUpperMoment_010_0, franklinUpperMoment_010_1, franklinUpperMoment_010_2,
      franklinUpperMoment_010_3, franklinUpperMoment_010_4]
    norm_num

-- Factored exact `6 × 6` rational certificate data for `section5HCyc` at
-- `K = (1, 1.1)`, `α = 0.10`.
private noncomputable def cyc2Lq : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(1 : ℝ), 0, 0, 0, 0, 0;
     117 / 200, 1, 0, 0, 0, 0;
     17 / 20, -19 / 200, 1, 0, 0, 0;
     49 / 100, 8 / 5, 7 / 10, 1, 0, 0;
     63 / 200, -1 / 20, 111 / 200, -17 / 40, 1, 0;
     -3 / 200, 239 / 200, 14 / 25, 2 / 5, 67 / 100, 1]

private noncomputable def cyc2Dq : Fin 6 → ℝ :=
  ![1, 353 / 200, 41 / 40, 7 / 20, 149 / 200, 3 / 25]

private noncomputable def cyc2Lm : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(1 : ℝ), 0, 0, 0, 0, 0;
     3 / 50, 1, 0, 0, 0, 0;
     2 / 25, 3 / 50, 1, 0, 0, 0;
     1 / 10, 1 / 25, 3 / 50, 1, 0, 0;
     -3 / 50, 1 / 25, 0, 1 / 10, 1, 0;
     0, -1 / 50, 0, -1 / 25, 3 / 25, 1]

private noncomputable def cyc2Dm : Fin 6 → ℝ :=
  ![1 / 125, 7 / 1000, 1 / 125, 7 / 1000, 7 / 1000, 7 / 1000]

private noncomputable def cyc2Q6 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(1 : ℝ), (117 / 200), (17 / 20), (49 / 100), (63 / 200), (-3 / 200);
     (117 / 200), (84289 / 40000), (13183 / 40000), (62213 / 20000), (3841 / 40000),
       (5251 / 2500);
     (17 / 20), (13183 / 40000), (14107433 / 8000000), (21643 / 25000), (676007 / 800000),
       (2887027 / 8000000);
     (49 / 100), (62213 / 20000), (21643 / 25000), (22443 / 4000), (21009 / 80000),
       (390913 / 100000);
     (63 / 200), (3841 / 40000), (676007 / 800000), (21009 / 80000), (1964131 / 1600000),
       (518429 / 800000);
     (-3 / 200), (5251 / 2500), (2887027 / 8000000), (390913 / 100000), (518429 / 800000),
       (26820477 / 8000000)]

private noncomputable def cyc2G1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(0 : ℝ), 1, 0, 0, 0, 0;
     -2, (-11 / 5), 0, 0, 1, (11 / 10);
     0, 0, 0, 1, 0, 0;
     1, (11 / 10), -1, (-11 / 10), 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 1, (11 / 10), -1, (-11 / 10)]

private noncomputable def cyc2G2 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![(-1 : ℝ), (-11 / 10), 0, 0, (1 / 2), (11 / 20);
     0, 0, 0, 0, 0, 0;
     (1 / 2), (11 / 20), (-1 / 2), (-11 / 20), 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, (1 / 2), (11 / 20), (-1 / 2), (-11 / 20);
     0, 0, 0, 0, 0, 0]

private noncomputable def cyc2QG1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((-17 / 25) : ℝ), (63 / 250), (-101 / 200), (589 / 2000), (3 / 5), (39 / 40);
     (-5519 / 5000), (-31459 / 50000), (-4041 / 4000), (-7817 / 10000), (273 / 40000),
       (41413 / 400000);
     (20657 / 100000), (1077227 / 1000000), (-4038733 / 8000000), (96648267 / 80000000),
       (-250427 / 8000000), (64846003 / 80000000);
     (-12211 / 20000), (-36321 / 200000), (-85081 / 50000), (-503031 / 500000),
       (-9981 / 12500), (-1231431 / 2000000);
     (1129 / 16000), (62819 / 160000), (308339 / 800000), (10151799 / 8000000),
       (-441609 / 800000), (1240739 / 2000000);
     (-29167 / 100000), (-335837 / 1000000), (-4452563 / 8000000), (-20107923 / 80000000),
       (-10017277 / 8000000), (-58347147 / 80000000)]

private noncomputable def cyc2QG2 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((-23 / 40) : ℝ), (-253 / 400), (-107 / 400), (-1177 / 4000), (137 / 400), (1507 / 4000);
     (-33617 / 80000), (-369787 / 800000), (-4671 / 40000), (-51381 / 400000),
       (19559 / 80000), (215149 / 800000);
     (507433 / 16000000), (5581763 / 160000000), (-7347363 / 16000000),
       (-80820993 / 160000000), (3993 / 1600000), (43923 / 16000000);
     (-2857 / 50000), (-31427 / 500000), (-241243 / 800000), (-2653673 / 8000000),
       (18191 / 160000), (200101 / 1600000);
     (172007 / 1600000), (1892077 / 16000000), (612117 / 3200000), (6733287 / 32000000),
       (-1460131 / 3200000), (-16061441 / 32000000);
     (3127027 / 16000000), (34397297 / 160000000), (2297263 / 16000000),
       (25269893 / 160000000), (-530429 / 1600000), (-5834719 / 16000000)]

private noncomputable def cyc2C1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((-34 / 25) : ℝ), (-4259 / 5000), (-29843 / 100000), (-6321 / 20000), (10729 / 16000),
       (68333 / 100000);
     (-4259 / 5000), (-31459 / 25000), (66977 / 1000000), (-192661 / 200000),
       (63911 / 160000), (-464609 / 2000000);
     (-29843 / 100000), (66977 / 1000000), (-4038733 / 4000000), (-39481333 / 80000000),
       (2832963 / 8000000), (20320373 / 80000000);
     (-6321 / 20000), (-192661 / 200000), (-39481333 / 80000000), (-503031 / 250000),
       (3763959 / 8000000), (-69365163 / 80000000);
     (10729 / 16000), (63911 / 160000), (2832963 / 8000000), (3763959 / 8000000),
       (-441609 / 400000), (-5054321 / 8000000);
     (68333 / 100000), (-464609 / 2000000), (20320373 / 80000000), (-69365163 / 80000000),
       (-5054321 / 8000000), (-58347147 / 40000000)]

private noncomputable def cyc2C2 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((8941 / 20000) : ℝ), (9617 / 400000), (1329513 / 16000000), (51487 / 250000),
       (-579401 / 1600000), (-4009461 / 16000000);
     (9617 / 400000), (511963 / 1000000), (-37779357 / 160000000), (7162653 / 10000000),
       (1110389 / 16000000), (88617729 / 160000000);
     (1329513 / 16000000), (-37779357 / 160000000), (906517 / 4000000),
       (-8315519 / 160000000), (-4158359 / 16000000), (2616023 / 80000000);
     (51487 / 250000), (7162653 / 10000000), (-8315519 / 160000000), (1099895477 / 800000000),
       (-32998719 / 160000000), (387435509 / 400000000);
     (-579401 / 1600000), (1110389 / 16000000), (-4158359 / 16000000),
       (-32998719 / 160000000), (1385611 / 4000000), (-90611 / 160000000);
     (-4009461 / 16000000), (88617729 / 160000000), (2616023 / 80000000),
       (387435509 / 400000000), (-90611 / 160000000), (645750917 / 800000000)]

private noncomputable def cyc2C3 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((156657 / 100000) : ℝ), (1148227 / 1000000), (2953207 / 16000000),
       (37559607 / 160000000), (-15854927 / 16000000), (-157203497 / 160000000);
     (1148227 / 1000000), (6305497 / 10000000), (-10314723 / 160000000),
       (-57644323 / 1600000000), (-119604197 / 160000000), (-1126438467 / 1600000000);
     (2953207 / 16000000), (-10314723 / 160000000), (7122123 / 8000000),
       (20803269 / 40000000), (-11289053 / 16000000), (-93573733 / 160000000);
     (37559607 / 160000000), (-57644323 / 1600000000), (20803269 / 40000000),
       (53566953 / 800000000), (-123780283 / 160000000), (-1024918763 / 1600000000);
     (-15854927 / 16000000), (-119604197 / 160000000), (-11289053 / 16000000),
       (-123780283 / 160000000), (921609 / 800000), (12974743 / 16000000);
     (-157203497 / 160000000), (-1126438467 / 1600000000), (-93573733 / 160000000),
       (-1024918763 / 1600000000), (12974743 / 16000000), (7801871 / 20000000)]

private noncomputable def cyc2C4 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((18907433 / 32000000) : ℝ), (207981763 / 320000000), (1212637 / 32000000),
       (13339007 / 320000000), (-1092007 / 3200000), (-12012077 / 32000000);
     (207981763 / 320000000), (2287799393 / 3200000000), (13339007 / 320000000),
       (146729077 / 3200000000), (-12012077 / 32000000), (-132132847 / 320000000);
     (1212637 / 32000000), (13339007 / 320000000), (2601987 / 8000000), (28621857 / 80000000),
       (-1468117 / 6400000), (-16149287 / 64000000);
     (13339007 / 320000000), (146729077 / 3200000000), (28621857 / 80000000),
       (314840427 / 800000000), (-16149287 / 64000000), (-177642157 / 640000000);
     (-1092007 / 3200000), (-12012077 / 32000000), (-1468117 / 6400000),
       (-16149287 / 64000000), (2556131 / 6400000), (28117441 / 64000000);
     (-12012077 / 32000000), (-132132847 / 320000000), (-16149287 / 64000000),
       (-177642157 / 640000000), (28117441 / 64000000), (309291851 / 640000000)]

private noncomputable def cyc2Lmd : Matrix (Fin 6) (Fin 6) ℝ :=
  !![((1 / 125) : ℝ), (3 / 6250), (2 / 3125), (1 / 1250), (-3 / 6250), 0;
     (3 / 6250), (4393 / 625000), (573 / 1250000), (41 / 125000), (157 / 625000),
       (-7 / 50000);
     (2 / 3125), (573 / 1250000), (20191 / 2500000), (701 / 1250000), (-27 / 1250000),
       (-21 / 2500000);
     (1 / 1250), (41 / 125000), (701 / 1250000), (89 / 12500), (829 / 1250000),
       (-357 / 1250000);
     (-3 / 6250), (157 / 625000), (-27 / 1250000), (829 / 1250000), (711 / 100000),
       (63 / 78125);
     0, (-7 / 50000), (-21 / 2500000), (-357 / 1250000), (63 / 78125), (17787 / 2500000)]

private lemma cyc2_Q6_eq : cyc2Lq * Matrix.diagonal cyc2Dq * cyc2Lqᵀ = cyc2Q6 := by
  ext i j
  rw [ldlt_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [cyc2Lq, cyc2Dq, cyc2Q6, Fin.sum_univ_six]; norm_num)

private lemma cyc2_G1_eq :
    (kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
      kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 (11 / 10))).reindex prod32Equiv prod32Equiv =
      cyc2G1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, prod32_symm_mk, Matrix.sub_apply,
      kron_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_one, section5HCyc, doubleIntAd,
      gainRow, cyc2G1]; norm_num)

private lemma cyc2_G2_eq :
    (-(kron section5HCyc (!![(1 / 2 : ℝ); 0] * gainRow 1 (11 / 10)))).reindex
        prod32Equiv prod32Equiv = cyc2G2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.reindex_apply, Matrix.submatrix_apply, prod32_symm_mk, Matrix.neg_apply,
      kron_apply, Matrix.mul_apply, Fin.sum_univ_one, section5HCyc, gainRow, cyc2G2]; norm_num)

private lemma cyc2_QG1_eq : cyc2Q6 * cyc2G1 = cyc2QG1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_six, cyc2Q6, cyc2G1, cyc2QG1]; norm_num)

private lemma cyc2_QG2_eq : cyc2Q6 * cyc2G2 = cyc2QG2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_six, cyc2Q6, cyc2G2, cyc2QG2]; norm_num)

private lemma cyc2_C1_eq : cyc2QG1 + cyc2QG1ᵀ = cyc2C1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.transpose_apply, cyc2QG1, cyc2C1]; norm_num)

private lemma cyc2_C2_eq : cyc2QG2 + cyc2QG2ᵀ + cyc2G1ᵀ * cyc2QG1 = cyc2C2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
      cyc2QG2, cyc2G1, cyc2QG1, cyc2C2]; norm_num)

private lemma cyc2_C3_eq : cyc2G1ᵀ * cyc2QG2 + (cyc2G1ᵀ * cyc2QG2)ᵀ = cyc2C3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
      cyc2G1, cyc2QG2, cyc2C3]; norm_num)

private lemma cyc2_C4_eq : cyc2G2ᵀ * cyc2QG2 = cyc2C4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_six,
      cyc2G2, cyc2QG2, cyc2C4]; norm_num)

private lemma cyc2_Lmd_eq : cyc2Lm * Matrix.diagonal cyc2Dm * cyc2Lmᵀ = cyc2Lmd := by
  ext i j
  rw [ldlt_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [cyc2Lm, cyc2Dm, cyc2Lmd, Fin.sum_univ_six]; norm_num)

private lemma cyc2_diagDom (i : Fin 6) :
    let R := cyc2Q6 - (franklinUpperMoment (1 / 10) 0 • cyc2Q6 +
      franklinUpperMoment (1 / 10) 1 • cyc2C1 + franklinUpperMoment (1 / 10) 2 • cyc2C2 +
      franklinUpperMoment (1 / 10) 3 • cyc2C3 + franklinUpperMoment (1 / 10) 4 • cyc2C4) -
      cyc2Lmd
    (∑ j ∈ Finset.univ.erase i, |R i j|) < R i i := by
  dsimp only
  rw [franklinUpperMoment_010_0, franklinUpperMoment_010_1, franklinUpperMoment_010_2,
    franklinUpperMoment_010_3, franklinUpperMoment_010_4]
  fin_cases i <;>
    (rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
     simp only [Fin.sum_univ_six, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
       smul_eq_mul, cyc2Q6, cyc2C1, cyc2C2, cyc2C3, cyc2C4, cyc2Lmd]
     norm_num)

/-- Exact `6 × 6` `LDLᵀ + diagonal-dominance` certificate for `section5HCyc` at
`K = (1, 1.1)`, `α = 0.10`. -/
private lemma section5HCyc_cert_k1_11_a010 :
    ∃ Q : SymMatrix (Fin 3 × Fin 2), Q.val.PosDef ∧
      (-(lyapSymOp franklinPiMeasure
          (consensusDecayMatrix section5HCyc (gainRow 1 (11 / 10)) (1 / 10))
          isIIDGraininess_franklinPi
          (measurable_decayShiftedMatrix
            (measurable_consensusErrorMatrix section5HCyc (gainRow 1 (11 / 10))) (1 / 10))
          (franklinPi_hasSquareIntegrable_consensus section5HCyc (gainRow 1 (11 / 10)) (1 / 10))
          Q)).val.PosDef := by
  have hQ6pos : cyc2Q6.PosDef := by
    rw [← cyc2_Q6_eq]
    exact posDef_ldlt_unitLowerTri cyc2Lq
      (fun i ↦ by fin_cases i <;> norm_num [cyc2Lq])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [cyc2Lq])
      cyc2Dq (fun i ↦ by fin_cases i <;> norm_num [cyc2Dq])
  let Qm : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
    cyc2Q6.reindex prod32Equiv.symm prod32Equiv.symm
  have hQpos : Qm.PosDef := posDef_reindex_prod32 hQ6pos
  let Q : SymMatrix (Fin 3 × Fin 2) := ⟨Qm, hQpos.isHermitian⟩
  refine ⟨Q, hQpos, consensusBlock_negLyap_posDef_of_rational section5HCyc (gainRow 1 (11 / 10))
    (1 / 10) (by norm_num) (by norm_num) Q hQpos ?_⟩
  dsimp only
  have hQsym : Q.valᵀ = Q.val := (isHermitian_iff_transpose_eq Q.val).mp Q.isHermitian
  rw [sum_fin3_moment_quad _ _ _ _ hQsym]
  set Mrat := Q.val - (franklinUpperMoment (1 / 10) 0 • Q.val +
    franklinUpperMoment (1 / 10) 1 • (Q.val * (kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
      kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 (11 / 10))) +
      (Q.val * (kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
        kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 (11 / 10))))ᵀ) +
    franklinUpperMoment (1 / 10) 2 • (Q.val * (-(kron section5HCyc
      (!![(1 / 2 : ℝ); 0] * gainRow 1 (11 / 10)))) +
      (Q.val * (-(kron section5HCyc (!![(1 / 2 : ℝ); 0] * gainRow 1 (11 / 10)))))ᵀ +
      (kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
        kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 (11 / 10)))ᵀ *
      (Q.val * (kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
        kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 (11 / 10))))) +
    franklinUpperMoment (1 / 10) 3 • ((kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
        kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 (11 / 10)))ᵀ *
      (Q.val * (-(kron section5HCyc (!![(1 / 2 : ℝ); 0] * gainRow 1 (11 / 10))))) +
      ((kron (1 : Matrix (Fin 3) (Fin 3) ℝ) doubleIntAd -
        kron section5HCyc (!![(0 : ℝ); 1] * gainRow 1 (11 / 10)))ᵀ *
      (Q.val * (-(kron section5HCyc (!![(1 / 2 : ℝ); 0] * gainRow 1 (11 / 10))))))ᵀ) +
    franklinUpperMoment (1 / 10) 4 • ((-(kron section5HCyc
      (!![(1 / 2 : ℝ); 0] * gainRow 1 (11 / 10))))ᵀ *
      (Q.val * (-(kron section5HCyc (!![(1 / 2 : ℝ); 0] * gainRow 1 (11 / 10)))))))
  suffices hM6 : (Mrat.reindex prod32Equiv prod32Equiv).PosDef by
    have hre := posDef_reindex_prod32 hM6
    have heq : (Mrat.reindex prod32Equiv prod32Equiv).reindex prod32Equiv.symm prod32Equiv.symm =
        Mrat := by
      ext p q; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rwa [heq] at hre
  have hQ6re : Q.val.reindex prod32Equiv prod32Equiv = cyc2Q6 := by
    ext i j; simp [Q, Qm, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hM6_eq : Mrat.reindex prod32Equiv prod32Equiv =
      cyc2Q6 - (franklinUpperMoment (1 / 10) 0 • cyc2Q6 +
        franklinUpperMoment (1 / 10) 1 • cyc2C1 + franklinUpperMoment (1 / 10) 2 • cyc2C2 +
        franklinUpperMoment (1 / 10) 3 • cyc2C3 + franklinUpperMoment (1 / 10) 4 • cyc2C4) := by
    dsimp only [Mrat]
    rw [reindex_sub_quad5 prod32Equiv]
    dsimp only
    rw [hQ6re, cyc2_G1_eq, cyc2_G2_eq, cyc2_QG1_eq, cyc2_QG2_eq, cyc2_C1_eq, cyc2_C2_eq,
      cyc2_C3_eq, cyc2_C4_eq]
  have hM6_sym : (Mrat.reindex prod32Equiv prod32Equiv).IsHermitian := by
    dsimp only [Mrat]
    rw [reindex_sub_quad5 prod32Equiv]
    dsimp only
    rw [hQ6re]
    exact isHermitian_quad5 _ _ _ _ ((isHermitian_iff_transpose_eq cyc2Q6).mp hQ6pos.isHermitian)
  apply posDef_of_ldlt_add_diagDominant hM6_sym cyc2Lm cyc2Dm
    (fun i ↦ by fin_cases i <;> norm_num [cyc2Dm])
  intro i
  rw [hM6_eq, cyc2_Lmd_eq]
  exact cyc2_diagDom i

/-- **Section 5 Positive Certification (`K = (1, 1.1)`, `α = 0.10`)**:
Increasing `k₂` slightly to `1.1` moves the gain inside the `α = 0.1` contour of Fig. 3,
achieving global mean-square exponential consensus with decay rate greater than `α = 0.10`
(and satisfying Corollary 1 eq. (11)). -/
theorem section5_consensus_k1_11_alpha_0_10 :
    IsMeanSquareExponentiallyStableWithRate franklinPiMeasure (fun ω n ↦ ω n)
        (consensusErrorMatrix section5H (gainRow 1 (11 / 10))) (1 / 10) ∧
      (∃ hTbar : ∀ z ∈ spectrum ℂ
          ((1 + meanScaledMatrix franklinPiMeasure (fun ω n ↦ ω n)
            (consensusDecayMatrix section5H (gainRow 1 (11 / 10)) (1 / 10))).map Complex.ofReal),
          ‖z‖ < 1,
        spectralRadius ℂ (complexifySymOp
          ((neumannSymOp
              (steinStepOp (1 + meanScaledMatrix franklinPiMeasure (fun ω n ↦ ω n)
                (consensusDecayMatrix section5H (gainRow 1 (11 / 10)) (1 / 10))))
              (spectralRadius_steinStepOp_lt_one_of_spectrum _ hTbar)).comp
            (centeredNoiseSymOp franklinPiMeasure
              (consensusDecayMatrix section5H (gainRow 1 (11 / 10)) (1 / 10))
              isIIDGraininess_franklinPi
              (measurable_decayShiftedMatrix
                (measurable_consensusErrorMatrix section5H (gainRow 1 (11 / 10))) (1 / 10))
              (franklinPi_hasSquareIntegrable_consensus section5H
                (gainRow 1 (11 / 10)) (1 / 10))))) < 1) :=
  consensus_decay_of_posDef_lyap franklinPiMeasure isIIDGraininess_franklinPi
    section5H (gainRow 1 (11 / 10)) (1 / 10)
    (franklinPi_hasSquareIntegrable_consensus section5H (gainRow 1 (11 / 10)) (1 / 10))
    (section5_posDef_lyap_of_blocks (gainRow 1 (11 / 10)) (1 / 10)
      section5HCyc_cert_k1_11_a010 scalarBlock_cert_lam1_k1_11_a010
      scalarBlock_cert_lam2_k1_11_a010)

end Section5Example

end ConsensusTimeScale
