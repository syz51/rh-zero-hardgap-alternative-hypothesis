/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperPointwise
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart3

/-!
# Paper B2-2 Unified (`W2A`) — Pair-Shifted Diagonal Bridges & Region 1 (`ShiftedHarperDiags`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input structures):
provides the two-point scaling factor `pairScale k T₀ α Δ`, all pair-shifted Dirichlet-polynomial
diagonal bounds (`pair_subblock_multiExp_diag_le`, `pair_subblock_multiExp_2k_diag_le`,
`pair_sqShell_diag_hom_le`, `pair_badBlock_diag_hom_le`), large prime-square shell `L²` decay
`pair_sqLarge_sqrt_decay`, and the Region 1 (`T_hol`) continuous `L²([T₀, 2T₀])` integral bound
`pair_eval_sqMajorantAt_le`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.LandauGonek

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-! ## 1. Two-Point Scaling Factor `pairScale` & Continuous `L²` Helper -/

/-- Two-point shifted-Harper moment scale `(logScale T₀ α)^{k²/2} * (min (logScale T₀ α) |Δ|⁻¹)^{k²/2}`. -/
def pairScale (k T₀ α Δ : ℝ) : ℝ :=
  (logScale T₀ α) ^ (k ^ 2 / 2) * (min (logScale T₀ α) (|Δ|⁻¹)) ^ (k ^ 2 / 2)

lemma one_le_pairScale {k T₀ α Δ : ℝ} (hT : Real.exp 2 ≤ T₀) (hα_half : α ≤ 1 / 2)
    (hΔ0 : 0 < |Δ|) (hΔ1 : |Δ| ≤ 1) :
    (1 : ℝ) ≤ pairScale k T₀ α Δ := by
  unfold pairScale
  have hls : (1 : ℝ) ≤ logScale T₀ α := by linarith [logScale_ge_two hT hα_half]
  have hinv : (1 : ℝ) ≤ |Δ|⁻¹ := (one_le_inv₀ hΔ0).mpr hΔ1
  have hmin : (1 : ℝ) ≤ min (logScale T₀ α) (|Δ|⁻¹) := le_min hls hinv
  have h1 : (1 : ℝ) ≤ (logScale T₀ α) ^ (k ^ 2 / 2) := Real.one_le_rpow hls (by positivity)
  have h2 : (1 : ℝ) ≤ (min (logScale T₀ α) (|Δ|⁻¹)) ^ (k ^ 2 / 2) := Real.one_le_rpow hmin (by positivity)
  nlinarith

lemma pair_int_finset_sum {ι : Type*} (S : Finset ι) (T₀ : ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    ∫ t in Set.Icc T₀ (2 * T₀), ∑ i ∈ S, f i t =
      ∑ i ∈ S, ∫ t in Set.Icc T₀ (2 * T₀), f i t := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun t => ∑ i ∈ s, f i t) :=
      continuous_finset_sum_real s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa.continuousOn.integrableOn_Icc hfs.continuousOn.integrableOn_Icc,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma pair_int_poly_le {T₀ C_mv : ℝ} (_hT : 0 < T₀) (hCmv : 0 < C_mv)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X →
      ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (T₀ + C_mv * (X : ℝ)) * dirichletPolyDiag X a)
    {X : ℕ} (a : ℕ → ℂ) (hX : 1 ≤ X) (hXlen : (X : ℝ) ≤ T₀) :
    ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      (1 + C_mv) * T₀ * dirichletPolyDiag X a := by
  refine (hmv X a hX).trans (mul_le_mul_of_nonneg_right ?_ (dirichletPolyDiag_nonneg X a))
  nlinarith

lemma pair_int_cs {T₀ : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfn : ∀ t, 0 ≤ f t) (hgn : ∀ t, 0 ≤ g t) :
    ∫ t in Set.Icc T₀ (2 * T₀), f t * g t ≤
      Real.sqrt (∫ t in Set.Icc T₀ (2 * T₀), (f t) ^ 2) *
      Real.sqrt (∫ t in Set.Icc T₀ (2 * T₀), (g t) ^ 2) :=
  Foundations.LibANTGL1.integral_mul_le_sqrt_mul_sqrt measurableSet_Icc
    (fun t _ => hfn t) (fun t _ => hgn t)
    (hf.pow 2).continuousOn.integrableOn_Icc (hg.pow 2).continuousOn.integrableOn_Icc
    (hf.mul hg).continuousOn.integrableOn_Icc

/-! ## 2. Pair-Shifted Diagonal Bridges -/

lemma pair_subblock_multiExp_diag_le {k C_sl C_maj T₀ α Δ C_pair : ℝ}
    (hk : 0 < k) (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (hΔ0 : 0 < |Δ|) (hΔ1 : |Δ| ≤ 1)
    (hpair : ∀ {T x a d : ℝ}, Real.exp 4 ≤ T → 2 ≤ x → x ≤ T → 0 ≤ a → a ≤ 1 / 2 → 0 < |d| → |d| ≤ 1 →
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, ‖pairPrimeCoeff x a d p‖ ^ 2 / (p : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (logScale T a) + (1 / 2 : ℝ) * Real.log (min (logScale T a) (|d|⁻¹)) + C_pair)
    {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀)
    {B : ℕ → Finset ℕ} (hB : ∀ i, B i ⊆ harperBlock T₀ i) :
    dirichletPolyDiag (harperExpTotalLen k T₀ ℓ)
        (multiExpCoeff B k (harperR k T₀) (pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ) (ℓ + 1)) ≤
      Real.exp (C_pair * k ^ 2) * pairScale k T₀ α Δ := by
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hL.hT_ee1.le
  have hT_e4 : Real.exp 4 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_gt_d9])) hL.hT_ee2
  have hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := fun i j hne =>
    Disjoint.mono (hB i) (hB j) (harperBlock_disjoint hL.hT_ee1 i j hne)
  have hP : ∀ i, ∀ p ∈ B i, Nat.Prime p := fun i p hp => harperBlock_prime T₀ i p (hB i hp)
  have hdiag := dirichletPolyDiag_multiExp_le hP hdisj k
    (pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ) (harper_expBlock_len_ok hL k hB) (ℓ + 1)
  have hsum : ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ B i, ‖pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ p‖ ^ 2 / (p : ℝ) ≤
      (1 / 2 : ℝ) * Real.log (logScale T₀ α) + (1 / 2 : ℝ) * Real.log (min (logScale T₀ α) (|Δ|⁻¹)) + C_pair := by
    have h1 : ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ B i, ‖pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ p‖ ^ 2 / (p : ℝ) ≤
        ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ harperBlock T₀ i, ‖pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ p‖ ^ 2 / (p : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (hB i) fun _ _ _ => by positivity
    have hdisjH : Set.PairwiseDisjoint (Finset.range (ℓ + 1) : Set ℕ) (harperBlock T₀) :=
      fun i _ j _ hne => harperBlock_disjoint hL.hT_ee1 i j hne
    rw [← Finset.sum_biUnion hdisjH, harperBlock_biUnion_eq hL.hT_ee1 ℓ] at h1
    exact h1.trans (hpair hT_e4 (hL.hcutoff_ge2 ℓ) (hL.hcutoff_le_T hk hℓ) hα0 hα_half hΔ0 hΔ1)
  have hls_pos : 0 < logScale T₀ α := lt_of_lt_of_le (by norm_num) (logScale_ge_two hT_e2 hα_half)
  have hmin_pos : 0 < min (logScale T₀ α) (|Δ|⁻¹) := lt_min hls_pos (inv_pos.mpr hΔ0)
  refine hdiag.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (sq_nonneg k))).trans_eq ?_)
  unfold pairScale
  rw [show k ^ 2 * ((1 / 2 : ℝ) * Real.log (logScale T₀ α) +
        (1 / 2 : ℝ) * Real.log (min (logScale T₀ α) (|Δ|⁻¹)) + C_pair) =
      C_pair * k ^ 2 + (Real.log (logScale T₀ α) * (k ^ 2 / 2) +
        Real.log (min (logScale T₀ α) (|Δ|⁻¹)) * (k ^ 2 / 2)) by ring,
    Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hls_pos, ← Real.rpow_def_of_pos hmin_pos]

lemma pair_subblock_multiExp_2k_diag_le {k C_sl C_maj T₀ α Δ : ℝ}
    (hk : 0 < k) (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀) :
    dirichletPolyDiag (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ) ≤
      Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2) := by
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hL.hT_ee1.le
  have hls_pos : 0 < logScale T₀ α := lt_of_lt_of_le (by norm_num) (logScale_ge_two hT_e2 hα_half)
  have hdiag := dirichletPolyDiag_multiExp_le (fun i p hp => harperBlock_prime T₀ i p hp)
    (fun i j hne => harperBlock_disjoint hL.hT_ee1 i j hne) (2 * k)
    (pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ) (harper_expBlock_len_ok hL (2 * k) fun _ => Finset.Subset.rfl) (ℓ + 1)
  have hsum : ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ harperBlock T₀ i,
      ‖pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ p‖ ^ 2 / (p : ℝ) ≤ Real.log (logScale T₀ α) + 90 := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p hp => ?_).trans
      (harper_diag_blocks_le hk hL hα0 hα_half hℓ fun _ => Finset.Subset.rfl)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (norm_pairPrimeCoeff_le_cc (harperBlock_prime T₀ i p hp).one_le) 2) (Nat.cast_nonneg _)
  refine hdiag.trans ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (sq_nonneg (2 * k)))).trans ?_)
  rw [show (2 * k) ^ 2 * (Real.log (logScale T₀ α) + 90) = 360 * k ^ 2 + Real.log (logScale T₀ α) * (4 * k ^ 2) by ring,
    Real.exp_add, ← Real.rpow_def_of_pos hls_pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hls_pos.le logScale_le_log (by positivity)) (Real.exp_pos _).le

lemma pair_sqShell_diag_hom_le {k C_sl C_maj T₀ α Δ : ℝ}
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (ℓ m r : ℕ) :
    dirichletPolyDiag ((2 ^ (2 * (m + 1))) ^ r)
        (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) r (pairPrimeSqCoeff (harperCutoff T₀ ℓ) α Δ)) ≤
      (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ r := by
  have hPsq : ∀ p ∈ sqShell (harperCutoff T₀ ℓ) m, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hXsq : ∀ q, isSmoothOn (sqShell (harperCutoff T₀ ℓ) m) q → q.primeFactorsList.length ≤ r →
      q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r := fun q hsm hlen_q => by
    have hq := smooth_len_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
      (Nat.one_le_pow _ _ (by norm_num)) hsm hlen_q
    calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = (2 ^ (2 * (m + 1))) ^ r := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  have hsq_le : ∑ p ∈ sqShell (harperCutoff T₀ ℓ) m,
      ‖pairPrimeSqCoeff (harperCutoff T₀ ℓ) α Δ p‖ ^ 2 / (p : ℝ) ^ 2 ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
    have h1 := sqShell_diag_le (hL.hcutoff_ge2 ℓ) hα0 m
    simp_rw [Nat.cast_pow] at h1
    refine (Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_pairPrimeSqCoeff_le_cc (hPsq p hp).one_le) 2) (sq_nonneg _)).trans h1
  exact (dirichletPolyDiag_sqHom_le hPsq r _ _ hXsq).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsq_le _) (by positivity))

lemma pair_badBlock_diag_hom_le {k C_sl C_maj T₀ α Δ : ℝ}
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) {j ℓ_bad : ℕ}
    (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ_bad) (m : ℕ) :
    dirichletPolyDiag (⌊harperCutoff T₀ j⌋₊ ^ m)
        (blockHomCoeff (harperBlock T₀ j) m (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ)) ≤
      (Nat.factorial m : ℝ) * (10 : ℝ) ^ m := by
  have hXhom : ∀ n, isSmoothOn (harperBlock T₀ j) n → n.primeFactorsList.length ≤ m →
      n ≤ ⌊harperCutoff T₀ j⌋₊ ^ m := fun n hsm hlen_n =>
    smooth_len_le_pow (fun p hp => by cases j with | zero => omega | succ j' => exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
      (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 j])) hsm hlen_n
  have hsum : ∑ p ∈ harperBlock T₀ j, ‖pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ p‖ ^ 2 / (p : ℝ) ≤ 10 :=
    (Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (norm_pairPrimeCoeff_le_cc (harperBlock_prime T₀ j p hp).one_le) 2) (Nat.cast_nonneg _)).trans
      (harper_block_diag_single_le hL.hT_ee1 hL.hx0_e8 hα0 hj1 hjℓ)
  exact (dirichletPolyDiag_blockHom_le (harperBlock_prime T₀ j) m _ _ hXhom).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum _) (by positivity))

lemma pair_sqLarge_sqrt_decay {k C_sl C_maj T₀ α Δ C_mv : ℝ} (hk : 0 < k)
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hCmv : 0 < C_mv)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X →
      ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (T₀ + C_mv * (X : ℝ)) * dirichletPolyDiag X a)
    {ℓ m : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀)
    (hm_lo : sqSplitIdx T₀ < m) (hm_hi : m ≤ sqMax (harperCutoff T₀ ℓ)) :
    Real.sqrt (∫ t in Set.Icc T₀ (2 * T₀),
      ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
        (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) (sqLargeR k T₀ m) (pairPrimeSqCoeff (harperCutoff T₀ ℓ) α Δ))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m ≤
      Real.sqrt ((1 + C_mv) * T₀) * (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))) := by
  have hT := hL.hT_ee1
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT)
  have hm_r_hi := harper_sqLarge_hm_hi hk hL hℓ hm_hi
  have hm_2_gt : (Real.log (Real.log T₀)) ^ 2 < (2 : ℝ) ^ m := by
    have h1 : ⌊(Real.log (Real.log T₀)) ^ 2⌋₊ < 2 ^ (sqSplitIdx T₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 2 ^ (sqSplitIdx T₀ + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_lo
    have h3 : (Real.log (Real.log T₀)) ^ 2 < (⌊(Real.log (Real.log T₀)) ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h4 : (⌊(Real.log (Real.log T₀)) ^ 2⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast (by omega : ⌊(Real.log (Real.log T₀)) ^ 2⌋₊ + 1 ≤ 2 ^ m)
    linarith
  have hm8 : 8 ≤ m := by
    have hnat : sqStart k < m := by
      by_contra hle; push Not at hle
      have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ sqStart k := pow_le_pow_right₀ (by norm_num) hle
      linarith [hL.hm0_lt, hm_2_gt]
    have := le_max_left 8 (8 * Nat.ceil (Real.log (1000 * (k + 1)) / Real.log 2))
    unfold sqStart at hnat; omega
  let r := sqLargeR k T₀ m
  let X := (2 ^ (2 * (m + 1))) ^ r
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by norm_num))
  have hXlen : (X : ℝ) ≤ T₀ := (sqLargeLen_le hT m).trans (by
    calc T₀ ^ (2 / 25 : ℝ) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      _ = T₀ := Real.rpow_one T₀)
  have hpoly := pair_int_poly_le hT_pos hCmv hmv
    (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) r (pairPrimeSqCoeff (harperCutoff T₀ ℓ) α Δ)) hX1 hXlen
  have hdiag := pair_sqShell_diag_hom_le (Δ := Δ) hL hα0 ℓ m r
  have hfac : (Nat.factorial r : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have heval_le : ∫ t in Set.Icc T₀ (2 * T₀),
      ‖dirichletPolyAt X (sqHomCoeff (sqShell (harperCutoff T₀ ℓ) m) r (pairPrimeSqCoeff (harperCutoff T₀ ℓ) α Δ))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      ((1 + C_mv) * T₀) * (((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ r) := by
    calc _ ≤ (1 + C_mv) * T₀ * ((Nat.factorial r : ℝ) * ((2 : ℝ) ^ (-(m : ℝ))) ^ r) :=
          hpoly.trans (mul_le_mul_of_nonneg_left hdiag (by positivity))
      _ ≤ (1 + C_mv) * T₀ * ((r : ℝ) ^ r * ((2 : ℝ) ^ (-(m : ℝ))) ^ r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)
      _ = ((1 + C_mv) * T₀) * (((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ r) := by rw [mul_pow]
  have hden_pos : 0 < ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r := by positivity
  have hdec := sqLarge_decay_le hk hT hL.hll_big_sq hL.hT_pow_sq hm8 hm_2_gt hm_r_hi
  have hdiv_sqrt : Real.sqrt (((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ r) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r =
      Real.sqrt ((((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r) := by
    rw [div_pow, Real.sqrt_div (by positivity), pow_right_comm ((2 : ℝ) ^ (-(m : ℝ) / 10)) 2 r, Real.sqrt_sq hden_pos.le]
  calc _ ≤ Real.sqrt (((1 + C_mv) * T₀) * (((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) ^ r)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt heval_le) hden_pos.le
    _ = Real.sqrt ((1 + C_mv) * T₀) * Real.sqrt ((((r : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ r) := by
        rw [Real.sqrt_mul (by positivity), mul_div_assoc, hdiv_sqrt]
    _ ≤ Real.sqrt ((1 + C_mv) * T₀) * Real.sqrt ((Real.log T₀) ^ (-(100 * (k ^ 2 + k + 10)))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdec) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 + C_mv) * T₀) * (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))) := by
        rw [Real.sqrt_eq_rpow ((Real.log T₀) ^ _), ← Real.rpow_mul hlogT_pos.le]; congr 2; ring

/-! ## 3. Region 1 (`T_hol`) Bound on `pairSqMajorantAt` -/

theorem pair_eval_sqMajorantAt_le {k C_sl C_maj T₀ α Δ C_mv C_pair : ℝ}
    (hk : 0 < k) (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (hΔ0 : 0 < |Δ|) (hΔ1 : |Δ| ≤ 1) (hCmv : 0 < C_mv)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X →
      ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (T₀ + C_mv * (X : ℝ)) * dirichletPolyDiag X a)
    (hpair : ∀ {T x a d : ℝ}, Real.exp 4 ≤ T → 2 ≤ x → x ≤ T → 0 ≤ a → a ≤ 1 / 2 → 0 < |d| → |d| ≤ 1 →
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, ‖pairPrimeCoeff x a d p‖ ^ 2 / (p : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (logScale T a) + (1 / 2 : ℝ) * Real.log (min (logScale T a) (|d|⁻¹)) + C_pair)
    {ℓ : ℕ} (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀) :
    ∫ t in Set.Icc T₀ (2 * T₀), pairSqMajorantAt k T₀ α Δ ℓ t ≤
      (2 * Real.exp (2 * k * ((sqStart k : ℝ) + 80) + 2 + C_pair * k ^ 2) +
       Real.exp (180 * k ^ 2 + 120 * k + 1)) * (1 + C_mv) * T₀ * pairScale k T₀ α Δ := by
  have hT := hL.hT_ee1
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hT.le
  have hlogT_ge1 : 1 ≤ Real.log T₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans (Real.exp_le_exp.mpr (by norm_num)) hT_e2)
  set x := harperCutoff T₀ ℓ
  set m₀ := sqStart k
  set m_sp := sqSplitIdx T₀
  set m_max := sqMax x
  set C_sm := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
  set f1 : ℝ → ℝ := fun t => C_sm * ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ) (pairExpCoeff k T₀ α Δ ℓ)
    (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
  set f2 : ℝ → ℝ := fun t => ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
    C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
      ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ m)
          (sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)
  set f3 : ℝ → ℝ := fun t => ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
    Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
      ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ)
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
      ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
        (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (sqLargeR k T₀ m)
  have hc1 : Continuous f1 := continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)
  have hc2 : Continuous f2 := continuous_finset_sum_real _ _ fun _ _ =>
    (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _
  have hc3 : Continuous f3 := continuous_finset_sum_real _ _ fun _ _ =>
    ((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul (continuous_norm_dirichletPolyAt _ _)).div_const _
  have hsplit : ∫ t in Set.Icc T₀ (2 * T₀), pairSqMajorantAt k T₀ α Δ ℓ t =
      (∫ t in Set.Icc T₀ (2 * T₀), f1 t) + (∫ t in Set.Icc T₀ (2 * T₀), f2 t) +
      (∫ t in Set.Icc T₀ (2 * T₀), f3 t) := by
    have hfun : pairSqMajorantAt k T₀ α Δ ℓ = fun t => (f1 t + f2 t) + f3 t := rfl
    have hc12 : Continuous (fun t => f1 t + f2 t) := hc1.add hc2
    rw [hfun]
    dsimp only
    rw [integral_add hc12.continuousOn.integrableOn_Icc hc3.continuousOn.integrableOn_Icc,
      integral_add hc1.continuousOn.integrableOn_Icc hc2.continuousOn.integrableOn_Icc]
  -- Branch 1
  have hb1 : ∫ t in Set.Icc T₀ (2 * T₀), f1 t ≤
      Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + C_pair * k ^ 2) * (1 + C_mv) * T₀ * pairScale k T₀ α Δ := by
    dsimp only [f1]; rw [integral_const_mul]
    have hXlen : (harperExpTotalLen k T₀ ℓ : ℝ) ≤ T₀ := (harper_multiExpLen_le hk hT hL.hbm_ll hℓ).trans (by
      calc T₀ ^ (1 / 100 : ℝ) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
        _ = T₀ := Real.rpow_one T₀)
    have h1 := pair_int_poly_le hT_pos hCmv hmv (pairExpCoeff k T₀ α Δ ℓ)
      (by have := harperExpTotalLen_ge2 hL k ℓ; omega) hXlen
    have hd := pair_subblock_multiExp_diag_le hk hL hα0 hα_half hΔ0 hΔ1 hpair hℓ (B := harperBlock T₀) fun _ => Finset.Subset.rfl
    calc C_sm * ∫ t in Set.Icc T₀ (2 * T₀), _ ≤ C_sm * ((1 + C_mv) * T₀ * (Real.exp (C_pair * k ^ 2) * pairScale k T₀ α Δ)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hd (by positivity))) (by positivity)
      _ = Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + C_pair * k ^ 2) * (1 + C_mv) * T₀ * pairScale k T₀ α Δ := by
          dsimp only [C_sm]
          rw [Real.exp_add (2 * k * ((m₀ : ℝ) + 80) + 2) (C_pair * k ^ 2)]
          ring
  -- Branch 2
  have hpS_nn : 0 ≤ pairScale k T₀ α Δ := by linarith [one_le_pairScale (k := k) hT_e2 hα_half hΔ0 hΔ1]
  have hb2 : ∫ t in Set.Icc T₀ (2 * T₀), f2 t ≤
      Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + C_pair * k ^ 2) * (1 + C_mv) * T₀ * pairScale k T₀ α Δ := by
    dsimp only [f2]
    rw [pair_int_finset_sum (Finset.Icc m₀ (min m_sp m_max)) T₀
      (fun m t => C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
        ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
          (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ m)
            (sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m))
      fun _ _ => (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _]
    have hterm : ∀ m ∈ Finset.Icc m₀ (min m_sp m_max),
        ∫ t in Set.Icc T₀ (2 * T₀),
          C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
              (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ m)
                (sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) ≤
        Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + C_pair * k ^ 2) * (1 + C_mv) * T₀ * pairScale k T₀ α Δ *
          (2 : ℝ) ^ (-(m : ℝ)) := by
      intro m hm
      have hm_lo := (Finset.mem_Icc.mp hm).1; have hm_hi := (Finset.mem_Icc.mp hm).2
      have hm8 : 8 ≤ m := le_trans (le_max_left _ _) hm_lo
      let X₁ := harperExpTotalLen k T₀ ℓ; let X₂ := (2 ^ (2 * (m + 1))) ^ sqSmallR m
      have hX12 : 1 ≤ X₁ * X₂ :=
        Nat.mul_pos (by have := harperExpTotalLen_ge2 hL k ℓ; omega)
          (Nat.pow_pos (Nat.pow_pos (by norm_num)))
      have hlen : ((X₁ * X₂ : ℕ) : ℝ) ≤ T₀ := by
        rw [Nat.cast_mul]
        calc (X₁ : ℝ) * (X₂ : ℝ) ≤ T₀ ^ (1 / 100 : ℝ) * T₀ ^ (1 / 25 : ℝ) :=
              mul_le_mul (harper_multiExpLen_le hk hT hL.hbm_ll hℓ)
                (sqSmallLen_le hT hL.hll3_logT hm8 (pow_two_le_ll_sq_of_le_split hL (hm_hi.trans (min_le_left _ _))))
                (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
          _ = T₀ ^ ((1 / 100 : ℝ) + 1 / 25) := (Real.rpow_add hT_pos _ _).symm
          _ ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
          _ = T₀ := Real.rpow_one T₀
      have hrew : (fun t : ℝ => C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
          ‖dirichletPolyAt (X₁ * X₂) (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ m)
            (sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) =
          (fun t : ℝ => (C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) *
            ‖dirichletPolyAt (X₁ * X₂) (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by ext t; ring
      rw [hrew, integral_const_mul]
      have hpoly := pair_int_poly_le hT_pos hCmv hmv
        (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ m)
          (sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)))
        hX12 hlen
      have hdj := harperBlockAbove_disjoint_sqShell T₀ x ℓ m
      have hsm1 := multiExpCoeff_smooth (harperBlockAbove T₀ (2 ^ (m + 1))) k (harperR k T₀) (pairPrimeCoeff x α Δ) (ℓ + 1)
      have hsm2 := sqHomCoeff_smooth (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)
      have htr1 := multiExpCoeff_trunc (B := harperBlockAbove T₀ (2 ^ (m + 1))) k (pairPrimeCoeff x α Δ)
        (harper_expBlock_len_ok hL k fun _ => Finset.filter_subset _ _) (ℓ + 1)
      have htr2 := harper_sqShell_trunc x m (sqSmallR m) (pairPrimeSqCoeff x α Δ)
      dsimp only [X₁, X₂, harperExpTotalLen, pairExpAboveCoeff] at hpoly
      rw [dirichletPolyDiag_dirichletConv hdj le_rfl hsm1 hsm2 htr1 htr2] at hpoly
      have hd1 := pair_subblock_multiExp_diag_le hk hL hα0 hα_half hΔ0 hΔ1 hpair hℓ
        (B := harperBlockAbove T₀ (2 ^ (m + 1))) fun _ => Finset.filter_subset _ _
      have hd2 := pair_sqShell_diag_hom_le (Δ := Δ) hL hα0 ℓ m (sqSmallR m)
      have hfac : (Nat.factorial (sqSmallR m) : ℝ) ≤ ((sqSmallR m : ℝ)) ^ sqSmallR m := by exact_mod_cast Nat.factorial_le_pow _
      have hdec := sqSmall_decay_le hk hm_lo
      have hpow_rew : ((sqSmallR m : ℝ) ^ sqSmallR m * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m) /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) =
          (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m := by
        rw [← mul_pow, pow_mul, ← div_pow]
      calc _ ≤ (C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) *
            ((1 + C_mv) * T₀ * ((Real.exp (C_pair * k ^ 2) * pairScale k T₀ α Δ) *
              ((sqSmallR m : ℝ) ^ sqSmallR m * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m))) :=
            mul_le_mul_of_nonneg_left (hpoly.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul hd1 (hd2.trans (mul_le_mul_of_nonneg_right hfac (by positivity)))
                (dirichletPolyDiag_nonneg _ _) (by positivity)) (by positivity))) (by positivity)
        _ = Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + C_pair * k ^ 2) * (1 + C_mv) * T₀ * pairScale k T₀ α Δ *
            (Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
              (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m) := by
            rw [← hpow_rew]; dsimp only [C_sm]
            rw [Real.exp_add (2 * k * ((m₀ : ℝ) + 80) + 2) (C_pair * k ^ 2)]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hdec (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have htail : ∑ m ∈ Finset.Icc m₀ (min m_sp m_max), (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 :=
      sum_two_rpow_neg_Icc_le_one (le_trans (by norm_num : 1 ≤ 8) (le_max_left 8 _))
    exact (mul_le_mul_of_nonneg_left htail (mul_nonneg (by positivity) hpS_nn)).trans (by rw [mul_one])
  -- Branch 3
  have hb3 : ∫ t in Set.Icc T₀ (2 * T₀), f3 t ≤
      Real.exp (180 * k ^ 2 + 120 * k + 1) * (1 + C_mv) * T₀ * pairScale k T₀ α Δ := by
    dsimp only [f3]
    rw [pair_int_finset_sum (Finset.Icc (m_sp + 1) m_max) T₀
      (fun m t => Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
        ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ)
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
          (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (sqLargeR k T₀ m))
      fun _ _ => ((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul
        (continuous_norm_dirichletPolyAt _ _)).div_const _]
    have hE2k_sqrt : Real.sqrt (∫ t in Set.Icc T₀ (2 * T₀),
        ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ)
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        Real.sqrt ((1 + C_mv) * T₀) * Real.exp (180 * k ^ 2) * (Real.log T₀) ^ (2 * k ^ 2) := by
      have hXlen : (harperExpTotalLen (2 * k) T₀ ℓ : ℝ) ≤ T₀ := (harper_multiExpLen_2k_le hk hL hℓ).trans (by
        calc T₀ ^ (1 / 100 : ℝ) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
          _ = T₀ := Real.rpow_one T₀)
      have h1 := (pair_int_poly_le hT_pos hCmv hmv (pairExpCoeff (2 * k) T₀ α Δ ℓ)
          (by have := harperExpTotalLen_ge2 hL (2 * k) ℓ; omega) hXlen).trans
        (mul_le_mul_of_nonneg_left (pair_subblock_multiExp_2k_diag_le (Δ := Δ) hk hL hα0 hα_half hℓ) (by positivity))
      refine (Real.sqrt_le_sqrt h1).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.exp_pos _).le,
        Real.sqrt_eq_rpow (Real.exp (360 * k ^ 2)), ← Real.exp_mul,
        Real.sqrt_eq_rpow ((Real.log T₀) ^ (4 * k ^ 2)), ← Real.rpow_mul (by linarith)]
      have h180 : 360 * k ^ 2 * (1 / 2 : ℝ) = 180 * k ^ 2 := by ring
      have h2k2 : 4 * k ^ 2 * (1 / 2 : ℝ) = 2 * k ^ 2 := by ring
      rw [h180, h2k2]; ring
    have hlog_pow : (Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) *
        (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))) ≤ (Real.log T₀) ^ (-1 : ℝ) := by
      have hlogT_pos : 0 < Real.log T₀ := by linarith
      rw [← Real.rpow_add hlogT_pos, ← Real.rpow_add hlogT_pos]
      exact Real.rpow_le_rpow_of_exponent_le hlogT_ge1 (by nlinarith [sq_nonneg k])
    have hterm : ∀ m ∈ Finset.Icc (m_sp + 1) m_max,
        ∫ t in Set.Icc T₀ (2 * T₀),
          Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
            ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ)
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
              (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (sqLargeR k T₀ m) ≤
        Real.exp (180 * k ^ 2 + 120 * k + 1) * (1 + C_mv) * T₀ * (Real.log T₀) ^ (-1 : ℝ) := by
      intro m hm
      have hrew : (fun t : ℝ => Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
          ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ)
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (sqLargeR k T₀ m)) =
          (fun t : ℝ => (Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (sqLargeR k T₀ m)) *
            (‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ)
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
             ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
              (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)) := by ext t; ring
      rw [hrew, integral_const_mul]
      have hcs := pair_int_cs (T₀ := T₀)
        (continuous_norm_dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ))
        (continuous_norm_dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
          (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ)))
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hsq_dec := pair_sqLarge_sqrt_decay (Δ := Δ) hk hL hα0 hCmv hmv hℓ
        (by have := (Finset.mem_Icc.mp hm).1; omega) (Finset.mem_Icc.mp hm).2
      have hrp : 0 ≤ (Real.log T₀) ^ (2 * k) := Real.rpow_nonneg (by linarith) _
      calc _ ≤ (Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k)) *
            (Real.sqrt (∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ)
              (pairExpCoeff (2 * k) T₀ α Δ ℓ) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) *
             (Real.sqrt (∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
              (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (sqLargeR k T₀ m))) := by
            refine (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
        _ ≤ (Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k)) *
            ((Real.sqrt ((1 + C_mv) * T₀) * Real.exp (180 * k ^ 2) * (Real.log T₀) ^ (2 * k ^ 2)) *
             (Real.sqrt ((1 + C_mv) * T₀) * (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hE2k_sqrt hsq_dec (by positivity) (by positivity)) (by positivity)
        _ = Real.exp (180 * k ^ 2 + 120 * k + 1) * ((1 + C_mv) * T₀) *
            ((Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) * (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10)))) := by
            have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ (1 + C_mv) * T₀)
            rw [show 180 * k ^ 2 + 120 * k + 1 = (120 * k + 1) + 180 * k ^ 2 by ring,
              Real.exp_add (120 * k + 1) (180 * k ^ 2)]
            linear_combination
              Real.exp (120 * k + 1) * Real.exp (180 * k ^ 2) *
                (Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) *
                (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))) * hsq
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hlog_pow (by positivity : 0 ≤ Real.exp (180 * k ^ 2 + 120 * k + 1) * ((1 + C_mv) * T₀))
            linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hprod1 : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀) ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one]
      calc ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀)⁻¹
          ≤ Real.log T₀ * (Real.log T₀)⁻¹ := mul_le_mul_of_nonneg_right (sqMax_card_le_log hk hL hℓ (m_sp + 1)) (by positivity)
        _ = 1 := mul_inv_cancel₀ (by linarith)
    have hps := one_le_pairScale (k := k) hT_e2 hα_half hΔ0 hΔ1
    have hbase : 0 ≤ Real.exp (180 * k ^ 2 + 120 * k + 1) * (1 + C_mv) * T₀ := by positivity
    calc _ = Real.exp (180 * k ^ 2 + 120 * k + 1) * (1 + C_mv) * T₀ *
          (((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀) ^ (-1 : ℝ)) := by ring
      _ ≤ Real.exp (180 * k ^ 2 + 120 * k + 1) * (1 + C_mv) * T₀ * 1 := mul_le_mul_of_nonneg_left hprod1 hbase
      _ ≤ Real.exp (180 * k ^ 2 + 120 * k + 1) * (1 + C_mv) * T₀ * pairScale k T₀ α Δ := mul_le_mul_of_nonneg_left hps hbase
  rw [hsplit]; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `1 ≤ pairScale 2 (exp 2) (1/2) (1/2)`. -/
example : (1 : ℝ) ≤ pairScale 2 (Real.exp 2) (1 / 2) (1 / 2) :=
  one_le_pairScale le_rfl le_rfl (by norm_num) (by norm_num)

end ZeroHardGapAH.ShiftedHarper
