/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperRegion2

/-!
# Paper B2-2 Unified (`W2A`) — Pair-Shifted Regions 3–4 & Master Integral Bound (`ShiftedHarperEval`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input structures):
evaluates Regions 3 (`S(0)` small-`G`) and 4 (`S(0)` Soundararajan `V`-slices) of
`pairHarperMajorantTotal` in `L²([T₀, 2T₀])` and combines Regions 1–4 in
`pair_harper_continuous_integral_bound`.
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

/-! ## 3. Regions 3 & 4 (`S(0)`) Bounds and Master Continuous Integral Theorem -/

private lemma pair_region3_bound {k C_sl C_maj T₀ α Δ C_mv : ℝ}
    (hk : 0 < k) (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (hΔ0 : 0 < |Δ|) (hΔ1 : |Δ| ≤ 1) (hCmv : 0 < C_mv)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X →
      ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (T₀ + C_mv * (X : ℝ)) * dirichletPolyDiag X a) :
    ∫ t in Set.Icc T₀ (2 * T₀),
      Real.exp (2 * k * s0V0 k T₀) * ∑ ℓ ∈ Finset.range (harperI (harperBetaMax k C_sl) T₀),
        ‖pairHarperF T₀ α Δ ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ 0) /
          (harperA T₀ 0) ^ (2 * harperM T₀ 0) ≤
      (1 + C_mv) * T₀ * pairScale k T₀ α Δ := by
  have hT := hL.hT_ee1
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hT.le
  have hlogT1 : 1 ≤ Real.log T₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans (Real.exp_le_exp.mpr (by norm_num)) hT_e2)
  set I := harperI (harperBetaMax k C_sl) T₀; set m0 := harperM T₀ 0
  have hI0 : 0 < I := lt_of_lt_of_le (by norm_num) hL.hI_ge2
  rw [integral_const_mul, pair_int_finset_sum (Finset.range I) T₀
    (fun ℓ t => ‖pairHarperF T₀ α Δ ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * m0) / (harperA T₀ 0) ^ (2 * m0))
    fun ℓ _ => ((continuous_pairHarperF_norm T₀ α Δ ℓ 0).pow _).div_const _]
  have hterm : ∀ ℓ ∈ Finset.range I,
      ∫ t in Set.Icc T₀ (2 * T₀),
        ‖pairHarperF T₀ α Δ ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * m0) / (harperA T₀ 0) ^ (2 * m0) ≤
      Real.log T₀ * ((1 + C_mv) * T₀) * (((m0 : ℝ) * (2 * Real.log (Real.log T₀))) / (harperA T₀ 0) ^ 2) ^ m0 := by
    intro ℓ _
    let X := ⌊harperCutoff T₀ 0⌋₊ ^ m0
    let a := blockHomCoeff (harperBlock T₀ 0) m0 (pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ)
    have hrew : (fun t : ℝ => ‖pairHarperF T₀ α Δ ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * m0) /
        (harperA T₀ 0) ^ (2 * m0)) = fun t : ℝ => ((harperA T₀ 0) ^ (2 * m0))⁻¹ *
          ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      ext t; rw [pairHarperF_pow_eq_dirichletPolyAt (hL.hcutoff_ge2 0) m0, norm_pow, ← pow_mul, mul_comm m0 2]; ring
    rw [hrew, integral_const_mul]
    have hX1 : 1 ≤ X := Nat.one_le_pow m0 _ (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 0]))
    have hXlen : (X : ℝ) ≤ T₀ := (harper_badBlock_len_le hT 0 (hL.hcutoff_ge2 0)).trans (by
      calc T₀ ^ (1 / 20 : ℝ) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
        _ = T₀ := Real.rpow_one T₀)
    have hXhom : ∀ n, isSmoothOn (harperBlock T₀ 0) n → n.primeFactorsList.length ≤ m0 → n ≤ X :=
      fun n hsm hlen => smooth_len_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 0])) hsm hlen
    have hdiag : dirichletPolyDiag X a ≤ (m0 : ℝ) ^ m0 * (2 * Real.log (Real.log T₀)) ^ m0 := by
      have hfac : (Nat.factorial m0 : ℝ) ≤ (m0 : ℝ) ^ m0 := by exact_mod_cast Nat.factorial_le_pow m0
      exact (dirichletPolyDiag_blockHom_le (harperBlock_prime T₀ 0) m0 X _ hXhom).trans
        (mul_le_mul hfac (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
          (pair_prime_diag_le_two_ll hL hα0 (hL.hcutoff_ge2 0) (hL.hcutoff_le_T hk hI0)
            (hL.hcutoff_ge2 ℓ) (harperCutoff_mono hT (Nat.zero_le ℓ))) _) (by positivity) (by positivity))
    have hA_pos : 0 < harperA T₀ 0 := Real.rpow_pos_of_pos (harperBeta_pos hT 0) _
    have hpoly := (pair_int_poly_le hT_pos hCmv hmv a hX1 hXlen).trans (mul_le_mul_of_nonneg_left hdiag (by positivity))
    have h1 := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ ((harperA T₀ 0) ^ (2 * m0))⁻¹)
    have hll_nn : 0 ≤ Real.log (Real.log T₀) := by linarith [hL.hll_ge2]
    have hrew2 : ((harperA T₀ 0) ^ (2 * m0))⁻¹ * ((1 + C_mv) * T₀ * ((m0 : ℝ) ^ m0 * (2 * Real.log (Real.log T₀)) ^ m0)) =
        1 * ((1 + C_mv) * T₀) * (((m0 : ℝ) * (2 * Real.log (Real.log T₀))) / (harperA T₀ 0) ^ 2) ^ m0 := by
      rw [div_pow, mul_pow, pow_mul]; ring
    rw [hrew2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlogT1 (by positivity)) (by positivity))
  have hll_1000 : 1000 * (k + 1) ≤ Real.log (Real.log T₀) := by
    have h2 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have h3 : 10 * (k + 1) ≤ (k ^ 2 + k + 10) ^ 2 := by nlinarith [sq_nonneg k]
    nlinarith [hL.hll_big_sq]
  have hdec := s0_small_decay_le hk hT hll_1000 hL.hbm_ll
  calc _ ≤ Real.exp (2 * k * s0V0 k T₀) * ∑ _ℓ ∈ Finset.range I,
        Real.log T₀ * ((1 + C_mv) * T₀) * (((m0 : ℝ) * (2 * Real.log (Real.log T₀))) / (harperA T₀ 0) ^ 2) ^ m0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (Real.exp_pos _).le
    _ = ((1 + C_mv) * T₀) * (Real.log T₀ * Real.exp (2 * k * s0V0 k T₀) * (I : ℝ) *
          (((m0 : ℝ) * (2 * Real.log (Real.log T₀))) / (harperA T₀ 0) ^ 2) ^ m0) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((1 + C_mv) * T₀) * 1 := mul_le_mul_of_nonneg_left hdec (by positivity)
    _ ≤ ((1 + C_mv) * T₀) * pairScale k T₀ α Δ :=
        mul_le_mul_of_nonneg_left (one_le_pairScale hT_e2 hα_half hΔ0 hΔ1) (by positivity)

private lemma pair_region4_bound {k C_sl C_maj T₀ α Δ C_mv : ℝ}
    (hk : 0 < k) (hCsl : 1 ≤ C_sl) (hL : HarperLargeT k C_sl C_maj T₀)
    (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2) (hΔ0 : 0 < |Δ|) (hΔ1 : |Δ| ≤ 1) (hCmv : 0 < C_mv)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X →
      ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (T₀ + C_mv * (X : ℝ)) * dirichletPolyDiag X a) :
    ∫ t in Set.Icc T₀ (2 * T₀),
      ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
        Real.exp (2 * k * ((V : ℝ) + 1)) *
          (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
              (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeCoeff (s0Cutoff C_sl T₀ V) α Δ))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
           ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
              (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V)) ≤
      2 * (1 + C_mv) * T₀ * pairScale k T₀ α Δ := by
  have hT := hL.hT_ee1
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hT.le
  have hlogT1 : 1 ≤ Real.log T₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans (Real.exp_le_exp.mpr (by norm_num)) hT_e2)
  have hfl_ge1 : 1 ≤ ⌊s0V0 k T₀⌋₊ := Nat.le_floor (by
    have : (1000 : ℝ) ≤ s0V0 k T₀ / 2 := le_trans (le_max_left _ _) hL.hV0_big; norm_num; linarith)
  rw [pair_int_finset_sum (Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊) T₀
    (fun V t => Real.exp (2 * k * ((V : ℝ) + 1)) *
      (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeCoeff (s0Cutoff C_sl T₀ V) α Δ))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
       ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V)))
    fun _ _ => continuous_const.mul
      (((continuous_norm_sq_dirichletPolyAt _ _).div_const _).add ((continuous_norm_sq_dirichletPolyAt _ _).div_const _))]
  have hterm : ∀ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
      ∫ t in Set.Icc T₀ (2 * T₀), Real.exp (2 * k * ((V : ℝ) + 1)) *
        (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
            (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeCoeff (s0Cutoff C_sl T₀ V) α Δ))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
         ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
            (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V)) ≤
      (2 * (1 + C_mv) * T₀) * Real.exp (-(V : ℝ)) := by
    intro V hV
    obtain ⟨hV_lo, hV_hi⟩ := Finset.mem_Icc.mp hV
    have hV_ge_half : s0V0 k T₀ / 2 ≤ (V : ℝ) := by
      have h1 : s0V0 k T₀ - 1 < (⌊s0V0 k T₀⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (s0V0 k T₀)]
      have h2 : (⌊s0V0 k T₀⌋₊ : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_lo
      have h3 : (1000 : ℝ) ≤ s0V0 k T₀ / 2 := le_trans (le_max_left _ _) hL.hV0_big
      linarith
    have hV_160 : 160 * C_sl ≤ (V : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hL.hV0_big.trans hV_ge_half)
    have hV1 : 1 ≤ V := le_trans hfl_ge1 hV_lo
    have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV1
    have hxV2 : 2 ≤ s0Cutoff C_sl T₀ V := by
      have hV_le : (V : ℝ) ≤ s0VMax C_sl T₀ + 1 := by
        have h1 : (V : ℝ) ≤ (⌈s0VMax C_sl T₀⌉₊ : ℝ) := by exact_mod_cast hV_hi
        have h2 := Nat.ceil_lt_add_one (by unfold s0VMax; have := hL.hll_ge2; positivity : 0 ≤ s0VMax C_sl T₀)
        linarith
      have hxV_e4 : Real.exp 4 ≤ s0Cutoff C_sl T₀ V := by
        unfold s0Cutoff; rw [Real.rpow_def_of_pos hT_pos]; apply Real.exp_le_exp.mpr
        have h1 : 4 * C_sl * Real.log T₀ / (s0VMax C_sl T₀ + 2) ≤ 4 * C_sl * Real.log T₀ / (V : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hV_pos (by linarith)
        have hrew : Real.log T₀ * (4 * C_sl / (V : ℝ)) = 4 * C_sl * Real.log T₀ / (V : ℝ) := by ring
        linarith [hL.hVmax_cut]
      exact le_trans (le_trans (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) (Real.exp_le_exp.mpr (by norm_num))) hxV_e4
    have hxV_le_T : s0Cutoff C_sl T₀ V ≤ T₀ := by
      unfold s0Cutoff
      calc T₀ ^ (4 * C_sl / (V : ℝ)) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 ((div_le_one hV_pos).mpr (by linarith))
        _ = T₀ := Real.rpow_one T₀
    let rV := s0Power C_sl V; let XV := ⌊s0Cutoff C_sl T₀ V⌋₊ ^ rV
    have hX1 : 1 ≤ XV := Nat.one_le_pow rV _ (Nat.le_floor (by norm_num; linarith))
    have hXlen : (XV : ℝ) ≤ T₀ := (s0Len_le (by linarith) hT hV1).trans (by
      calc T₀ ^ (1 / 20 : ℝ) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
        _ = T₀ := Real.rpow_one T₀)
    let aP := blockHomCoeff (s0PrimeBlock C_sl T₀ V) rV (pairPrimeCoeff (s0Cutoff C_sl T₀ V) α Δ)
    let aQ := sqHomCoeff (s0SqTailBlock C_sl T₀ V) rV (pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ)
    have hfac : (Nat.factorial rV : ℝ) ≤ (rV : ℝ) ^ rV := by exact_mod_cast Nat.factorial_le_pow rV
    have hdP : dirichletPolyDiag XV aP ≤ (rV : ℝ) ^ rV * (2 * Real.log (Real.log T₀)) ^ rV :=
      (dirichletPolyDiag_blockHom_le (s0PrimeBlock_prime C_sl T₀ V) rV XV _ fun n hsm hlen =>
        smooth_len_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.le_floor (by norm_num; linarith)) hsm hlen).trans
        (mul_le_mul hfac (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
          (pair_prime_diag_le_two_ll hL hα0 hxV2 hxV_le_T hxV2 le_rfl) _) (by positivity) (by positivity))
    have hdQ : dirichletPolyDiag XV aQ ≤ (rV : ℝ) ^ rV * (1 / (V : ℝ) ^ 2) ^ rV := by
      have hXQ : ∀ q, isSmoothOn (s0SqTailBlock C_sl T₀ V) q → q.primeFactorsList.length ≤ rV → q ^ 2 ≤ XV := by
        intro q hsm hlen
        have hsq_le : ⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊ ^ 2 ≤ ⌊s0Cutoff C_sl T₀ V⌋₊ := Nat.le_floor (by
          push_cast; calc (⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊ : ℝ) ^ 2 ≤ (Real.sqrt (s0Cutoff C_sl T₀ V)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2
            _ = s0Cutoff C_sl T₀ V := Real.sq_sqrt (by linarith))
        have hq := smooth_len_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.le_floor (by push_cast; rw [Real.le_sqrt zero_le_one (by linarith)]; linarith)) hsm hlen
        calc q ^ 2 ≤ (⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊ ^ rV) ^ 2 := Nat.pow_le_pow_left hq 2
          _ = (⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊ ^ 2) ^ rV := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ XV := Nat.pow_le_pow_left hsq_le rV
      have hsq_sum : ∑ p ∈ s0SqTailBlock C_sl T₀ V, ‖pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ p‖ ^ 2 / (p : ℝ) ^ 2 ≤
          1 / (V : ℝ) ^ 2 := by
        have hterm_q : ∀ p ∈ s0SqTailBlock C_sl T₀ V,
            ‖pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ p‖ ^ 2 / (p : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * (1 / (p : ℝ) ^ 2) := fun p hp => by
          have hmem := Finset.mem_filter.mp hp
          have hc := (norm_pairPrimeSqCoeff_le_cc (x := s0Cutoff C_sl T₀ V) (α := α) (Δ := Δ) hmem.2.one_le).trans
            (norm_ccPrimeSqCoeff_le hxV2 hα0 hmem.2.two_le (Finset.mem_Ioc.mp hmem.1).2)
          have hc2 : ‖pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ p‖ ^ 2 ≤ 1 / 4 := by
            have := norm_nonneg (pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ p); nlinarith
          rw [show (1 / 4 : ℝ) * (1 / (p : ℝ) ^ 2) = (1 / 4) / (p : ℝ) ^ 2 by ring]
          exact div_le_div_of_nonneg_right hc2 (sq_nonneg _)
        calc _ ≤ (1 / 4 : ℝ) * ∑ p ∈ s0SqTailBlock C_sl T₀ V, 1 / (p : ℝ) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_q
          _ ≤ (1 / 4 : ℝ) * ∑ p ∈ Finset.Ioc (V ^ 2) ⌊Real.sqrt (s0Cutoff C_sl T₀ V)⌋₊, 1 / (p : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity) (by norm_num)
          _ ≤ (1 / 4 : ℝ) * (1 / ((V ^ 2 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le (a := V ^ 2) (by nlinarith)) (by norm_num)
          _ ≤ 1 / (V : ℝ) ^ 2 := by rw [Nat.cast_pow]; rw [show (1 / 4 : ℝ) * (1 / (V : ℝ) ^ 2) = (1 / 4) / (V : ℝ) ^ 2 by ring]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      exact (dirichletPolyDiag_sqHom_le (s0SqTailBlock_prime C_sl T₀ V) rV XV _ hXQ).trans
        (mul_le_mul hfac (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsq_sum _) (by positivity) (by positivity))
    rw [integral_const_mul, integral_add ((continuous_norm_sq_dirichletPolyAt XV aP).div_const _).continuousOn.integrableOn_Icc
      ((continuous_norm_sq_dirichletPolyAt XV aQ).div_const _).continuousOn.integrableOn_Icc]
    have hP_ev : ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt XV aP (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * rV) ≤
        Real.log T₀ * ((1 + C_mv) * T₀) * (((rV : ℝ) * (2 * Real.log (Real.log T₀))) / ((V : ℝ) / 4) ^ 2) ^ rV := by
      rw [integral_div]
      have h1 := div_le_div_of_nonneg_right ((pair_int_poly_le hT_pos hCmv hmv aP hX1 hXlen).trans
        (mul_le_mul_of_nonneg_left hdP (by positivity))) (by positivity : 0 ≤ ((V : ℝ) / 4) ^ (2 * rV))
      have hrew : (1 + C_mv) * T₀ * ((rV : ℝ) ^ rV * (2 * Real.log (Real.log T₀)) ^ rV) / ((V : ℝ) / 4) ^ (2 * rV) =
          1 * ((1 + C_mv) * T₀) * (((rV : ℝ) * (2 * Real.log (Real.log T₀))) / ((V : ℝ) / 4) ^ 2) ^ rV := by
        conv_rhs => rw [div_pow, mul_pow, ← pow_mul]
        ring
      rw [hrew] at h1
      have hll_nn : 0 ≤ Real.log (Real.log T₀) := by linarith [hL.hll_ge2]
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlogT1 (by positivity)) (by positivity))
    have hQ_ev : ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt XV aQ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * rV) ≤
        Real.log T₀ * ((1 + C_mv) * T₀) * (((rV : ℝ) * (1 / (V : ℝ) ^ 2)) / ((V : ℝ) / 8) ^ 2) ^ rV := by
      rw [integral_div]
      have h1 := div_le_div_of_nonneg_right ((pair_int_poly_le hT_pos hCmv hmv aQ hX1 hXlen).trans
        (mul_le_mul_of_nonneg_left hdQ (by positivity))) (by positivity : 0 ≤ ((V : ℝ) / 8) ^ (2 * rV))
      have hrew : (1 + C_mv) * T₀ * ((rV : ℝ) ^ rV * (1 / (V : ℝ) ^ 2) ^ rV) / ((V : ℝ) / 8) ^ (2 * rV) =
          1 * ((1 + C_mv) * T₀) * (((rV : ℝ) * (1 / (V : ℝ) ^ 2)) / ((V : ℝ) / 8) ^ 2) ^ rV := by
        conv_rhs => rw [div_pow, mul_pow, ← pow_mul]
        ring
      rw [hrew] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlogT1 (by positivity)) (by positivity))
    have hdec := s0_large_decay_le hk hCsl hT hL.hll_big_s0 hV_ge_half hV_160
    calc _ ≤ ((1 + C_mv) * T₀) * (Real.log T₀ * Real.exp (2 * k * ((V : ℝ) + 1)) *
          ((((rV : ℝ) * (2 * Real.log (Real.log T₀))) / ((V : ℝ) / 4) ^ 2) ^ rV +
           (((rV : ℝ) * (1 / (V : ℝ) ^ 2)) / ((V : ℝ) / 8) ^ 2) ^ rV)) := by
          have := mul_le_mul_of_nonneg_left (add_le_add hP_ev hQ_ev) (Real.exp_pos (2 * k * ((V : ℝ) + 1))).le
          linarith
      _ ≤ ((1 + C_mv) * T₀) * (2 * Real.exp (-(V : ℝ))) := mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  calc (2 * (1 + C_mv) * T₀) * ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊, Real.exp (-(V : ℝ))
      ≤ (2 * (1 + C_mv) * T₀) * 1 := mul_le_mul_of_nonneg_left (sum_exp_neg_Icc_le_one hfl_ge1) (by positivity)
    _ ≤ (2 * (1 + C_mv) * T₀) * pairScale k T₀ α Δ :=
        mul_le_mul_of_nonneg_left (one_le_pairScale hT_e2 hα_half hΔ0 hΔ1) (by positivity)

/-- **Master Continuous `L²([T₀, 2T₀])` Integral Bound for `pairHarperMajorantTotal`:**
Evaluates all 4 regions of `pairHarperMajorantTotal` in `L²([T₀, 2T₀])` with exact two-point scale
`pairScale k T₀ α Δ = (logScale T₀ α)^{k²/2} * (min (logScale T₀ α) |Δ|⁻¹)^{k²/2}`. -/
theorem pair_harper_continuous_integral_bound {k C_sl C_maj : ℝ}
    (hk : 0 < k) (hCsl : 1 ≤ C_sl) :
    ∃ C_eval : ℝ, 0 < C_eval ∧
      ∀ {T₀ α Δ : ℝ}, HarperLargeT k C_sl C_maj T₀ →
        0 ≤ α → α ≤ 1 / 2 → 0 < |Δ| → |Δ| ≤ 1 →
        ∫ t in Set.Icc T₀ (2 * T₀), pairHarperMajorantTotal k C_sl C_maj T₀ α Δ t ≤
          C_eval * T₀ * pairScale k T₀ α Δ := by
  obtain ⟨C_mv, hCmv, hmv⟩ := cont_dirichletPolyAt_l2_bound
  obtain ⟨C_pair, hCpair, hpair⟩ := pair_diag_blocks_le
  set C_sq : ℝ := 2 * Real.exp (2 * k * ((sqStart k : ℝ) + 80) + 2 + C_pair * k ^ 2) +
    Real.exp (180 * k ^ 2 + 120 * k + 1)
  set C_eval : ℝ := ((Real.exp (2 * k * (6 + C_maj + 20 * C_sl / harperBetaMax k C_sl)) +
    Real.exp (2 * k * (6 + C_maj))) * C_sq + 3) * (1 + C_mv)
  refine ⟨C_eval, by positivity, fun {T₀ α Δ} hL hα0 hα_half hΔ0 hΔ1 => ?_⟩
  have hT := hL.hT_ee1
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hT.le
  set I := harperI (harperBetaMax k C_sl) T₀
  have hmvT : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X →
      ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (T₀ + C_mv * (X : ℝ)) * dirichletPolyDiag X a := fun X a hX => hmv X a T₀ hX hT_pos
  -- Split `pairHarperMajorantTotal` into 4 continuous summands
  set r1 : ℝ → ℝ := fun t => Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (I - 1))) *
    pairSqMajorantAt k T₀ α Δ (I - 1) t
  set r2 : ℝ → ℝ := fun t => ∑ j ∈ Finset.Ico 1 I, ∑ ℓ_bad ∈ Finset.Ico j I,
    Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
      (‖pairHarperF T₀ α Δ ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
        (harperA T₀ j) ^ (2 * harperM T₀ j)) * pairSqMajorantAt k T₀ α Δ (j - 1) t
  set r3 : ℝ → ℝ := fun t => Real.exp (2 * k * s0V0 k T₀) * ∑ ℓ ∈ Finset.range I,
    ‖pairHarperF T₀ α Δ ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ 0) /
      (harperA T₀ 0) ^ (2 * harperM T₀ 0)
  set r4 : ℝ → ℝ := fun t => ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
    Real.exp (2 * k * ((V : ℝ) + 1)) *
      (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeCoeff (s0Cutoff C_sl T₀ V) α Δ))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
       ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V))
  have hc1 : Continuous r1 := continuous_const.mul (continuous_pairSqMajorantAt _ _ _ _ _)
  have hc2 : Continuous r2 := continuous_finset_sum_real _ _ fun j _ => continuous_finset_sum_real _ _ fun ℓ _ =>
    (continuous_const.mul (((continuous_pairHarperF_norm T₀ α Δ ℓ j).pow _).div_const _)).mul
      (continuous_pairSqMajorantAt _ _ _ _ _)
  have hc3 : Continuous r3 := continuous_const.mul (continuous_finset_sum_real (Finset.range I)
    (fun ℓ t => ‖pairHarperF T₀ α Δ ℓ 0 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ 0) /
      (harperA T₀ 0) ^ (2 * harperM T₀ 0))
    fun ℓ _ => ((continuous_pairHarperF_norm T₀ α Δ ℓ 0).pow _).div_const _)
  have hc4 : Continuous r4 := continuous_finset_sum_real _ _ fun _ _ => continuous_const.mul
    (((continuous_norm_sq_dirichletPolyAt _ _).div_const _).add ((continuous_norm_sq_dirichletPolyAt _ _).div_const _))
  have hsplit : ∫ t in Set.Icc T₀ (2 * T₀), pairHarperMajorantTotal k C_sl C_maj T₀ α Δ t =
      (∫ t in Set.Icc T₀ (2 * T₀), r1 t) + (∫ t in Set.Icc T₀ (2 * T₀), r2 t) +
      (∫ t in Set.Icc T₀ (2 * T₀), r3 t) + (∫ t in Set.Icc T₀ (2 * T₀), r4 t) := by
    have hfun : pairHarperMajorantTotal k C_sl C_maj T₀ α Δ = fun t => ((r1 t + r2 t) + r3 t) + r4 t := rfl
    have hc12 : Continuous (fun t => r1 t + r2 t) := hc1.add hc2
    have hc123 : Continuous (fun t => (r1 t + r2 t) + r3 t) := hc12.add hc3
    rw [hfun]
    dsimp only
    rw [integral_add hc123.continuousOn.integrableOn_Icc hc4.continuousOn.integrableOn_Icc,
      integral_add hc12.continuousOn.integrableOn_Icc hc3.continuousOn.integrableOn_Icc,
      integral_add hc1.continuousOn.integrableOn_Icc hc2.continuousOn.integrableOn_Icc]
  have hps_nn : 0 ≤ pairScale k T₀ α Δ := le_trans zero_le_one (one_le_pairScale hT_e2 hα_half hΔ0 hΔ1)
  -- Region 1
  have hr1 : ∫ t in Set.Icc T₀ (2 * T₀), r1 t ≤
      Real.exp (2 * k * (6 + C_maj + 20 * C_sl / harperBetaMax k C_sl)) * C_sq * (1 + C_mv) * T₀ * pairScale k T₀ α Δ := by
    dsimp only [r1]; rw [integral_const_mul]
    have hlast := harperBeta_last_gt (harperBetaMax_pos hk) hT hL.hbm_ll
    have hβ_inv : C_sl / harperBeta T₀ (I - 1) ≤ 20 * C_sl / harperBetaMax k C_sl := by
      have h1 : harperBetaMax k C_sl / 20 < harperBeta T₀ (I - 1) := hlast
      rw [div_le_div_iff₀ (harperBeta_pos hT (I - 1)) (harperBetaMax_pos hk)]
      nlinarith [harperBetaMax_pos (C_sl := C_sl) hk, hCsl]
    have hexp_le : Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (I - 1))) ≤
        Real.exp (2 * k * (6 + C_maj + 20 * C_sl / harperBetaMax k C_sl)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hI2 := hL.hI_ge2
    have hsq := pair_eval_sqMajorantAt_le hk hL hα0 hα_half hΔ0 hΔ1 hCmv hmvT hpair (ℓ := I - 1) (by omega)
    exact (mul_le_mul hexp_le hsq (setIntegral_nonneg measurableSet_Icc fun _ _ => pairSqMajorantAt_nonneg (by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]) _ _) (Real.exp_pos _).le).trans_eq (by ring)
  -- Region 2
  have hr2 : ∫ t in Set.Icc T₀ (2 * T₀), r2 t ≤
      Real.exp (2 * k * (6 + C_maj)) * C_sq * (1 + C_mv) * T₀ * pairScale k T₀ α Δ := by
    dsimp only [r2]
    rw [pair_int_finset_sum (Finset.Ico 1 I) T₀
      (fun j t => ∑ ℓ_bad ∈ Finset.Ico j I,
        Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
          (‖pairHarperF T₀ α Δ ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
            (harperA T₀ j) ^ (2 * harperM T₀ j)) * pairSqMajorantAt k T₀ α Δ (j - 1) t)
      fun j _ => continuous_finset_sum_real _ _ fun ℓ _ =>
        (continuous_const.mul (((continuous_pairHarperF_norm T₀ α Δ ℓ j).pow _).div_const _)).mul
          (continuous_pairSqMajorantAt _ _ _ _ _)]
    have hinner : ∀ j ∈ Finset.Ico 1 I,
        ∫ t in Set.Icc T₀ (2 * T₀), ∑ ℓ_bad ∈ Finset.Ico j I,
          Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
            (‖pairHarperF T₀ α Δ ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
              (harperA T₀ j) ^ (2 * harperM T₀ j)) * pairSqMajorantAt k T₀ α Δ (j - 1) t ≤
        ∑ _ℓ ∈ Finset.Ico j I, (Real.exp (2 * k * (6 + C_maj)) * C_sq * (1 + C_mv) * T₀ * pairScale k T₀ α Δ) *
          Real.exp (-5 / harperBeta T₀ j) := fun j hj => by
      rw [pair_int_finset_sum (Finset.Ico j I) T₀
        (fun ℓ_bad t => Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
          (‖pairHarperF T₀ α Δ ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
            (harperA T₀ j) ^ (2 * harperM T₀ j)) * pairSqMajorantAt k T₀ α Δ (j - 1) t)
        fun ℓ _ => (continuous_const.mul (((continuous_pairHarperF_norm T₀ α Δ ℓ j).pow _).div_const _)).mul
          (continuous_pairSqMajorantAt _ _ _ _ _)]
      exact Finset.sum_le_sum fun ℓ hℓ => pair_region2_term_bound hk hCsl hL hα0 hα_half hΔ0 hΔ1 hCmv hmvT hpair
        (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hℓ).1 (Finset.mem_Ico.mp hℓ).2
    calc _ ≤ ∑ j ∈ Finset.Ico 1 I, ∑ _ℓ ∈ Finset.Ico j I,
          (Real.exp (2 * k * (6 + C_maj)) * C_sq * (1 + C_mv) * T₀ * pairScale k T₀ α Δ) * Real.exp (-5 / harperBeta T₀ j) :=
          Finset.sum_le_sum hinner
      _ = (Real.exp (2 * k * (6 + C_maj)) * C_sq * (1 + C_mv) * T₀ * pairScale k T₀ α Δ) *
          ∑ j ∈ Finset.Ico 1 I, ∑ _ℓ ∈ Finset.Ico j I, Real.exp (-5 / harperBeta T₀ j) := by simp_rw [← Finset.mul_sum]
      _ ≤ _ * 1 := mul_le_mul_of_nonneg_left (harper_double_sum_exp_decay hk hL) (by positivity)
      _ = _ := mul_one _
  have hr3 := pair_region3_bound (Δ := Δ) hk hL hα0 hα_half hΔ0 hΔ1 hCmv hmvT
  have hr4 := pair_region4_bound (Δ := Δ) hk hCsl hL hα0 hα_half hΔ0 hΔ1 hCmv hmvT
  rw [hsplit]
  dsimp only [C_eval]
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `pair_harper_continuous_integral_bound` yields a positive constant `C_eval`
at `k = 2, C_sl = 2, C_maj = 1`. -/
example : ∃ C_eval : ℝ, 0 < C_eval := by
  obtain ⟨C_eval, hC, _⟩ := pair_harper_continuous_integral_bound (k := 2) (C_sl := 2) (C_maj := 1)
    (by norm_num) (by norm_num)
  exact ⟨C_eval, hC⟩

end ZeroHardGapAH.ShiftedHarper
