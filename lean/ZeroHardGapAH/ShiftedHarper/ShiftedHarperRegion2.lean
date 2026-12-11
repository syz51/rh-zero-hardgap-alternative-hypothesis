/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperDiags

/-!
# Paper B2-2 Unified (`W2A`) — Pair-Shifted Region 2 (`S_hol`) Integral Bound (`ShiftedHarperRegion2`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input structures):
proves the pair-shifted `L²([T₀, 2T₀])` Region 2 (`S_hol(j, ℓ)`) term bound `pair_region2_term_bound`
alongside `pairHarperF_pow_eq_dirichletPolyAt` and `pair_prime_diag_le_two_ll`.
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

/-! ## 1. Auxiliary Helpers for `pairHarperF` Powers & Prime Diagonals -/

lemma pairHarperF_pow_eq_dirichletPolyAt {T₀ α Δ : ℝ} {j ℓ_bad : ℕ}
    (hx2 : 2 ≤ harperCutoff T₀ j) (m : ℕ) (s : ℂ) :
    dirichletPolyAt (⌊harperCutoff T₀ j⌋₊ ^ m)
      (blockHomCoeff (harperBlock T₀ j) m (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ)) s =
      (pairHarperF T₀ α Δ ℓ_bad j s) ^ m := by
  have h1 : 1 ≤ ⌊harperCutoff T₀ j⌋₊ := Nat.le_floor (by norm_num; linarith)
  refine (dirichletPolyAt_blockHom_eq (harperBlock_prime T₀ j) m (⌊harperCutoff T₀ j⌋₊ ^ m)
    (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ) s ?_).trans rfl
  intro n hsm hlen
  refine smooth_len_le_pow (fun p hp => ?_) h1 hsm hlen
  cases j with
  | zero => exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  | succ j' => exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2

lemma pair_prime_diag_le_two_ll {k C_sl C_maj T₀ α Δ x : ℝ}
    (hL : HarperLargeT k C_sl C_maj T₀) (hα0 : 0 ≤ α) (hx2 : 2 ≤ x) (hxT : x ≤ T₀)
    {y : ℝ} (hy2 : 2 ≤ y) (hxy : x ≤ y) :
    ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, ‖pairPrimeCoeff y α Δ p‖ ^ 2 / (p : ℝ) ≤
      2 * Real.log (Real.log T₀) := by
  have hll_le : Real.log (Real.log x) ≤ Real.log (Real.log T₀) :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hxT)
  have h64 : 64 ≤ Real.log (Real.log T₀) := by
    have h2 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have h3 : (1 : ℝ) ≤ (k ^ 2 + k + 10) ^ 2 := by nlinarith [sq_nonneg (k + 1 / 2)]
    nlinarith [hL.hll_big_sq]
  have hterm : ∀ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
      ‖pairPrimeCoeff y α Δ p‖ ^ 2 / (p : ℝ) ≤ (1 : ℝ) / (p : ℝ) := fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    have hIcc := Finset.mem_Icc.mp hmem.1
    have hc := (norm_pairPrimeCoeff_le_cc (x := y) (α := α) (Δ := Δ) hmem.2.one_le).trans
      (norm_ccPrimeCoeff_le_one hy2 hα0 hmem.2.two_le (hIcc.2.trans (Nat.floor_mono hxy)))
    have hc2 : ‖pairPrimeCoeff y α Δ p‖ ^ 2 ≤ 1 := by have := norm_nonneg (pairPrimeCoeff y α Δ p); nlinarith
    exact div_le_div_of_nonneg_right hc2 (Nat.cast_nonneg p)
  exact ((Finset.sum_le_sum hterm).trans (sum_inv_prime_le hx2)).trans (by linarith)

/-! ## 2. Region 2 (`S_hol(j, ℓ)`) Bound -/

theorem pair_region2_term_bound {k C_sl C_maj T₀ α Δ C_mv C_pair : ℝ}
    (hk : 0 < k) (hCsl : 1 ≤ C_sl) (hL : HarperLargeT k C_sl C_maj T₀)
    (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2) (hΔ0 : 0 < |Δ|) (hΔ1 : |Δ| ≤ 1) (hCmv : 0 < C_mv)
    (hmv : ∀ (X : ℕ) (a : ℕ → ℂ), 1 ≤ X →
      ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
        (T₀ + C_mv * (X : ℝ)) * dirichletPolyDiag X a)
    (hpair : ∀ {T x a d : ℝ}, Real.exp 4 ≤ T → 2 ≤ x → x ≤ T → 0 ≤ a → a ≤ 1 / 2 → 0 < |d| → |d| ≤ 1 →
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, ‖pairPrimeCoeff x a d p‖ ^ 2 / (p : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (logScale T a) + (1 / 2 : ℝ) * Real.log (min (logScale T a) (|d|⁻¹)) + C_pair)
    {j ℓ_bad : ℕ} (hj1 : 1 ≤ j) (hjℓ : j ≤ ℓ_bad) (hℓ_bad : ℓ_bad < harperI (harperBetaMax k C_sl) T₀) :
    ∫ t in Set.Icc T₀ (2 * T₀),
      Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
        (‖pairHarperF T₀ α Δ ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * harperM T₀ j) /
          (harperA T₀ j) ^ (2 * harperM T₀ j)) *
        pairSqMajorantAt k T₀ α Δ (j - 1) t ≤
      Real.exp (2 * k * (6 + C_maj)) *
        (2 * Real.exp (2 * k * ((sqStart k : ℝ) + 80) + 2 + C_pair * k ^ 2) +
         Real.exp (180 * k ^ 2 + 120 * k + 1)) *
        (1 + C_mv) * T₀ * pairScale k T₀ α Δ * Real.exp (-5 / harperBeta T₀ j) := by
  have hT := hL.hT_ee1
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1)]
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])) hT.le
  have hlogT_ge1 : 1 ≤ Real.log T₀ := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (le_trans (Real.exp_le_exp.mpr (by norm_num)) hT_e2)
  have hj_lt : j < harperI (harperBetaMax k C_sl) T₀ := lt_of_le_of_lt hjℓ hℓ_bad
  have hjm1_lt : j - 1 < harperI (harperBetaMax k C_sl) T₀ := lt_of_le_of_lt (Nat.sub_le j 1) hj_lt
  have hjm1_add : j - 1 + 1 = j := by omega
  have hA_pos : 0 < harperA T₀ j := Real.rpow_pos_of_pos (harperBeta_pos hT j) _
  have hβ_inv := harperBeta_sub_one_inv hT hj1
  have hexp_split : Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) =
      Real.exp (2 * k * (6 + C_maj)) * Real.exp (40 * k * C_sl / harperBeta T₀ j) := by
    rw [← Real.exp_add]; congr 1
    have h1 : C_sl / harperBeta T₀ (j - 1) = 20 * C_sl / harperBeta T₀ j := by
      calc C_sl / harperBeta T₀ (j - 1) = C_sl * (1 / harperBeta T₀ (j - 1)) := by ring
        _ = C_sl * (20 / harperBeta T₀ j) := by rw [hβ_inv]
        _ = 20 * C_sl / harperBeta T₀ j := by ring
    rw [h1]; ring
  set x := harperCutoff T₀ (j - 1)
  set m₀ := sqStart k; set m_sp := sqSplitIdx T₀; set m_max := sqMax x
  set C_sm := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
  set mj := harperM T₀ j
  set E_pref := Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1)))
  have hcheb1 : Real.exp (40 * k * C_sl / harperBeta T₀ j) *
      ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj / (harperA T₀ j) ^ (2 * mj)) ≤ Real.exp (-5 / harperBeta T₀ j) := by
    have hfac : (Nat.factorial mj : ℝ) ≤ (mj : ℝ) ^ mj := by exact_mod_cast Nat.factorial_le_pow mj
    have hd := harper_chebyshev_decay_le hk hCsl hT hL.hbm_ll hj_lt (c_mul := 1) le_rfl (by norm_num)
    simp only [Nat.cast_one, mul_one, one_mul] at hd
    have hrew : ((mj : ℝ) ^ mj * (10 : ℝ) ^ mj / (harperA T₀ j) ^ (2 * mj)) = ((mj : ℝ) * 10 / (harperA T₀ j) ^ 2) ^ mj := by
      rw [← mul_pow, pow_mul, ← div_pow]
    have h10_5 : Real.exp (-10 / harperBeta T₀ j) ≤ Real.exp (-5 / harperBeta T₀ j) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (harperBeta_pos hT j).le)
    calc _ ≤ Real.exp (40 * k * C_sl / harperBeta T₀ j) * ((mj : ℝ) * 10 / (harperA T₀ j) ^ 2) ^ mj := by
          rw [← hrew]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)) (Real.exp_pos _).le
      _ ≤ Real.exp (-5 / harperBeta T₀ j) := hd.trans h10_5
  let Fw : ℝ → ℝ := fun t => E_pref *
    (‖pairHarperF T₀ α Δ ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * mj) / (harperA T₀ j) ^ (2 * mj))
  have hcont_Fw : Continuous Fw := continuous_const.mul (((continuous_pairHarperF_norm T₀ α Δ ℓ_bad j).pow _).div_const _)
  let g1 : ℝ → ℝ := fun t => Fw t * (C_sm * ‖dirichletPolyAt (harperExpTotalLen k T₀ (j - 1))
    (pairExpCoeff k T₀ α Δ (j - 1)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)
  let g2 : ℝ → ℝ := fun t => ∑ m ∈ Finset.Icc m₀ (min m_sp m_max), Fw t *
    (C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
      ‖dirichletPolyAt (harperExpTotalLen k T₀ (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        (dirichletConv (pairExpAboveCoeff k T₀ α Δ (j - 1) m)
          (sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m))
  let g3 : ℝ → ℝ := fun t => ∑ m ∈ Finset.Icc (m_sp + 1) m_max, Fw t *
    (Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
      ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ (j - 1)) (pairExpCoeff (2 * k) T₀ α Δ (j - 1))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
      ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
        (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m)
  have hcg1 : Continuous g1 := hcont_Fw.mul (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _))
  have hcg2 : Continuous g2 := continuous_finset_sum_real _ _ fun _ _ =>
    hcont_Fw.mul ((continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _)
  have hcg3 : Continuous g3 := continuous_finset_sum_real _ _ fun _ _ =>
    hcont_Fw.mul (((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul
      (continuous_norm_dirichletPolyAt _ _)).div_const _)
  have hsplit : ∫ t in Set.Icc T₀ (2 * T₀), Fw t * pairSqMajorantAt k T₀ α Δ (j - 1) t =
      (∫ t in Set.Icc T₀ (2 * T₀), g1 t) + (∫ t in Set.Icc T₀ (2 * T₀), g2 t) + (∫ t in Set.Icc T₀ (2 * T₀), g3 t) := by
    have hfun : (fun t => Fw t * pairSqMajorantAt k T₀ α Δ (j - 1) t) = fun t => (g1 t + g2 t) + g3 t := by
      ext t; dsimp only [g1, g2, g3, pairSqMajorantAt, x, m₀, m_sp, m_max, C_sm]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hcg12 : Continuous (fun t => g1 t + g2 t) := hcg1.add hcg2
    rw [hfun, integral_add hcg12.continuousOn.integrableOn_Icc hcg3.continuousOn.integrableOn_Icc,
      integral_add hcg1.continuousOn.integrableOn_Icc hcg2.continuousOn.integrableOn_Icc]
  have hdj_prev : Disjoint ((Finset.range (j - 1 + 1)).biUnion (harperBlock T₀)) (harperBlock T₀ j) := by
    rw [hjm1_add]; exact harper_prev_disjoint_block hL hj1
  have hpS_nn : 0 ≤ pairScale k T₀ α Δ := by linarith [one_le_pairScale (k := k) hT_e2 hα_half hΔ0 hΔ1]
  -- Branch 1
  have hb1 : ∫ t in Set.Icc T₀ (2 * T₀), g1 t ≤
      Real.exp (2 * k * (6 + C_maj)) * Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + C_pair * k ^ 2) *
        (1 + C_mv) * T₀ * pairScale k T₀ α Δ * Real.exp (-5 / harperBeta T₀ j) := by
    let X₁ := harperExpTotalLen k T₀ (j - 1); let X₂ := ⌊harperCutoff T₀ j⌋₊ ^ mj
    have htr1 := multiExpCoeff_trunc (B := harperBlock T₀) k (pairPrimeCoeff x α Δ)
      (harper_expBlock_len_ok hL k fun _ => Finset.Subset.rfl) (j - 1 + 1)
    have htr2 := harper_badBlock_trunc j (hL.hcutoff_ge2 j) mj (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ)
    have hrew : g1 = fun t : ℝ => (E_pref * C_sm / (harperA T₀ j) ^ (2 * mj)) *
        ‖dirichletPolyAt (X₁ * X₂) (dirichletConv (pairExpCoeff k T₀ α Δ (j - 1))
          (blockHomCoeff (harperBlock T₀ j) mj (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ)))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
      ext t; dsimp only [g1, Fw, X₁, X₂, harperExpTotalLen, pairExpCoeff]
      rw [dirichletPolyAt_dirichletConv le_rfl htr1 htr2, pairHarperF_pow_eq_dirichletPolyAt (hL.hcutoff_ge2 j) mj,
        norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm mj 2]; ring
    rw [hrew, integral_const_mul]
    have hX12 : 1 ≤ X₁ * X₂ :=
      Nat.mul_pos (by have := harperExpTotalLen_ge2 hL k (j - 1); omega)
        (Nat.pow_pos (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 j])))
    have hlen : ((X₁ * X₂ : ℕ) : ℝ) ≤ T₀ := by
      rw [Nat.cast_mul]
      calc (X₁ : ℝ) * (X₂ : ℝ) ≤ T₀ ^ (1 / 100 : ℝ) * T₀ ^ (1 / 20 : ℝ) :=
            mul_le_mul (harper_multiExpLen_le hk hT hL.hbm_ll hjm1_lt)
              (harper_badBlock_len_le hT j (hL.hcutoff_ge2 j)) (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
        _ = T₀ ^ ((1 / 100 : ℝ) + 1 / 20) := (Real.rpow_add hT_pos _ _).symm
        _ ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
        _ = T₀ := Real.rpow_one T₀
    have hsm1 := multiExpCoeff_smooth (harperBlock T₀) k (harperR k T₀) (pairPrimeCoeff x α Δ) (j - 1 + 1)
    have hsm2 := blockHomCoeff_smooth (harperBlock T₀ j) mj (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ)
    have hpoly := pair_int_poly_le hT_pos hCmv hmv
      (dirichletConv (pairExpCoeff k T₀ α Δ (j - 1))
        (blockHomCoeff (harperBlock T₀ j) mj (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ)))
      hX12 hlen
    dsimp only [X₁, X₂, harperExpTotalLen, pairExpCoeff] at hpoly
    rw [dirichletPolyDiag_dirichletConv hdj_prev le_rfl hsm1 hsm2 htr1 htr2] at hpoly
    have hd1 := pair_subblock_multiExp_diag_le hk hL hα0 hα_half hΔ0 hΔ1 hpair hjm1_lt (B := harperBlock T₀) fun _ => Finset.Subset.rfl
    have hd2 := pair_badBlock_diag_hom_le (Δ := Δ) hL hα0 hj1 hjℓ mj
    calc _ ≤ (E_pref * C_sm / (harperA T₀ j) ^ (2 * mj)) *
          ((1 + C_mv) * T₀ * ((Real.exp (C_pair * k ^ 2) * pairScale k T₀ α Δ) * ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj))) :=
          mul_le_mul_of_nonneg_left (hpoly.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul hd1 hd2 (dirichletPolyDiag_nonneg _ _) (by positivity)) (by positivity))) (by positivity)
      _ = Real.exp (2 * k * (6 + C_maj)) * Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + C_pair * k ^ 2) *
          (1 + C_mv) * T₀ * pairScale k T₀ α Δ *
          (Real.exp (40 * k * C_sl / harperBeta T₀ j) * ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj / (harperA T₀ j) ^ (2 * mj))) := by
          rw [hexp_split]; dsimp only [C_sm]
          rw [Real.exp_add (2 * k * ((m₀ : ℝ) + 80) + 2) (C_pair * k ^ 2)]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcheb1 (by positivity)
  -- Branch 2
  have hb2 : ∫ t in Set.Icc T₀ (2 * T₀), g2 t ≤
      Real.exp (2 * k * (6 + C_maj)) * Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + C_pair * k ^ 2) *
        (1 + C_mv) * T₀ * pairScale k T₀ α Δ * Real.exp (-5 / harperBeta T₀ j) := by
    dsimp only [g2]
    rw [pair_int_finset_sum (Finset.Icc m₀ (min m_sp m_max)) T₀
      (fun m t => Fw t * (C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
        ‖dirichletPolyAt (harperExpTotalLen k T₀ (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
          (dirichletConv (pairExpAboveCoeff k T₀ α Δ (j - 1) m)
            (sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)))
      fun _ _ => hcont_Fw.mul ((continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _)]
    have hterm : ∀ m ∈ Finset.Icc m₀ (min m_sp m_max),
        ∫ t in Set.Icc T₀ (2 * T₀), Fw t * (C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
          ‖dirichletPolyAt (harperExpTotalLen k T₀ (j - 1) * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (pairExpAboveCoeff k T₀ α Δ (j - 1) m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m)) ≤
        Real.exp (2 * k * (6 + C_maj)) * Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + C_pair * k ^ 2) *
          (1 + C_mv) * T₀ * pairScale k T₀ α Δ * Real.exp (-5 / harperBeta T₀ j) * (2 : ℝ) ^ (-(m : ℝ)) := by
      intro m hm
      have hm_lo := (Finset.mem_Icc.mp hm).1; have hm_hi := (Finset.mem_Icc.mp hm).2
      have hm8 : 8 ≤ m := le_trans (le_max_left _ _) hm_lo
      let X₁ := harperExpTotalLen k T₀ (j - 1); let X₂ := (2 ^ (2 * (m + 1))) ^ sqSmallR m
      let X₃ := ⌊harperCutoff T₀ j⌋₊ ^ mj
      let a₁ := pairExpAboveCoeff k T₀ α Δ (j - 1) m
      let a₂ := sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)
      let a₃ := blockHomCoeff (harperBlock T₀ j) mj (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ)
      have htr1 := multiExpCoeff_trunc (B := harperBlockAbove T₀ (2 ^ (m + 1))) k (pairPrimeCoeff x α Δ)
        (harper_expBlock_len_ok hL k fun _ => Finset.filter_subset _ _) (j - 1 + 1)
      have htr2 := harper_sqShell_trunc x m (sqSmallR m) (pairPrimeSqCoeff x α Δ)
      have htr3 := harper_badBlock_trunc j (hL.hcutoff_ge2 j) mj (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ)
      have htr12 := dirichletConv_trunc htr1 htr2
      have hrew : (fun t : ℝ => Fw t * (C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
          ‖dirichletPolyAt (X₁ * X₂) (dirichletConv a₁ a₂) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m))) =
          fun t : ℝ => (E_pref * C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) /
            ((harperA T₀ j) ^ (2 * mj) * ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m))) *
            ‖dirichletPolyAt (X₁ * X₂ * X₃) (dirichletConv (dirichletConv a₁ a₂) a₃)
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
        ext t; dsimp only [Fw, X₁, X₂, X₃, a₁, a₂, a₃, harperExpTotalLen, pairExpAboveCoeff, x]
        rw [dirichletPolyAt_dirichletConv le_rfl htr12 htr3, pairHarperF_pow_eq_dirichletPolyAt (hL.hcutoff_ge2 j) mj,
          norm_mul, mul_pow, norm_pow,
          ← pow_mul ‖pairHarperF T₀ α Δ ℓ_bad j (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ mj 2,
          mul_comm mj 2]; ring
      rw [hrew, integral_const_mul]
      have hX123 : 1 ≤ X₁ * X₂ * X₃ :=
        Nat.mul_pos (Nat.mul_pos (by have := harperExpTotalLen_ge2 hL k (j - 1); omega)
          (Nat.pow_pos (Nat.pow_pos (by norm_num))))
          (Nat.pow_pos (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 j])))
      have hlen : ((X₁ * X₂ * X₃ : ℕ) : ℝ) ≤ T₀ := by
        rw [nat_cast_mul3]
        calc (X₁ : ℝ) * (X₂ : ℝ) * (X₃ : ℝ) ≤ T₀ ^ (1 / 100 : ℝ) * T₀ ^ (1 / 25 : ℝ) * T₀ ^ (1 / 20 : ℝ) :=
              mul_le_mul (mul_le_mul (harper_multiExpLen_le hk hT hL.hbm_ll hjm1_lt)
                (sqSmallLen_le hT hL.hll3_logT hm8 (pow_two_le_ll_sq_of_le_split hL (hm_hi.trans (min_le_left _ _))))
                (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _))
                (harper_badBlock_len_le hT j (hL.hcutoff_ge2 j)) (Nat.cast_nonneg _) (by positivity)
          _ = T₀ ^ ((1 / 100 : ℝ) + 1 / 25 + 1 / 20) := by rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
          _ ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
          _ = T₀ := Real.rpow_one T₀
      have hsm1 := multiExpCoeff_smooth (harperBlockAbove T₀ (2 ^ (m + 1))) k (harperR k T₀) (pairPrimeCoeff x α Δ) (j - 1 + 1)
      have hsm2 := sqHomCoeff_smooth (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ)
      have hsm3 := blockHomCoeff_smooth (harperBlock T₀ j) mj (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ)
      have hdj12 := harperBlockAbove_disjoint_sqShell T₀ x (j - 1) m
      have hdj12_3 : Disjoint ((Finset.range (j - 1 + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1))) ∪ sqShell x m)
          (harperBlock T₀ j) := Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono_left (Finset.biUnion_subset.mpr fun i hi =>
            (Finset.filter_subset _ _).trans (Finset.subset_biUnion_of_mem (harperBlock T₀) hi)) hdj_prev,
         harper_sqShell_disjoint_block hL hj1 (hm_hi.trans (min_le_left _ _)) _⟩
      have hpoly := pair_int_poly_le hT_pos hCmv hmv (dirichletConv (dirichletConv a₁ a₂) a₃) hX123 hlen
      dsimp only [X₁, X₂, X₃, a₁, a₂, a₃, harperExpTotalLen, pairExpAboveCoeff] at hpoly
      rw [dirichletPolyDiag_dirichletConv hdj12_3 le_rfl (dirichletConv_smooth hsm1 hsm2) hsm3 htr12 htr3,
        dirichletPolyDiag_dirichletConv hdj12 le_rfl hsm1 hsm2 htr1 htr2] at hpoly
      have hd1 := pair_subblock_multiExp_diag_le hk hL hα0 hα_half hΔ0 hΔ1 hpair hjm1_lt
        (B := harperBlockAbove T₀ (2 ^ (m + 1))) fun _ => Finset.filter_subset _ _
      have hd2 := pair_sqShell_diag_hom_le (Δ := Δ) hL hα0 (j - 1) m (sqSmallR m)
      have hd3 := pair_badBlock_diag_hom_le (Δ := Δ) hL hα0 hj1 hjℓ mj
      have hfac2 : (Nat.factorial (sqSmallR m) : ℝ) ≤ ((sqSmallR m : ℝ)) ^ sqSmallR m := by exact_mod_cast Nat.factorial_le_pow _
      have hpow_rew : ((sqSmallR m : ℝ) ^ sqSmallR m * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m) /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) =
          (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m := by
        rw [← mul_pow, pow_mul, ← div_pow]
      have hmul_dec : (Real.exp (40 * k * C_sl / harperBeta T₀ j) * ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj / (harperA T₀ j) ^ (2 * mj))) *
          (Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m) ≤
          Real.exp (-5 / harperBeta T₀ j) * (2 : ℝ) ^ (-(m : ℝ)) :=
        mul_le_mul hcheb1 (sqSmall_decay_le hk hm_lo) (by positivity) (Real.exp_pos _).le
      calc _ ≤ (E_pref * C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) /
            ((harperA T₀ j) ^ (2 * mj) * ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m))) *
            ((1 + C_mv) * T₀ * (((Real.exp (C_pair * k ^ 2) * pairScale k T₀ α Δ) *
              ((sqSmallR m : ℝ) ^ sqSmallR m * ((2 : ℝ) ^ (-(m : ℝ))) ^ sqSmallR m)) * ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj))) :=
            mul_le_mul_of_nonneg_left (hpoly.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul hd1 (hd2.trans (mul_le_mul_of_nonneg_right hfac2 (by positivity)))
                (dirichletPolyDiag_nonneg _ _) (by positivity)) hd3 (dirichletPolyDiag_nonneg _ _) (by positivity))
              (by positivity))) (by positivity)
        _ = Real.exp (2 * k * (6 + C_maj)) * Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + C_pair * k ^ 2) *
            (1 + C_mv) * T₀ * pairScale k T₀ α Δ *
            ((Real.exp (40 * k * C_sl / harperBeta T₀ j) * ((Nat.factorial mj : ℝ) * (10 : ℝ) ^ mj / (harperA T₀ j) ^ (2 * mj))) *
             (Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
              (((sqSmallR m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ 2) ^ sqSmallR m)) := by
            rw [← hpow_rew, hexp_split]; dsimp only [C_sm]
            rw [Real.exp_add (2 * k * ((m₀ : ℝ) + 80) + 2) (C_pair * k ^ 2)]
            ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hmul_dec (by positivity :
              0 ≤ Real.exp (2 * k * (6 + C_maj)) * Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2 + C_pair * k ^ 2) *
                (1 + C_mv) * T₀ * pairScale k T₀ α Δ)
            linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have htail : ∑ m ∈ Finset.Icc m₀ (min m_sp m_max), (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 :=
      sum_two_rpow_neg_Icc_le_one (le_trans (by norm_num : 1 ≤ 8) (le_max_left 8 _))
    exact (mul_le_mul_of_nonneg_left htail (by positivity)).trans (by rw [mul_one])
  -- Branch 3
  have hb3 : ∫ t in Set.Icc T₀ (2 * T₀), g3 t ≤
      Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
        (1 + C_mv) * T₀ * pairScale k T₀ α Δ * Real.exp (-5 / harperBeta T₀ j) := by
    dsimp only [g3]
    rw [pair_int_finset_sum (Finset.Icc (m_sp + 1) m_max) T₀
      (fun m t => Fw t * (Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
        ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ (j - 1)) (pairExpCoeff (2 * k) T₀ α Δ (j - 1))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
          (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (sqLargeR k T₀ m)))
      fun _ _ => hcont_Fw.mul (((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul
        (continuous_norm_dirichletPolyAt _ _)).div_const _)]
    let X₁ := harperExpTotalLen (2 * k) T₀ (j - 1); let X₂ := ⌊harperCutoff T₀ j⌋₊ ^ (2 * mj)
    let a12 := dirichletConv (pairExpCoeff (2 * k) T₀ α Δ (j - 1))
      (blockHomCoeff (harperBlock T₀ j) (2 * mj) (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ))
    have htr1 := multiExpCoeff_trunc (B := harperBlock T₀) (2 * k) (pairPrimeCoeff x α Δ)
      (harper_expBlock_len_ok hL (2 * k) fun _ => Finset.Subset.rfl) (j - 1 + 1)
    have htr2 := harper_badBlock_trunc j (hL.hcutoff_ge2 j) (2 * mj) (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ)
    have hE2kF : Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj) *
        Real.sqrt (∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt (X₁ * X₂) a12 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) ≤
        Real.sqrt ((1 + C_mv) * T₀) * Real.exp (180 * k ^ 2) * (Real.log T₀) ^ (2 * k ^ 2) * Real.exp (-5 / harperBeta T₀ j) := by
      have hX12 : 1 ≤ X₁ * X₂ :=
        Nat.mul_pos (by have := harperExpTotalLen_ge2 hL (2 * k) (j - 1); omega)
          (Nat.pow_pos (Nat.le_floor (by norm_num; linarith [hL.hcutoff_ge2 j])))
      have hlen12 : ((X₁ * X₂ : ℕ) : ℝ) ≤ T₀ := by
        rw [Nat.cast_mul]
        calc (X₁ : ℝ) * (X₂ : ℝ) ≤ T₀ ^ (1 / 100 : ℝ) * T₀ ^ (1 / 20 : ℝ) :=
              mul_le_mul (harper_multiExpLen_2k_le hk hL hjm1_lt) (harper_homLen_le hT j)
                (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
          _ = T₀ ^ ((1 / 100 : ℝ) + 1 / 20) := (Real.rpow_add hT_pos _ _).symm
          _ ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
          _ = T₀ := Real.rpow_one T₀
      have hsm1 := multiExpCoeff_smooth (harperBlock T₀) (2 * k) (harperR (2 * k) T₀) (pairPrimeCoeff x α Δ) (j - 1 + 1)
      have hsm2 := blockHomCoeff_smooth (harperBlock T₀ j) (2 * mj) (pairPrimeCoeff (harperCutoff T₀ ℓ_bad) α Δ)
      have hpoly := pair_int_poly_le hT_pos hCmv hmv a12 hX12 hlen12
      dsimp only [X₁, X₂, a12, harperExpTotalLen, pairExpCoeff] at hpoly
      rw [dirichletPolyDiag_dirichletConv hdj_prev le_rfl hsm1 hsm2 htr1 htr2] at hpoly
      have hd1 := pair_subblock_multiExp_2k_diag_le (Δ := Δ) hk hL hα0 hα_half hjm1_lt
      have hd2 := pair_badBlock_diag_hom_le (Δ := Δ) hL hα0 hj1 hjℓ (2 * mj)
      have hcheb2 : Real.exp (80 * k * C_sl / harperBeta T₀ j) *
          ((Nat.factorial (2 * mj) : ℝ) * (10 : ℝ) ^ (2 * mj) / (harperA T₀ j) ^ (4 * mj)) ≤ Real.exp (-10 / harperBeta T₀ j) := by
        have hfac : (Nat.factorial (2 * mj) : ℝ) ≤ ((2 * mj : ℕ) : ℝ) ^ (2 * mj) := by exact_mod_cast Nat.factorial_le_pow (2 * mj)
        have hd := harper_chebyshev_decay_le hk hCsl hT hL.hbm_ll hj_lt (c_mul := 2) (by norm_num) le_rfl
        rw [show 40 * ((2 : ℕ) : ℝ) * k * C_sl / harperBeta T₀ j = 80 * k * C_sl / harperBeta T₀ j by push_cast; ring] at hd
        have hrew : ((2 * mj : ℕ) : ℝ) ^ (2 * mj) * (10 : ℝ) ^ (2 * mj) / (harperA T₀ j) ^ (4 * mj) =
            (((2 * mj : ℕ) : ℝ) * 10 / (harperA T₀ j) ^ 2) ^ (2 * mj) := by
          rw [← mul_pow, show 4 * mj = 2 * (2 * mj) by ring, pow_mul (harperA T₀ j) 2 (2 * mj), ← div_pow]
        calc _ ≤ Real.exp (80 * k * C_sl / harperBeta T₀ j) * (((2 * mj : ℕ) : ℝ) * 10 / (harperA T₀ j) ^ 2) ^ (2 * mj) := by
              rw [← hrew]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hfac (by positivity)) (by positivity)) (Real.exp_pos _).le
          _ ≤ Real.exp (-10 / harperBeta T₀ j) := hd
      have hsq_in : (Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj)) ^ 2 *
          ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt (X₁ * X₂) a12 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
          ((1 + C_mv) * T₀) * (Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2)) * Real.exp (-10 / harperBeta T₀ j) := by
        have hpow_sq : (Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj)) ^ 2 =
            Real.exp (80 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (4 * mj) := by
          rw [div_pow, ← Real.exp_nat_mul, ← pow_mul]; congr 1
          · congr 1; push_cast; ring
          · congr 1; ring
        rw [hpow_sq]
        calc _ ≤ (Real.exp (80 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (4 * mj)) *
              ((1 + C_mv) * T₀ * ((Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2)) *
                ((Nat.factorial (2 * mj) : ℝ) * (10 : ℝ) ^ (2 * mj)))) :=
              mul_le_mul_of_nonneg_left (hpoly.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul hd1 hd2 (dirichletPolyDiag_nonneg _ _) (by positivity)) (by positivity))) (by positivity)
          _ = ((1 + C_mv) * T₀) * (Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2)) *
              (Real.exp (80 * k * C_sl / harperBeta T₀ j) *
                ((Nat.factorial (2 * mj) : ℝ) * (10 : ℝ) ^ (2 * mj) / (harperA T₀ j) ^ (4 * mj))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hcheb2 (by positivity)
      calc _ = Real.sqrt ((Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj)) ^ 2 *
            ∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt (X₁ * X₂) a12 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt (((1 + C_mv) * T₀) * (Real.exp (360 * k ^ 2) * (Real.log T₀) ^ (4 * k ^ 2)) *
            Real.exp (-10 / harperBeta T₀ j)) := Real.sqrt_le_sqrt hsq_in
        _ = Real.sqrt ((1 + C_mv) * T₀) * Real.exp (180 * k ^ 2) * (Real.log T₀) ^ (2 * k ^ 2) * Real.exp (-5 / harperBeta T₀ j) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.exp_pos _).le,
              Real.sqrt_eq_rpow (Real.exp (360 * k ^ 2)), ← Real.exp_mul,
              Real.sqrt_eq_rpow ((Real.log T₀) ^ (4 * k ^ 2)), ← Real.rpow_mul (by linarith),
              Real.sqrt_eq_rpow (Real.exp (-10 / harperBeta T₀ j)), ← Real.exp_mul]
            rw [show 360 * k ^ 2 * (1 / 2 : ℝ) = 180 * k ^ 2 by ring,
              show 4 * k ^ 2 * (1 / 2 : ℝ) = 2 * k ^ 2 by ring,
              show -10 / harperBeta T₀ j * (1 / 2 : ℝ) = -5 / harperBeta T₀ j by ring]; ring
    have hlog_pow : (Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) *
        (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))) ≤ (Real.log T₀) ^ (-1 : ℝ) := by
      have hlogT_pos : 0 < Real.log T₀ := by linarith
      rw [← Real.rpow_add hlogT_pos, ← Real.rpow_add hlogT_pos]
      exact Real.rpow_le_rpow_of_exponent_le hlogT_ge1 (by nlinarith [sq_nonneg k])
    have hterm : ∀ m ∈ Finset.Icc (m_sp + 1) m_max,
        ∫ t in Set.Icc T₀ (2 * T₀), Fw t * (Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
          ‖dirichletPolyAt X₁ (pairExpCoeff (2 * k) T₀ α Δ (j - 1)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m) ≤
        Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
          (1 + C_mv) * T₀ * Real.exp (-5 / harperBeta T₀ j) * (Real.log T₀) ^ (-1 : ℝ) := by
      intro m hm
      have hrew : (fun t : ℝ => Fw t * (Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
          ‖dirichletPolyAt X₁ (pairExpCoeff (2 * k) T₀ α Δ (j - 1)) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
            (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m)) =
          fun t : ℝ => (Real.exp (2 * k * (6 + C_maj)) * Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
            (Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj)) /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m) *
            (‖dirichletPolyAt (X₁ * X₂) a12 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
             ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
              (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := by
        ext t; dsimp only [Fw, X₁, X₂, a12, harperExpTotalLen, pairExpCoeff]
        rw [hexp_split, dirichletPolyAt_dirichletConv le_rfl htr1 htr2,
          pairHarperF_pow_eq_dirichletPolyAt (hL.hcutoff_ge2 j) (2 * mj), norm_mul, norm_pow]; ring
      rw [hrew, integral_const_mul]
      have hcs := pair_int_cs (T₀ := T₀)
        (continuous_norm_dirichletPolyAt (X₁ * X₂) a12)
        (continuous_norm_dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
          (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ)))
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hsq_dec := pair_sqLarge_sqrt_decay (Δ := Δ) hk hL hα0 hCmv hmv hjm1_lt
        (by have := (Finset.mem_Icc.mp hm).1; omega) (Finset.mem_Icc.mp hm).2
      have hrp : 0 ≤ (Real.log T₀) ^ (2 * k) := Real.rpow_nonneg (by linarith) _
      calc _ ≤ (Real.exp (2 * k * (6 + C_maj)) * Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k)) *
            ((Real.exp (40 * k * C_sl / harperBeta T₀ j) / (harperA T₀ j) ^ (2 * mj) *
              Real.sqrt (∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt (X₁ * X₂) a12 (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2)) *
             (Real.sqrt (∫ t in Set.Icc T₀ (2 * T₀), ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
              (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ))
              (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ sqLargeR k T₀ m)) := by
            refine (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
        _ ≤ (Real.exp (2 * k * (6 + C_maj)) * Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k)) *
            ((Real.sqrt ((1 + C_mv) * T₀) * Real.exp (180 * k ^ 2) * (Real.log T₀) ^ (2 * k ^ 2) * Real.exp (-5 / harperBeta T₀ j)) *
             (Real.sqrt ((1 + C_mv) * T₀) * (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hE2kF hsq_dec (by positivity) (by positivity)) (by positivity)
        _ = Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
            ((1 + C_mv) * T₀) * Real.exp (-5 / harperBeta T₀ j) *
            ((Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) * (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10)))) := by
            have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ (1 + C_mv) * T₀)
            rw [show 180 * k ^ 2 + 120 * k + 1 = (120 * k + 1) + 180 * k ^ 2 by ring,
              Real.exp_add (120 * k + 1) (180 * k ^ 2)]
            linear_combination
              Real.exp (2 * k * (6 + C_maj)) * Real.exp (120 * k + 1) * Real.exp (180 * k ^ 2) *
                Real.exp (-5 / harperBeta T₀ j) *
                (Real.log T₀) ^ (2 * k) * (Real.log T₀) ^ (2 * k ^ 2) *
                (Real.log T₀) ^ (-(50 * (k ^ 2 + k + 10))) * hsq
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hlog_pow (by positivity :
              0 ≤ Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
                ((1 + C_mv) * T₀) * Real.exp (-5 / harperBeta T₀ j))
            linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hprod1 : ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀) ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one]
      calc ((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀)⁻¹
          ≤ Real.log T₀ * (Real.log T₀)⁻¹ := mul_le_mul_of_nonneg_right (sqMax_card_le_log hk hL hjm1_lt (m_sp + 1)) (by positivity)
        _ = 1 := mul_inv_cancel₀ (by linarith)
    have hps := one_le_pairScale (k := k) hT_e2 hα_half hΔ0 hΔ1
    have hbase : 0 ≤ Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
        (1 + C_mv) * T₀ * Real.exp (-5 / harperBeta T₀ j) := by positivity
    calc _ = Real.exp (2 * k * (6 + C_maj)) * Real.exp (180 * k ^ 2 + 120 * k + 1) *
          (1 + C_mv) * T₀ * Real.exp (-5 / harperBeta T₀ j) *
          (((Finset.Icc (m_sp + 1) m_max).card : ℝ) * (Real.log T₀) ^ (-1 : ℝ)) := by ring
      _ ≤ _ * 1 := mul_le_mul_of_nonneg_left hprod1 hbase
      _ ≤ _ * pairScale k T₀ α Δ := mul_le_mul_of_nonneg_left hps hbase
      _ = _ := by ring
  change ∫ t in Set.Icc T₀ (2 * T₀), Fw t * pairSqMajorantAt k T₀ α Δ (j - 1) t ≤ _
  rw [hsplit]; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `pairHarperF_pow_eq_dirichletPolyAt` instantiates at `m = 0`. -/
example (T₀ α Δ : ℝ) (j ℓ : ℕ) (hx2 : 2 ≤ harperCutoff T₀ j) (s : ℂ) :
    dirichletPolyAt (⌊harperCutoff T₀ j⌋₊ ^ 0)
      (blockHomCoeff (harperBlock T₀ j) 0 (pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ)) s =
      (pairHarperF T₀ α Δ ℓ j s) ^ 0 :=
  pairHarperF_pow_eq_dirichletPolyAt hx2 0 s

end ZeroHardGapAH.ShiftedHarper
