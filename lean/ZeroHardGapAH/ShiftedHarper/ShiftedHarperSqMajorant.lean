/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperSetup

/-!
# Paper B2-2 Unified (`W2A`) — Pair-Shifted 3-Branch Prime-Square Majorant (`ShiftedHarperSqMajorant`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input structures):
proves the 3-branch prime + prime-square pointwise majorant `pair_block_sq_majorant` on all good
prime blocks `‖pairHarperF T₀ α Δ ℓ i s‖ ≤ harperA T₀ i` (`i ≤ ℓ`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.LandauGonek

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-- Pair-shifted block + prime-square 3-branch pointwise majorant. -/
theorem pair_block_sq_majorant {k C_sl C_maj T₀ α Δ t : ℝ} {ℓ : ℕ}
    (hk : 0 < k) (hL : HarperLargeT k C_sl C_maj T₀)
    (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀) (hα0 : 0 ≤ α)
    (hgood : ∀ i ≤ ℓ, ‖pairHarperF T₀ α Δ ℓ i (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ harperA T₀ i) :
    Real.exp (2 * k * ((pairPrimePoly (harperCutoff T₀ ℓ) α Δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
      (pairPrimeSqPoly (harperCutoff T₀ ℓ) α Δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re)) ≤
      pairSqMajorantAt k T₀ α Δ ℓ t := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set x := harperCutoff T₀ ℓ
  set m₀ := sqStart k
  set m_sp := sqSplitIdx T₀
  set m_max := sqMax x
  have hx2 : 2 ≤ x := hL.hcutoff_ge2 ℓ
  have hxT : x ≤ T₀ := hL.hcutoff_le_T hk hℓ
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1), hL.hT_ee1]
  have hrp_nn : 0 ≤ (Real.log T₀) ^ (2 * k) := Real.rpow_nonneg (Real.log_nonneg hT1) _
  by_cases hPgood : ∀ m ∈ Finset.Icc m₀ m_max, ‖pairHarperQ x α Δ m s‖ ≤ (2 : ℝ) ^ (-(m : ℝ) / 10)
  · have hQ_re : (pairPrimeSqPoly x α Δ s).re ≤ (m₀ : ℝ) + 80 := by
      rw [pairPrimeSqPoly_split_shells x α Δ m₀ s, Complex.add_re]
      have h1 := pair_sq_pref_le (Δ := Δ) (t := t) hx2 hα0 m₀
      have hlogm0 : Real.log (Real.log ((2 : ℝ) ^ m₀)) ≤ (m₀ : ℝ) := by
        rw [Real.log_pow]
        have hm0_8 : 8 ≤ m₀ := le_max_left _ _
        have hm0_pos : (0 : ℝ) < (m₀ : ℝ) * Real.log 2 :=
          mul_pos (by exact_mod_cast (by omega : 0 < m₀)) (Real.log_pos (by norm_num))
        have hle := Real.log_le_sub_one_of_pos hm0_pos
        have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) m₀]
      have h2 : (∑ m ∈ Finset.Icc m₀ m_max, pairHarperQ x α Δ m s).re ≤ 16 := by
        rw [Complex.re_sum]
        exact (Finset.sum_le_sum fun m hm => (Complex.re_le_norm _).trans (hPgood m hm)).trans
          (sum_two_rpow_neg_tenth_le m₀ m_max)
      linarith
    have hP_bd := pair_prod_exp_le (Δ := Δ) (t := t) (α := α) hk le_rfl hL hℓ (harperBlock T₀)
      (fun _ => Finset.Subset.rfl) (fun i hi => by
        have hA_nn : 0 ≤ harperA T₀ i := Real.rpow_nonneg (harperBeta_pos hL.hT_ee1 i).le _
        have hg := hgood i hi; unfold pairHarperF at hg; linarith)
    have hP_eq : pairPrimePoly x α Δ s =
        ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ harperBlock T₀ i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s) :=
      pairPrimePoly_eq_sum_pairHarperF hL.hT_ee1 α Δ ℓ s
    rw [← hP_eq] at hP_bd
    have hstep : Real.exp (2 * k * ((pairPrimePoly x α Δ s).re + (pairPrimeSqPoly x α Δ s).re)) ≤
        Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) *
          ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ) (pairExpCoeff k T₀ α Δ ℓ) s‖ ^ 2 := by
      rw [mul_add, Real.exp_add, Real.exp_add]
      calc Real.exp (2 * k * (pairPrimePoly x α Δ s).re) * Real.exp (2 * k * (pairPrimeSqPoly x α Δ s).re)
          ≤ (Real.exp 2 * ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ) (pairExpCoeff k T₀ α Δ ℓ) s‖ ^ 2) *
            Real.exp (2 * k * ((m₀ : ℝ) + 80)) :=
            mul_le_mul hP_bd (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hQ_re (by positivity)))
              (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    unfold pairSqMajorantAt
    have hnn2 : 0 ≤ ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
        Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
          ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
            (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ m)
              (sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ))) s‖ ^ 2 /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) := Finset.sum_nonneg fun _ _ => by positivity
    have hnn3 : 0 ≤ ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
        Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
          ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ) s‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
            (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ)) s‖ /
          ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (sqLargeR k T₀ m) := Finset.sum_nonneg fun _ _ => by positivity
    linarith
  · push Not at hPgood
    set F_bad : Finset ℕ := (Finset.Icc m₀ m_max).filter (fun m => (2 : ℝ) ^ (-(m : ℝ) / 10) < ‖pairHarperQ x α Δ m s‖)
    have hF_ne : F_bad.Nonempty := by obtain ⟨m, hm1, hm2⟩ := hPgood; exact ⟨m, Finset.mem_filter.mpr ⟨hm1, hm2⟩⟩
    set m : ℕ := F_bad.max' hF_ne
    have hm_mem : m ∈ F_bad := Finset.max'_mem F_bad hF_ne
    have hm_Icc : m ∈ Finset.Icc m₀ m_max := (Finset.mem_filter.mp hm_mem).1
    have hm_fail : (2 : ℝ) ^ (-(m : ℝ) / 10) < ‖pairHarperQ x α Δ m s‖ := (Finset.mem_filter.mp hm_mem).2
    have hm_tail : ∀ n ∈ Finset.Icc (m + 1) m_max, ‖pairHarperQ x α Δ n s‖ ≤ (2 : ℝ) ^ (-(n : ℝ) / 10) := by
      intro n hn; by_contra hgt; push Not at hgt
      have hnF : n ∈ F_bad := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨le_trans (Finset.mem_Icc.mp hm_Icc).1 (by have := (Finset.mem_Icc.mp hn).1; omega),
         (Finset.mem_Icc.mp hn).2⟩, hgt⟩
      have hle := Finset.le_max' F_bad n hnF; have := (Finset.mem_Icc.mp hn).1; omega
    have hsq_eval : ∀ r : ℕ,
        dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r)
          (sqHomCoeff (sqShell x m) r (pairPrimeSqCoeff x α Δ)) s = (pairHarperQ x α Δ m s) ^ r := fun r => by
      refine (dirichletPolyAt_sqHom_eq (sqShell_prime x m) r ((2 ^ (2 * (m + 1))) ^ r)
        (pairPrimeSqCoeff x α Δ) s ?_).trans rfl
      intro q hsm hlen
      have hq_le : q ≤ (2 ^ (m + 1)) ^ r :=
        smooth_len_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
          (Nat.one_le_pow _ _ (by norm_num)) hsm hlen
      calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r) ^ 2 := Nat.pow_le_pow_left hq_le 2
        _ = (2 ^ (2 * (m + 1))) ^ r := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hQ_re_m : (pairPrimeSqPoly x α Δ s).re ≤
        (1 / 2 : ℝ) * (Real.log (Real.log ((2 : ℝ) ^ (m + 1))) + 64) + 16 := by
      rw [pairPrimeSqPoly_split_shells x α Δ (m + 1) s, Complex.add_re]
      have h1 := pair_sq_pref_le (Δ := Δ) (t := t) hx2 hα0 (m + 1)
      have h2 : (∑ n ∈ Finset.Icc (m + 1) m_max, pairHarperQ x α Δ n s).re ≤ 16 := by
        rw [Complex.re_sum]
        exact (Finset.sum_le_sum fun n hn => (Complex.re_le_norm _).trans (hm_tail n hn)).trans
          (sum_two_rpow_neg_tenth_le (m + 1) m_max)
      linarith
    by_cases hsm : m ≤ m_sp
    · set r := sqSmallR m
      have hP_rem : ‖∑ p ∈ ((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).filter (fun p => p ≤ 2 ^ (m + 1)),
          pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)‖ ≤ 3 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ p ∈ ((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).filter (fun p => p ≤ 2 ^ (m + 1)),
            ‖pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)‖ ≤ (1 : ℝ) / Real.sqrt (p : ℝ) := fun p hp => by
          have hp1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          have hp_Icc := Finset.mem_Icc.mp hp1.1
          have hc := (norm_pairPrimeCoeff_le_cc (x := x) (α := α) (Δ := Δ) hp1.2.one_le).trans (norm_ccPrimeCoeff_le_one hx2 hα0 hp_Icc.1 hp_Icc.2)
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1.2.pos
          have hpn : ‖(p : ℂ) ^ (-s)‖ = (1 : ℝ) / Real.sqrt (p : ℝ) := by
            rw [show (p : ℂ) = ((p : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
            simp only [s, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero]
            rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, one_div]
          rw [norm_mul, hpn]; exact mul_le_of_le_one_left (by positivity) hc
        have hsub : ((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).filter (fun p => p ≤ 2 ^ (m + 1)) ⊆
            Finset.Icc 1 (2 ^ (m + 1)) := fun p hp => by
          have hle := (Finset.mem_filter.mp hp).2
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
          exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
        have hsq2 : Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, Real.sqrt_mul (by positivity),
            Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          rw [show (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) / 2 by ring]
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((m : ℝ) / 2)]
        calc _ ≤ ∑ p ∈ Finset.Icc (1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / Real.sqrt (p : ℝ) :=
              (Finset.sum_le_sum hterm).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          _ ≤ 2 * Real.sqrt ((2 ^ (m + 1) : ℕ) : ℝ) := sum_inv_sqrt_le _
          _ ≤ 3 * (2 : ℝ) ^ ((m : ℝ) / 2) := by linarith
      have hP_split : pairPrimePoly x α Δ s =
          (∑ p ∈ ((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).filter (fun p => p ≤ 2 ^ (m + 1)),
            pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)) +
          (∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ harperBlockAbove T₀ (2 ^ (m + 1)) i,
            pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)) := by
        unfold pairPrimePoly
        have hdisj_ab : Set.PairwiseDisjoint (Finset.range (ℓ + 1) : Set ℕ) (harperBlockAbove T₀ (2 ^ (m + 1))) :=
          fun i _ j _ hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (harperBlock_disjoint hL.hT_ee1 i j hne)
        rw [← Finset.sum_biUnion hdisj_ab]
        have hbi : (Finset.range (ℓ + 1)).biUnion (harperBlockAbove T₀ (2 ^ (m + 1))) =
            ((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).filter (fun p => ¬(p ≤ 2 ^ (m + 1))) := by
          rw [← harperBlock_biUnion_eq hL.hT_ee1 ℓ]
          ext p; simp only [harperBlockAbove, Finset.mem_biUnion, Finset.mem_filter, not_le]
          exact ⟨fun ⟨i, hi, hp, hgt⟩ => ⟨⟨i, hi, hp⟩, hgt⟩, fun ⟨⟨i, hi, hp⟩, hgt⟩ => ⟨i, hi, hp, hgt⟩⟩
        rw [hbi, Finset.sum_filter_add_sum_filter_not]
      have hFab_bd : ∀ i ≤ ℓ, ‖∑ p ∈ harperBlockAbove T₀ (2 ^ (m + 1)) i,
          pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)‖ ≤ 2 * harperA T₀ i := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0
          have hsub : harperBlock T₀ 0 = (harperBlock T₀ 0).filter (fun p => p ≤ 2 ^ (m + 1)) ∪
              harperBlockAbove T₀ (2 ^ (m + 1)) 0 := by
            ext p; simp only [harperBlockAbove, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun hp => by by_cases h : p ≤ 2 ^ (m + 1) <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, by omega⟩],
              by rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp⟩
          have hdj : Disjoint ((harperBlock T₀ 0).filter (fun p => p ≤ 2 ^ (m + 1)))
              (harperBlockAbove T₀ (2 ^ (m + 1)) 0) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hsum0 : pairHarperF T₀ α Δ ℓ 0 s =
              (∑ p ∈ (harperBlock T₀ 0).filter (fun p => p ≤ 2 ^ (m + 1)), pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)) +
              (∑ p ∈ harperBlockAbove T₀ (2 ^ (m + 1)) 0, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)) := by
            unfold pairHarperF; conv_lhs => rw [hsub]; exact Finset.sum_union hdj
          have h2m := pow_two_le_ll_sq_of_le_split hL hsm
          have hrem0 : ‖∑ p ∈ (harperBlock T₀ 0).filter (fun p => p ≤ 2 ^ (m + 1)),
              pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)‖ ≤ 3 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
            have heq : (harperBlock T₀ 0).filter (fun p => p ≤ 2 ^ (m + 1)) =
                ((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).filter (fun p => p ≤ 2 ^ (m + 1)) := by
              ext p; simp only [harperBlock, Finset.mem_filter, Finset.mem_Icc]
              have hfl : ⌊harperCutoff T₀ 0⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (harperCutoff_mono hL.hT_ee1 (Nat.zero_le ℓ))
              have h2m1 : 2 ^ (m + 1) ≤ ⌊harperCutoff T₀ 0⌋₊ := Nat.le_floor (by
                have hpow : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; push_cast; ring
                rw [hpow]; linarith [hL.hsq_lt_x0, sq_nonneg (Real.log (Real.log T₀))])
              exact ⟨fun ⟨⟨⟨h2, hle⟩, hp⟩, hm⟩ => ⟨⟨⟨h2, hle.trans hfl⟩, hp⟩, hm⟩,
                fun ⟨⟨⟨h2, _⟩, hp⟩, hm⟩ => ⟨⟨⟨h2, hm.trans h2m1⟩, hp⟩, hm⟩⟩
            rw [heq]; exact hP_rem
          have h3_le_A0 : 3 * (2 : ℝ) ^ ((m : ℝ) / 2) ≤ harperA T₀ 0 := by
            have hll_ge2 := hL.hll_ge2
            have h2m2 : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ Real.log (Real.log T₀) := by
              have h := Real.rpow_le_rpow (by positivity) h2m (by norm_num : (0 : ℝ) ≤ 1 / 2)
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h
              simpa [div_eq_mul_inv] using h
            have hA0 : harperA T₀ 0 = (Real.log (Real.log T₀)) ^ (3 / 2 : ℝ) := by
              unfold harperA harperBeta; simp only [pow_zero]
              rw [one_div, Real.inv_rpow (sq_nonneg _), Real.rpow_neg (sq_nonneg _), inv_inv,
                ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
            rw [hA0]
            have hll9 : 9 ≤ Real.log (Real.log T₀) := by
              have he1 : (1 : ℝ) ≤ Real.exp 100 := Real.one_le_exp (by norm_num)
              nlinarith [hL.hll_big_sq, sq_nonneg k, sq_nonneg (k ^ 2 + k + 10)]
            have h3ll : 3 ≤ (Real.log (Real.log T₀)) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by linarith)]; linarith
            calc 3 * (2 : ℝ) ^ ((m : ℝ) / 2) ≤ 3 * Real.log (Real.log T₀) := by linarith
              _ ≤ (Real.log (Real.log T₀)) ^ (1 / 2 : ℝ) * (Real.log (Real.log T₀)) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h3ll (by linarith)
              _ = (Real.log (Real.log T₀)) ^ ((1 / 2 : ℝ) + 1) := (Real.rpow_add (by linarith) _ _).symm
              _ = (Real.log (Real.log T₀)) ^ (3 / 2 : ℝ) := by norm_num
          have htri : ‖∑ p ∈ harperBlockAbove T₀ (2 ^ (m + 1)) 0, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)‖ ≤
              ‖pairHarperF T₀ α Δ ℓ 0 s‖ + ‖∑ p ∈ (harperBlock T₀ 0).filter (fun p => p ≤ 2 ^ (m + 1)),
                pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)‖ := by
            have heq : (∑ p ∈ harperBlockAbove T₀ (2 ^ (m + 1)) 0, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)) =
                pairHarperF T₀ α Δ ℓ 0 s - ∑ p ∈ (harperBlock T₀ 0).filter (fun p => p ≤ 2 ^ (m + 1)),
                  pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s) := by rw [hsum0]; ring
            rw [heq]; exact norm_sub_le _ _
          linarith [hgood 0 (Nat.zero_le ℓ)]
        · rw [harperBlockAbove_eq_of_pos hL hsm (by omega)]
          have hA_nn : 0 ≤ harperA T₀ i := Real.rpow_nonneg (harperBeta_pos hL.hT_ee1 i).le _
          have hg := hgood i hi; unfold pairHarperF at hg; linarith
      have hP_ab := pair_prod_exp_le (Δ := Δ) (t := t) (α := α) hk le_rfl hL hℓ
        (harperBlockAbove T₀ (2 ^ (m + 1))) (fun _ => Finset.filter_subset _ _) hFab_bd
      have hconv_eval : dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ r)
            (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ m) (sqHomCoeff (sqShell x m) r (pairPrimeSqCoeff x α Δ))) s =
          dirichletPolyAt (harperExpTotalLen k T₀ ℓ) (pairExpAboveCoeff k T₀ α Δ ℓ m) s * (pairHarperQ x α Δ m s) ^ r := by
        have ha_tr := multiExpCoeff_trunc (B := harperBlockAbove T₀ (2 ^ (m + 1))) k (pairPrimeCoeff x α Δ)
          (harper_expBlock_len_ok hL k (fun _ => Finset.filter_subset _ _)) (ℓ + 1)
        have hb_tr : ∀ n : ℕ, (2 ^ (2 * (m + 1))) ^ r < n → sqHomCoeff (sqShell x m) r (pairPrimeSqCoeff x α Δ) n = 0 := by
          intro n hgt; unfold sqHomCoeff
          have hnot : ¬∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn (sqShell x m) q ∧ q.primeFactorsList.length = r := by
            rintro ⟨q, rfl, hsm_q, hlen_q⟩
            have hq_le : q ≤ (2 ^ (m + 1)) ^ r :=
              smooth_len_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (min_le_left _ _))
                (Nat.one_le_pow _ _ (by norm_num)) hsm_q hlen_q.le
            have : q ^ 2 ≤ (2 ^ (2 * (m + 1))) ^ r := by
              calc q ^ 2 ≤ ((2 ^ (m + 1)) ^ r) ^ 2 := Nat.pow_le_pow_left hq_le 2
                _ = (2 ^ (2 * (m + 1))) ^ r := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
            omega
          simp [hnot]
        unfold pairExpAboveCoeff harperExpTotalLen
        rw [dirichletPolyAt_dirichletConv le_rfl ha_tr hb_tr s, hsq_eval r]
      have hQ_m2 : (pairPrimeSqPoly x α Δ s).re ≤ (2 : ℝ) ^ ((m : ℝ) / 2) + 80 := by
        have hll_m : Real.log (Real.log ((2 : ℝ) ^ (m + 1))) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
          rw [Real.log_pow]
          have hpos : 0 < ((m + 1 : ℕ) : ℝ) * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
          have h1 := Real.log_le_sub_one_of_pos hpos
          have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have hm_2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
            have hm_half : m / 2 + 1 ≤ 2 ^ (m / 2) := by have := Nat.lt_two_pow_self (n := m / 2); omega
            have hpow_le : ((2 ^ (m / 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hcast : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 2
              linarith
            have hcast1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((m / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * (m / 2 + 1))
            have hcast2 : ((m / 2 + 1 : ℕ) : ℝ) ≤ ((2 ^ (m / 2) : ℕ) : ℝ) := by exact_mod_cast hm_half
            linarith
          nlinarith
        linarith
      have hratio_ge1 : 1 ≤ ‖pairHarperQ x α Δ m s‖ ^ (2 * r) / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * r) :=
        (one_le_div (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hm_fail.le _)
      have hterm_bd : Real.exp (2 * k * ((pairPrimePoly x α Δ s).re + (pairPrimeSqPoly x α Δ s).re)) ≤
          Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
            ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (m + 1))) ^ r)
              (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ m)
                (sqHomCoeff (sqShell x m) r (pairPrimeSqCoeff x α Δ))) s‖ ^ 2 /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * r) := by
        rw [hconv_eval, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm r 2]
        have hre_split : (pairPrimePoly x α Δ s).re ≤
            3 * (2 : ℝ) ^ ((m : ℝ) / 2) +
            (∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ harperBlockAbove T₀ (2 ^ (m + 1)) i,
              pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)).re := by
          rw [hP_split, Complex.add_re]
          linarith [Complex.re_le_norm (∑ p ∈ ((Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime).filter (fun p => p ≤ 2 ^ (m + 1)),
            pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s))]
        have htot_re : 2 * k * ((pairPrimePoly x α Δ s).re + (pairPrimeSqPoly x α Δ s).re) ≤
            (2 * k * ((m₀ : ℝ) + 80) + 8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) +
            2 * k * (∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ harperBlockAbove T₀ (2 ^ (m + 1)) i,
              pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)).re := by
          have hm0_nn : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg _
          nlinarith
        calc Real.exp (2 * k * ((pairPrimePoly x α Δ s).re + (pairPrimeSqPoly x α Δ s).re))
            ≤ Real.exp (2 * k * ((m₀ : ℝ) + 80)) * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
                Real.exp (2 * k * (∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ harperBlockAbove T₀ (2 ^ (m + 1)) i,
                  pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)).re) := by
              rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr htot_re
          _ ≤ Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
                ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ) (pairExpAboveCoeff k T₀ α Δ ℓ m) s‖ ^ 2 * 1 := by
              have h0 := mul_le_mul_of_nonneg_left hP_ab (by positivity :
                0 ≤ Real.exp (2 * k * ((m₀ : ℝ) + 80)) * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)))
              refine h0.trans_eq ?_
              unfold pairExpAboveCoeff; rw [Real.exp_add]; ring
          _ ≤ _ := by
              have h1 := mul_le_mul_of_nonneg_left hratio_ge1 (by positivity :
                0 ≤ Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
                  ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ) (pairExpAboveCoeff k T₀ α Δ ℓ m) s‖ ^ 2)
              exact h1.trans_eq (by ring)
      have hm_in : m ∈ Finset.Icc m₀ (min m_sp m_max) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm_Icc).1, le_min hsm (Finset.mem_Icc.mp hm_Icc).2⟩
      have hsingle := Finset.single_le_sum (f := fun n : ℕ =>
        Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (8 * k * (2 : ℝ) ^ ((n : ℝ) / 2)) *
          ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (n + 1))) ^ sqSmallR n)
            (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ n)
              (sqHomCoeff (sqShell x n) (sqSmallR n) (pairPrimeSqCoeff x α Δ))) s‖ ^ 2 /
          ((2 : ℝ) ^ (-(n : ℝ) / 10)) ^ (2 * sqSmallR n)) (fun _ _ => by positivity) hm_in
      unfold pairSqMajorantAt
      have hnn1 : 0 ≤ Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) *
          ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ) (pairExpCoeff k T₀ α Δ ℓ) s‖ ^ 2 := by positivity
      have hnn3 : 0 ≤ ∑ n ∈ Finset.Icc (m_sp + 1) m_max,
          Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
            ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ) s‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (n + 1))) ^ sqLargeR k T₀ n)
              (sqHomCoeff (sqShell x n) (sqLargeR k T₀ n) (pairPrimeSqCoeff x α Δ)) s‖ /
            ((2 : ℝ) ^ (-(n : ℝ) / 10)) ^ (sqLargeR k T₀ n) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    · push Not at hsm
      set r := sqLargeR k T₀ m
      have hP2 := pair_prod_exp_le (Δ := Δ) (t := t) (α := α) hk (by linarith : k ≤ 2 * k) hL hℓ
        (harperBlock T₀) (fun _ => Finset.Subset.rfl) (fun i hi => by
          have hA_nn : 0 ≤ harperA T₀ i := Real.rpow_nonneg (harperBeta_pos hL.hT_ee1 i).le _
          have hg := hgood i hi; unfold pairHarperF at hg; linarith)
      have hP_eq : pairPrimePoly x α Δ s =
          ∑ i ∈ Finset.range (ℓ + 1), ∑ p ∈ harperBlock T₀ i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s) :=
        pairPrimePoly_eq_sum_pairHarperF hL.hT_ee1 α Δ ℓ s
      rw [← hP_eq] at hP2
      have hP_sqrt : Real.exp (2 * k * (pairPrimePoly x α Δ s).re) ≤
          Real.exp 1 * ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ) s‖ := by
        have hsq := Real.sqrt_le_sqrt hP2
        have hl : Real.sqrt (Real.exp (2 * (2 * k) * (pairPrimePoly x α Δ s).re)) =
            Real.exp (2 * k * (pairPrimePoly x α Δ s).re) := by
          rw [show 2 * (2 * k) * (pairPrimePoly x α Δ s).re =
              2 * k * (pairPrimePoly x α Δ s).re + 2 * k * (pairPrimePoly x α Δ s).re by ring,
            Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
        have hr : Real.sqrt (Real.exp 2 * ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ)
              (pairExpCoeff (2 * k) T₀ α Δ ℓ) s‖ ^ 2) =
            Real.exp 1 * ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ)
              (pairExpCoeff (2 * k) T₀ α Δ ℓ) s‖ := by
          rw [Real.sqrt_mul (Real.exp_pos 2).le, Real.sqrt_sq (norm_nonneg _),
            show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos 1).le]
        unfold pairExpCoeff at hr ⊢; linarith
      have hQ_log : (pairPrimeSqPoly x α Δ s).re ≤ Real.log (Real.log T₀) + 60 := by
        have hm_le_sq : 2 ^ m ≤ ⌊Real.sqrt x⌋₊ := by
          have h1 : 2 ^ m ≤ 2 ^ Nat.log 2 ⌊Real.sqrt x⌋₊ := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hm_Icc).2
          have hfl1 : 1 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor (by
            have : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
            simpa using this)
          exact h1.trans (Nat.pow_log_le_self 2 (by omega))
        have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ T₀ := by
          have h1 : (2 : ℝ) ^ m ≤ Real.sqrt x :=
            (by exact_mod_cast hm_le_sq : (2 : ℝ) ^ m ≤ (⌊Real.sqrt x⌋₊ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
          have hT4 : 4 ≤ T₀ := by
            have he2 : Real.exp 2 ≤ Real.exp (Real.exp 1) := Real.exp_le_exp.mpr (by linarith [Real.exp_one_gt_d9])
            have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_one_gt_d9, hL.hT_ee1]
          have h2sq : 2 * Real.sqrt T₀ ≤ T₀ := by
            have : (2 : ℝ) ≤ Real.sqrt T₀ := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
            nlinarith [Real.sq_sqrt (show 0 ≤ T₀ by linarith)]
          rw [pow_succ]; linarith [Real.sqrt_le_sqrt hxT]
        have hlog_pos : 0 < Real.log ((2 : ℝ) ^ (m + 1)) := Real.log_pos (by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega); linarith)
        have hll_le := Real.log_le_log hlog_pos (Real.log_le_log (by positivity) h2m1_le)
        linarith [hL.hll_ge2]
      have hQ_exp : Real.exp (2 * k * (pairPrimeSqPoly x α Δ s).re) ≤ Real.exp (120 * k) * (Real.log T₀) ^ (2 * k) := by
        have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hL.hT_ee1)
        calc _ ≤ Real.exp (2 * k * (Real.log (Real.log T₀) + 60)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hQ_log (by positivity))
          _ = Real.exp (120 * k) * Real.exp (Real.log (Real.log T₀) * (2 * k)) := by rw [← Real.exp_add]; congr 1; ring
          _ = Real.exp (120 * k) * (Real.log T₀) ^ (2 * k) := by rw [← Real.rpow_def_of_pos hlogT_pos]
      have hratio_ge1 : 1 ≤ ‖pairHarperQ x α Δ m s‖ ^ r / ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r :=
        (one_le_div (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hm_fail.le _)
      have hterm_bd : Real.exp (2 * k * ((pairPrimePoly x α Δ s).re + (pairPrimeSqPoly x α Δ s).re)) ≤
          Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
            ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ) s‖ *
            ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ r) (sqHomCoeff (sqShell x m) r (pairPrimeSqCoeff x α Δ)) s‖ /
            ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ r := by
        rw [hsq_eval r, norm_pow, mul_add, Real.exp_add]
        calc Real.exp (2 * k * (pairPrimePoly x α Δ s).re) * Real.exp (2 * k * (pairPrimeSqPoly x α Δ s).re)
            ≤ Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
                ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ) s‖ * 1 := by
              have h0 := mul_le_mul hP_sqrt hQ_exp (Real.exp_pos _).le (by positivity)
              refine h0.trans_eq ?_
              rw [Real.exp_add]; ring
          _ ≤ _ := by
              have h1 := mul_le_mul_of_nonneg_left hratio_ge1 (by positivity :
                0 ≤ Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
                  ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ) s‖)
              exact h1.trans_eq (by ring)
      have hm_in : m ∈ Finset.Icc (m_sp + 1) m_max :=
        Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hm_Icc).2⟩
      have hsingle := Finset.single_le_sum (f := fun n : ℕ =>
        Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
          ‖dirichletPolyAt (harperExpTotalLen (2 * k) T₀ ℓ) (pairExpCoeff (2 * k) T₀ α Δ ℓ) s‖ *
          ‖dirichletPolyAt ((2 ^ (2 * (n + 1))) ^ sqLargeR k T₀ n)
            (sqHomCoeff (sqShell x n) (sqLargeR k T₀ n) (pairPrimeSqCoeff x α Δ)) s‖ /
          ((2 : ℝ) ^ (-(n : ℝ) / 10)) ^ (sqLargeR k T₀ n)) (fun _ _ => by positivity) hm_in
      unfold pairSqMajorantAt
      have hnn1 : 0 ≤ Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) *
          ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ) (pairExpCoeff k T₀ α Δ ℓ) s‖ ^ 2 := by positivity
      have hnn2 : 0 ≤ ∑ n ∈ Finset.Icc m₀ (min m_sp m_max),
          Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2) * Real.exp (8 * k * (2 : ℝ) ^ ((n : ℝ) / 2)) *
            ‖dirichletPolyAt (harperExpTotalLen k T₀ ℓ * (2 ^ (2 * (n + 1))) ^ sqSmallR n)
              (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ n)
                (sqHomCoeff (sqShell x n) (sqSmallR n) (pairPrimeSqCoeff x α Δ))) s‖ ^ 2 /
            ((2 : ℝ) ^ (-(n : ℝ) / 10)) ^ (2 * sqSmallR n) := Finset.sum_nonneg fun _ _ => by positivity
      linarith


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `pairSqMajorantAt` is nonnegative at `k = 2, T₀ = exp(exp 2), Δ = 1`. -/
example : 0 ≤ pairSqMajorantAt 2 (Real.exp (Real.exp 2)) 0 1 0 0 :=
  pairSqMajorantAt_nonneg (by
    have : (1 : ℝ) < Real.exp (Real.exp 2) := Real.one_lt_exp_iff.mpr (Real.exp_pos 2)
    linarith) 0 0

end ZeroHardGapAH.ShiftedHarper
