/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperSqMajorant
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart3

/-!
# Paper B2-2 Unified (`W2A`) — Pair-Shifted 4-Region Pointwise Harper Majorant (`ShiftedHarperPointwise`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input structures):
defines the full 4-region continuous nonnegative pair-shifted Harper + Soundararajan majorant
`pairHarperMajorantTotal` and proves `pair_harper_pointwise_majorant`.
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

/-- Full 4-region continuous nonnegative pair-shifted Harper + Soundararajan majorant. -/
def pairHarperMajorantTotal (k C_sl C_maj T₀ α Δ : ℝ) (t : ℝ) : ℝ :=
  let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let I := harperI (harperBetaMax k C_sl) T₀
  Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (I - 1))) *
    pairSqMajorantAt k T₀ α Δ (I - 1) t +
  ∑ j ∈ Finset.Ico 1 I, ∑ ℓ_bad ∈ Finset.Ico j I,
    Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
      (‖pairHarperF T₀ α Δ ℓ_bad j s‖ ^ (2 * harperM T₀ j) / (harperA T₀ j) ^ (2 * harperM T₀ j)) *
      pairSqMajorantAt k T₀ α Δ (j - 1) t +
  Real.exp (2 * k * s0V0 k T₀) *
    ∑ ℓ ∈ Finset.range I,
      ‖pairHarperF T₀ α Δ ℓ 0 s‖ ^ (2 * harperM T₀ 0) / (harperA T₀ 0) ^ (2 * harperM T₀ 0) +
  ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
    Real.exp (2 * k * ((V : ℝ) + 1)) *
      (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V)
            (pairPrimeCoeff (s0Cutoff C_sl T₀ V) α Δ)) s‖ ^ 2 /
          ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
       ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V)
            (pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ)) s‖ ^ 2 /
          ((V : ℝ) / 8) ^ (2 * s0Power C_sl V))


lemma pairHarperMajorantTotal_nonneg {k C_sl C_maj T₀ α Δ : ℝ} (hT : 1 ≤ T₀) (t : ℝ) :
    0 ≤ pairHarperMajorantTotal k C_sl C_maj T₀ α Δ t := by
  unfold pairHarperMajorantTotal
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact mul_nonneg (Real.exp_pos _).le (pairSqMajorantAt_nonneg hT _ t)
  · refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => ?_
    have hA_sq : 0 ≤ (harperA T₀ j) ^ (2 * harperM T₀ j) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (norm_nonneg _) _) hA_sq))
      (pairSqMajorantAt_nonneg hT _ t)
  · refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => ?_)
    have hA_sq : 0 ≤ (harperA T₀ 0) ^ (2 * harperM T₀ 0) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    exact div_nonneg (pow_nonneg (norm_nonneg _) _) hA_sq
  · refine Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (add_nonneg ?_ ?_)
    · exact div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    · exact div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)


lemma continuous_pairHarperMajorantTotal (k C_sl C_maj T₀ α Δ : ℝ) :
    Continuous (pairHarperMajorantTotal k C_sl C_maj T₀ α Δ) := by
  unfold pairHarperMajorantTotal
  refine (((continuous_const.mul (continuous_pairSqMajorantAt k T₀ α Δ _)).add
    (continuous_finset_sum_real _ _ fun j _ =>
      continuous_finset_sum_real _ _ fun ℓ _ =>
        (continuous_const.mul (((continuous_pairHarperF_norm T₀ α Δ ℓ j).pow _).div_const _)).mul
          (continuous_pairSqMajorantAt k T₀ α Δ _))).add
    (continuous_const.mul (continuous_finset_sum_real _ _ fun ℓ _ =>
      ((continuous_pairHarperF_norm T₀ α Δ ℓ 0).pow _).div_const _))).add
    (continuous_finset_sum_real _ _ fun _ _ =>
      continuous_const.mul (((continuous_norm_sq_dirichletPolyAt _ _).div_const _).add
        ((continuous_norm_sq_dirichletPolyAt _ _).div_const _)))


/-! ## 4. Soundararajan `S(0)` Pair-Shifted Homogeneous Majorant -/

private lemma pair_s0_G_le_VMax {k C_sl C_maj T₀ α Δ t G : ℝ}
    (hk : 0 < k) (hCsl : 1 ≤ C_sl) (hT : Real.exp (Real.exp 2) ≤ T₀)
    (hCmaj : C_maj ≤ Real.log T₀ / Real.log (Real.log T₀)) (hα0 : 0 ≤ α)
    (hBFH_sq : G ≤ Real.exp (2 * k *
      (-((1 / 2 : ℝ) * (ccPrimeSum ((Real.log T₀) ^ 2) (α * Real.log ((Real.log T₀) ^ 2) + lambda_unit) t +
        ccPrimeSum ((Real.log T₀) ^ 2) (α * Real.log ((Real.log T₀) ^ 2) + lambda_unit) (t + Δ))) +
      C_sl * (Real.log T₀ / Real.log ((Real.log T₀) ^ 2)) + C_maj))) :
    G ≤ Real.exp (2 * k * s0VMax C_sl T₀) := by
  have hlogT : Real.exp 2 ≤ Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hT
  have hll : 2 ≤ Real.log (Real.log T₀) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlogT
  have hx2 : 2 ≤ (Real.log T₀) ^ 2 := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith [Real.exp_one_gt_d9]
    nlinarith
  have hlogx : Real.log ((Real.log T₀) ^ 2) = 2 * Real.log (Real.log T₀) := by
    rw [Real.log_pow]; push_cast; ring
  have hlam : lambda_unit ≤ α * Real.log ((Real.log T₀) ^ 2) + lambda_unit := by
    linarith [mul_nonneg hα0 (Real.log_pos (by linarith : (1 : ℝ) < (Real.log T₀) ^ 2)).le]
  have hcc1 := (abs_le.mp (abs_ccPrimeSum_le hx2 hlam t)).1
  have hcc2 := (abs_le.mp (abs_ccPrimeSum_le hx2 hlam (t + Δ))).1
  rw [Real.sqrt_sq (by linarith [Real.exp_pos 2]), hlogx] at hcc1 hcc2
  refine hBFH_sq.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  unfold s0VMax
  have hdiv1 : 46 * Real.log T₀ / (2 * Real.log (Real.log T₀)) = 23 * (Real.log T₀ / Real.log (Real.log T₀)) := by ring
  have hdiv2 : C_sl * (Real.log T₀ / (2 * Real.log (Real.log T₀))) = (C_sl / 2) * (Real.log T₀ / Real.log (Real.log T₀)) := by ring
  have hdiv3 : (C_sl + 50) * Real.log T₀ / Real.log (Real.log T₀) = (C_sl + 50) * (Real.log T₀ / Real.log (Real.log T₀)) := by ring
  have hpos_r : 0 ≤ Real.log T₀ / Real.log (Real.log T₀) := div_nonneg (by linarith [Real.exp_pos 2]) (by linarith)
  rw [hlogx, hdiv2, hdiv3]
  have : 0 ≤ C_sl * (Real.log T₀ / Real.log (Real.log T₀)) :=
    mul_nonneg (by linarith) hpos_r
  linarith [hcc1, hcc2, hdiv1]

private lemma pair_s0_large_pointwise {k C_sl C_maj T₀ α Δ t G : ℝ} {V : ℕ}
    (hk : 0 < k) (hCsl : 1 ≤ C_sl) (hT : Real.exp (Real.exp 1) < T₀)
    (hV_ge : max 1000 (4 * (6 + C_maj)) ≤ (V : ℝ)) (hV_lo : 160 * C_sl ≤ (V : ℝ))
    (hx_ge2 : 2 ≤ s0Cutoff C_sl T₀ V) (hα0 : 0 ≤ α)
    (hG_lo : Real.exp (2 * k * (V : ℝ)) ≤ G) (hG_hi : G ≤ Real.exp (2 * k * ((V : ℝ) + 1)))
    (hBFH : G ≤ Real.exp (2 * k *
      (-((1 / 2 : ℝ) * (ccPrimeSum (s0Cutoff C_sl T₀ V) (α * Real.log (s0Cutoff C_sl T₀ V) + lambda_unit) t +
        ccPrimeSum (s0Cutoff C_sl T₀ V) (α * Real.log (s0Cutoff C_sl T₀ V) + lambda_unit) (t + Δ))) +
      C_sl * (Real.log T₀ / Real.log (s0Cutoff C_sl T₀ V)) + C_maj))) :
    G ≤ Real.exp (2 * k * ((V : ℝ) + 1)) *
      (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeCoeff (s0Cutoff C_sl T₀ V) α Δ))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
       ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
          (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ))
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / ((V : ℝ) / 8) ^ (2 * s0Power C_sl V)) := by
  set x := s0Cutoff C_sl T₀ V
  set r := s0Power C_sl V
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT
  have hV1000 : (1000 : ℝ) ≤ (V : ℝ) := le_trans (le_max_left _ _) hV_ge
  have hV_cmaj : 4 * (6 + C_maj) ≤ (V : ℝ) := le_trans (le_max_right _ _) hV_ge
  have hV_pos : (0 : ℝ) < (V : ℝ) := by linarith
  have hslope : C_sl * (Real.log T₀ / Real.log x) = (V : ℝ) / 4 := by
    have hlogx : Real.log x = 4 * C_sl * Real.log T₀ / (V : ℝ) := by
      dsimp only [x, s0Cutoff]; rw [Real.log_rpow hT_pos]; ring
    rw [hlogx]
    have hlogT_ne : Real.log T₀ ≠ 0 := (Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hT)).ne'
    field_simp [(show C_sl ≠ 0 by linarith), hlogT_ne, hV_pos.ne']
  have hlog_in : (V : ℝ) ≤ -((1 / 2 : ℝ) * (ccPrimeSum x (α * Real.log x + lambda_unit) t +
      ccPrimeSum x (α * Real.log x + lambda_unit) (t + Δ))) + (V : ℝ) / 4 + C_maj := by
    have hle := Real.exp_le_exp.mp (hG_lo.trans hBFH)
    rw [hslope] at hle
    linarith [le_of_mul_le_mul_left hle (by positivity : (0 : ℝ) < 2 * k)]
  have hsum_ge : (V : ℝ) / 2 ≤ (pairPrimePoly x α Δ s).re + (pairPrimeSqPoly x α Δ s).re := by
    linarith [neg_avg_ccPrimeSum_le (Δ := Δ) (t := t) hx_ge2 hα0]
  have hsq_split : pairPrimeSqPoly x α Δ s =
      (∑ p ∈ (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
        pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) +
      (∑ p ∈ s0SqTailBlock C_sl T₀ V, pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) := by
    unfold pairPrimeSqPoly s0SqTailBlock
    have hdisj : Disjoint ((Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime)
        ((Finset.Ioc (V ^ 2) ⌊Real.sqrt x⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have h1 : p ≤ V ^ 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2.trans (min_le_left _ _)
      have h2 : V ^ 2 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1; omega
    rw [← Finset.sum_union hdisj]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨h2, hle⟩, hp⟩ => by by_cases h : p ≤ V ^ 2 <;> [exact Or.inl ⟨⟨h2, h, hle⟩, hp⟩; exact Or.inr ⟨⟨by omega, hle⟩, hp⟩],
      by rintro (⟨⟨h2, _, hle⟩, hp⟩ | ⟨⟨_, hle⟩, hp⟩) <;> [exact ⟨⟨h2, hle⟩, hp⟩; exact ⟨⟨hp.two_le, hle⟩, hp⟩]⟩
  have hsq_small_re : (∑ p ∈ (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
      pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)).re ≤ (V : ℝ) / 8 := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hterm : ∀ p ∈ (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
        ‖pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hc := (norm_pairPrimeSqCoeff_le_cc (x := x) (α := α) (Δ := Δ) hp_pr.one_le).trans
        (norm_ccPrimeSqCoeff_le hx_ge2 hα0 hp_pr.two_le (hle.trans (min_le_right _ _)))
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp_pr.pos 2
      have hpow_norm : ‖((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ = (1 : ℝ) / (p : ℝ) := by
        rw [show ((p ^ 2 : ℕ) : ℂ) = (((p ^ 2 : ℕ) : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]
        simp only [s, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero]
        rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hp_pos.le, one_div]
      rw [norm_mul, hpow_norm]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hsub : (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime ⊆
        (Finset.Icc 2 ⌊((V : ℝ) ^ 2)⌋₊).filter Nat.Prime := fun p hp => by
      have h1 := Finset.mem_filter.mp hp; have h2 := Finset.mem_Icc.mp h1.1
      have hfl : ⌊((V : ℝ) ^ 2)⌋₊ = V ^ 2 := by
        rw [show ((V : ℝ) ^ 2) = ((V ^ 2 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.1, by rw [hfl]; exact h2.2.trans (min_le_left _ _)⟩, h1.2⟩
    have hsum1 : ∑ p ∈ (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
        ‖pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) * (Real.log (Real.log ((V : ℝ) ^ 2)) + 64) := by
      calc _ ≤ (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 2 (min (V ^ 2) ⌊Real.sqrt x⌋₊)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 2 ⌊((V : ℝ) ^ 2)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (Real.log (Real.log ((V : ℝ) ^ 2)) + 64) :=
            mul_le_mul_of_nonneg_left (sum_inv_prime_le (by nlinarith)) (by norm_num)
    have hll_V : Real.log (Real.log ((V : ℝ) ^ 2)) ≤ 2 * Real.log (V : ℝ) := by
      rw [Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (mul_pos two_pos (Real.log_pos (by linarith : (1 : ℝ) < (V : ℝ))))]
    have hlogV_le : Real.log (V : ℝ) ≤ (V : ℝ) / 16 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (V : ℝ) / 32 by positivity)
      rw [Real.log_div hV_pos.ne' (by norm_num)] at h
      have hl32 : Real.log 32 ≤ 4 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
      linarith [hV1000]
    linarith
  have htail_ge : (V : ℝ) / 4 ≤ ‖pairPrimePoly x α Δ s‖ ∨
      (V : ℝ) / 8 ≤ ‖∑ p ∈ s0SqTailBlock C_sl T₀ V, pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ := by
    rw [hsq_split, Complex.add_re] at hsum_ge
    by_contra h; push Not at h
    linarith [Complex.re_le_norm (pairPrimePoly x α Δ s),
      Complex.re_le_norm (∑ p ∈ s0SqTailBlock C_sl T₀ V, pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s))]
  have hxfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hP_eval : dirichletPolyAt (⌊x⌋₊ ^ r) (blockHomCoeff (s0PrimeBlock C_sl T₀ V) r (pairPrimeCoeff x α Δ)) s =
      (pairPrimePoly x α Δ s) ^ r := by
    refine (dirichletPolyAt_blockHom_eq (s0PrimeBlock_prime C_sl T₀ V) r (⌊x⌋₊ ^ r) (pairPrimeCoeff x α Δ) s ?_).trans rfl
    exact fun n hsm hlen => smooth_len_le_pow (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) hxfl1 hsm hlen
  have hQ_eval : dirichletPolyAt (⌊x⌋₊ ^ r) (sqHomCoeff (s0SqTailBlock C_sl T₀ V) r (pairPrimeSqCoeff x α Δ)) s =
      (∑ p ∈ s0SqTailBlock C_sl T₀ V, pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) ^ r := by
    refine (dirichletPolyAt_sqHom_eq (s0SqTailBlock_prime C_sl T₀ V) r (⌊x⌋₊ ^ r) (pairPrimeSqCoeff x α Δ) s ?_).trans rfl
    intro q hsm hlen
    have hfl_sq : ⌊Real.sqrt x⌋₊ ^ 2 ≤ ⌊x⌋₊ := by
      have h1 : (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : ((⌊Real.sqrt x⌋₊ ^ 2 : ℕ) : ℝ) ≤ x := by
        rw [Nat.cast_pow]; calc (⌊Real.sqrt x⌋₊ : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          _ = x := Real.sq_sqrt (by linarith)
      exact Nat.le_floor h2
    have hq : q ≤ ⌊Real.sqrt x⌋₊ ^ r :=
      smooth_len_le_pow (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.le_floor (by push_cast; rw [Real.le_sqrt zero_le_one (by linarith)]; linarith)) hsm hlen
    calc q ^ 2 ≤ (⌊Real.sqrt x⌋₊ ^ r) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = (⌊Real.sqrt x⌋₊ ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ⌊x⌋₊ ^ r := Nat.pow_le_pow_left hfl_sq r
  have h1le : 1 ≤ ‖dirichletPolyAt (⌊x⌋₊ ^ r) (blockHomCoeff (s0PrimeBlock C_sl T₀ V) r (pairPrimeCoeff x α Δ)) s‖ ^ 2 /
      ((V : ℝ) / 4) ^ (2 * r) +
      ‖dirichletPolyAt (⌊x⌋₊ ^ r) (sqHomCoeff (s0SqTailBlock C_sl T₀ V) r (pairPrimeSqCoeff x α Δ)) s‖ ^ 2 /
      ((V : ℝ) / 8) ^ (2 * r) := by
    rw [hP_eval, hQ_eval, norm_pow, norm_pow, ← pow_mul, ← pow_mul, mul_comm r 2]
    rcases htail_ge with hP | hQ
    · have h1 : 1 ≤ ‖pairPrimePoly x α Δ s‖ ^ (2 * r) / ((V : ℝ) / 4) ^ (2 * r) :=
        (one_le_div (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hP _)
      have h2 : 0 ≤ ‖∑ p ∈ s0SqTailBlock C_sl T₀ V, pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ^ (2 * r) /
          ((V : ℝ) / 8) ^ (2 * r) := by positivity
      linarith
    · have h1 : 0 ≤ ‖pairPrimePoly x α Δ s‖ ^ (2 * r) / ((V : ℝ) / 4) ^ (2 * r) := by positivity
      have h2 : 1 ≤ ‖∑ p ∈ s0SqTailBlock C_sl T₀ V, pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ^ (2 * r) /
          ((V : ℝ) / 8) ^ (2 * r) :=
        (one_le_div (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hQ _)
      linarith
  have := mul_le_mul_of_nonneg_left h1le (Real.exp_pos (2 * k * ((V : ℝ) + 1))).le
  linarith

/-! ## 5. Master Pointwise Pair-Shifted Harper Majorant Theorem -/

/-- **Master Pointwise Pair-Shifted Harper Majorant Theorem:**
For ANY `G ≥ 0` satisfying the pair-averaged BFH prime-sum majorant on `x ∈ [2, T₀]`,
`G ≤ pairHarperMajorantTotal k C_sl C_maj T₀ α Δ t`. -/
theorem pair_harper_pointwise_majorant {k C_sl C_maj T₀ α Δ t G : ℝ}
    (hk : 0 < k) (hCsl : 1 ≤ C_sl) (hL : HarperLargeT k C_sl C_maj T₀)
    (hα0 : 0 ≤ α) (hα_half : α ≤ 1 / 2)
    (hBFH : ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → α + lambda_unit / Real.log x ≤ 3 / 2 →
      G ≤ Real.exp (2 * k * (-((1 / 2 : ℝ) * (ccPrimeSum x (α * Real.log x + lambda_unit) t +
        ccPrimeSum x (α * Real.log x + lambda_unit) (t + Δ))) +
        C_sl * (Real.log T₀ / Real.log x) + C_maj))) :
    G ≤ pairHarperMajorantTotal k C_sl C_maj T₀ α Δ t := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set I := harperI (harperBetaMax k C_sl) T₀
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hL.hT_ee1
  have hT1 : 1 ≤ T₀ := by linarith [Real.one_lt_exp_iff.mpr (Real.exp_pos 1), hL.hT_ee1]
  have hI2 : 2 ≤ I := hL.hI_ge2
  have hβ32_of_e4 : ∀ x : ℝ, Real.exp 4 ≤ x → α + lambda_unit / Real.log x ≤ 3 / 2 := fun x hx => by
    have hlogx : 4 ≤ Real.log x := by rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hx
    have hdiv : lambda_unit / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [lambda_unit_lt_one])
    linarith
  have hBFH_at_ℓ : ∀ ℓ < I, (∀ i ≤ ℓ, ‖pairHarperF T₀ α Δ ℓ i s‖ ≤ harperA T₀ i) →
      G ≤ Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ ℓ)) * pairSqMajorantAt k T₀ α Δ ℓ t := by
    intro ℓ hℓ hgood
    have hx_e8 : Real.exp 8 ≤ harperCutoff T₀ ℓ :=
      hL.hx0_e8.trans (harperCutoff_mono hL.hT_ee1 (Nat.zero_le ℓ))
    have hx_e4 : Real.exp 4 ≤ harperCutoff T₀ ℓ := le_trans (Real.exp_le_exp.mpr (by norm_num)) hx_e8
    have hx2 : 2 ≤ harperCutoff T₀ ℓ := hL.hcutoff_ge2 ℓ
    have h1 := hBFH (harperCutoff T₀ ℓ) hx2 (hL.hcutoff_le_T hk hℓ) (hβ32_of_e4 _ hx_e4)
    have hneg := neg_avg_ccPrimeSum_le (Δ := Δ) (t := t) hx2 hα0
    have hlog_eq : Real.log T₀ / Real.log (harperCutoff T₀ ℓ) = 1 / harperBeta T₀ ℓ := by
      unfold harperCutoff; rw [Real.log_rpow hT_pos]
      have hlogT_ne : Real.log T₀ ≠ 0 := (Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)) hL.hT_ee1)).ne'
      field_simp [hlogT_ne, (harperBeta_pos hL.hT_ee1 ℓ).ne']
    rw [hlog_eq, mul_one_div] at h1
    have hsq_m := pair_block_sq_majorant (Δ := Δ) hk hL hℓ hα0 hgood
    calc G ≤ Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ ℓ)) *
          Real.exp (2 * k * ((pairPrimePoly (harperCutoff T₀ ℓ) α Δ s).re +
            (pairPrimeSqPoly (harperCutoff T₀ ℓ) α Δ s).re)) := by
          rw [← Real.exp_add]
          exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq_m (Real.exp_pos _).le
  have hnn1 : 0 ≤ Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (I - 1))) *
      pairSqMajorantAt k T₀ α Δ (I - 1) t := mul_nonneg (Real.exp_pos _).le (pairSqMajorantAt_nonneg hT1 _ t)
  have hnn2 : 0 ≤ ∑ j ∈ Finset.Ico 1 I, ∑ ℓ_bad ∈ Finset.Ico j I,
      Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
        (‖pairHarperF T₀ α Δ ℓ_bad j s‖ ^ (2 * harperM T₀ j) / (harperA T₀ j) ^ (2 * harperM T₀ j)) *
        pairSqMajorantAt k T₀ α Δ (j - 1) t :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (norm_nonneg _) _)
        (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))) (pairSqMajorantAt_nonneg hT1 _ t)
  have hnn3 : 0 ≤ Real.exp (2 * k * s0V0 k T₀) * ∑ ℓ ∈ Finset.range I,
      ‖pairHarperF T₀ α Δ ℓ 0 s‖ ^ (2 * harperM T₀ 0) / (harperA T₀ 0) ^ (2 * harperM T₀ 0) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ =>
      div_nonneg (pow_nonneg (norm_nonneg _) _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))
  have hnn4 : 0 ≤ ∑ V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊,
      Real.exp (2 * k * ((V : ℝ) + 1)) *
        (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
            (blockHomCoeff (s0PrimeBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeCoeff (s0Cutoff C_sl T₀ V) α Δ)) s‖ ^ 2 /
            ((V : ℝ) / 4) ^ (2 * s0Power C_sl V) +
         ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ V⌋₊ ^ s0Power C_sl V)
            (sqHomCoeff (s0SqTailBlock C_sl T₀ V) (s0Power C_sl V) (pairPrimeSqCoeff (s0Cutoff C_sl T₀ V) α Δ)) s‖ ^ 2 /
            ((V : ℝ) / 8) ^ (2 * s0Power C_sl V)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le
      (add_nonneg (div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))
        (div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)))
  by_cases hAllGood : ∀ ℓ < I, ∀ i ≤ ℓ, ‖pairHarperF T₀ α Δ ℓ i s‖ ≤ harperA T₀ i
  · have h1 := hBFH_at_ℓ (I - 1) (by omega) (hAllGood (I - 1) (by omega))
    unfold pairHarperMajorantTotal; linarith
  · push Not at hAllGood
    set BadJ : Finset ℕ := (Finset.range I).filter (fun i => ∃ ℓ ∈ Finset.Ico i I, harperA T₀ i < ‖pairHarperF T₀ α Δ ℓ i s‖)
    have hBadJ_ne : BadJ.Nonempty := by
      obtain ⟨ℓ, hℓ, i, hi, hfail⟩ := hAllGood
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ℓ, Finset.mem_Ico.mpr ⟨hi, hℓ⟩, hfail⟩⟩
    set j : ℕ := BadJ.min' hBadJ_ne
    have hj_mem : j ∈ BadJ := Finset.min'_mem BadJ hBadJ_ne
    have hj_lt : j < I := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    obtain ⟨ℓ_bad, hℓ_bad, hfail_j⟩ := (Finset.mem_filter.mp hj_mem).2
    by_cases hj0 : j = 0
    · rw [hj0] at hfail_j hℓ_bad
      by_cases hGsm : G ≤ Real.exp (2 * k * s0V0 k T₀)
      · have hA_pos : 0 < harperA T₀ 0 := Real.rpow_pos_of_pos (harperBeta_pos hL.hT_ee1 0) _
        have hrat : 1 ≤ ‖pairHarperF T₀ α Δ ℓ_bad 0 s‖ ^ (2 * harperM T₀ 0) / (harperA T₀ 0) ^ (2 * harperM T₀ 0) :=
          (one_le_div (pow_pos hA_pos _)).mpr (pow_le_pow_left₀ hA_pos.le hfail_j.le _)
        have hsingle := Finset.single_le_sum (f := fun ℓ =>
          ‖pairHarperF T₀ α Δ ℓ 0 s‖ ^ (2 * harperM T₀ 0) / (harperA T₀ 0) ^ (2 * harperM T₀ 0))
          (fun _ _ => div_nonneg (pow_nonneg (norm_nonneg _) _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))
          (Finset.mem_range.mpr (Finset.mem_Ico.mp hℓ_bad).2)
        have h3 : G ≤ Real.exp (2 * k * s0V0 k T₀) * ∑ ℓ ∈ Finset.range I,
            ‖pairHarperF T₀ α Δ ℓ 0 s‖ ^ (2 * harperM T₀ 0) / (harperA T₀ 0) ^ (2 * harperM T₀ 0) := by
          calc G ≤ Real.exp (2 * k * s0V0 k T₀) * 1 := by rw [mul_one]; exact hGsm
            _ ≤ _ := mul_le_mul_of_nonneg_left (hrat.trans hsingle) (Real.exp_pos _).le
        unfold pairHarperMajorantTotal; linarith
      · push Not at hGsm
        have hG_pos : 0 < G := lt_trans (Real.exp_pos _) hGsm
        have hlogT_ge : Real.exp 2 ≤ Real.log T₀ := by
          rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hL.hT_ee2
        have hxsq_e4 : Real.exp 4 ≤ (Real.log T₀) ^ 2 := by
          rw [show Real.exp 4 = (Real.exp 2) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
          exact pow_le_pow_left₀ (Real.exp_pos 2).le hlogT_ge 2
        have hxsq_2 : 2 ≤ (Real.log T₀) ^ 2 := by
          have : (2 : ℝ) ≤ Real.exp 4 := le_trans (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) (Real.exp_le_exp.mpr (by norm_num))
          linarith
        have hxsq_T : (Real.log T₀) ^ 2 ≤ T₀ := by
          have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt T₀ / 2 by positivity)
          rw [Real.log_div (Real.sqrt_pos.mpr hT_pos).ne' (by norm_num), Real.log_sqrt hT_pos.le] at h1
          have hlog_sq : Real.log T₀ ≤ Real.sqrt T₀ := by linarith [Real.log_two_lt_d9]
          calc (Real.log T₀) ^ 2 ≤ (Real.sqrt T₀) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg hT1) hlog_sq 2
            _ = T₀ := Real.sq_sqrt hT_pos.le
        have hG_Vmax : G ≤ Real.exp (2 * k * s0VMax C_sl T₀) :=
          pair_s0_G_le_VMax hk hCsl hL.hT_ee2 hL.hCmaj_log hα0 (hBFH ((Real.log T₀) ^ 2) hxsq_2 hxsq_T (hβ32_of_e4 _ hxsq_e4))
        set V : ℕ := Nat.floor (Real.log G / (2 * k))
        have hV0_lt : s0V0 k T₀ < Real.log G / (2 * k) := by
          rw [lt_div_iff₀ (by positivity)]; have := Real.log_lt_log (Real.exp_pos _) hGsm; rwa [Real.log_exp, mul_comm] at this
        have hVmax_ge : Real.log G / (2 * k) ≤ s0VMax C_sl T₀ := by
          rw [div_le_iff₀ (by positivity)]; have := Real.log_le_log hG_pos hG_Vmax; rwa [Real.log_exp, mul_comm] at this
        have hV_in : V ∈ Finset.Icc ⌊s0V0 k T₀⌋₊ ⌈s0VMax C_sl T₀⌉₊ :=
          Finset.mem_Icc.mpr ⟨Nat.floor_mono hV0_lt.le, (Nat.floor_mono hVmax_ge).trans (Nat.floor_le_ceil _)⟩
        have hG_lo : Real.exp (2 * k * (V : ℝ)) ≤ G := by
          have hs0V0_nn : 0 ≤ s0V0 k T₀ := by unfold s0V0; positivity
          have h1 : (V : ℝ) ≤ Real.log G / (2 * k) := Nat.floor_le (by linarith)
          have h2 : 2 * k * (V : ℝ) ≤ Real.log G := by have := (le_div_iff₀ (by positivity : 0 < 2 * k)).mp h1; linarith
          calc Real.exp (2 * k * (V : ℝ)) ≤ Real.exp (Real.log G) := Real.exp_le_exp.mpr h2
            _ = G := Real.exp_log hG_pos
        have hG_hi : G ≤ Real.exp (2 * k * ((V : ℝ) + 1)) := by
          have h1 : Real.log G / (2 * k) < (V : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : Real.log G ≤ 2 * k * ((V : ℝ) + 1) := by have := (div_lt_iff₀ (by positivity : 0 < 2 * k)).mp h1; linarith
          calc G = Real.exp (Real.log G) := (Real.exp_log hG_pos).symm
            _ ≤ Real.exp (2 * k * ((V : ℝ) + 1)) := Real.exp_le_exp.mpr h2
        have hV_ge_half : s0V0 k T₀ / 2 ≤ (V : ℝ) := by
          linarith [hV0_lt.trans (Nat.lt_floor_add_one _), le_trans (le_max_left 1000 _) hL.hV0_big]
        have hV_ge_all : max 1000 (4 * (6 + C_maj)) ≤ (V : ℝ) :=
          le_trans (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (hL.hV0_big.trans hV_ge_half)
        have hV_160 : 160 * C_sl ≤ (V : ℝ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hL.hV0_big.trans hV_ge_half)
        have hxV_e4 : Real.exp 4 ≤ s0Cutoff C_sl T₀ V := by
          unfold s0Cutoff; rw [Real.rpow_def_of_pos hT_pos]; apply Real.exp_le_exp.mpr
          have hV_le : (V : ℝ) ≤ s0VMax C_sl T₀ + 2 := by
            have := Nat.floor_le (by linarith [show 0 ≤ s0V0 k T₀ by unfold s0V0; positivity] : 0 ≤ Real.log G / (2 * k))
            linarith
          have hV_pos : (0 : ℝ) < (V : ℝ) := by linarith
          have hstep : 4 * C_sl * Real.log T₀ / (s0VMax C_sl T₀ + 2) ≤ 4 * C_sl * Real.log T₀ / (V : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg (by positivity) (Real.log_nonneg hT1)) hV_pos hV_le
          have hrew : Real.log T₀ * (4 * C_sl / (V : ℝ)) = 4 * C_sl * Real.log T₀ / (V : ℝ) := by ring
          linarith [hL.hVmax_cut]
        have hxV_2 : 2 ≤ s0Cutoff C_sl T₀ V :=
          le_trans (le_trans (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) (Real.exp_le_exp.mpr (by norm_num))) hxV_e4
        have hxV_T : s0Cutoff C_sl T₀ V ≤ T₀ := by
          unfold s0Cutoff
          have h1 : 4 * C_sl / (V : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc T₀ ^ (4 * C_sl / (V : ℝ)) ≤ T₀ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 h1
            _ = T₀ := Real.rpow_one T₀
        have hs0_pt := pair_s0_large_pointwise (Δ := Δ) hk hCsl hL.hT_ee1 hV_ge_all hV_160 hxV_2 hα0 hG_lo hG_hi
          (hBFH (s0Cutoff C_sl T₀ V) hxV_2 hxV_T (hβ32_of_e4 _ hxV_e4))
        have hsingle := Finset.single_le_sum (f := fun W : ℕ =>
          Real.exp (2 * k * ((W : ℝ) + 1)) *
            (‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ W⌋₊ ^ s0Power C_sl W)
                (blockHomCoeff (s0PrimeBlock C_sl T₀ W) (s0Power C_sl W) (pairPrimeCoeff (s0Cutoff C_sl T₀ W) α Δ)) s‖ ^ 2 /
                ((W : ℝ) / 4) ^ (2 * s0Power C_sl W) +
             ‖dirichletPolyAt (⌊s0Cutoff C_sl T₀ W⌋₊ ^ s0Power C_sl W)
                (sqHomCoeff (s0SqTailBlock C_sl T₀ W) (s0Power C_sl W) (pairPrimeSqCoeff (s0Cutoff C_sl T₀ W) α Δ)) s‖ ^ 2 /
                ((W : ℝ) / 8) ^ (2 * s0Power C_sl W)))
          (fun _ _ => mul_nonneg (Real.exp_pos _).le
            (add_nonneg (div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))
              (div_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)))) hV_in
        unfold pairHarperMajorantTotal; linarith
    · have hj1 : 1 ≤ j := by omega
      have hgood_prev : ∀ i ≤ j - 1, ‖pairHarperF T₀ α Δ (j - 1) i s‖ ≤ harperA T₀ i := by
        intro i hi; by_contra hgt; push Not at hgt
        have hi_mem : i ∈ BadJ := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), j - 1, Finset.mem_Ico.mpr ⟨hi, by omega⟩, hgt⟩
        have hmin := Finset.min'_le BadJ i hi_mem; omega
      have h1 := hBFH_at_ℓ (j - 1) (by omega) hgood_prev
      have hA_pos : 0 < harperA T₀ j := Real.rpow_pos_of_pos (harperBeta_pos hL.hT_ee1 j) _
      have hrat : 1 ≤ ‖pairHarperF T₀ α Δ ℓ_bad j s‖ ^ (2 * harperM T₀ j) / (harperA T₀ j) ^ (2 * harperM T₀ j) :=
        (one_le_div (pow_pos hA_pos _)).mpr (pow_le_pow_left₀ hA_pos.le hfail_j.le _)
      have hterm_j : G ≤ Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
          (‖pairHarperF T₀ α Δ ℓ_bad j s‖ ^ (2 * harperM T₀ j) / (harperA T₀ j) ^ (2 * harperM T₀ j)) *
          pairSqMajorantAt k T₀ α Δ (j - 1) t := by
        calc G ≤ Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) * 1 *
              pairSqMajorantAt k T₀ α Δ (j - 1) t := by rw [mul_one]; exact h1
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le)
              (pairSqMajorantAt_nonneg hT1 _ t)
      have hinner := Finset.single_le_sum (f := fun ℓ =>
        Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j - 1))) *
          (‖pairHarperF T₀ α Δ ℓ j s‖ ^ (2 * harperM T₀ j) / (harperA T₀ j) ^ (2 * harperM T₀ j)) *
          pairSqMajorantAt k T₀ α Δ (j - 1) t)
        (fun _ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg (norm_nonneg _) _)
          (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))) (pairSqMajorantAt_nonneg hT1 _ t)) hℓ_bad
      have houter := Finset.single_le_sum (f := fun j' => ∑ ℓ ∈ Finset.Ico j' I,
        Real.exp (2 * k * (6 + C_maj + C_sl / harperBeta T₀ (j' - 1))) *
          (‖pairHarperF T₀ α Δ ℓ j' s‖ ^ (2 * harperM T₀ j') / (harperA T₀ j') ^ (2 * harperM T₀ j')) *
          pairSqMajorantAt k T₀ α Δ (j' - 1) t)
        (fun j' _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (div_nonneg (pow_nonneg (norm_nonneg _) _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)))
          (pairSqMajorantAt_nonneg hT1 _ t)) (Finset.mem_Ico.mpr ⟨hj1, hj_lt⟩)
      unfold pairHarperMajorantTotal; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `pairHarperMajorantTotal` is continuous and nonnegative at
`T₀ = exp(exp 2), α = 0, Δ = 1/2`. -/
example :
    Continuous (pairHarperMajorantTotal 1 1 1 (Real.exp (Real.exp 2)) 0 (1 / 2)) ∧
    0 ≤ pairHarperMajorantTotal 1 1 1 (Real.exp (Real.exp 2)) 0 (1 / 2) 0 :=
  ⟨continuous_pairHarperMajorantTotal 1 1 1 _ 0 (1 / 2),
   pairHarperMajorantTotal_nonneg (by
     have : (1 : ℝ) < Real.exp (Real.exp 2) := Real.one_lt_exp_iff.mpr (Real.exp_pos 2)
     linarith) 0⟩

end ZeroHardGapAH.ShiftedHarper
