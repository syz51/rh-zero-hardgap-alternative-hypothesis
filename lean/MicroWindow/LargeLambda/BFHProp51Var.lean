/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHProp51Setup
import Mathlib.Tactic

/-!
# companion Pillar B — Multi-Block Variance, Degree & Prime-Shift Bounds (`BFHProp51Var`)

100% pure-Mathlib (`Bucket B = 0`) analytic bounds powering `BFHProp51`:
1. `sum_beta_j_rpow_le`: geometric-series sum `∑_{k=1}^ℓ β_k^α ≤ β_ℓ^α / (1 - (100/101)^α)`.
2. `bfh_variance_block1_lower`: block-0 variance lower bound `(1/16) L_δ ≤ (1/2) ∑_{S_0} (‖v‖^2 + ‖w‖^2)`.
3. `bfh_total_variance_upper`: total multi-block variance upper bound `(1/2) L_δ + C_v(c) (1 + z_ℓ^2)`.
4. `bfh_block_sq_sum_le`: per-block `∑_{p ∈ S_i} (‖v‖ + ‖w‖)^2` bounds for `blkBumpEps` / `blkDerivEps`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT
open MicroWindow.Localization
open MicroWindow.SeamC
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.ShellLowerBound

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 1. Reusable Geometric-Series Bound on `beta_j` & Reciprocal Squares -/

/-- Exact geometric-series bound `∑_{k=1}^ℓ (β_k)^α ≤ (β_ℓ)^α / (1 - (100/101)^α)` for `α > 0`. -/
lemma sum_beta_j_rpow_le {T α : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) (hα : 0 < α)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ k ∈ Finset.Icc 1 ℓ, (beta_j k T) ^ α ≤
      (beta_j ℓ T) ^ α / (1 - (100 / 101 : ℝ) ^ α) := by
  set r : ℝ := (100 / 101 : ℝ) ^ α
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have h1mr : 0 < 1 - r := by linarith only [hr_lt1]
  induction ℓ with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp only [Finset.Icc_self, Finset.sum_singleton]
      rw [le_div_iff₀ h1mr]
      have hnn : 0 ≤ (beta_j 1 T) ^ α := Real.rpow_nonneg (beta_j_pos hT).le _
      nlinarith only [hnn, hr_pos]
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : beta_j m T = (100 / 101 : ℝ) * beta_j (m + 1) T := by
        have h := beta_j_succ hm1 T; linarith only [h]
      have hrpow : (beta_j m T) ^ α = r * (beta_j (m + 1) T) ^ α := by
        rw [hstep, Real.mul_rpow (by norm_num) (beta_j_pos hT).le]
      have h1 := ih hm1
      rw [hrpow] at h1
      have hident : (beta_j (m + 1) T) ^ α + r * (beta_j (m + 1) T) ^ α / (1 - r) =
          (beta_j (m + 1) T) ^ α / (1 - r) := by field_simp [h1mr.ne']; ring
      linarith only [h1, hident]

private lemma sum_inv_sq_primeSet_le {S : Finset ℕ} (hS : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  by_cases hne : S.Nonempty
  · set N := S.sup id
    have hN2 : 2 ≤ N := by obtain ⟨p, hp⟩ := hne; exact (hS p hp).trans (Finset.le_sup (f := id) hp)
    have hsub : S ⊆ Finset.Icc 2 N := fun p hp => Finset.mem_Icc.mpr ⟨hS p hp, Finset.le_sup (f := id) hp⟩
    have hstrong : ∀ K : ℕ, 1 ≤ K → ∑ n ∈ Finset.Icc 2 K, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 - 1 / (K : ℝ) := by
      intro K hK; induction K with
      | zero => omega
      | succ r ih =>
        by_cases hr : r = 0
        · subst hr; simp
        · have hI : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp)]
          have h1 := ih (by omega)
          have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
            rw [div_sub_div _ _ hr_pos.ne' hr1_pos.ne', one_mul, mul_one]
            have hsub' : ((r + 1 : ℕ) : ℝ) - (r : ℝ) = 1 := by push_cast; ring
            rw [hsub']
            refine one_div_le_one_div_of_le (mul_pos hr_pos hr1_pos) ?_
            have hr_le : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
            nlinarith only [hr_pos, hr_le]
          linarith only [h1, hstep]
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (hstrong N (by omega))
    have h2 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith only [h1, h2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; norm_num

/-! ## 2. Block-0 Variance Lower Bound & Total / Per-Block Variance Upper Bounds -/

/-- Block-0 variance lower bound: `(1 / 16) * L_delta δ ≤ (1 / 2) * ∑_{p ∈ S_0} (‖v_p‖^2 + ‖w_p‖^2)`. -/
lemma bfh_variance_block1_lower {c B_bd θ T δ : ℝ} (hc : 0 < c) (hB_nn : 0 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13)
    {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    (hlog_gap : (3 / 4 : ℝ) * L_delta δ ≤
      Real.log (min (1 / (4 * δ)) (Real.log (T_j 1 T) / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T))) -
        Real.log (Real.log (bfhPcut c B_bd j T))) :
    (1 / 16 : ℝ) * L_delta δ ≤
      (1 / 2 : ℝ) * ∑ p ∈ bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩,
        (‖bfhV T δ j p‖ ^ 2 + ‖bfhW T δ j p‖ ^ 2) := by
  obtain ⟨_, _, hL2_pos, hL3_ge200, hL2_huge, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  obtain ⟨hLδ_lo, _, hδ_pos⟩ := bfh_L_delta_bounds hc hT hδ_lo hδ_hi
  have hj1 : 1 ≤ j := hℓ1.trans hℓj
  have hLδ_ge200 : 200 ≤ L_delta δ := by
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le, hL2_huge]
  set M_x : ℝ := min (1 / (4 * δ)) (Real.log (T_j 1 T) / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T))
  set X : ℝ := Real.exp M_x
  have hD_ge100 : 100 ≤ 100 + 8 * |Real.log (1 / c)| + 240 * L_3 T := by
    linarith [abs_nonneg (Real.log (1 / c)), hL3_ge200]
  have hlogT1_pos : 0 < Real.log (T_j 1 T) := lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT le_rfl).2.2
  have hMx_pos : 0 < M_x := lt_min (by positivity) (div_pos hlogT1_pos (by linarith only [hD_ge100]))
  have hPcut_ge4 : 4 ≤ bfhPcut c B_bd j T := by
    have hz_pos := (z_bfh_bounds hθ hθ1 hθ_gt hT hj1 hjK).1
    have hAj : 30 ≤ bfhAj c j T := by unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), hz_pos]
    unfold bfhPcut; have h1 : 100 ≤ 10 ^ 5 * (B_bd + 100) * bfhAj c j T := by nlinarith only [hB_nn, hAj]
    nlinarith only [h1]
  have hlog_Pcut_pos : 0 < Real.log (bfhPcut c B_bd j T) := Real.log_pos (by linarith only [hPcut_ge4])
  have hlog_Pcut_le : Real.log (bfhPcut c B_bd j T) ≤ M_x := by
    have h0 : 0 ≤ Real.log M_x - Real.log (Real.log (bfhPcut c B_bd j T)) := by linarith only [hlog_gap, hLδ_ge200]
    exact (Real.log_le_log_iff hlog_Pcut_pos hMx_pos).mp (by linarith only [h0])
  have hPcut_le_X : bfhPcut c B_bd j T ≤ X := by
    dsimp only [X]; rw [← Real.exp_log (by linarith only [hPcut_ge4] : 0 < bfhPcut c B_bd j T)]
    exact Real.exp_le_exp.mpr hlog_Pcut_le
  have hX_le_T1 : X ≤ T_j 1 T := by
    dsimp only [X]
    have hT1_pos : 0 < T_j 1 T := lt_of_lt_of_le (Real.exp_pos 6) (T_j_ge_exp6 hT le_rfl).1
    rw [← Real.exp_log hT1_pos]
    exact Real.exp_le_exp.mpr ((min_le_right _ _).trans (div_le_self hlogT1_pos.le (by linarith only [hD_ge100])))
  have hX_ge4 : 4 ≤ X := hPcut_ge4.trans hPcut_le_X
  have hm_P := (abs_le.mp (mertens_second_approx hPcut_ge4)).2
  have hm_X := (abs_le.mp (mertens_second_approx hX_ge4)).1
  have hpart : (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime =
      (Finset.Icc 1 ⌊bfhPcut c B_bd j T⌋₊).filter Nat.Prime ∪ primeIoc (bfhPcut c B_bd j T) X := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, primeIoc, Finset.mem_Ioc]
    have hfl : ⌊bfhPcut c B_bd j T⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono hPcut_le_X
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h : p ≤ ⌊bfhPcut c B_bd j T⌋₊
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hfl⟩, hp⟩
      · exact ⟨⟨hp.one_le, h2⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 ⌊bfhPcut c B_bd j T⌋₊).filter Nat.Prime) (primeIoc (bfhPcut c B_bd j T) X) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hsum_inv_ge : (1 / 2 : ℝ) * L_delta δ ≤ ∑ p ∈ primeIoc (bfhPcut c B_bd j T) X, (1 : ℝ) / (p : ℝ) := by
    have hsum_eq : ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ (Finset.Icc 1 ⌊bfhPcut c B_bd j T⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ primeIoc (bfhPcut c B_bd j T) X, (1 : ℝ) / (p : ℝ)) := by
      rw [hpart, Finset.sum_union hdisj]
    have hlogX : Real.log X = M_x := Real.log_exp M_x
    rw [hlogX] at hm_X
    linarith only [hm_P, hm_X, hsum_eq, hlog_gap, hLδ_ge200]
  have hZ := bfh_Z_lam_le hc hθ hθ1 hθ_gt hT hδ_lo hj1 hjK
  have hzj_le : z_bfh j T ≤ 30 * L_3 T := (z_bfh_bounds hθ hθ1 hθ_gt hT hj1 hjK).2.2.1
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) :=
    Z_lam_nonneg (mul_pos hδ_pos (lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT hj1).2.2))
  have hcp_ge_half : ∀ p ∈ primeIoc (bfhPcut c B_bd j T) X, (1 / 2 : ℝ) ≤ ‖c_prime (T_j j T) δ p‖ := by
    intro p hp
    have hpr := primeIoc_prime _ _ p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hp_le_X : (p : ℝ) ≤ X :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith only [hX_ge4]))
    have hp_le_Tj : (p : ℝ) ≤ T_j j T := (hp_le_X.trans hX_le_T1).trans (T_j_mono hj1 hT)
    have hlogp_le : Real.log (p : ℝ) ≤ M_x := (Real.log_le_log hp_pos hp_le_X).trans_eq (Real.log_exp M_x)
    have hδlp : δ * Real.log (p : ℝ) ≤ 1 / 4 := by
      have h2 := mul_le_mul_of_nonneg_left (hlogp_le.trans (min_le_left _ _)) hδ_pos.le
      have h3 : δ * (1 / (4 * δ)) = 1 / 4 := by field_simp [hδ_pos.ne']
      linarith only [h2, h3]
    have hp_rpow_ge : (3 / 4 : ℝ) ≤ (p : ℝ) ^ (-δ) := by
      rw [Real.rpow_def_of_pos hp_pos]
      have h1 := Real.add_one_le_exp (-(δ * Real.log (p : ℝ)))
      have heq : Real.log (p : ℝ) * -δ = -(δ * Real.log (p : ℝ)) := by ring
      rw [heq]; linarith only [h1, hδlp]
    have hLx_ge : Real.log (T_j 1 T) ≤ Real.log (T_j j T) :=
      Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 6) (T_j_ge_exp6 hT le_rfl).1) (T_j_mono hj1 hT)
    have hu_le : Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T) := by
      have h2 := (div_le_div_of_nonneg_right (hlogp_le.trans (min_le_right _ _)) (lt_of_lt_of_le hlogT1_pos hLx_ge).le).trans
        (div_le_div_of_nonneg_left (div_nonneg hlogT1_pos.le (by linarith only [hD_ge100])) hlogT1_pos hLx_ge)
      have h3 : Real.log (T_j 1 T) / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T) / Real.log (T_j 1 T) =
          1 / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T) := by field_simp [hlogT1_pos.ne']
      linarith only [h2, h3]
    have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log (T_j j T) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (lt_of_lt_of_le hlogT1_pos hLx_ge).le
    have hu_le1 : Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 := hu_le.trans (by rw [div_le_one (by linarith only [hD_ge100])]; linarith only [hD_ge100])
    have hb_err := (abs_b_delta_prime_add_one_le hpr hp_le_Tj hδ_pos).1
    have hcoeff_bd : 10 + 2 * Z_lam (δ * Real.log (T_j j T)) ≤ (1 / 4 : ℝ) * (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T) := by
      linarith only [hZ, hzj_le]
    have herr_le : |b_delta p (T_j j T) δ + 1| ≤ 1 / 4 := by
      have h1 : (Real.log (p : ℝ) / Real.log (T_j j T)) * (1 - Real.log (p : ℝ) / Real.log (T_j j T)) ≤
          Real.log (p : ℝ) / Real.log (T_j j T) := by nlinarith only [hu_nn, hu_le1]
      have h2 : |b_delta p (T_j j T) δ + 1| ≤ (10 + 2 * Z_lam (δ * Real.log (T_j j T))) *
          (Real.log (p : ℝ) / Real.log (T_j j T)) := by nlinarith only [hb_err, h1, hZ_nn]
      have h3 := h2.trans (mul_le_mul hcoeff_bd hu_le hu_nn (by linarith only [hD_ge100]))
      have h4 : (1 / 4 : ℝ) * (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T) *
          (1 / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T)) = 1 / 4 := by
        field_simp [(by linarith only [hD_ge100] : (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T) ≠ 0)]
      linarith only [h3, h4]
    have hb_ge : (3 / 4 : ℝ) ≤ |b_delta p (T_j j T) δ| := by
      have h := (abs_le.mp herr_le).2; have habs : -b_delta p (T_j j T) δ ≤ |b_delta p (T_j j T) δ| := neg_le_abs _
      linarith only [h, habs]
    unfold c_prime
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
    have hmul := mul_le_mul hb_ge hp_rpow_ge (by norm_num) (abs_nonneg _)
    linarith only [hmul]
  have hsub_S0 : primeIoc (bfhPcut c B_bd j T) X ⊆ bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩ := by
    intro p hp; unfold bfhBlockS; simp only [↓reduceIte]
    have hfl := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hfl.1, hfl.2.trans (Nat.floor_mono hX_le_T1)⟩,
      (Finset.mem_filter.mp hp).2⟩
  calc (1 / 16 : ℝ) * L_delta δ
      = (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) * L_delta δ)) := by ring
    _ ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ∑ p ∈ primeIoc (bfhPcut c B_bd j T) X, (1 : ℝ) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_inv_ge (by norm_num)) (by norm_num)
    _ = (1 / 2 : ℝ) * ∑ p ∈ primeIoc (bfhPcut c B_bd j T) X, (1 / 4 : ℝ) * ((1 : ℝ) / (p : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ) * ∑ p ∈ primeIoc (bfhPcut c B_bd j T) X, (‖bfhV T δ j p‖ ^ 2 + ‖bfhW T δ j p‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by norm_num)
        have hpr := primeIoc_prime _ _ p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        have hv_sq : ‖bfhV T δ j p‖ ^ 2 = ‖c_prime (T_j j T) δ p‖ ^ 2 * ((1 : ℝ) / (p : ℝ)) := by
          unfold bfhV
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
            mul_pow, Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hp_pos.le, one_div]
        have h1 : (1 / 4 : ℝ) ≤ ‖c_prime (T_j j T) δ p‖ ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num) (hcp_ge_half p hp) 2; linarith only [this]
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ))
        have hw_nn : 0 ≤ ‖bfhW T δ j p‖ ^ 2 := sq_nonneg _
        linarith only [hv_sq, h2, hw_nn]
    _ ≤ (1 / 2 : ℝ) * ∑ p ∈ bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩, (‖bfhV T δ j p‖ ^ 2 + ‖bfhW T δ j p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_S0 fun _ _ _ => by positivity) (by norm_num)

private lemma bfhW_norm_sq_le {c θ T δ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ_gt : beta0 T ≤ θ) (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13)
    {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K_bfh θ T) {p : ℕ} (hpr : Nat.Prime p) :
    ‖bfhW T δ j p‖ ^ 2 ≤ ((bfhAj c j T) ^ 2 / 4) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
  obtain ⟨_, _, hL2_pos, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  obtain ⟨_, _, hδ_pos⟩ := bfh_L_delta_bounds hc hT hδ_lo hδ_hi
  have hZ := bfh_Z_lam_le hc hθ hθ1 hθ_gt hT hδ_lo hj1 hjK
  have hTj_pos : 0 < T_j j T := lt_of_lt_of_le (Real.exp_pos 6) (T_j_ge_exp6 hT hj1).1
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) :=
    Z_lam_nonneg (mul_pos hδ_pos (lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT hj1).2.2))
  have hz_pos := (z_bfh_bounds hθ hθ1 hθ_gt hT hj1 hjK).1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  unfold bfhW; split_ifs with hpsq
  · have hp2x : (p : ℝ) ^ 2 ≤ T_j j T := by
      have := pow_le_pow_left₀ hp_pos.le hpsq 2; rwa [Real.sq_sqrt hTj_pos.le] at this
    have hLx : 0 < Real.log (T_j j T) := lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT hj1).2.2
    have hu_le : 2 * Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 := by
      rw [div_le_one hLx, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (pow_pos hp_pos 2) hp2x
    have h2u : (2 * Real.log (p : ℝ) / Real.log (T_j j T)) * (1 - 2 * Real.log (p : ℝ) / Real.log (T_j j T)) ≤ 1 := by
      nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log (T_j j T) - 1 / 2)]
    have hb := abs_b_delta_prime_sq_le hpr hp2x hδ_pos
    have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith)
    have hcq : ‖c_primeSq (T_j j T) δ p‖ ≤ bfhAj c j T / 2 := by
      unfold c_primeSq
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _)]
      have h1 : |b_delta (p ^ 2) (T_j j T) δ| * ((p : ℝ) ^ 2) ^ (-δ) ≤ 11 + Z_lam (δ * Real.log (T_j j T)) :=
        (mul_le_of_le_one_right (abs_nonneg _) hrp).trans (by nlinarith only [hb, hu_le, h2u, hZ_nn])
      unfold bfhAj; linarith only [h1, hZ, abs_nonneg (Real.log (1 / c)), hz_pos]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), mul_pow, inv_pow, one_div]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hcq 2).trans_eq (by ring)) (by positivity)
  · rw [norm_zero, zero_pow two_ne_zero]; positivity

/-- Total multi-block variance upper bound across all `ℓ` blocks (`1 ≤ ℓ ≤ j ≤ K`). -/
lemma bfh_total_variance_upper {c B_bd θ T δ : ℝ} (hc : 0 < c)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (hδ_ub : δ ≤ 1 / 2)
    {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T) :
    (1 / 2 : ℝ) * ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i,
        (‖bfhV T δ j p‖ ^ 2 + ‖bfhW T δ j p‖ ^ 2) ≤
      (1 / 2 : ℝ) * L_delta δ +
        (250 + 40 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + (40 + 4 * |Real.log (1 / c)|) ^ 2) *
          (1 + (z_bfh ℓ T) ^ 2) := by
  have hdisj := bfhBlockS_pairwise_disjoint (c := c) (B_bd := B_bd) (j := j) (ℓ := ℓ) hT
  set Sall := Finset.biUnion Finset.univ (fun i : Fin ℓ => bfhBlockS c B_bd T j ℓ i)
  have hSall_sub : Sall ⊆ primeSet (T_j ℓ T) := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    have hmem := mem_primesUpTo.mp (bfhBlockS_subset_primesUpTo i hi)
    have hfl : bfhBlockB T ℓ i ≤ ⌊T_j ℓ T⌋₊ := Nat.floor_mono (T_j_mono (by have := i.2; omega) hT)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmem.2.two_le, hmem.1.trans hfl⟩, hmem.2⟩
  have hsum_v : ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ ^ 2 ≤
      L_delta δ + (90 + 80 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + 320) * (1 + (z_bfh ℓ T) ^ 2) := by
    rw [← Finset.sum_biUnion fun a _ b _ hab => hdisj hab]
    have hrew : ∀ p ∈ Sall, ‖bfhV T δ j p‖ ^ 2 = ‖c_prime (T_j j T) δ p‖ ^ 2 / (p : ℝ) := fun p hp => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (primeSet_prime _ p (hSall_sub hp)).pos
      unfold bfhV
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
        mul_pow, Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hp_pos.le, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hrew]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSall_sub fun _ _ _ => by positivity).trans
      (bfh_variance_upper hc hθ hθ1 hθ_gt hT hδ_lo hδ_ub hℓ1 hℓj hjK)
  have hsum_w : ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhW T δ j p‖ ^ 2 ≤ (bfhAj c j T) ^ 2 / 4 := by
    rw [← Finset.sum_biUnion fun a _ b _ hab => hdisj hab]
    have hinv := sum_inv_sq_primeSet_le (S := Sall) fun p hp => (primeSet_prime _ p (hSall_sub hp)).two_le
    calc ∑ p ∈ Sall, ‖bfhW T δ j p‖ ^ 2
        ≤ ∑ p ∈ Sall, ((bfhAj c j T) ^ 2 / 4) * ((1 : ℝ) / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum fun p hp => bfhW_norm_sq_le hc hθ hθ1 hθ_gt hT hδ_lo hδ_hi (hℓ1.trans hℓj) hjK
            (primeSet_prime _ p (hSall_sub hp))
      _ = ((bfhAj c j T) ^ 2 / 4) * ∑ p ∈ Sall, (1 : ℝ) / (p : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ((bfhAj c j T) ^ 2 / 4) * 1 := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (bfhAj c j T) ^ 2 / 4 := mul_one _
  have hzj_le_zℓ : z_bfh j T ≤ z_bfh ℓ T := by
    unfold z_bfh
    exact Real.log_le_log (by have := beta_j_pos (j := j) hT; positivity)
      (one_div_le_one_div_of_le (beta_j_pos (j := ℓ) hT) (beta_j_mono hℓj hT))
  have hz_pos := (z_bfh_bounds hθ hθ1 hθ_gt hT (hℓ1.trans hℓj) hjK).1
  have hAj_sq : (bfhAj c j T) ^ 2 / 4 ≤ (40 + 4 * |Real.log (1 / c)|) ^ 2 + 16 * (z_bfh ℓ T) ^ 2 := by
    have hAj_le : bfhAj c j T ≤ (40 + 4 * |Real.log (1 / c)|) + 4 * z_bfh ℓ T := by unfold bfhAj; linarith only [hzj_le_zℓ]
    have hAj_nn : 0 ≤ bfhAj c j T := by unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), hz_pos]
    have h1 := pow_le_pow_left₀ hAj_nn hAj_le 2
    nlinarith only [h1, sq_nonneg ((40 + 4 * |Real.log (1 / c)|) - 4 * z_bfh ℓ T)]
  have hsum_add : ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ ^ 2 + ‖bfhW T δ j p‖ ^ 2) =
      (∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ ^ 2) +
      (∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhW T δ j p‖ ^ 2) := by simp_rw [Finset.sum_add_distrib]
  rw [hsum_add]
  have hA1 := sq_nonneg (14 + 2 * |Real.log (1 / c)|)
  have hA2 := sq_nonneg (40 + 4 * |Real.log (1 / c)|)
  have hz2 := sq_nonneg (z_bfh ℓ T)
  nlinarith only [hsum_v, hsum_w, hAj_sq, hA1, hA2, hz2]

/-- Per-block `∑_{p ∈ S_i} (‖v‖ + ‖w‖)^2` bound for `blkBumpEps` / `blkDerivEps`. -/
lemma bfh_block_sq_sum_le {c B_bd θ T δ : ℝ} (hc : 0 < c)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (hδ_ub : δ ≤ 1 / 2)
    {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T) (i : Fin ℓ) :
    (i.1 = 0 → ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2 ≤
      4 * bfhMaxS1Ac c * L_2 T) ∧
    (i.1 ≠ 0 → ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2 ≤
      3 * 10 ^ 6 * ((16 + 2 * |Real.log (1 / c)|) ^ 2 + 10) * (c_bfh (i.1 + 1) T) ^ 2) := by
  have h2sq : ∀ p : ℕ, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2 ≤ 2 * (‖bfhV T δ j p‖ ^ 2 + ‖bfhW T δ j p‖ ^ 2) := fun p => by
    nlinarith only [sq_nonneg (‖bfhV T δ j p‖ - ‖bfhW T δ j p‖)]
  constructor
  · intro hi0
    have hS0_sub : bfhBlockS c B_bd T j ℓ i ⊆ primeSet (T_j 1 T) := fun p hp => by
      have hmem := mem_primesUpTo.mp (bfhBlockS_subset_primesUpTo i hp)
      unfold bfhBlockB at hmem; rw [hi0] at hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmem.2.two_le, hmem.1⟩, hmem.2⟩
    have hsum_v : ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ ^ 2 ≤
        L_delta δ + (90 + 80 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + 320) * (1 + (z_bfh 1 T) ^ 2) := by
      have hrew : ∀ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ ^ 2 = ‖c_prime (T_j j T) δ p‖ ^ 2 / (p : ℝ) := fun p hp => by
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (primeSet_prime _ p (hS0_sub hp)).pos
        unfold bfhV
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
          mul_pow, Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hp_pos.le, div_eq_mul_inv]
      rw [Finset.sum_congr rfl hrew]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hS0_sub fun _ _ _ => by positivity).trans
        (bfh_variance_upper hc hθ hθ1 hθ_gt hT hδ_lo hδ_ub le_rfl (hℓ1.trans hℓj) hjK)
    have hsum_w : ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhW T δ j p‖ ^ 2 ≤ (bfhAj c j T) ^ 2 / 4 := by
      have hinv := sum_inv_sq_primeSet_le (S := bfhBlockS c B_bd T j ℓ i) fun p hp =>
        (primeSet_prime _ p (hS0_sub hp)).two_le
      calc ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhW T δ j p‖ ^ 2
          ≤ ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ((bfhAj c j T) ^ 2 / 4) * ((1 : ℝ) / (p : ℝ) ^ 2) :=
            Finset.sum_le_sum fun p hp => bfhW_norm_sq_le hc hθ hθ1 hθ_gt hT hδ_lo hδ_hi (hℓ1.trans hℓj) hjK
              (primeSet_prime _ p (hS0_sub hp))
        _ = ((bfhAj c j T) ^ 2 / 4) * ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (1 : ℝ) / (p : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ ((bfhAj c j T) ^ 2 / 4) * 1 := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (bfhAj c j T) ^ 2 / 4 := mul_one _
    obtain ⟨_, _, hL2_pos, hL3_ge200, hL2_huge, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
    obtain ⟨_, hLδ_hi, _⟩ := bfh_L_delta_bounds hc hT hδ_lo hδ_hi
    have hz1_le : z_bfh 1 T ≤ 30 * L_3 T := (z_bfh_bounds hθ hθ1 hθ_gt hT le_rfl (by omega)).2.2.1
    have hzj_le : z_bfh j T ≤ 30 * L_3 T := (z_bfh_bounds hθ hθ1 hθ_gt hT (hℓ1.trans hℓj) hjK).2.2.1
    have hL3_sq : (L_3 T) ^ 2 ≤ L_2 T := by
      have h1 : (200 : ℝ) ^ 4 ≤ L_3 T ^ 4 := pow_le_pow_left₀ (by norm_num) hL3_ge200 4
      have h2 : L_3 T ^ 6 = L_3 T ^ 2 * L_3 T ^ 4 := by ring
      nlinarith only [h1, h2, hL3_le]
    have hz1_sq : 1 + (z_bfh 1 T) ^ 2 ≤ 901 * L_2 T := by
      have hz1_nn : 0 ≤ z_bfh 1 T := (z_bfh_bounds hθ hθ1 hθ_gt hT le_rfl (by omega)).1.le
      have h1 := pow_le_pow_left₀ hz1_nn hz1_le 2
      nlinarith only [h1, hL3_sq, hL2_huge]
    have hAj_sq : (bfhAj c j T) ^ 2 / 4 ≤ 8 * (14 + 2 * |Real.log (1 / c)|) ^ 2 * L_2 T + 3600 * L_2 T := by
      have hAj_le : bfhAj c j T ≤ 4 * (14 + 2 * |Real.log (1 / c)|) + 120 * L_3 T := by
        unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), hzj_le]
      have hAj_nn : 0 ≤ bfhAj c j T := by
        unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), (z_bfh_bounds hθ hθ1 hθ_gt hT (hℓ1.trans hℓj) hjK).1]
      have h1 := pow_le_pow_left₀ hAj_nn hAj_le 2
      have h2 : (bfhAj c j T) ^ 2 / 4 ≤ 8 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + 7200 * (L_3 T) ^ 2 := by
        nlinarith only [h1, sq_nonneg (4 * (14 + 2 * |Real.log (1 / c)|) - 120 * L_3 T)]
      have h3 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
      have h4 : 0 ≤ (14 + 2 * |Real.log (1 / c)|) ^ 2 := sq_nonneg _
      have hL3_sq2 : 7200 * (L_3 T) ^ 2 ≤ 3600 * L_2 T := by
        have h1' : (200 : ℝ) ^ 4 ≤ L_3 T ^ 4 := pow_le_pow_left₀ (by norm_num) hL3_ge200 4
        have h2' : L_3 T ^ 6 = L_3 T ^ 2 * L_3 T ^ 4 := by ring
        nlinarith only [h1', h2', hL3_le]
      nlinarith only [h2, h3, h4, hL3_sq2]
    have htot_le : (∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ ^ 2) +
        (∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhW T δ j p‖ ^ 2) ≤ 2 * bfhMaxS1Ac c * L_2 T := by
      have hA1 := sq_nonneg (14 + 2 * |Real.log (1 / c)|)
      have hA2 := sq_nonneg (14 + |Real.log (1 / c)|)
      have habs := abs_nonneg (Real.log (1 / c))
      have hL1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
      have hmul1 : (90 + 80 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + 320) * (1 + (z_bfh 1 T) ^ 2) ≤
          (90 + 80 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + 320) * (901 * L_2 T) :=
        mul_le_mul_of_nonneg_left hz1_sq (by linarith only [hA1])
      have habs_le : |Real.log (1 / c)| ≤ |Real.log (1 / c)| * L_2 T := le_mul_of_one_le_right habs hL1
      unfold bfhMaxS1Ac
      nlinarith only [hsum_v, hsum_w, hLδ_hi, hmul1, hAj_sq, habs_le, hA1, hA2, hL2_pos]
    calc ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2
        ≤ ∑ p ∈ bfhBlockS c B_bd T j ℓ i, 2 * (‖bfhV T δ j p‖ ^ 2 + ‖bfhW T δ j p‖ ^ 2) :=
          Finset.sum_le_sum fun p _ => h2sq p
      _ = 2 * ((∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ ^ 2) +
            (∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhW T δ j p‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (2 * bfhMaxS1Ac c * L_2 T) := mul_le_mul_of_nonneg_left htot_le (by norm_num)
      _ = 4 * bfhMaxS1Ac c * L_2 T := by ring
  · intro hi0
    have hS_eq : bfhBlockS c B_bd T j ℓ i = primeIoc (T_j i.1 T) (T_j (i.1 + 1) T) := by
      unfold bfhBlockS; simp [hi0]
    have hi2 : 2 ≤ i.1 + 1 := by omega
    have hi_le_j : i.1 + 1 ≤ j := by have := i.2; omega
    have hsum_v : ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ ^ 2 ≤
        (100 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 400) * (1 + (z_bfh (i.1 + 1) T) ^ 2) := by
      rw [hS_eq]
      have hrew : ∀ p ∈ primeIoc (T_j i.1 T) (T_j (i.1 + 1) T),
          ‖bfhV T δ j p‖ ^ 2 = ‖c_prime (T_j j T) δ p‖ ^ 2 / (p : ℝ) := fun p hp => by
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (primeIoc_prime _ _ p hp).pos
        unfold bfhV
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
          mul_pow, Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hp_pos.le, div_eq_mul_inv]
      rw [Finset.sum_congr rfl hrew]
      simpa [Nat.add_sub_cancel] using bfh_increment_variance_upper hc hθ hθ1 hθ_gt hT hδ_lo hδ_ub hi2 hi_le_j hjK
    have hsum_w : ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhW T δ j p‖ ^ 2 ≤ (bfhAj c j T) ^ 2 / 4 := by
      have hinv := sum_inv_sq_primeSet_le (S := bfhBlockS c B_bd T j ℓ i) fun p hp =>
        (mem_primesUpTo.mp (bfhBlockS_subset_primesUpTo i hp)).2.two_le
      calc ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhW T δ j p‖ ^ 2
          ≤ ∑ p ∈ bfhBlockS c B_bd T j ℓ i, ((bfhAj c j T) ^ 2 / 4) * ((1 : ℝ) / (p : ℝ) ^ 2) :=
            Finset.sum_le_sum fun p hp => bfhW_norm_sq_le hc hθ hθ1 hθ_gt hT hδ_lo hδ_hi (hℓ1.trans hℓj) hjK
              (mem_primesUpTo.mp (bfhBlockS_subset_primesUpTo i hp)).2
        _ = ((bfhAj c j T) ^ 2 / 4) * ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (1 : ℝ) / (p : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ ((bfhAj c j T) ^ 2 / 4) * 1 := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (bfhAj c j T) ^ 2 / 4 := mul_one _
    have hzj_le : z_bfh j T ≤ z_bfh (i.1 + 1) T := by
      unfold z_bfh
      exact Real.log_le_log (by have := beta_j_pos (j := j) hT; positivity)
        (one_div_le_one_div_of_le (beta_j_pos (j := i.1 + 1) hT) (beta_j_mono hi_le_j hT))
    have hz_bd := z_bfh_bounds hθ hθ1 hθ_gt hT (by omega : 1 ≤ i.1 + 1) (hi_le_j.trans hjK)
    have hAj_sq : (bfhAj c j T) ^ 2 / 4 ≤ 9 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 16 * (z_bfh (i.1 + 1) T) ^ 2 := by
      have hAj_le : bfhAj c j T ≤ 3 * (16 + 2 * |Real.log (1 / c)|) + 4 * z_bfh (i.1 + 1) T := by
        unfold bfhAj; linarith only [hzj_le, abs_nonneg (Real.log (1 / c))]
      have hAj_nn : 0 ≤ bfhAj c j T := by
        unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), (z_bfh_bounds hθ hθ1 hθ_gt hT (hℓ1.trans hℓj) hjK).1]
      have h1 := pow_le_pow_left₀ hAj_nn hAj_le 2
      nlinarith only [h1, sq_nonneg (3 * (16 + 2 * |Real.log (1 / c)|) - 4 * z_bfh (i.1 + 1) T)]
    have hc_ge1 : 1 ≤ c_bfh (i.1 + 1) T := by
      have hlog_nn : 0 ≤ Real.log (c_bfh (i.1 + 1) T) := by linarith only [hz_bd.1, hz_bd.2.1]
      have hc_pos := (c_bfh_pos_and_anti (i := i.1 + 1) le_rfl hT).1
      rw [← Real.exp_log hc_pos, ← Real.exp_zero]; exact Real.exp_le_exp.mpr hlog_nn
    have hz2_le_c2 : 1 + (z_bfh (i.1 + 1) T) ^ 2 ≤ 8101 * (c_bfh (i.1 + 1) T) ^ 2 := by
      have h1 : (z_bfh (i.1 + 1) T) ^ 2 ≤ (90 * c_bfh (i.1 + 1) T) ^ 2 :=
        pow_le_pow_left₀ hz_bd.1.le hz_bd.2.2.2 2
      have h2 : (1 : ℝ) ≤ (c_bfh (i.1 + 1) T) ^ 2 := by nlinarith only [hc_ge1]
      nlinarith only [h1, h2]
    have hA_nn : 0 ≤ (16 + 2 * |Real.log (1 / c)|) ^ 2 := sq_nonneg _
    have hz2_nn : 0 ≤ (z_bfh (i.1 + 1) T) ^ 2 := sq_nonneg _
    have htot : (∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ ^ 2) +
        (∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhW T δ j p‖ ^ 2) ≤
        150 * ((16 + 2 * |Real.log (1 / c)|) ^ 2 + 10) * (1 + (z_bfh (i.1 + 1) T) ^ 2) := by
      nlinarith only [hsum_v, hsum_w, hAj_sq, hA_nn, hz2_nn]
    calc ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2
        ≤ ∑ p ∈ bfhBlockS c B_bd T j ℓ i, 2 * (‖bfhV T δ j p‖ ^ 2 + ‖bfhW T δ j p‖ ^ 2) :=
          Finset.sum_le_sum fun p _ => h2sq p
      _ = 2 * ((∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ ^ 2) +
            (∑ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhW T δ j p‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * (150 * ((16 + 2 * |Real.log (1 / c)|) ^ 2 + 10) * (1 + (z_bfh (i.1 + 1) T) ^ 2)) :=
          mul_le_mul_of_nonneg_left htot (by norm_num)
      _ ≤ 2 * (150 * ((16 + 2 * |Real.log (1 / c)|) ^ 2 + 10) * (8101 * (c_bfh (i.1 + 1) T) ^ 2)) := by gcongr
      _ ≤ 3 * 10 ^ 6 * ((16 + 2 * |Real.log (1 / c)|) ^ 2 + 10) * (c_bfh (i.1 + 1) T) ^ 2 := by
          have hc2 : 0 ≤ (c_bfh (i.1 + 1) T) ^ 2 := sq_nonneg _
          nlinarith only [hA_nn, hc2]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_beta_j_rpow_le` applies at `ℓ = 1`, `α = 1`,
`T = exp (exp (exp 200))`. -/
example :
    ∑ k ∈ Finset.Icc 1 1, (beta_j k (Real.exp (Real.exp (Real.exp 200)))) ^ (1 : ℝ) ≤
      (beta_j 1 (Real.exp (Real.exp (Real.exp 200)))) ^ (1 : ℝ) /
        (1 - (100 / 101 : ℝ) ^ (1 : ℝ)) :=
  sum_beta_j_rpow_le le_rfl one_pos le_rfl

end MicroWindow.LargeLambda
