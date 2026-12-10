/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.LargeLambdaCor2Aux
import Mathlib.Tactic

/-!
# companion Large-Λ — Single-Bin Coefficient, Length & Envelope Bounds (`LargeLambdaCor2Env`)
100% pure-Mathlib (`Bucket B = 0`) parameter and envelope bounds feeding `LargeLambdaCor2Bins`:
`cor2_coeff_bounds`, `cor2_length_and_shift_bounds`, and `cor2_env_bound`.
-/
set_option autoImplicit false
open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT MicroWindow.Localization
open MicroWindow.SeamC HardGapBarrier1.HadamardBFH HardGapBarrier1.ShellLowerBound
namespace MicroWindow.LargeLambda
noncomputable section

/-- Single-block parameters (`S_0`, `Δ₀`, `X₀`, `a₀`, `U_max`, `P₀`) for Pillar A2. -/
def cor2S0 (T : ℝ) : Finset ℕ := primeIoc (10 ^ 8 : ℝ) (x_big T)
def cor2Delta (T : ℝ) : ℝ := 2 * Real.sqrt (L_2 T)
def cor2X (T : ℝ) : ℝ := 10000 * (cor2Delta T) ^ 8 * L_2 T
def cor2A (T : ℝ) : ℝ := 4 * Real.pi * (cor2Delta T) ^ 8
def cor2Umax (T : ℝ) : ℝ := 24 * L_2 T + 6
def cor2P0 (T : ℝ) : ℕ := ⌊2304 * (cor2Delta T) ^ 8⌋₊ + 1

lemma cor2_coeff_bounds {T δ : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2)
    (hLδ_big : (10 ^ 6 : ℝ) ≤ L_delta δ) :
    (∀ p ∈ cor2S0 T, ‖cor2V T δ p‖ ≤ 12 / Real.sqrt (p : ℝ)) ∧
    (∀ p ∈ cor2S0 T, ‖cor2V T δ p‖ + ‖cor2W T δ p‖ ≤ 1 / 500) ∧
    ((1 / 4 : ℝ) * Real.sqrt (L_delta δ)) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ ^ 2 + ‖cor2W T δ p‖ ^ 2) ∧
    (1 / 2 : ℝ) * ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ ^ 2 + ‖cor2W T δ p‖ ^ 2) ≤ (1 / 2 : ℝ) * L_delta δ + 3000 ∧
    ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 2 ≤ 4 * L_2 T ∧
    ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 3 ≤ 60000 := by
  obtain ⟨hT_pos, _, _, _, hL2_huge, _, _, _, _, _, hx2, _⟩ := large_lambda_tower_L3 hT
  have ht_self : T ∈ Set.Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  obtain ⟨hδ_pos, _, _, _, hZ1, hLδ_le, _⟩ := large_lambda_Z_and_err_le hT hδ_lb hδ_ub ht_self
  have hv_norm : ∀ p ∈ cor2S0 T, ‖cor2V T δ p‖ = ‖c_prime (x_big T) δ p‖ / Real.sqrt (p : ℝ) := fun p hp => by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (primeIoc_prime _ _ p hp).pos
    unfold cor2V
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
      Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hw_norm_le : ∀ p ∈ cor2S0 T, ‖cor2W T δ p‖ ≤ 6 / (p : ℝ) := fun p hp => by
    have hp_pr := primeIoc_prime _ _ p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
    unfold cor2W; split_ifs with hsq
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (norm_c_primeSq_le_six hp_pr hsq hx2 hδ_pos hZ1) hp_pos.le
    · rw [norm_zero]; positivity
  have hv_le : ∀ p ∈ cor2S0 T, ‖cor2V T δ p‖ ≤ 12 / Real.sqrt (p : ℝ) := fun p hp => by
    rw [hv_norm p hp]
    have hpx : (p : ℝ) ≤ x_big T :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith))
    exact div_le_div_of_nonneg_right (norm_c_prime_le_twelve (primeIoc_prime _ _ p hp) hpx hδ_pos hZ1) (Real.sqrt_nonneg _)
  have hp_gt : ∀ p ∈ cor2S0 T, (10 ^ 8 : ℝ) < (p : ℝ) := fun p hp => by
    have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    rw [show ⌊(10 ^ 8 : ℝ)⌋₊ = 10 ^ 8 by norm_num] at h1
    exact_mod_cast h1
  have hsum_le18 : ∀ p ∈ cor2S0 T, ‖cor2V T δ p‖ + ‖cor2W T δ p‖ ≤ 18 / Real.sqrt (p : ℝ) := fun p hp => by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith [hp_gt p hp]
    have hsq_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hinv : (6 : ℝ) / (p : ℝ) ≤ 6 / Real.sqrt (p : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) hsq_le
    have h18 : (12 : ℝ) / Real.sqrt (p : ℝ) + 6 / Real.sqrt (p : ℝ) = 18 / Real.sqrt (p : ℝ) := by ring
    linarith only [hv_le p hp, hw_norm_le p hp, hinv, h18]
  have hBmax : ∀ p ∈ cor2S0 T, ‖cor2V T δ p‖ + ‖cor2W T δ p‖ ≤ 1 / 500 := fun p hp => by
    have h1 := hsum_le18 p hp
    have hpg := hp_gt p hp
    have hsq : (10 ^ 4 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num at hpg ⊢; linarith
    have h2 : 18 / Real.sqrt (p : ℝ) ≤ 18 / (10 ^ 4 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
    have h3 : (18 : ℝ) / (10 ^ 4 : ℝ) ≤ 1 / 500 := by norm_num
    linarith only [h1, h2, h3]
  have hv_sq_eq : ∀ p ∈ cor2S0 T, ‖cor2V T δ p‖ ^ 2 = ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) := fun p hp => by
    rw [hv_norm p hp, div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hw_sq_le : ∑ p ∈ cor2S0 T, ‖cor2W T δ p‖ ^ 2 ≤ 1 := by
    have hq := variance_Q_sq_gt_le (M := 100) (by norm_num) hx2 hδ_pos hZ1
    have hsub : ∑ p ∈ cor2S0 T, ‖cor2W T δ p‖ ^ 2 ≤ ∑ p ∈ primeIoc 100 (Real.sqrt (x_big T)),
        ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2) := by
      have hfilt : ∑ p ∈ cor2S0 T, ‖cor2W T δ p‖ ^ 2 = ∑ p ∈ (cor2S0 T).filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt (x_big T)),
          ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p hp => ?_
        unfold cor2W; split_ifs
        · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (primeIoc_prime _ _ p hp).pos
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos),
            ← div_eq_mul_inv, div_pow]
        · simp
      rw [hfilt]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro p hp
      obtain ⟨hpS, hsq⟩ := Finset.mem_filter.mp hp
      have hp_pr := primeIoc_prime _ _ p hpS
      have hp_gt100 : ⌊(100 : ℝ)⌋₊ < p := by
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpS).1).1
        have h100 : ⌊(100 : ℝ)⌋₊ ≤ ⌊(10 ^ 8 : ℝ)⌋₊ := Nat.floor_mono (by norm_num)
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt100, Nat.le_floor hsq⟩, hp_pr⟩
    linarith [hsub, hq]
  have hv_hi : ∑ p ∈ cor2S0 T, ‖cor2V T δ p‖ ^ 2 ≤ L_delta δ + 5850 := by
    rw [Finset.sum_congr rfl hv_sq_eq]
    have hsub : cor2S0 T ⊆ primeSet (x_big T) := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(primeIoc_prime _ _ p hp).two_le,
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩, primeIoc_prime _ _ p hp⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (variance_x_big_le hT hδ_lb hδ_ub)
  have hvar_lo : ((1 / 4 : ℝ) * Real.sqrt (L_delta δ)) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ ^ 2 + ‖cor2W T δ p‖ ^ 2) := by
    have hlo : (1 / 8 : ℝ) * L_delta δ ≤ ∑ p ∈ cor2S0 T, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) :=
      variance_x_big_tail_ge hT hδ_lb hδ_ub hLδ_big
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hsum_ge : ∑ p ∈ cor2S0 T, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) ≤
        ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ ^ 2 + ‖cor2W T δ p‖ ^ 2) := by
      refine Finset.sum_le_sum fun p hp => ?_; rw [hv_sq_eq p hp]; linarith [sq_nonneg ‖cor2W T δ p‖]
    have h16 : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
    rw [h16]; linarith only [hlo, hsum_ge]
  have hvar_hi : (1 / 2 : ℝ) * ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ ^ 2 + ‖cor2W T δ p‖ ^ 2) ≤ (1 / 2 : ℝ) * L_delta δ + 3000 := by
    rw [Finset.sum_add_distrib]; linarith only [hv_hi, hw_sq_le]
  have hW_le : ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 2 ≤ 4 * L_2 T := by
    have h2 : ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 2 ≤ 2 * ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ ^ 2 + ‖cor2W T δ p‖ ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (‖cor2V T δ p‖ - ‖cor2W T δ p‖)]
    linarith only [h2, hvar_hi, hLδ_le, hL2_huge]
  have hM3 : ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 3 ≤ 60000 := by
    calc ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 3
        ≤ ∑ p ∈ cor2S0 T, (18 / Real.sqrt (p : ℝ)) ^ 3 := Finset.sum_le_sum fun p hp =>
            pow_le_pow_left₀ (by positivity) (hsum_le18 p hp) 3
      _ = 5832 * ∑ p ∈ cor2S0 T, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp => ?_
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (primeIoc_prime _ _ p hp).pos
            rw [div_pow, show (18 : ℝ) ^ 3 = 5832 by norm_num, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3,
              ← Real.rpow_mul hp_pos.le, div_eq_mul_inv, one_div]; norm_num
      _ ≤ 5832 * 10 := mul_le_mul_of_nonneg_left
            (sum_inv_prime_rpow_three_halves_le fun p hp => primeIoc_prime _ _ p hp) (by norm_num)
      _ ≤ 60000 := by norm_num
  exact ⟨hv_le, hBmax, hvar_lo, hvar_hi, hW_le, hM3⟩

lemma cor2_length_and_shift_bounds {T δ : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2) :
    ((bfhBumpPoly (cor2Delta T) (cor2X T)).natDegree : ℝ) ≤ 10 ^ 12 * (L_2 T) ^ 9 ∧
    ((((⌊x_big T⌋₊ ^ 2) ^ (bfhBumpPoly (cor2Delta T) (cor2X T)).natDegree : ℕ) : ℝ)) ≤ T ^ (1 / 100 : ℝ) ∧
    ((((⌊x_big T⌋₊ ^ 2) ^ (bfhBumpPoly (cor2Delta T) (cor2X T)).natDegree : ℕ) : ℝ)) *
      ((((⌊x_big T⌋₊ ^ 2) ^ (bfhBumpPoly (cor2Delta T) (cor2X T)).natDegree : ℕ) : ℝ)) / T ≤ 1 ∧
    (((((⌊x_big T⌋₊ ^ 2) ^ (bfhBumpPoly (cor2Delta T) (cor2X T)).natDegree : ℕ) : ℝ)) *
      ((((⌊x_big T⌋₊ ^ 2) ^ (bfhBumpPoly (cor2Delta T) (cor2X T)).natDegree : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) *
      (Real.log (2 * ((((⌊x_big T⌋₊ ^ 2) ^ (bfhBumpPoly (cor2Delta T) (cor2X T)).natDegree : ℕ) : ℝ)) *
        ((((⌊x_big T⌋₊ ^ 2) ^ (bfhBumpPoly (cor2Delta T) (cor2X T)).natDegree : ℕ) : ℝ)) * T)) ^ ((5 : ℝ) / 2) /
      (T * Real.log T)) ≤ 1 ∧
    (8 / Real.log T) * (1280 * Real.log (2 * ((((⌊x_big T⌋₊ ^ 2) ^ (bfhBumpPoly (cor2Delta T) (cor2X T)).natDegree : ℕ) : ℝ))) +
      ∑ p ∈ primesUpTo (cor2P0 T), Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤ 20000 ∧
    (8 / Real.log T) * (∑ p ∈ (cor2S0 T).filter (fun p => cor2P0 T < p),
      (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖cor2V T δ p‖) * (800 * (cor2Delta T) ^ 12) ≤ 1 := by
  set B₀ := ⌊x_big T⌋₊
  set d₀ := (bfhBumpPoly (cor2Delta T) (cor2X T)).natDegree
  set N_prod := (B₀ ^ 2) ^ d₀
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, hlogx, _, hxe6, hx2, hx_le_T⟩ :=
    large_lambda_tower_L3 hT
  have ht_self : T ∈ Set.Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  obtain ⟨hδ_pos, _, _, _, hZ1, _, _⟩ := large_lambda_Z_and_err_le hT hδ_lb hδ_ub ht_self
  have hΔ2 : (cor2Delta T) ^ 2 = 4 * L_2 T := by unfold cor2Delta; rw [mul_pow, Real.sq_sqrt hL2_pos.le]; norm_num
  have hΔ8 : (cor2Delta T) ^ 8 = 256 * (L_2 T) ^ 4 := by
    rw [show (cor2Delta T) ^ 8 = ((cor2Delta T) ^ 2) ^ 4 by ring, hΔ2]; ring
  have hΔ12 : (cor2Delta T) ^ 12 = 4096 * (L_2 T) ^ 6 := by
    rw [show (cor2Delta T) ^ 12 = ((cor2Delta T) ^ 2) ^ 6 by ring, hΔ2]; ring
  have hd_le : (d₀ : ℝ) ≤ 10 ^ 12 * (L_2 T) ^ 9 := by
    have h1 : (d₀ : ℝ) ≤ (bfhDeg (cor2Delta T) (cor2X T) : ℝ) := by
      exact_mod_cast bfhBumpPoly_natDegree_le_bfhDeg (cor2Delta T) (cor2X T)
    have hX_nn : 0 ≤ cor2X T := by unfold cor2X cor2Delta; positivity
    have h2 : (bfhDeg (cor2Delta T) (cor2X T) : ℝ) ≤ 200 * cor2X T * (cor2Delta T) ^ 8 :=
      Nat.floor_le (by positivity)
    have h3 : 200 * cor2X T * (cor2Delta T) ^ 8 = 200 * 10000 * 256 * 256 * (L_2 T) ^ 9 := by
      unfold cor2X; rw [hΔ8]; ring
    have hL9 : 0 ≤ (L_2 T) ^ 9 := by positivity
    nlinarith only [h1, h2, h3, hL9]
  have hN_le : (N_prod : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have hB_le : (B₀ : ℝ) ≤ x_big T := Nat.floor_le (by linarith)
    have h1 : (N_prod : ℝ) ≤ (x_big T) ^ (2 * d₀) := by
      dsimp only [N_prod]; push_cast; rw [← pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg B₀) hB_le (2 * d₀)
    have hexp_le : (2 * d₀ : ℝ) * Real.log (x_big T) ≤ Real.log T / 100 := by
      rw [hlogx]
      have hL3 : (10 ^ 15 : ℝ) ≤ (L_2 T) ^ 3 := by
        have h1' : (10 ^ 26 : ℝ) ^ 3 ≤ (L_2 T) ^ 3 := pow_le_pow_left₀ (by positivity) hL2_huge 3
        norm_num at h1' ⊢; linarith only [h1']
      have hmul : (2 * d₀ : ℝ) * (L_T T / (L_2 T) ^ 12) ≤ (2 * 10 ^ 12 * (L_2 T) ^ 9) * (L_T T / (L_2 T) ^ 12) :=
        mul_le_mul_of_nonneg_right (by linarith only [hd_le]) (by positivity)
      have hsim : (2 * 10 ^ 12 * (L_2 T) ^ 9) * (L_T T / (L_2 T) ^ 12) = L_T T * ((2 * 10 ^ 12) / (L_2 T) ^ 3) := by
        field_simp [hL2_pos.ne']
      have hrat : (2 * 10 ^ 12 : ℝ) / (L_2 T) ^ 3 ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num at hL3 ⊢; linarith only [hL3]
      have hfinal := hmul.trans (hsim.le.trans (mul_le_mul_of_nonneg_left hrat hLT_pos.le))
      change (2 * d₀ : ℝ) * (L_T T / (L_2 T) ^ 12) ≤ L_T T / 100
      linarith only [hfinal]
    have hpow_eq : (x_big T) ^ (2 * d₀) = Real.exp ((2 * d₀ : ℝ) * Real.log (x_big T)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]; push_cast; rfl
    have hT_eq : T ^ (1 / 100 : ℝ) = Real.exp (Real.log T / 100) := by
      rw [Real.rpow_def_of_pos hT_pos]; ring_nf
    rw [hT_eq]; exact h1.trans (hpow_eq.le.trans (Real.exp_le_exp.mpr hexp_le))
  have hT_ge1 : (1 : ℝ) ≤ T := by
    have := Real.add_one_le_exp (Real.exp (Real.exp 200)); have := Real.exp_pos (Real.exp 200); linarith
  have hLT_ge : (10 ^ 50 : ℝ) ≤ Real.log T := by
    have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
    have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 31)
    have h3 : (10 ^ 52 : ℝ) ≤ (L_2 T) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hL2_huge 2; norm_num at this ⊢; linarith only [this]
    rw [show L_T T = Real.log T from rfl] at hL2_31; linarith only [h2, h3, hL2_31]
  have hN_nn : (0 : ℝ) ≤ (N_prod : ℝ) := Nat.cast_nonneg _
  have hN_ge1 : (1 : ℝ) ≤ (N_prod : ℝ) := by
    have hB1 : 1 ≤ B₀ := Nat.le_floor (by push_cast; linarith only [hx2])
    exact_mod_cast Nat.one_le_pow d₀ (B₀ ^ 2) (Nat.one_le_pow 2 B₀ hB1)
  have hN2_le : (N_prod : ℝ) * (N_prod : ℝ) / T ≤ 1 := by
    rw [div_le_one hT_pos]
    calc (N_prod : ℝ) * (N_prod : ℝ) ≤ T ^ (1 / 100 : ℝ) * T ^ (1 / 100 : ℝ) :=
          mul_le_mul hN_le hN_le hN_nn (by positivity)
      _ = T ^ (2 / 100 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
      _ = T := Real.rpow_one T
  have hLG_err : ((N_prod : ℝ) * (N_prod : ℝ) ^ ((3 : ℝ) / 2) *
      (Real.log (2 * (N_prod : ℝ) * (N_prod : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) ≤ 1 := by
    have hlogT_pos : 0 < Real.log T := hLT_pos
    rw [div_le_one (mul_pos hT_pos hlogT_pos)]
    have hN52 : (N_prod : ℝ) * (N_prod : ℝ) ^ ((3 : ℝ) / 2) ≤ T ^ (1 / 4 : ℝ) := by
      have h1 : (N_prod : ℝ) ^ ((3 : ℝ) / 2) ≤ (T ^ (1 / 100 : ℝ)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow hN_nn hN_le (by norm_num)
      calc (N_prod : ℝ) * (N_prod : ℝ) ^ ((3 : ℝ) / 2)
          ≤ T ^ (1 / 100 : ℝ) * (T ^ (1 / 100 : ℝ)) ^ ((3 : ℝ) / 2) :=
            mul_le_mul hN_le h1 (Real.rpow_nonneg hN_nn _) (by positivity)
        _ = T ^ (1 / 100 : ℝ) * T ^ ((1 / 100 : ℝ) * (3 / 2)) := by rw [← Real.rpow_mul hT_pos.le]
        _ = T ^ (1 / 40 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
        _ ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
    have hlog_le : Real.log (2 * (N_prod : ℝ) * (N_prod : ℝ) * T) ≤ 3 * Real.log T := by
      have hprod_le : 2 * (N_prod : ℝ) * (N_prod : ℝ) * T ≤ T ^ 3 := by
        have hN2 : (N_prod : ℝ) * (N_prod : ℝ) ≤ T := (div_le_one hT_pos).mp hN2_le
        have h2T : (2 : ℝ) ≤ T := by linarith [Real.exp_one_gt_d9, Real.add_one_le_exp (Real.exp (Real.exp 200))]
        calc 2 * (N_prod : ℝ) * (N_prod : ℝ) * T = 2 * ((N_prod : ℝ) * (N_prod : ℝ)) * T := by ring
          _ ≤ T * T * T := mul_le_mul_of_nonneg_right (mul_le_mul h2T hN2 (by positivity) hT_pos.le) hT_pos.le
          _ = T ^ 3 := by ring
      calc Real.log (2 * (N_prod : ℝ) * (N_prod : ℝ) * T)
          ≤ Real.log (T ^ 3) := Real.log_le_log (by positivity) hprod_le
        _ = 3 * Real.log T := by rw [Real.log_pow]; norm_num
    have hlog_nn : 0 ≤ Real.log (2 * (N_prod : ℝ) * (N_prod : ℝ) * T) := by
      refine Real.log_nonneg ?_
      calc (1 : ℝ) ≤ 2 * 1 * 1 * 1 := by norm_num
        _ ≤ 2 * (N_prod : ℝ) * (N_prod : ℝ) * T := by gcongr
    have hlog52 : (Real.log (2 * (N_prod : ℝ) * (N_prod : ℝ) * T)) ^ ((5 : ℝ) / 2) ≤ (3 * Real.log T) ^ 3 := by
      have h1 : (Real.log (2 * (N_prod : ℝ) * (N_prod : ℝ) * T)) ^ ((5 : ℝ) / 2) ≤ (3 * Real.log T) ^ ((5 : ℝ) / 2) :=
        Real.rpow_le_rpow hlog_nn hlog_le (by norm_num)
      have h2 : (3 * Real.log T) ^ ((5 : ℝ) / 2) ≤ (3 * Real.log T) ^ ((3 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hLT_ge]) (by norm_num)
      rw [Real.rpow_natCast] at h2; exact h1.trans h2
    have hT34 : (3 * Real.log T) ^ 3 ≤ T ^ (3 / 4 : ℝ) * Real.log T := by
      have h34 : 27 * (Real.log T) ^ 2 ≤ T ^ (3 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos]
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ Real.log T * (3 / 4 : ℝ)) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
        norm_num at hsum; nlinarith only [hsum, hLT_ge]
      have hmul := mul_le_mul_of_nonneg_right h34 hlogT_pos.le
      linarith only [hmul]
    calc (N_prod : ℝ) * (N_prod : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (N_prod : ℝ) * (N_prod : ℝ) * T)) ^ ((5 : ℝ) / 2)
        ≤ T ^ (1 / 4 : ℝ) * (3 * Real.log T) ^ 3 := mul_le_mul hN52 hlog52 (Real.rpow_nonneg hlog_nn _) (by positivity)
      _ ≤ T ^ (1 / 4 : ℝ) * (T ^ (3 / 4 : ℝ) * Real.log T) := mul_le_mul_of_nonneg_left hT34 (by positivity)
      _ = (T ^ (1 / 4 : ℝ) * T ^ (3 / 4 : ℝ)) * Real.log T := by ring
      _ = T * Real.log T := by rw [← Real.rpow_add hT_pos]; norm_num
  have hP0_sum : (8 / Real.log T) * (1280 * Real.log (2 * (N_prod : ℝ)) +
      ∑ p ∈ primesUpTo (cor2P0 T), Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤ 20000 := by
    have hlog2N : Real.log (2 * (N_prod : ℝ)) ≤ Real.log T := by
      have h2N : 2 * (N_prod : ℝ) ≤ T := by
        have h1 := hN_le.trans (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (1 / 100 : ℝ) ≤ 1 / 2))
        have h2 : (2 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hT_pos.le]
          have := Real.add_one_le_exp (Real.exp (Real.exp 200))
          have := Real.add_one_le_exp (Real.exp 200)
          have := Real.add_one_le_exp (200 : ℝ)
          linarith
        calc 2 * (N_prod : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := mul_le_mul h2 h1 hN_nn (by positivity)
          _ = T := by rw [← Real.rpow_add hT_pos]; norm_num
      exact Real.log_le_log (by positivity) h2N
    have hP0_le : (cor2P0 T : ℝ) ≤ 10 ^ 6 * (L_2 T) ^ 4 := by
      have hP0R : (cor2P0 T : ℝ) = (⌊2304 * (cor2Delta T) ^ 8⌋₊ : ℝ) + 1 := by unfold cor2P0; push_cast; rfl
      have hfl : (⌊2304 * (cor2Delta T) ^ 8⌋₊ : ℝ) ≤ 2304 * (cor2Delta T) ^ 8 := Nat.floor_le (by positivity)
      have hval : 2304 * (cor2Delta T) ^ 8 = 589824 * (L_2 T) ^ 4 := by rw [hΔ8]; ring
      have hL4 : (1 : ℝ) ≤ (L_2 T) ^ 4 := one_le_pow₀ (by linarith only [hL2_huge])
      linarith only [hP0R, hfl, hval, hL4]
    have hsumP0 : ∑ p ∈ primesUpTo (cor2P0 T), Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤ (cor2P0 T : ℝ) ^ 2 := by
      have hcard : ((primesUpTo (cor2P0 T)).card : ℝ) ≤ (cor2P0 T : ℝ) := by
        have hsub : primesUpTo (cor2P0 T) ⊆ Finset.Icc 1 (cor2P0 T) := fun p hp =>
          Finset.mem_Icc.mpr ⟨(mem_primesUpTo.mp hp).2.one_le, (mem_primesUpTo.mp hp).1⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
      calc ∑ p ∈ primesUpTo (cor2P0 T), Real.log (p : ℝ) / Real.sqrt (p : ℝ)
          ≤ ∑ _p ∈ primesUpTo (cor2P0 T), (cor2P0 T : ℝ) := Finset.sum_le_sum fun p hp => by
            have hp_pr := (mem_primesUpTo.mp hp).2
            have hp_le : (p : ℝ) ≤ (cor2P0 T : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1
            have hlog_le : Real.log (p : ℝ) ≤ (p : ℝ) := by linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hp_pr.pos)]
            have hsq1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg p)]; exact_mod_cast hp_pr.one_le
            exact (div_le_self (Real.log_nonneg (by exact_mod_cast hp_pr.one_le)) hsq1).trans (hlog_le.trans hp_le)
        _ = ((primesUpTo (cor2P0 T)).card : ℝ) * (cor2P0 T : ℝ) := by simp
        _ ≤ (cor2P0 T : ℝ) * (cor2P0 T : ℝ) := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
        _ = (cor2P0 T : ℝ) ^ 2 := (sq _).symm
    have hP0sq_le : (cor2P0 T : ℝ) ^ 2 ≤ Real.log T := by
      have h1 : (cor2P0 T : ℝ) ^ 2 ≤ (10 ^ 6 * (L_2 T) ^ 4) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP0_le 2
      have h2 : (L_2 T) ^ 8 * (L_2 T) ≤ (L_2 T) ^ 31 := by
        rw [show (L_2 T) ^ 8 * L_2 T = (L_2 T) ^ 9 by ring]
        exact pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num : 9 ≤ 31)
      have h3 : (10 ^ 6 : ℝ) ^ 2 ≤ L_2 T := by linarith only [hL2_huge]
      have hL8 : 0 ≤ (L_2 T) ^ 8 := by positivity
      rw [show L_T T = Real.log T from rfl] at hL2_31
      nlinarith only [h1, h2, h3, hL8, hL2_31]
    have hnum : 1280 * Real.log (2 * (N_prod : ℝ)) + ∑ p ∈ primesUpTo (cor2P0 T), Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤
        1281 * Real.log T := by linarith only [hlog2N, hsumP0, hP0sq_le]
    have hmul := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ 8 / Real.log T)
    have hcancel : 8 / Real.log T * (1281 * Real.log T) = 8 * 1281 := by field_simp [hLT_pos.ne']
    linarith only [hmul, hcancel]
  have hderiv_le : (8 / Real.log T) * (∑ p ∈ (cor2S0 T).filter (fun p => cor2P0 T < p),
      (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖cor2V T δ p‖) * (800 * (cor2Delta T) ^ 12) ≤ 1 := by
    have hsum_inv : ∑ p ∈ primeSet (x_big T), (1 : ℝ) / (p : ℝ) ≤ 2 * L_2 T := by
      have hx4 : (4 : ℝ) ≤ x_big T := by
        have h1 : (4 : ℝ) ≤ Real.exp 6 := by have := Real.add_one_le_exp (6 : ℝ); linarith
        linarith only [h1, hxe6]
      have hm := (abs_le.mp (mertens_second_approx hx4)).2
      have hll : Real.log (Real.log (x_big T)) ≤ L_2 T := by
        unfold L_2
        exact Real.log_le_log (by rw [hlogx]; positivity) (Real.log_le_log (by linarith) hx_le_T)
      have hset : primeSet (x_big T) ⊆ (Finset.Icc 1 ⌊x_big T⌋₊).filter Nat.Prime := fun p hp =>
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(primeSet_prime _ p hp).one_le,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩, primeSet_prime _ p hp⟩
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hset fun _ _ _ => by positivity
      linarith only [hsub, hm, hll, hL2_huge]
    have hsum_log : ∑ p ∈ (cor2S0 T).filter (fun p => cor2P0 T < p),
        (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖cor2V T δ p‖ ≤ 24 * Real.log (x_big T) * L_2 T := by
      calc ∑ p ∈ (cor2S0 T).filter (fun p => cor2P0 T < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖cor2V T δ p‖
          ≤ ∑ p ∈ (cor2S0 T).filter (fun p => cor2P0 T < p), (12 * Real.log (x_big T)) * ((1 : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum fun p hp => by
              have hpS := (Finset.mem_filter.mp hp).1
              have hp_pr := primeIoc_prime _ _ p hpS
              have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
              have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_le
              have hpx : (p : ℝ) ≤ x_big T := le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpS).1).2)
                (Nat.floor_le (by linarith))
              have hlog_le : Real.log (p : ℝ) ≤ Real.log (x_big T) := Real.log_le_log hp_pos hpx
              have hv : ‖cor2V T δ p‖ ≤ 12 / Real.sqrt (p : ℝ) := by
                unfold cor2V
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
                  Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
                exact div_le_div_of_nonneg_right (norm_c_prime_le_twelve hp_pr hpx hδ_pos hZ1) (Real.sqrt_nonneg _)
              have hmul : (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖cor2V T δ p‖ ≤
                  (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * (12 / Real.sqrt (p : ℝ)) :=
                mul_le_mul_of_nonneg_left hv (div_nonneg (Real.log_nonneg hp1) (Real.sqrt_nonneg (p : ℝ)))
              refine hmul.trans ?_
              rw [div_mul_div_comm, Real.mul_self_sqrt hp_pos.le, mul_one_div]
              exact div_le_div_of_nonneg_right (by linarith only [hlog_le]) hp_pos.le
        _ = (12 * Real.log (x_big T)) * ∑ p ∈ (cor2S0 T).filter (fun p => cor2P0 T < p), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (12 * Real.log (x_big T)) * ∑ p ∈ primeSet (x_big T), (1 : ℝ) / (p : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
              (by rw [hlogx]; positivity)
            intro p hp
            have hpS := (Finset.mem_filter.mp hp).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(primeIoc_prime _ _ p hpS).two_le,
              (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpS).1).2⟩, primeIoc_prime _ _ p hpS⟩
        _ ≤ (12 * Real.log (x_big T)) * (2 * L_2 T) := mul_le_mul_of_nonneg_left hsum_inv (by rw [hlogx]; positivity)
        _ = 24 * Real.log (x_big T) * L_2 T := by ring
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_log (by positivity : 0 ≤ 8 / Real.log T))
      (by positivity : 0 ≤ 800 * (cor2Delta T) ^ 12)
    refine hmul.trans ?_
    rw [hlogx, hΔ12]
    have hsim : 8 / Real.log T * (24 * (L_T T / L_2 T ^ 12) * L_2 T) * (800 * (4096 * L_2 T ^ 6)) =
        (8 * 24 * 800 * 4096 : ℝ) / (L_2 T) ^ 5 := by
      unfold L_T; field_simp [hLT_pos.ne', hL2_pos.ne']
    rw [hsim, div_le_one (by positivity)]
    have hL5 : (L_2 T) ≤ (L_2 T) ^ 5 := by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num : 1 ≤ 5)
    linarith only [hL2_huge, hL5]
  exact ⟨hd_le, hN_le, hN2_le, hLG_err, hP0_sum, hderiv_le⟩

private lemma cor2_eps_bounds {T δ : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2)
    (hLδ_big : (10 ^ 6 : ℝ) ≤ L_delta δ) :
    ((blkGridBox (cor2Delta T) (12 * L_2 T)).card : ℝ) *
        blkBumpEps (cor2S0 T) (cor2V T δ) (cor2W T δ) (cor2Delta T) (cor2X T) (cor2A T) (cor2Umax T) ≤
        Real.exp (-2 * L_2 T) ∧
    ((blkGridBox (cor2Delta T) (12 * L_2 T)).card : ℝ) *
        blkDerivEps (cor2S0 T) (cor2V T δ) (cor2W T δ) (cor2Delta T) (cor2X T) (cor2A T) (cor2Umax T) ≤
        Real.exp (-2 * L_2 T) := by
  set S₀ := cor2S0 T
  set Δ₀ := cor2Delta T
  set X₀ := cor2X T
  set a₀ := cor2A T
  set U₀ := cor2Umax T
  set I₀ := blkGridBox Δ₀ (12 * L_2 T)
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  obtain ⟨_, _, _, _, hW_le, _⟩ := cor2_coeff_bounds hT hδ_lb hδ_ub hLδ_big
  obtain ⟨hd_le, _, _, _, _, _⟩ := cor2_length_and_shift_bounds hT hδ_lb hδ_ub
  have hΔ2 : Δ₀ ^ 2 = 4 * L_2 T := by dsimp only [Δ₀]; unfold cor2Delta; rw [mul_pow, Real.sq_sqrt hL2_pos.le]; norm_num
  have hΔ8 : Δ₀ ^ 8 = 256 * (L_2 T) ^ 4 := by rw [show Δ₀ ^ 8 = (Δ₀ ^ 2) ^ 4 by ring, hΔ2]; ring
  have hΔ_ge10 : 10 ≤ Δ₀ := by
    dsimp only [Δ₀]; unfold cor2Delta
    have : (5 : ℝ) ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt (by norm_num) hL2_pos.le]; linarith only [hL2_huge]
    linarith
  have hhoeff_exp : (4 * Real.pi * Δ₀ ^ 8 + a₀) * U₀ - a₀ * (X₀ - 1) +
      (4 * Real.pi * Δ₀ ^ 8 + a₀) ^ 2 / 2 * (∑ p ∈ S₀, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 2) +
      4 * Real.pi * Δ₀ ^ 8 ≤ -4 * L_2 T := by
    have hpi_lo : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hpi_hi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hΔ8_ge : (256 : ℝ) ≤ Δ₀ ^ 8 := by
      rw [hΔ8]; have := one_le_pow₀ (n := 4) (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T); linarith only [this]
    have hΔ8_pos : 0 < Δ₀ ^ 8 := by linarith
    have hterm1 : (4 * Real.pi * Δ₀ ^ 8 + a₀) * U₀ ≤ 800 * (Δ₀ ^ 8) ^ 2 * L_2 T := by
      have h1 : 4 * Real.pi * Δ₀ ^ 8 + a₀ = 8 * Real.pi * Δ₀ ^ 8 := by dsimp only [a₀]; unfold cor2A; ring
      have h2 : U₀ ≤ 25 * L_2 T := by dsimp only [U₀]; unfold cor2Umax; linarith only [hL2_huge]
      rw [h1]
      calc 8 * Real.pi * Δ₀ ^ 8 * U₀ ≤ 8 * 4 * Δ₀ ^ 8 * (25 * L_2 T) := by
            have hU_nn : 0 ≤ U₀ := by dsimp only [U₀]; unfold cor2Umax; positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_hi (by norm_num)) hΔ8_pos.le)
              h2 hU_nn (by positivity)
        _ = 800 * Δ₀ ^ 8 * L_2 T := by ring
        _ ≤ 800 * (Δ₀ ^ 8) ^ 2 * L_2 T := by
            have hsq : Δ₀ ^ 8 ≤ (Δ₀ ^ 8) ^ 2 := by nlinarith only [hΔ8_ge]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hL2_pos.le
    have hterm2 : (4 * Real.pi * Δ₀ ^ 8 + a₀) ^ 2 / 2 * (∑ p ∈ S₀, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 2) ≤
        2100 * (Δ₀ ^ 8) ^ 2 * L_2 T := by
      have h1 : (4 * Real.pi * Δ₀ ^ 8 + a₀) ^ 2 / 2 = 32 * Real.pi ^ 2 * (Δ₀ ^ 8) ^ 2 := by
        dsimp only [a₀]; unfold cor2A; ring
      rw [h1]
      have hpi2 : 32 * Real.pi ^ 2 ≤ 512 := by nlinarith only [hpi_hi, Real.pi_pos]
      calc 32 * Real.pi ^ 2 * (Δ₀ ^ 8) ^ 2 * (∑ p ∈ S₀, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 2)
          ≤ 512 * (Δ₀ ^ 8) ^ 2 * (4 * L_2 T) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpi2 (sq_nonneg _)) hW_le
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 2048 * (Δ₀ ^ 8) ^ 2 * L_2 T := by ring
        _ ≤ 2100 * (Δ₀ ^ 8) ^ 2 * L_2 T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hL2_pos.le
    have hterm3 : 4 * Real.pi * Δ₀ ^ 8 ≤ 16 * (Δ₀ ^ 8) ^ 2 * L_2 T := by
      have hsq : Δ₀ ^ 8 ≤ (Δ₀ ^ 8) ^ 2 := by nlinarith only [hΔ8_ge]
      have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
      calc 4 * Real.pi * Δ₀ ^ 8 ≤ 16 * (Δ₀ ^ 8) ^ 2 := mul_le_mul (by linarith only [hpi_hi]) hsq hΔ8_pos.le (by norm_num)
        _ = 16 * (Δ₀ ^ 8) ^ 2 * 1 := by ring
        _ ≤ 16 * (Δ₀ ^ 8) ^ 2 * L_2 T := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsub : 100000 * (Δ₀ ^ 8) ^ 2 * L_2 T ≤ a₀ * (X₀ - 1) := by
      have ha_lo : 12 * Δ₀ ^ 8 ≤ a₀ := by dsimp only [a₀]; unfold cor2A; nlinarith only [hpi_lo, hΔ8_pos]
      have hX_lo : 9000 * Δ₀ ^ 8 * L_2 T ≤ X₀ - 1 := by dsimp only [X₀]; unfold cor2X; nlinarith only [hΔ8_ge, hL2_huge]
      calc 100000 * (Δ₀ ^ 8) ^ 2 * L_2 T
          ≤ 108000 * (Δ₀ ^ 8) ^ 2 * L_2 T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hL2_pos.le
        _ = (12 * Δ₀ ^ 8) * (9000 * Δ₀ ^ 8 * L_2 T) := by ring
        _ ≤ a₀ * (X₀ - 1) := mul_le_mul ha_lo hX_lo (by positivity) (by linarith)
    have hlead : 4 * L_2 T ≤ (Δ₀ ^ 8) ^ 2 * L_2 T :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hΔ8_ge] : (4 : ℝ) ≤ (Δ₀ ^ 8) ^ 2) hL2_pos.le
    have hD16_nn : 0 ≤ (Δ₀ ^ 8) ^ 2 * L_2 T := by positivity
    linarith only [hterm1, hterm2, hterm3, hsub, hlead, hD16_nn]
  have hcard_I : (I₀.card : ℝ) ≤ 100 * (L_2 T) ^ 2 := by
    have h1 : (I₀.card : ℝ) ≤ 2 * (12 * L_2 T + 2) * Δ₀ + 5 :=
      blkGridBox_card_le hΔ_ge10 (by positivity : 0 ≤ 12 * L_2 T)
    have hΔ_le : Δ₀ ≤ 2 * L_2 T := by
      dsimp only [Δ₀]; unfold cor2Delta
      have : Real.sqrt (L_2 T) ≤ L_2 T := by rw [Real.sqrt_le_left hL2_pos.le]; nlinarith only [hL2_huge]
      linarith
    have h13 : 12 * L_2 T + 2 ≤ 13 * L_2 T := by linarith only [hL2_huge]
    have hprod : (12 * L_2 T + 2) * Δ₀ ≤ (13 * L_2 T) * (2 * L_2 T) :=
      mul_le_mul h13 hΔ_le (by linarith only [hΔ_ge10]) (by positivity)
    have hL2sq : (1 : ℝ) ≤ (L_2 T) ^ 2 := one_le_pow₀ (by linarith only [hL2_huge])
    linarith only [h1, hprod, hL2sq]
  have hpoly_kill : ∀ C : ℝ, 0 ≤ C → C ≤ 10 ^ 25 * (L_2 T) ^ 25 → C * Real.exp (-4 * L_2 T) ≤ Real.exp (-2 * L_2 T) := by
    intro C hC_nn hC_le
    have hexp_ge : 10 ^ 25 * (L_2 T) ^ 25 ≤ Real.exp (2 * L_2 T) := by
      have h1 : 10 * L_2 T ≤ Real.exp ((2 * L_2 T) / 25) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * L_2 T / 25) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
        norm_num at hsum; nlinarith only [hsum, hL2_huge]
      calc 10 ^ 25 * (L_2 T) ^ 25 = (10 * L_2 T) ^ 25 := by ring
        _ ≤ (Real.exp ((2 * L_2 T) / 25)) ^ 25 := pow_le_pow_left₀ (by positivity) h1 25
        _ = Real.exp (2 * L_2 T) := by rw [← Real.exp_nat_mul]; congr 1; ring
    calc C * Real.exp (-4 * L_2 T)
        ≤ Real.exp (2 * L_2 T) * Real.exp (-4 * L_2 T) := mul_le_mul_of_nonneg_right (hC_le.trans hexp_ge) (Real.exp_pos _).le
      _ = Real.exp (-2 * L_2 T) := by rw [← Real.exp_add]; congr 1; ring
  constructor
  · have hhoeff_act : (4 * Real.pi * Δ₀ ^ 8 + a₀) * U₀ - a₀ * (2 * X₀) +
        (4 * Real.pi * Δ₀ ^ 8 + a₀) ^ 2 / 2 * (∑ p ∈ S₀, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 2) ≤ -4 * L_2 T := by
      have ha_nn : 0 ≤ a₀ := by dsimp only [a₀]; unfold cor2A; positivity
      have hX_ge1 : 1 ≤ X₀ := by dsimp only [X₀]; unfold cor2X; rw [hΔ8]; have := one_le_pow₀ (n := 4) (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T); nlinarith only [this, hL2_huge]
      nlinarith only [hhoeff_exp, ha_nn, hX_ge1, Real.pi_pos, show (0 : ℝ) < Δ₀ ^ 8 by positivity]
    have hε_le : blkBumpEps S₀ (cor2V T δ) (cor2W T δ) Δ₀ X₀ a₀ U₀ ≤ (1 + 8 * Δ₀ ^ 32) * Real.exp (-4 * L_2 T) := by
      unfold blkBumpEps
      rw [hΔ2, show -(4 * L_2 T) = -4 * L_2 T by ring, add_mul (1 : ℝ), one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhoeff_act) (by positivity : 0 ≤ 8 * Δ₀ ^ 32))
    have hΔ32 : Δ₀ ^ 32 = 2 ^ 32 * (L_2 T) ^ 16 := by rw [show Δ₀ ^ 32 = (Δ₀ ^ 2) ^ 16 by ring, hΔ2]; ring
    have hprod_le : (I₀.card : ℝ) * (1 + 8 * Δ₀ ^ 32) ≤ 10 ^ 25 * (L_2 T) ^ 25 := by
      have h1 : 1 + 8 * Δ₀ ^ 32 ≤ 10 ^ 12 * (L_2 T) ^ 16 := by
        rw [hΔ32]; have h16 : (1 : ℝ) ≤ (L_2 T) ^ 16 := one_le_pow₀ (by linarith only [hL2_huge])
        norm_num; linarith only [h16]
      have h2 := mul_le_mul hcard_I h1 (by positivity) (by positivity)
      have h18 : (L_2 T) ^ 18 ≤ (L_2 T) ^ 25 := pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num : 18 ≤ 25)
      calc (I₀.card : ℝ) * (1 + 8 * Δ₀ ^ 32) ≤ 100 * (L_2 T) ^ 2 * (10 ^ 12 * (L_2 T) ^ 16) := h2
        _ = 10 ^ 14 * (L_2 T) ^ 18 := by ring
        _ ≤ 10 ^ 25 * (L_2 T) ^ 25 := mul_le_mul (by norm_num) h18 (by positivity) (by norm_num)
    calc (I₀.card : ℝ) * blkBumpEps S₀ (cor2V T δ) (cor2W T δ) Δ₀ X₀ a₀ U₀
        ≤ (I₀.card : ℝ) * ((1 + 8 * Δ₀ ^ 32) * Real.exp (-4 * L_2 T)) := mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg _)
      _ = ((I₀.card : ℝ) * (1 + 8 * Δ₀ ^ 32)) * Real.exp (-4 * L_2 T) := by ring
      _ ≤ Real.exp (-2 * L_2 T) := hpoly_kill _ (by positivity) hprod_le
  · have hε_le : blkDerivEps S₀ (cor2V T δ) (cor2W T δ) Δ₀ X₀ a₀ U₀ ≤
        (2 * ((bfhBumpPoly Δ₀ X₀).natDegree : ℝ) * Δ₀ ^ 4 + 32 * Real.pi * Δ₀ ^ 40) * Real.exp (-4 * L_2 T) := by
      unfold blkDerivEps
      rw [hΔ2, show -(4 * L_2 T) = -4 * L_2 T by ring, mul_assoc (32 * Real.pi * Δ₀ ^ 40), ← Real.exp_add,
        add_mul (2 * ((bfhBumpPoly Δ₀ X₀).natDegree : ℝ) * Δ₀ ^ 4)]
      have h1 : Real.exp (4 * Real.pi * Δ₀ ^ 8 + ((4 * Real.pi * Δ₀ ^ 8 + a₀) * U₀ - a₀ * (X₀ - 1) +
            (4 * Real.pi * Δ₀ ^ 8 + a₀) ^ 2 / 2 * ∑ p ∈ S₀, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 2)) ≤ Real.exp (-4 * L_2 T) :=
        Real.exp_le_exp.mpr (by linarith only [hhoeff_exp])
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * Real.pi * Δ₀ ^ 40))
    have hΔ4 : Δ₀ ^ 4 = 16 * (L_2 T) ^ 2 := by rw [show Δ₀ ^ 4 = (Δ₀ ^ 2) ^ 2 by ring, hΔ2]; ring
    have hΔ40 : Δ₀ ^ 40 = 2 ^ 40 * (L_2 T) ^ 20 := by rw [show Δ₀ ^ 40 = (Δ₀ ^ 2) ^ 20 by ring, hΔ2]; ring
    have hprod_le : (I₀.card : ℝ) * (2 * ((bfhBumpPoly Δ₀ X₀).natDegree : ℝ) * Δ₀ ^ 4 + 32 * Real.pi * Δ₀ ^ 40) ≤
        10 ^ 25 * (L_2 T) ^ 25 := by
      have h1 : 2 * ((bfhBumpPoly Δ₀ X₀).natDegree : ℝ) * Δ₀ ^ 4 ≤ 10 ^ 15 * (L_2 T) ^ 11 := by
        rw [hΔ4]
        calc 2 * ((bfhBumpPoly Δ₀ X₀).natDegree : ℝ) * (16 * (L_2 T) ^ 2)
            = ((bfhBumpPoly Δ₀ X₀).natDegree : ℝ) * (32 * (L_2 T) ^ 2) := by ring
          _ ≤ (10 ^ 12 * (L_2 T) ^ 9) * (32 * (L_2 T) ^ 2) := mul_le_mul_of_nonneg_right hd_le (by positivity)
          _ = 32 * 10 ^ 12 * (L_2 T) ^ 11 := by ring
          _ ≤ 10 ^ 15 * (L_2 T) ^ 11 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have h2 : 32 * Real.pi * Δ₀ ^ 40 ≤ 10 ^ 15 * (L_2 T) ^ 20 := by
        rw [hΔ40]
        calc 32 * Real.pi * (2 ^ 40 * (L_2 T) ^ 20) ≤ 32 * 4 * (2 ^ 40 * (L_2 T) ^ 20) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_lt_four.le (by norm_num)) (by positivity)
          _ = 128 * 2 ^ 40 * (L_2 T) ^ 20 := by ring
          _ ≤ 10 ^ 15 * (L_2 T) ^ 20 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have h11_20 : (L_2 T) ^ 11 ≤ (L_2 T) ^ 20 := pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num : 11 ≤ 20)
      have hsum_le : 2 * ((bfhBumpPoly Δ₀ X₀).natDegree : ℝ) * Δ₀ ^ 4 + 32 * Real.pi * Δ₀ ^ 40 ≤
          2 * 10 ^ 15 * (L_2 T) ^ 20 := by
        have h1' : 2 * ((bfhBumpPoly Δ₀ X₀).natDegree : ℝ) * Δ₀ ^ 4 ≤ 10 ^ 15 * (L_2 T) ^ 20 :=
          h1.trans (mul_le_mul_of_nonneg_left h11_20 (by positivity))
        linarith only [h1', h2]
      have h3 := mul_le_mul hcard_I hsum_le (by positivity) (by positivity)
      have h22_25 : (L_2 T) ^ 22 ≤ (L_2 T) ^ 25 := pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num : 22 ≤ 25)
      calc (I₀.card : ℝ) * (2 * ((bfhBumpPoly Δ₀ X₀).natDegree : ℝ) * Δ₀ ^ 4 + 32 * Real.pi * Δ₀ ^ 40)
          ≤ 100 * (L_2 T) ^ 2 * (2 * 10 ^ 15 * (L_2 T) ^ 20) := h3
        _ = 2 * 10 ^ 17 * (L_2 T) ^ 22 := by ring
        _ ≤ 10 ^ 25 * (L_2 T) ^ 25 := mul_le_mul (by norm_num) h22_25 (by positivity) (by norm_num)
    calc (I₀.card : ℝ) * blkDerivEps S₀ (cor2V T δ) (cor2W T δ) Δ₀ X₀ a₀ U₀
        ≤ (I₀.card : ℝ) * ((2 * ((bfhBumpPoly Δ₀ X₀).natDegree : ℝ) * Δ₀ ^ 4 + 32 * Real.pi * Δ₀ ^ 40) * Real.exp (-4 * L_2 T)) :=
          mul_le_mul_of_nonneg_left hε_le (Nat.cast_nonneg _)
      _ = ((I₀.card : ℝ) * (2 * ((bfhBumpPoly Δ₀ X₀).natDegree : ℝ) * Δ₀ ^ 4 + 32 * Real.pi * Δ₀ ^ 40)) * Real.exp (-4 * L_2 T) := by ring
      _ ≤ Real.exp (-2 * L_2 T) := hpoly_kill _ (by positivity) hprod_le

lemma cor2_env_bound {T δ u₀ : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2)
    (hLδ_big : (10 ^ 6 : ℝ) ≤ L_delta δ)
    (hu₀_nn : 0 ≤ u₀) (hu₀_hi : u₀ ≤ 10 * L_delta δ + 1) :
    (multiblockEnv (le_rfl : 1 ≤ 1) (fun _ => cor2S0 T) (fun _ => cor2V T δ) (fun _ => cor2W T δ)
        (fun _ => cor2Delta T) (fun _ => cor2Umax T)
        (fun _ => 1 + 5 * Real.exp (-(cor2Delta T) ^ 2 / 2))
        (fun _ => blkBumpEps (cor2S0 T) (cor2V T δ) (cor2W T δ) (cor2Delta T) (cor2X T) (cor2A T) (cor2Umax T))
        (fun _ => blkGridBox (cor2Delta T) (12 * L_2 T)) (1 / 500)
        ((1 / 4 : ℝ) * Real.sqrt (L_delta δ)) (Real.sqrt ((1 / 2 : ℝ) * L_delta δ + 3000)) u₀ ≤
      Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) +
        Real.exp (-2 * L_2 T)) ∧
    (multiblockEnv (le_rfl : 1 ≤ 1) (fun _ => cor2S0 T) (fun _ => cor2V T δ) (fun _ => cor2W T δ)
        (fun _ => cor2Delta T) (fun _ => cor2Umax T)
        (Function.update (fun _ : Fin 1 => 1 + 5 * Real.exp (-(cor2Delta T) ^ 2 / 2)) 0 (800 * (cor2Delta T) ^ 12))
        (Function.update (fun _ : Fin 1 => blkBumpEps (cor2S0 T) (cor2V T δ) (cor2W T δ) (cor2Delta T) (cor2X T) (cor2A T) (cor2Umax T))
          0 (blkDerivEps (cor2S0 T) (cor2V T δ) (cor2W T δ) (cor2Delta T) (cor2X T) (cor2A T) (cor2Umax T)))
        (fun _ => blkGridBox (cor2Delta T) (12 * L_2 T)) (1 / 500)
        ((1 / 4 : ℝ) * Real.sqrt (L_delta δ)) (Real.sqrt ((1 / 2 : ℝ) * L_delta δ + 3000)) u₀ ≤
      800 * (cor2Delta T) ^ 12 * (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ)) +
        Real.exp (-2 * L_2 T)) := by
  set S₀ := cor2S0 T
  set Δ₀ := cor2Delta T
  set σ₀ := (1 / 4 : ℝ) * Real.sqrt (L_delta δ)
  set σ := Real.sqrt ((1 / 2 : ℝ) * L_delta δ + 3000)
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  obtain ⟨_, _, _, _, _, hM3⟩ := cor2_coeff_bounds hT hδ_lb hδ_ub hLδ_big
  obtain ⟨hε_act_bd, hε_der_bd⟩ := cor2_eps_bounds hT hδ_lb hδ_ub hLδ_big
  have hLδ_pos : 0 < L_delta δ := by linarith
  have hΔ_ge10 : 10 ≤ Δ₀ := by
    dsimp only [Δ₀]; unfold cor2Delta
    have : (5 : ℝ) ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt (by norm_num) hL2_pos.le]; linarith only [hL2_huge]
    linarith
  have hσ_sq : σ ^ 2 = (1 / 2 : ℝ) * L_delta δ + 3000 := Real.sq_sqrt (by positivity)
  have hlam_abs : |u₀ / σ ^ 2| ≤ 21 := by
    rw [hσ_sq, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith only [hu₀_hi, hLδ_big]
  have hgauss : Real.exp (-u₀ ^ 2 / (2 * σ ^ 2)) ≤ Real.exp 726000 * Real.exp (-u₀ ^ 2 / L_delta δ) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [hσ_sq]
    have hdiff : -u₀ ^ 2 / (2 * ((1 / 2 : ℝ) * L_delta δ + 3000)) - (-u₀ ^ 2 / L_delta δ) =
        6000 * u₀ ^ 2 / (L_delta δ * (L_delta δ + 6000)) := by
      field_simp [hLδ_pos.ne', (show L_delta δ + 6000 ≠ 0 by linarith)]; ring
    have hu11 : u₀ ≤ 11 * L_delta δ := by linarith only [hu₀_hi, hLδ_big]
    have hnum : 6000 * u₀ ^ 2 ≤ 726000 * (L_delta δ * (L_delta δ + 6000)) := by
      have hu2 : u₀ ^ 2 ≤ 121 * (L_delta δ) ^ 2 := by
        have := pow_le_pow_left₀ hu₀_nn hu11 2; linarith only [this]
      nlinarith only [hu2, hLδ_pos]
    have hdiv : 6000 * u₀ ^ 2 / (L_delta δ * (L_delta δ + 6000)) ≤ 726000 :=
      (div_le_iff₀ (by positivity)).mpr hnum
    linarith only [hdiff, hdiv]
  have hmain_fac : Real.exp (2 * |u₀ / σ ^ 2| + 2 * |u₀ / σ ^ 2| / Δ₀ + 2 * |u₀ / σ ^ 2| * (1 / 500) +
        |u₀ / σ ^ 2| ^ 3 / 2 * (∑ _i : Fin 1, ∑ p ∈ S₀, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 3)) *
        blkConstBE (1 / 500) * σ₀⁻¹ * Real.exp (-u₀ ^ 2 / (2 * σ ^ 2)) ≤
      (1 / 6 : ℝ) * Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) := by
    have hM3' : ∑ _i : Fin 1, ∑ p ∈ S₀, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 3 ≤ 60000 := by simpa using hM3
    have hlam3 : |u₀ / σ ^ 2| ^ 3 ≤ 9261 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlam_abs 3; norm_num at this; exact this
    have hexp_arg : 2 * |u₀ / σ ^ 2| + 2 * |u₀ / σ ^ 2| / Δ₀ + 2 * |u₀ / σ ^ 2| * (1 / 500) +
        |u₀ / σ ^ 2| ^ 3 / 2 * (∑ _i : Fin 1, ∑ p ∈ S₀, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 3) ≤ 3 * 10 ^ 8 := by
      have hdiv : 2 * |u₀ / σ ^ 2| / Δ₀ ≤ 42 :=
        (div_le_self (by positivity) (by linarith)).trans (by linarith only [hlam_abs])
      have hprod : |u₀ / σ ^ 2| ^ 3 / 2 * (∑ _i : Fin 1, ∑ p ∈ S₀, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 3) ≤ 277830000 := by
        have h1 := mul_le_mul (by linarith only [hlam3] : |u₀ / σ ^ 2| ^ 3 / 2 ≤ 9261 / 2) hM3'
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
        have hnum : (9261 : ℝ) / 2 * 60000 = 277830000 := by norm_num
        linarith only [h1, hnum]
      have h3e8 : (3 : ℝ) * 10 ^ 8 = 300000000 := by norm_num
      linarith only [hlam_abs, hdiv, hprod, h3e8]
    have hBE : blkConstBE (1 / 500) ≤ 200 := by
      unfold blkConstBE
      have hm : max (1 : ℝ) (2 * (1 / 500 : ℝ)) = 1 := max_eq_left (by norm_num)
      rw [hm, mul_one]
      have hsq : Real.sqrt Real.pi ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
      have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      nlinarith [Real.pi_pos, hpi4, Real.sqrt_nonneg Real.pi, hsq]
    have hσ0_inv : σ₀⁻¹ = 4 * (L_delta δ) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [σ₀]; rw [mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hLδ_pos.le]; norm_num
    have h4800 : (4800 : ℝ) ≤ Real.exp 100 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum; linarith only [hsum]
    calc _ ≤ Real.exp (3 * 10 ^ 8) * 200 * (4 * (L_delta δ) ^ (-(1 / 2 : ℝ))) *
            (Real.exp 726000 * Real.exp (-u₀ ^ 2 / L_delta δ)) := by
          rw [hσ0_inv]
          have h1 := mul_le_mul (Real.exp_le_exp.mpr hexp_arg) hBE (blkConstBE_nonneg _) (Real.exp_pos _).le
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 4 * (L_delta δ) ^ (-(1 / 2 : ℝ)))
          exact mul_le_mul h2 hgauss (Real.exp_pos _).le (by positivity)
      _ = (1 / 6 : ℝ) * (4800 * Real.exp (3 * 10 ^ 8) * Real.exp 726000) *
            (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) := by ring
      _ ≤ (1 / 6 : ℝ) * Real.exp (4 * 10 ^ 8) *
            (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) := by
          have hcomb : 4800 * Real.exp (3 * 10 ^ 8) * Real.exp 726000 ≤ Real.exp (4 * 10 ^ 8) := by
            calc 4800 * Real.exp (3 * 10 ^ 8) * Real.exp 726000
                ≤ Real.exp 100 * Real.exp (3 * 10 ^ 8) * Real.exp 726000 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4800 (Real.exp_pos _).le) (Real.exp_pos _).le
              _ = Real.exp (100 + 3 * 10 ^ 8 + 726000) := by rw [← Real.exp_add, ← Real.exp_add]
              _ ≤ Real.exp (4 * 10 ^ 8) := Real.exp_le_exp.mpr (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcomb (by norm_num)) (Real.rpow_nonneg hLδ_pos.le _)) (Real.exp_pos _).le
  have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin 1) = ∅ := by decide
  have hc0_le6 : 1 + 5 * Real.exp (-Δ₀ ^ 2 / 2) ≤ 6 := by
    have : Real.exp (-Δ₀ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg Δ₀])
    linarith
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  constructor
  · unfold multiblockEnv; dsimp only; rw [herase, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one]
    have hmain_nn : 0 ≤ Real.exp (2 * |u₀ / σ ^ 2| + 2 * |u₀ / σ ^ 2| / Δ₀ + 2 * |u₀ / σ ^ 2| * (1 / 500) +
        |u₀ / σ ^ 2| ^ 3 / 2 * (∑ _i : Fin 1, ∑ p ∈ S₀, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 3)) *
        blkConstBE (1 / 500) * σ₀⁻¹ * Real.exp (-u₀ ^ 2 / (2 * σ ^ 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (blkConstBE_nonneg _)) (inv_nonneg.mpr hσ₀_pos.le)) (Real.exp_pos _).le
    have h1 := mul_le_mul hc0_le6 hmain_fac hmain_nn (by norm_num)
    have h2 : (6 : ℝ) * ((1 / 6 : ℝ) * Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ)) =
        Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) := by ring
    linarith only [h1, h2, hε_act_bd]
  · unfold multiblockEnv; dsimp only; rw [herase, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one]
    have hidx : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [hidx, Function.update_self, Function.update_self]
    have h1 := mul_le_mul_of_nonneg_left hmain_fac (by positivity : 0 ≤ 800 * Δ₀ ^ 12)
    have h16 : (1 / 6 : ℝ) ≤ 1 := by norm_num
    have h2 : 800 * Δ₀ ^ 12 * ((1 / 6 : ℝ) * Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ)) ≤
        800 * Δ₀ ^ 12 * (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ)) := by
      have hnn : 0 ≤ Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) := by positivity
      nlinarith only [h16, hnn, show (0 : ℝ) ≤ 800 * Δ₀ ^ 12 by positivity]
    linarith only [h1, h2, hε_der_bd]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `cor2_coeff_bounds` yields `≤ 60000` concretely at `T = exp(exp(exp 200))`, `δ = L_2^13 / L_T`. -/
example : let T := Real.exp (Real.exp (Real.exp 200)); let δ := (L_2 T) ^ 13 / L_T T
    ∑ p ∈ cor2S0 T, (‖cor2V T δ p‖ + ‖cor2W T δ p‖) ^ 3 ≤ 60000 := by
  intro T δ; obtain ⟨_, hLT_p, hL2_p, hL3_200, hL2_h, hL3_6, hL2_31, _, _, _, _, _⟩ := large_lambda_tower_L3 (T := T) le_rfl
  have hδ_ub : δ ≤ 1 / 2 := (div_le_iff₀ hLT_p).mpr (by
    have h18 : (2 : ℝ) ≤ (L_2 T) ^ 18 := (by norm_num : (2 : ℝ) ≤ 10 ^ 26).trans (hL2_h.trans
      (by simpa using pow_le_pow_right₀ (by linarith only [hL2_h] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 18)))
    have h1 : 2 * (L_2 T) ^ 13 ≤ (L_2 T) ^ 18 * (L_2 T) ^ 13 := mul_le_mul_of_nonneg_right h18 (by positivity)
    linarith only [h1, hL2_31, show (L_2 T) ^ 18 * (L_2 T) ^ 13 = (L_2 T) ^ 31 by ring])
  have hLδ_big : (10 ^ 6 : ℝ) ≤ L_delta δ := by
    have h1 : L_delta δ = L_2 T - 13 * L_3 T := by
      unfold L_delta; dsimp only [δ]; rw [one_div_div, Real.log_div hLT_p.ne' (pow_pos hL2_p 13).ne', Real.log_pow]
      push_cast; unfold L_2 L_3; rfl
    have h2 : 26 * L_3 T ≤ (L_3 T) ^ 6 := by
      have h5 : (200 : ℝ) ^ 5 ≤ (L_3 T) ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_200 5
      nlinarith only [h5, hL3_200, show (L_3 T) ^ 6 = L_3 T * (L_3 T) ^ 5 by ring]
    linarith only [h1, h2, hL3_6, hL2_h]
  exact (cor2_coeff_bounds (T := T) (δ := δ) le_rfl le_rfl hδ_ub hLδ_big).2.2.2.2.2

end MicroWindow.LargeLambda
