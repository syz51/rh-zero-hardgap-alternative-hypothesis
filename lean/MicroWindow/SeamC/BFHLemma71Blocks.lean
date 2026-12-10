/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.BFHLemma71Helpers

/-!
# companion Seam (c) — BFH Lemma 7.1 Dyadic & Prime-Square Block Bounds (`BFHLemma71Blocks`)

100% pure-Mathlib standalone block-tail probability bounds for `BFH` (`2610.27591v1`) Lemma 7.1:
- `bfh_lemma71_Q0_prob_le`: low-prime block `p ≤ X_max^{1/V}` (`≤ C_M e^2 e^{-3 V / 2}`)
- `bfh_lemma71_Qj_prob_le`: dyadic block `X_max^{j/V} < p ≤ X_max^{(j+1)/V}` (`≤ C_M e^{-V - 2 V / J}`)
- `bfh_lemma71_Qsq_prob_le`: prime-square tail `V^2 < p ≤ √x` (`≤ C_M e^2 e^{-3 V / 2}`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1.HarperComb

namespace MicroWindow.SeamC

noncomputable section

/-- Low-prime block bound `Q_0` (`p ≤ X_max^{1/V}`) in BFH Lemma 7.1. -/
lemma bfh_lemma71_Q0_prob_le {T δ C_M V X_max : ℝ} {J : ℕ}
    {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    (hCM : 0 ≤ C_M) (hδ_pos : 0 < δ) (hδ_ub : δ ≤ 1 / 2)
    (_hLT_pos : 0 < L_T T) (hL2_1000 : 1000 ≤ L_2 T) (hL3_pos : 0 < L_3 T) (hL4_100 : 100 ≤ L_4 T)
    (hXmax_gt1 : 1 < X_max) (hlogX_le : Real.log X_max ≤ L_T T)
    (hV_pos : 0 < V) (hVb_le_V : V0 (10 ^ 7 : ℝ) T ≤ V)
    (hlogVb_le : Real.log (V0 (10 ^ 7 : ℝ) T) ≤ 2 * L_3 T)
    (hVb_e : Real.exp 1 ≤ V0 (10 ^ 7 : ℝ) T)
    (hJ_ge500 : 500 ≤ J) (hJ_le_logV : (J : ℝ) ≤ Real.log V)
    (hlogJ_ge : (1 / 2 : ℝ) * L_4 T ≤ Real.log (J : ℝ))
    (hlogx_ge10 : 10 ≤ Real.log (X_max ^ ((J : ℝ) / V)))
    (hZ_le_J : Z_lam (δ * Real.log (X_max ^ ((J : ℝ) / V))) ≤ (J : ℝ))
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B) (hP_empty : P ∅ = 0)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hMomP : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q' : ℕ}, 1 ≤ B →
      (∀ p ∈ S', p ≤ B) → ∀ c' : ℕ → ℂ, 1 ≤ q' → ((B ^ q' : ℕ) : ℝ) ≤ X_max →
      E (fun t => ‖∑ p ∈ S', c' p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) ≤
        C_M * (Nat.factorial q' : ℝ) * (∑ p ∈ S', ‖c' p‖ ^ 2 / (p : ℝ)) ^ q') :
    let x := X_max ^ ((J : ℝ) / V)
    let w := V * Real.log (J : ℝ) / (8 * (J : ℝ))
    P {t ∈ Set.Icc T (2 * T) | w / 4 < ‖∑ p ∈ primeSet (X_max ^ ((1 : ℝ) / V)),
        c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp 2 * Real.exp (-3 * V / 2) := by
  intro x w
  have hXmax_pos : 0 < X_max := by linarith
  have hL2_pos : 0 < L_2 T := by linarith
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hlogx_eq : Real.log x = ((J : ℝ) / V) * Real.log X_max := Real.log_rpow hXmax_pos _
  have hw_pos : 0 < w := by dsimp only [w]; exact div_pos (mul_pos hV_pos (by linarith)) (by positivity)
  set q0 : ℕ := ⌊V⌋₊
  have hq0_ge1 : 1 ≤ q0 := Nat.le_floor (by norm_num; linarith [Real.exp_one_gt_d9])
  have hm := markov_prime_block_le (T := T) (C_M := C_M) (lam := w / 4) (coeff := c_prime x δ) (X_max := X_max)
    hCM (by positivity) hq0_ge1 (primeSet_prime (X_max ^ ((1 : ℝ) / V))) hP_mono hP_empty hMarkov hMomP
    (fun {B} _ hB => by
      obtain ⟨p, hp, rfl⟩ := hB
      have hp_le : (p : ℝ) ≤ X_max ^ ((1 : ℝ) / V) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
      calc ((p ^ q0 : ℕ) : ℝ) = (p : ℝ) ^ q0 := by push_cast; rfl
        _ ≤ (X_max ^ ((1 : ℝ) / V)) ^ q0 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le q0
        _ = X_max ^ (((q0 : ℝ) / V)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXmax_pos.le]; congr 1; ring
        _ ≤ X_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le
            ((div_le_one hV_pos).mpr (Nat.floor_le hV_pos.le))
        _ = X_max := Real.rpow_one X_max)
  have hsig0 : ∑ p ∈ primeSet (X_max ^ ((1 : ℝ) / V)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ 20 * L_2 T := by
    have hterm : ∀ p ∈ primeSet (X_max ^ ((1 : ℝ) / V)),
        ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ 16 * ((p : ℝ) ^ (-(1 + 2 * δ))) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hpy1 : (p : ℝ) ≤ X_max ^ ((1 : ℝ) / V) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
      have hpx : (p : ℝ) ≤ x := hpy1.trans (Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le
        (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ J)) hV_pos.le))
      have hu_le : Real.log (p : ℝ) / Real.log x ≤ 1 / (J : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) hJ_pos, hlogx_eq]
        have hlp : Real.log (p : ℝ) ≤ Real.log (X_max ^ ((1 : ℝ) / V)) := Real.log_le_log hp_pos hpy1
        rw [Real.log_rpow hXmax_pos] at hlp
        have := mul_le_mul_of_nonneg_right hlp hJ_pos.le
        linarith [show ((1 : ℝ) / V * Real.log X_max) * (J : ℝ) = 1 * ((J : ℝ) / V * Real.log X_max) by ring]
      have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).2
      have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos (by linarith))
      have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (by linarith)
      have h1u : 1 - Real.log (p : ℝ) / Real.log x ≤ 1 := by linarith
      have hb4 : |b_delta p x δ| ≤ 4 := by
        have h1 : 10 * (Real.log (p : ℝ) / Real.log x) ≤ 1 := by
          have : (500 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge500
          have : 10 * (1 / (J : ℝ)) ≤ 1 := by rw [show 10 * (1 / (J : ℝ)) = 10 / (J : ℝ) by ring, div_le_one hJ_pos]; linarith
          linarith
        have h2 : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) ≤ 2 := by
          have ha : (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ 1 / (J : ℝ) := by nlinarith
          have hb' := mul_le_mul ha hZ_le_J hZ_nn (by positivity)
          rw [show 1 / (J : ℝ) * (J : ℝ) = 1 by field_simp [hJ_pos.ne']] at hb'
          linarith [show 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) =
            2 * ((Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x)) by ring]
        linarith
      have hpow_eq : ((p : ℝ) ^ (-δ)) ^ 2 / (p : ℝ) = (p : ℝ) ^ (-(1 + 2 * δ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; congr 1; push_cast; ring
      unfold c_prime
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), mul_pow, sq_abs,
        show b_delta p x δ ^ 2 * ((p : ℝ) ^ (-δ)) ^ 2 / (p : ℝ) = b_delta p x δ ^ 2 * (((p : ℝ) ^ (-δ)) ^ 2 / (p : ℝ)) by ring, hpow_eq]
      have hsq16 : b_delta p x δ ^ 2 ≤ 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (b_delta p x δ)]
      exact mul_le_mul_of_nonneg_right hsq16 (Real.rpow_nonneg hp_pos.le _)
    by_cases hy2 : 2 ≤ X_max ^ ((1 : ℝ) / V)
    · have h1 := sum_inv_prime_rpow_le hy2 hδ_pos hδ_ub
      change ∑ p ∈ primeSet (X_max ^ ((1 : ℝ) / V)), (p : ℝ) ^ (-(1 + 2 * δ)) ≤ _ at h1
      have hlog_y1 : Real.log (X_max ^ ((1 : ℝ) / V)) ≤ L_T T := by
        rw [Real.log_rpow hXmax_pos]
        have : ((1 : ℝ) / V) * Real.log X_max ≤ 1 * L_T T :=
          mul_le_mul ((div_le_one hV_pos).mpr (by linarith [Real.exp_one_gt_d9])) hlogX_le (Real.log_nonneg hXmax_gt1.le) zero_le_one
        linarith
      have hmin : Real.log (min (Real.log (X_max ^ ((1 : ℝ) / V))) (1 / δ)) ≤ L_2 T := by
        unfold L_2
        exact Real.log_le_log (lt_min (Real.log_pos (by linarith)) (one_div_pos.mpr hδ_pos)) ((min_le_left _ _).trans hlog_y1)
      calc ∑ p ∈ primeSet (X_max ^ ((1 : ℝ) / V)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)
          ≤ 16 * ∑ p ∈ primeSet (X_max ^ ((1 : ℝ) / V)), (p : ℝ) ^ (-(1 + 2 * δ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ 16 * (L_2 T + 90) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        _ ≤ 20 * L_2 T := by linarith
    · push Not at hy2
      have hemp : primeSet (X_max ^ ((1 : ℝ) / V)) = ∅ := by
        ext p; simp only [primeSet, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro hIcc _; have : ⌊X_max ^ ((1 : ℝ) / V)⌋₊ < 2 := Nat.floor_lt (by positivity) |>.mpr hy2; omega
      rw [hemp, Finset.sum_empty]; positivity
  have hbase0 : (q0 : ℝ) * (∑ p ∈ primeSet (X_max ^ ((1 : ℝ) / V)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2 ≤
      Real.exp (-3 / 2) := by
    have h1 : (q0 : ℝ) * (∑ p ∈ primeSet (X_max ^ ((1 : ℝ) / V)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2 ≤
        20480 * ((J : ℝ) ^ 2 / (Real.log (J : ℝ)) ^ 2) * (L_2 T / V) := by
      have hnum : (q0 : ℝ) * (∑ p ∈ primeSet (X_max ^ ((1 : ℝ) / V)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) ≤ V * (20 * L_2 T) :=
        mul_le_mul (Nat.floor_le hV_pos.le) hsig0 (Finset.sum_nonneg fun _ _ => by positivity) hV_pos.le
      have hrew : V * (20 * L_2 T) / (w / 4) ^ 2 = 20480 * ((J : ℝ) ^ 2 / (Real.log (J : ℝ)) ^ 2) * (L_2 T / V) := by
        dsimp only [w]; field_simp [hV_pos.ne', hJ_pos.ne', (by linarith : Real.log (J : ℝ) ≠ 0)]; ring
      rw [← hrew]; exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
    have h2 : (J : ℝ) ^ 2 / V ≤ 16 * (L_4 T) ^ 2 / ((10 ^ 7 : ℝ) * L_2 T) := by
      have hsq := log_sq_div_le_four_mul hVb_e hVb_le_V
      have hJ2 : (J : ℝ) ^ 2 / V ≤ (Real.log V) ^ 2 / V :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hJ_pos.le hJ_le_logV 2) hV_pos.le
      have hVb_rat : 4 * ((Real.log (V0 (10 ^ 7 : ℝ) T)) ^ 2 / V0 (10 ^ 7 : ℝ) T) ≤
          16 * (L_4 T) ^ 2 / ((10 ^ 7 : ℝ) * L_2 T) := by
        have hnum : (Real.log (V0 (10 ^ 7 : ℝ) T)) ^ 2 ≤ 4 * (L_3 T) ^ 2 := by
          have := pow_le_pow_left₀ (Real.log_nonneg (by linarith [Real.exp_one_gt_d9])) hlogVb_le 2; linarith
        have hrew : 4 * (4 * (L_3 T) ^ 2 / V0 (10 ^ 7 : ℝ) T) = 16 * (L_4 T) ^ 2 / ((10 ^ 7 : ℝ) * L_2 T) := by
          unfold V0; field_simp [hL3_pos.ne', hL2_pos.ne', (by linarith : L_4 T ≠ 0)]; ring
        rw [← hrew]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by linarith [Real.exp_pos 1])) (by norm_num)
      exact hJ2.trans (hsq.trans hVb_rat)
    have h4 : 20480 * ((J : ℝ) ^ 2 / (Real.log (J : ℝ)) ^ 2) * (L_2 T / V) ≤ 1 / 7 := by
      have hrew : 20480 * ((J : ℝ) ^ 2 / (Real.log (J : ℝ)) ^ 2) * (L_2 T / V) =
          20480 * ((J : ℝ) ^ 2 / V) * (L_2 T / (Real.log (J : ℝ)) ^ 2) := by ring
      rw [hrew]
      have hlogJ_pos : 0 < Real.log (J : ℝ) := by linarith only [hlogJ_ge, hL4_100]
      have h5 : L_2 T / (Real.log (J : ℝ)) ^ 2 ≤ 4 * L_2 T / (L_4 T) ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos hlogJ_pos 2) (pow_pos (by linarith only [hL4_100] : 0 < L_4 T) 2)]
        have hsq : (L_4 T) ^ 2 ≤ 4 * (Real.log (J : ℝ)) ^ 2 := by nlinarith only [hlogJ_ge, hL4_100]
        nlinarith only [hsq, hL2_pos]
      have h6 := mul_le_mul h2 h5 (by positivity) (by positivity)
      have hL4_ne : L_4 T ≠ 0 := by linarith only [hL4_100]
      have h7 : 16 * (L_4 T) ^ 2 / ((10 ^ 7 : ℝ) * L_2 T) * (4 * L_2 T / (L_4 T) ^ 2) = 64 / 10 ^ 7 := by
        field_simp [hL2_pos.ne', hL4_ne]; ring
      rw [h7] at h6
      have h8 := mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℝ) ≤ 20480)
      rw [← mul_assoc] at h8
      linarith only [h8, show (20480 : ℝ) * (64 / 10 ^ 7) ≤ 1 / 7 by norm_num]
    have he3 : (1 / 7 : ℝ) ≤ Real.exp (-3 / 2) := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
      have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 ≤ (7 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (3 / 2 : ℝ) = 3 by norm_num]
        have h1' : (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 3
        rw [← Real.exp_nat_mul] at h1'; norm_num at h1' ⊢; linarith only [h1']
      nlinarith only [hsq, Real.exp_pos (3 / 2 : ℝ)]
    exact h1.trans (h4.trans he3)
  have hpow0 : ((q0 : ℝ) * (∑ p ∈ primeSet (X_max ^ ((1 : ℝ) / V)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2) ^ q0 ≤
      Real.exp 2 * Real.exp (-3 * V / 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase0 q0
    rw [← Real.exp_nat_mul] at h1
    have h2 : (q0 : ℝ) * (-3 / 2) ≤ 2 + (-3 * V / 2) := by linarith only [Nat.lt_floor_add_one V]
    exact h1.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h2)
  exact hm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow0 hCM)

/-- Dyadic prime block bound `Q_j` (`1 ≤ j < J`) in BFH Lemma 7.1. -/
lemma bfh_lemma71_Qj_prob_le {T δ C_star C_M V X_max : ℝ} {J j : ℕ}
    {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    (hCs : 1 ≤ C_star) (hCM : 0 ≤ C_M) (hδ_pos : 0 < δ)
    (hXmax_gt1 : 1 < X_max) (hV_pos : 0 < V) (hV_div_X : V / Real.log X_max ≤ 2 * C_star)
    (hJ_ge500 : 500 ≤ J) (hj1 : 1 ≤ j) (hjJ : j < J)
    (hJ_le_logV : (J : ℝ) ≤ Real.log V) (hJ_div_V_le : (J : ℝ) / V ≤ 1 / 100)
    (hlogx_ge10 : 10 ≤ Real.log (X_max ^ ((J : ℝ) / V)))
    (hZ_le_J : Z_lam (δ * Real.log (X_max ^ ((J : ℝ) / V))) ≤ (J : ℝ))
    (hlogJ_sq : 4096 * (225 * 3000 * (8 * C_star + 1)) * Real.exp 5 * (8 : ℝ) ^ 8 ≤ (Real.log (J : ℝ)) ^ 2)
    (hlogJ_ge50 : 50 ≤ Real.log (J : ℝ))
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B) (hP_empty : P ∅ = 0)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hMomP : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q' : ℕ}, 1 ≤ B →
      (∀ p ∈ S', p ≤ B) → ∀ c' : ℕ → ℂ, 1 ≤ q' → ((B ^ q' : ℕ) : ℝ) ≤ X_max →
      E (fun t => ‖∑ p ∈ S', c' p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) ≤
        C_M * (Nat.factorial q' : ℝ) * (∑ p ∈ S', ‖c' p‖ ^ 2 / (p : ℝ)) ^ q') :
    let x := X_max ^ ((J : ℝ) / V)
    let w := V * Real.log (J : ℝ) / (8 * (J : ℝ))
    let y : ℕ → ℝ := fun k => X_max ^ ((k : ℝ) / V)
    P {t ∈ Set.Icc T (2 * T) | w / (8 * ((J - j : ℕ) : ℝ) ^ 2) <
        ‖∑ p ∈ primeIoc (y j) (y (j + 1)), c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp (-V - 2 * V / (J : ℝ)) := by
  intro x w y
  have hXmax_pos : 0 < X_max := by linarith
  have hlogX_pos : 0 < Real.log X_max := Real.log_pos hXmax_gt1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hlogx_eq : Real.log x = ((J : ℝ) / V) * Real.log X_max := Real.log_rpow hXmax_pos _
  have hw_pos : 0 < w := by dsimp only [w]; exact div_pos (mul_pos hV_pos (by linarith)) (by positivity)
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hj1_le_J : ((j + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
  have hJm_pos : (0 : ℝ) < ((J - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - j)
  set K_sig : ℝ := 225 * 3000 * (8 * C_star + 1)
  have hK_sig : 1 ≤ K_sig := by dsimp only [K_sig]; nlinarith
  set qj : ℕ := ⌊V / ((j + 1 : ℕ) : ℝ)⌋₊
  have hqj_ge1 : 1 ≤ qj := Nat.le_floor ((one_le_div hj1_pos).mpr (by linarith [(div_le_iff₀ hV_pos).mp hJ_div_V_le]))
  have hm := markov_prime_block_le (T := T) (C_M := C_M) (lam := w / (8 * ((J - j : ℕ) : ℝ) ^ 2))
    (coeff := c_prime x δ) (X_max := X_max)
    hCM (by positivity) hqj_ge1 (primeIoc_prime (y j) (y (j + 1))) hP_mono hP_empty hMarkov hMomP
    (fun {B} _ hB => by
      obtain ⟨p, hp, rfl⟩ := hB
      have hp_le : (p : ℝ) ≤ y (j + 1) :=
        le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
      calc ((p ^ qj : ℕ) : ℝ) = (p : ℝ) ^ qj := by push_cast; rfl
        _ ≤ (y (j + 1)) ^ qj := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le qj
        _ = X_max ^ ((((j + 1 : ℕ) : ℝ) * (qj : ℝ)) / V) := by
            dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXmax_pos.le]; congr 1; ring
        _ ≤ X_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le
            ((div_le_one hV_pos).mpr (by
              have := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hV_pos.le hj1_pos.le)) hj1_pos.le
              rwa [mul_div_cancel₀ _ hj1_pos.ne'] at this))
        _ = X_max := Real.rpow_one X_max)
  have hZ_le_2J : Z_lam (δ * Real.log x) ≤ 2 * (J : ℝ) := by dsimp only [x]; linarith
  have hsigj : ∑ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤
      K_sig * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) := by
    by_cases hy4 : Real.exp 4 ≤ y j
    · have hs := sigma_r_sq_le hXmax_gt1 hV_pos hδ_pos hj1 hjJ hZ_le_2J hy4
      have hrat : 1 / (j : ℝ) + 32 * V / ((j : ℝ) * Real.log X_max) ≤ (2 + 128 * C_star) / ((j + 1 : ℕ) : ℝ) := by
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
        have h2 : 1 / (j : ℝ) ≤ 2 / ((j + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hj_pos hj1_pos]; push_cast; linarith [show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast hj1]
        have h3 : 32 * V / ((j : ℝ) * Real.log X_max) ≤ 128 * C_star / ((j + 1 : ℕ) : ℝ) := by
          rw [show 32 * V / ((j : ℝ) * Real.log X_max) = 32 * (V / Real.log X_max) * (1 / (j : ℝ)) by ring]
          have := mul_le_mul (mul_le_mul_of_nonneg_left hV_div_X (by norm_num : (0 : ℝ) ≤ 32)) h2 (by positivity) (by positivity)
          linarith [show 32 * (2 * C_star) * (2 / ((j + 1 : ℕ) : ℝ)) = 128 * C_star / ((j + 1 : ℕ) : ℝ) by ring]
        linarith [show (2 + 128 * C_star) / ((j + 1 : ℕ) : ℝ) = 2 / ((j + 1 : ℕ) : ℝ) + 128 * C_star / ((j + 1 : ℕ) : ℝ) by ring]
      have hks : 225 * (2 + 128 * C_star) ≤ K_sig := by dsimp only [K_sig]; nlinarith
      calc _ ≤ (15 * ((J - j : ℕ) : ℝ)) ^ 2 * ((2 + 128 * C_star) / ((j + 1 : ℕ) : ℝ)) :=
            hs.trans (mul_le_mul_of_nonneg_left hrat (sq_nonneg _))
        _ = (225 * (2 + 128 * C_star)) * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) := by ring
        _ ≤ K_sig * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hks (sq_nonneg _)) hj1_pos.le
    · push Not at hy4
      have hlyj : Real.log (y j) < 4 := by
        have := Real.log_lt_log (Real.rpow_pos_of_pos hXmax_pos _) hy4; rwa [Real.log_exp] at this
      have hj_lt : ((j : ℝ) / V) * Real.log X_max < 4 := by dsimp only [y] at hlyj; rwa [Real.log_rpow hXmax_pos] at hlyj
      have hj_bd : ((j + 1 : ℕ) : ℝ) ≤ 8 * C_star + 1 := by
        have h1 : (j : ℝ) < 4 * (V / Real.log X_max) := by
          rw [mul_div_assoc', lt_div_iff₀ hlogX_pos]
          have := (div_mul_eq_mul_div (j : ℝ) V (Real.log X_max)) ▸ hj_lt
          linarith [(div_lt_iff₀ hV_pos).mp this]
        push_cast; linarith
      have hyj1_le : y (j + 1) ≤ 3000 := by
        have h1 : Real.log (y (j + 1)) ≤ 8 := by
          dsimp only [y]; rw [Real.log_rpow hXmax_pos]
          have hstep : (1 / V) * Real.log X_max ≤ ((j : ℝ) / V) * Real.log X_max :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hj1) hV_pos.le) hlogX_pos.le
          push_cast; linarith [show (((j : ℝ) + 1) / V) * Real.log X_max = ((j : ℝ) / V) * Real.log X_max + (1 / V) * Real.log X_max by ring]
        have h2 : Real.exp 8 ≤ 3000 := by
          have h3 : (Real.exp 1) ^ 8 ≤ (2.72 : ℝ) ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 8
          rw [← Real.exp_nat_mul] at h3; norm_num at h3 ⊢; linarith
        dsimp only [y]
        rw [← Real.exp_log (Real.rpow_pos_of_pos hXmax_pos _)]
        exact (Real.exp_le_exp.mpr h1).trans h2
      have hterm : ∀ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ (15 * ((J - j : ℕ) : ℝ)) ^ 2 := fun p hp => by
        have hpr := primeIoc_prime _ _ p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hpy : y j < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hIoc.1
        have hpx : (p : ℝ) ≤ x := (le_trans (by exact_mod_cast hIoc.2) (Nat.floor_le (by positivity))).trans
          (Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le (div_le_div_of_nonneg_right hj1_le_J hV_pos.le))
        have h1mu : 1 - Real.log (p : ℝ) / Real.log x ≤ ((J - j : ℕ) : ℝ) / (J : ℝ) := by
          have hlp_gt : Real.log (y j) < Real.log (p : ℝ) := Real.log_lt_log (by positivity) hpy
          have hly : Real.log (y j) = ((j : ℝ) / V) * Real.log X_max := by dsimp only [y]; rw [Real.log_rpow hXmax_pos]
          have hu_gt : (j : ℝ) / (J : ℝ) < Real.log (p : ℝ) / Real.log x := by
            rw [div_lt_div_iff₀ hJ_pos (by linarith), hlogx_eq]; rw [hly] at hlp_gt
            have := mul_lt_mul_of_pos_right hlp_gt hJ_pos
            linarith [show (j : ℝ) * ((J : ℝ) / V * Real.log X_max) = ((j : ℝ) / V * Real.log X_max) * (J : ℝ) by ring]
          rw [Nat.cast_sub hjJ.le, sub_div, div_self hJ_pos.ne']; linarith
        have hu_le1 : Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one (by linarith)).mpr (Real.log_le_log hp_pos hpx)
        have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).2
        have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos (by linarith))
        have hm1 : (1 : ℝ) ≤ ((J - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ J - j)
        have hc_le : ‖c_prime x δ p‖ ≤ 15 * ((J - j : ℕ) : ℝ) := by
          unfold c_prime
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
          have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
          have hprod : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) ≤
              4 * ((J - j : ℕ) : ℝ) := by
            have h1 : (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ ((J - j : ℕ) : ℝ) / (J : ℝ) := by
              have := mul_le_mul hu_le1 h1mu (by linarith) zero_le_one; linarith
            have h2 := mul_le_mul (by linarith : 2 * ((Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x)) ≤
              2 * (((J - j : ℕ) : ℝ) / (J : ℝ))) hZ_le_2J hZ_nn (by positivity)
            rw [show 2 * (((J - j : ℕ) : ℝ) / (J : ℝ)) * (2 * (J : ℝ)) = 4 * ((J - j : ℕ) : ℝ) by field_simp [hJ_pos.ne']; ring] at h2
            linarith [show 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) =
              2 * ((Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x)) * Z_lam (δ * Real.log x) by ring]
          calc |b_delta p x δ| * (p : ℝ) ^ (-δ) ≤ |b_delta p x δ| * 1 := mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
            _ = |b_delta p x δ| := mul_one _
            _ ≤ 15 * ((J - j : ℕ) : ℝ) := by linarith
        calc ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ ‖c_prime x δ p‖ ^ 2 := div_le_self (sq_nonneg _) (by exact_mod_cast hpr.one_le)
          _ ≤ (15 * ((J - j : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc_le 2
      have hcard : ((primeIoc (y j) (y (j + 1))).card : ℝ) ≤ 3000 := by
        have hsub : primeIoc (y j) (y (j + 1)) ⊆ Finset.Ioc 0 ⌊y (j + 1)⌋₊ := fun p hp =>
          Finset.mem_Ioc.mpr ⟨(primeIoc_prime _ _ p hp).pos, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
        have hc := Finset.card_le_card hsub; rw [Nat.card_Ioc, tsub_zero] at hc
        exact (by exact_mod_cast hc : ((primeIoc (y j) (y (j + 1))).card : ℝ) ≤ (⌊y (j + 1)⌋₊ : ℝ)).trans
          ((Nat.floor_le (by positivity)).trans hyj1_le)
      calc ∑ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)
          ≤ ∑ _p ∈ primeIoc (y j) (y (j + 1)), (15 * ((J - j : ℕ) : ℝ)) ^ 2 := Finset.sum_le_sum hterm
        _ = ((primeIoc (y j) (y (j + 1))).card : ℝ) * (15 * ((J - j : ℕ) : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3000 * (15 * ((J - j : ℕ) : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        _ ≤ K_sig * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) := by
            rw [le_div_iff₀ hj1_pos]; dsimp only [K_sig]
            have h1 := mul_le_mul_of_nonneg_left hj_bd (show 0 ≤ 225 * 3000 * ((J - j : ℕ) : ℝ) ^ 2 by positivity)
            linarith [show 3000 * (15 * ((J - j : ℕ) : ℝ)) ^ 2 * ((j + 1 : ℕ) : ℝ) =
              225 * 3000 * ((J - j : ℕ) : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ) by ring]
  have hbasej : (qj : ℝ) * (∑ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) /
      (w / (8 * ((J - j : ℕ) : ℝ) ^ 2)) ^ 2 ≤ Real.exp (-((j : ℝ) + 5)) := by
    have hJ_mul : (J : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((J - j : ℕ) : ℝ) := by
      have h1 : (J : ℝ) ≤ ((j : ℝ) + 1) * ((J : ℝ) - (j : ℝ)) := by
        have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hJr : (j : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast hjJ
        nlinarith only [hj1r, hJr]
      simpa [Nat.cast_sub hjJ.le] using h1
    have h1 : (qj : ℝ) * (∑ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) /
        (w / (8 * ((J - j : ℕ) : ℝ) ^ 2)) ^ 2 ≤
        4096 * K_sig * ((J - j : ℕ) : ℝ) ^ 8 / (V * (Real.log (J : ℝ)) ^ 2) := by
      have hnum := mul_le_mul (Nat.floor_le (div_nonneg hV_pos.le hj1_pos.le)) hsigj
        (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have hrew : (V / ((j + 1 : ℕ) : ℝ)) * (K_sig * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ)) /
          (w / (8 * ((J - j : ℕ) : ℝ) ^ 2)) ^ 2 =
          4096 * K_sig * ((J : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2) * ((J - j : ℕ) : ℝ) ^ 6 /
            (V * (Real.log (J : ℝ)) ^ 2) := by
        dsimp only [w]; field_simp [hV_pos.ne', hJ_pos.ne', hj1_pos.ne', (by linarith : Real.log (J : ℝ) ≠ 0)]; ring
      have hrat_sq : (J : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((J - j : ℕ) : ℝ) ^ 2 := by
        rw [div_le_iff₀ (pow_pos hj1_pos 2), ← mul_pow, mul_comm]
        exact pow_le_pow_left₀ hJ_pos.le hJ_mul 2
      calc _ ≤ (V / ((j + 1 : ℕ) : ℝ)) * (K_sig * ((J - j : ℕ) : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ)) /
            (w / (8 * ((J - j : ℕ) : ℝ) ^ 2)) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = 4096 * K_sig * ((J : ℝ) ^ 2 / ((j + 1 : ℕ) : ℝ) ^ 2) * ((J - j : ℕ) : ℝ) ^ 6 /
            (V * (Real.log (J : ℝ)) ^ 2) := hrew
        _ ≤ 4096 * K_sig * (((J - j : ℕ) : ℝ) ^ 2) * ((J - j : ℕ) : ℝ) ^ 6 /
            (V * (Real.log (J : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_sq (by positivity)) (by positivity)) (by positivity)
        _ = 4096 * K_sig * ((J - j : ℕ) : ℝ) ^ 8 / (V * (Real.log (J : ℝ)) ^ 2) := by ring
    have h2 : 4096 * K_sig * ((J - j : ℕ) : ℝ) ^ 8 / (V * (Real.log (J : ℝ)) ^ 2) ≤ Real.exp (-((j : ℝ) + 5)) := by
      rw [div_le_iff₀ (by positivity), Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      have hexpV : Real.exp (J : ℝ) ≤ V := by rw [← Real.exp_log hV_pos]; exact Real.exp_le_exp.mpr hJ_le_logV
      have hexp_split : Real.exp ((j : ℝ) + 5) * Real.exp ((J - j : ℕ) : ℝ) = Real.exp 5 * Real.exp (J : ℝ) := by
        rw [← Real.exp_add, ← Real.exp_add, Nat.cast_sub hjJ.le]; congr 1; ring
      have hm8 : ((J - j : ℕ) : ℝ) ^ 8 ≤ (8 : ℝ) ^ 8 * Real.exp ((J - j : ℕ) : ℝ) := by
        have h1' : ((J - j : ℕ) : ℝ) / 8 ≤ Real.exp (((J - j : ℕ) : ℝ) / 8) := by
          linarith [Real.add_one_le_exp (((J - j : ℕ) : ℝ) / 8)]
        have h2' := pow_le_pow_left₀ (by positivity) h1' 8
        rw [div_pow, ← Real.exp_nat_mul, show (8 : ℕ) * (((J - j : ℕ) : ℝ) / 8) = ((J - j : ℕ) : ℝ) by push_cast; ring,
          div_le_iff₀ (by positivity)] at h2'; linarith
      calc 4096 * K_sig * ((J - j : ℕ) : ℝ) ^ 8 * Real.exp ((j : ℝ) + 5)
          ≤ 4096 * K_sig * ((8 : ℝ) ^ 8 * Real.exp ((J - j : ℕ) : ℝ)) * Real.exp ((j : ℝ) + 5) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm8 (by positivity)) (Real.exp_pos _).le
        _ = (4096 * K_sig * (8 : ℝ) ^ 8) * (Real.exp ((j : ℝ) + 5) * Real.exp ((J - j : ℕ) : ℝ)) := by ring
        _ = (4096 * K_sig * Real.exp 5 * (8 : ℝ) ^ 8) * Real.exp (J : ℝ) := by rw [hexp_split]; ring
        _ ≤ (Real.log (J : ℝ)) ^ 2 * V := mul_le_mul hlogJ_sq hexpV (Real.exp_pos _).le (sq_nonneg _)
        _ = V * (Real.log (J : ℝ)) ^ 2 := mul_comm _ _
    exact h1.trans h2
  have hpowj : ((qj : ℝ) * (∑ p ∈ primeIoc (y j) (y (j + 1)), ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) /
      (w / (8 * ((J - j : ℕ) : ℝ) ^ 2)) ^ 2) ^ qj ≤ Real.exp (-V - 2 * V / (J : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbasej qj
    rw [← Real.exp_nat_mul] at h1
    have hqj_lb : V / ((j + 1 : ℕ) : ℝ) - 1 ≤ (qj : ℝ) := by linarith [Nat.lt_floor_add_one (V / ((j + 1 : ℕ) : ℝ))]
    have hexp_le : (qj : ℝ) * -((j : ℝ) + 5) ≤ -V - 2 * V / (J : ℝ) := by
      have hstep1 : V + 4 * V / ((j + 1 : ℕ) : ℝ) - ((j : ℝ) + 5) ≤ (qj : ℝ) * ((j : ℝ) + 5) := by
        have hmul := mul_le_mul_of_nonneg_right hqj_lb (show 0 ≤ (j : ℝ) + 5 by positivity)
        have hrew : (V / ((j + 1 : ℕ) : ℝ) - 1) * ((j : ℝ) + 5) = V + 4 * V / ((j + 1 : ℕ) : ℝ) - ((j : ℝ) + 5) := by
          push_cast; field_simp [hj1_pos.ne']; ring
        linarith
      have h4VJ : 4 * V / (J : ℝ) ≤ 4 * V / ((j + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) hj1_pos hj1_le_J
      have hj5_le : (j : ℝ) + 5 ≤ 2 * V / (J : ℝ) := by
        have hJ500 : (500 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge500
        have hJ_le : (j : ℝ) + 5 ≤ 2 * (J : ℝ) := by
          have hj_le_J : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ.le
          linarith only [hj_le_J, hJ500]
        have hJ2 : 2 * (J : ℝ) ^ 2 ≤ 2 * V := by
          have hsum4 := Real.sum_le_exp_of_nonneg hJ_pos.le 4
          simp [Finset.sum_range_succ, Nat.factorial] at hsum4
          have hexpJ : Real.exp (J : ℝ) ≤ V := by rw [← Real.exp_log hV_pos]; exact Real.exp_le_exp.mpr hJ_le_logV
          nlinarith only [hsum4, hexpJ, hJ500, hJ_pos, pow_nonneg hJ_pos.le 2]
        have h2J : 2 * (J : ℝ) ≤ 2 * V / (J : ℝ) := (le_div_iff₀ hJ_pos).mpr (by nlinarith only [hJ2])
        linarith only [hJ_le, h2J]
      linarith only [hstep1, h4VJ, hj5_le,
        show (qj : ℝ) * -((j : ℝ) + 5) = -((qj : ℝ) * ((j : ℝ) + 5)) by ring,
        show 4 * V / (J : ℝ) = 2 * (2 * V / (J : ℝ)) by ring]
    exact h1.trans (Real.exp_le_exp.mpr hexp_le)
  exact hm.trans (mul_le_mul_of_nonneg_left hpowj hCM)

/-- Prime-square tail bound `Q_sq^{> V^2}` (`V^2 < p ≤ √x`) in BFH Lemma 7.1. -/
lemma bfh_lemma71_Qsq_prob_le {T δ C_M V X_max : ℝ} {J : ℕ}
    {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    (hCM : 0 ≤ C_M) (hδ_pos : 0 < δ) (hXmax_gt1 : 1 < X_max)
    (hV_ge100 : 100 ≤ V) (hJ_ge500 : 500 ≤ J)
    (hJ_le_logV : (J : ℝ) ≤ Real.log V) (hJ_div_V_le : (J : ℝ) / V ≤ 1 / 100)
    (hlogx_ge10 : 10 ≤ Real.log (X_max ^ ((J : ℝ) / V)))
    (hZ_le_J : Z_lam (δ * Real.log (X_max ^ ((J : ℝ) / V))) ≤ (J : ℝ))
    (hlogJ_ge50 : 50 ≤ Real.log (J : ℝ))
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B) (hP_empty : P ∅ = 0)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hMomSq : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q' : ℕ}, 1 ≤ B →
      (∀ p ∈ S', p ≤ B) → ∀ c' : ℕ → ℂ, 1 ≤ q' → ((B ^ (2 * q') : ℕ) : ℝ) ≤ X_max →
      E (fun t => ‖∑ p ∈ S', c' p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) ≤
        C_M * (Nat.factorial q' : ℝ) * (∑ p ∈ S', ‖c' p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q') :
    let x := X_max ^ ((J : ℝ) / V)
    let w := V * Real.log (J : ℝ) / (8 * (J : ℝ))
    P {t ∈ Set.Icc T (2 * T) | w / 8 <
        ‖∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * Real.exp 2 * Real.exp (-3 * V / 2) := by
  intro x w
  have hXmax_pos : 0 < X_max := by linarith
  have hV_pos : 0 < V := by linarith
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hXmax_pos _
  have hw_pos : 0 < w := by dsimp only [w]; exact div_pos (mul_pos hV_pos (by linarith)) (by positivity)
  set qsq : ℕ := ⌊V / (J : ℝ)⌋₊
  have hqsq_ge1 : 1 ≤ qsq := Nat.le_floor ((one_le_div hJ_pos).mpr (by linarith [(div_le_iff₀ hV_pos).mp hJ_div_V_le]))
  have hm := markov_primeSq_block_le (T := T) (C_M := C_M) (lam := w / 8) (coeff := c_primeSq x δ) (X_max := X_max)
    hCM (by positivity) hqsq_ge1 (primeIoc_prime (V ^ 2) (Real.sqrt x)) hP_mono hP_empty hMarkov hMomSq
    (fun {B} _ hB => by
      obtain ⟨p, hp, rfl⟩ := hB
      have hp_le : (p : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
      have hp2_le : (p : ℝ) ^ 2 ≤ x := (Real.le_sqrt (Nat.cast_nonneg _) hx_pos.le).mp hp_le
      calc ((p ^ (2 * qsq) : ℕ) : ℝ) = ((p : ℝ) ^ 2) ^ qsq := by push_cast; rw [pow_mul]
        _ ≤ x ^ qsq := pow_le_pow_left₀ (sq_nonneg _) hp2_le qsq
        _ = X_max ^ (((J : ℝ) * (qsq : ℝ)) / V) := by
            dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXmax_pos.le]; congr 1; ring
        _ ≤ X_max ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le
            ((div_le_one hV_pos).mpr (by
              have := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hV_pos.le hJ_pos.le)) hJ_pos.le
              rwa [mul_div_cancel₀ _ hJ_pos.ne'] at this))
        _ = X_max := Real.rpow_one X_max)
  have hZ_le_2J : Z_lam (δ * Real.log x) ≤ 2 * (J : ℝ) := by dsimp only [x]; linarith
  have hsig_sq : ∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤
      (11 + 2 * (J : ℝ)) ^ 2 * (2 / V ^ 2) := by
    have hterm : ∀ p ∈ primeIoc (V ^ 2) (Real.sqrt x),
        ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ (11 + 2 * (J : ℝ)) ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := fun p hp => by
      have hpr := primeIoc_prime _ _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_le : (p : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
      have hp2x : (p : ℝ) ^ 2 ≤ x := (Real.le_sqrt hp_pos.le hx_pos.le).mp hp_le
      have hc_le : ‖c_primeSq x δ p‖ ≤ 11 + 2 * (J : ℝ) := by
        unfold c_primeSq
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _)]
        have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith)
        have hb := abs_b_delta_prime_sq_le hpr hp2x hδ_pos
        have hu_le : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
          rw [div_le_one (by linarith), show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
          exact Real.log_le_log (pow_pos hp_pos 2) hp2x
        have h2u : (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 := by
          nlinarith [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
        have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos (by linarith))
        calc |b_delta (p ^ 2) x δ| * ((p : ℝ) ^ 2) ^ (-δ) ≤ |b_delta (p ^ 2) x δ| * 1 := mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
          _ = |b_delta (p ^ 2) x δ| := mul_one _
          _ ≤ 11 + 2 * (J : ℝ) := by nlinarith only [hb, hu_le, h2u, hZ_nn, hZ_le_2J]
      calc ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ (11 + 2 * (J : ℝ)) ^ 2 / ((p : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc_le 2) (sq_nonneg _)
        _ = (11 + 2 * (J : ℝ)) ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by ring
    have ha1 : 1 ≤ ⌊V ^ 2⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ V ^ 2 by push_cast; nlinarith only [hV_ge100])
    have hsub : primeIoc (V ^ 2) (Real.sqrt x) ⊆ Finset.Ioc ⌊V ^ 2⌋₊ ⌊Real.sqrt x⌋₊ := fun p hp => (Finset.mem_filter.mp hp).1
    have htail := sum_inv_sq_Ioc_le ⌊V ^ 2⌋₊ ⌊Real.sqrt x⌋₊ ha1
    have hfl_ge : V ^ 2 / 2 ≤ (⌊V ^ 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (V ^ 2), show (2 : ℝ) ≤ V ^ 2 by nlinarith]
    have hinv_le : 1 / (⌊V ^ 2⌋₊ : ℝ) ≤ 2 / V ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast ha1) (sq_pos_of_pos hV_pos)]; linarith
    calc ∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2)
        ≤ (11 + 2 * (J : ℝ)) ^ 2 * ∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (11 + 2 * (J : ℝ)) ^ 2 * (1 / (⌊V ^ 2⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans htail) (sq_nonneg _)
      _ ≤ (11 + 2 * (J : ℝ)) ^ 2 * (2 / V ^ 2) := mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
  have hbase_sq : (qsq : ℝ) * (∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2)) / (w / 8) ^ 2 ≤
      Real.exp (-(7 / 4 : ℝ) * (J : ℝ)) := by
    have hJ500 : (500 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge500
    have h1 : (qsq : ℝ) * (∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2)) / (w / 8) ^ 2 ≤
        10 ^ 5 * (J : ℝ) ^ 3 / V ^ 3 := by
      have hnum : (qsq : ℝ) * (∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ≤
          (V / (J : ℝ)) * ((3 * (J : ℝ)) ^ 2 * (2 / V ^ 2)) :=
        mul_le_mul (Nat.floor_le (div_nonneg hV_pos.le hJ_pos.le))
          (hsig_sq.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)))
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have hrew : (V / (J : ℝ)) * ((3 * (J : ℝ)) ^ 2 * (2 / V ^ 2)) / (w / 8) ^ 2 =
          73728 * (J : ℝ) ^ 3 / (V ^ 3 * (Real.log (J : ℝ)) ^ 2) := by
        dsimp only [w]; field_simp [hV_pos.ne', hJ_pos.ne', (by linarith : Real.log (J : ℝ) ≠ 0)]; ring
      have hlogJ1 : 1 ≤ (Real.log (J : ℝ)) ^ 2 := one_le_pow₀ (by linarith)
      have h2 : 73728 * (J : ℝ) ^ 3 / (V ^ 3 * (Real.log (J : ℝ)) ^ 2) ≤ 10 ^ 5 * (J : ℝ) ^ 3 / V ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hprod : 0 < (J : ℝ) ^ 3 * V ^ 3 := mul_pos (pow_pos hJ_pos 3) (pow_pos hV_pos 3)
        nlinarith [show 73728 * (J : ℝ) ^ 3 * V ^ 3 = 73728 * ((J : ℝ) ^ 3 * V ^ 3) by ring,
          show 10 ^ 5 * (J : ℝ) ^ 3 * (V ^ 3 * (Real.log (J : ℝ)) ^ 2) = 10 ^ 5 * (Real.log (J : ℝ)) ^ 2 * ((J : ℝ) ^ 3 * V ^ 3) by ring]
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans (hrew ▸ h2)
    have h2 : 10 ^ 5 * (J : ℝ) ^ 3 / V ^ 3 ≤ Real.exp (-(7 / 4 : ℝ) * (J : ℝ)) := by
      rw [div_le_iff₀ (pow_pos hV_pos 3), show -(7 / 4 : ℝ) * (J : ℝ) = -((7 / 4 : ℝ) * (J : ℝ)) by ring, Real.exp_neg,
        ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      have hexpJ : Real.exp (J : ℝ) ≤ V := by rw [← Real.exp_log hV_pos]; exact Real.exp_le_exp.mpr hJ_le_logV
      have hJ3 : (J : ℝ) ^ 3 ≤ 27 * Real.exp (J : ℝ) := by
        have h1' : (J : ℝ) / 3 ≤ Real.exp ((J : ℝ) / 3) := by linarith [Real.add_one_le_exp ((J : ℝ) / 3)]
        have h2' := pow_le_pow_left₀ (by positivity) h1' 3
        rw [div_pow, ← Real.exp_nat_mul, show (3 : ℕ) * ((J : ℝ) / 3) = (J : ℝ) by push_cast; ring,
          div_le_iff₀ (by positivity)] at h2'; norm_num at h2' ⊢; linarith
      have hqtr : 27 * (10 ^ 5 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * (J : ℝ)) := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 125) 5
        simp [Finset.sum_range_succ, Nat.factorial] at hs
        exact (by norm_num at hs ⊢; linarith : 27 * (10 ^ 5 : ℝ) ≤ Real.exp 125).trans (Real.exp_le_exp.mpr (by linarith))
      calc 10 ^ 5 * (J : ℝ) ^ 3 * Real.exp ((7 / 4 : ℝ) * (J : ℝ))
          ≤ 10 ^ 5 * (27 * Real.exp (J : ℝ)) * Real.exp ((7 / 4 : ℝ) * (J : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ3 (by positivity)) (Real.exp_pos _).le
        _ = (27 * 10 ^ 5) * (Real.exp (J : ℝ) * Real.exp ((7 / 4 : ℝ) * (J : ℝ))) := by ring
        _ ≤ Real.exp ((1 / 4 : ℝ) * (J : ℝ)) * (Real.exp (J : ℝ) * Real.exp ((7 / 4 : ℝ) * (J : ℝ))) :=
            mul_le_mul_of_nonneg_right hqtr (by positivity)
        _ = (Real.exp (J : ℝ)) ^ 3 := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ V ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le hexpJ 3
    exact h1.trans h2
  have hpow_sq : ((qsq : ℝ) * (∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2)) / (w / 8) ^ 2) ^ qsq ≤
      Real.exp 2 * Real.exp (-3 * V / 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase_sq qsq
    rw [← Real.exp_nat_mul] at h1
    have hqsq_lb : V / (J : ℝ) - 1 ≤ (qsq : ℝ) := by linarith [Nat.lt_floor_add_one (V / (J : ℝ))]
    have hJV : (J : ℝ) ≤ V / 100 := by linarith [(div_le_iff₀ hV_pos).mp hJ_div_V_le]
    have hexp_le : (qsq : ℝ) * (-(7 / 4 : ℝ) * (J : ℝ)) ≤ 2 + (-3 * V / 2) := by
      have hmul := mul_le_mul_of_nonneg_right hqsq_lb (show 0 ≤ (7 / 4 : ℝ) * (J : ℝ) by positivity)
      have hrew : (V / (J : ℝ) - 1) * ((7 / 4 : ℝ) * (J : ℝ)) = (7 / 4 : ℝ) * V - (7 / 4 : ℝ) * (J : ℝ) := by
        field_simp [hJ_pos.ne']
      linarith
    exact h1.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp_le)
  exact hm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow_sq hCM)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_lemma71_Qsq_prob_le` instantiated on concrete parameters with `P = 0`. -/
example : (0 : ℝ) ≤ (1 : ℝ) * Real.exp 2 * Real.exp (-3 * Real.exp (⌈Real.exp 50⌉₊ : ℝ) / 2) := by
  set J : ℕ := ⌈Real.exp 50⌉₊
  set V : ℝ := Real.exp (J : ℝ)
  set X_max : ℝ := Real.exp (10 * V / (J : ℝ))
  have h50 : Real.exp 50 ≤ (J : ℝ) := Nat.le_ceil _
  have hJ_ge500 : 500 ≤ J := by
    have h1 : (500 : ℝ) ≤ Real.exp 50 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 50) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith
    exact_mod_cast h1.trans h50
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hV_pos : 0 < V := Real.exp_pos _
  have hV_ge100 : 100 ≤ V := by
    have : (100 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 100 ≤ J)
    exact this.trans (by linarith [Real.add_one_le_exp (J : ℝ)])
  have hJ_div_V : (J : ℝ) / V ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hV_pos (by norm_num)]
    have hs := Real.sum_le_exp_of_nonneg hJ_pos.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    have h500r : (500 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge500
    nlinarith [hs, h500r]
  have hlogx : Real.log (X_max ^ ((J : ℝ) / V)) = 10 := by
    rw [Real.log_rpow (Real.exp_pos _), Real.log_exp]; field_simp [hJ_pos.ne', hV_pos.ne']
  have hZ : Z_lam ((1 / 2 : ℝ) * Real.log (X_max ^ ((J : ℝ) / V))) ≤ (J : ℝ) := by
    rw [hlogx]; exact (Z_lam_le_one_of_ge_one (by norm_num)).trans (by exact_mod_cast (by omega : 1 ≤ J))
  exact bfh_lemma71_Qsq_prob_le (T := 10) (δ := 1 / 2) (C_M := 1) (V := V) (X_max := X_max) (J := J)
    (P := fun _ => 0) (E := fun _ => 0)
    (by norm_num) (by norm_num) (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity))
    hV_ge100 hJ_ge500 (by dsimp only [V]; rw [Real.log_exp]) hJ_div_V (by rw [hlogx]) hZ
    (by rw [← Real.log_exp 50]; exact Real.log_le_log (Real.exp_pos 50) h50)
    (fun _ => le_rfl) rfl (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by positivity)

end MicroWindow.SeamC
