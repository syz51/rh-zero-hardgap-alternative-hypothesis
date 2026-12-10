/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.SeamCCaseBSetup

/-!
# companion Seam (c) — Unified Case B Engine (`seam_c_case_b_engine`)

100% pure-Mathlib unified Case B probability bound on `[60 L₂(T), V₀(C₀', T)]` for
Proposition 4.1 (`companion` §4, `‖P₁‖ ≤ V / 2`):
- Slices `S₁ ∈ [-V/2, V/2]` into integer bins `u ∈ [-⌈V/2⌉, ⌈V/2⌉]` (`≤ (L_2 T)²` bins),
- Applies `seam_c_case_b_bin_pointwise` + the 3 untilted remainders + the 2 tilted blocks +
  `bfh_lemma23_variance_P1` + exact `u`-cancellation (`F141MicroWindow.range2_fubini_and_endpoint_algebra.2.2`),
- Outputs `exp(V) * P {t ∈ [T, 2T] | V < W_delta δ t ∧ ‖P_1‖ ≤ V / 2} ≤ (3 C_M + 8 C_t) e² δ^{-1/4} / (L_2 T)^8`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter

namespace MicroWindow.SeamC

noncomputable section

/-- **Unified Seam (c) Case B Engine:**
Under `RiemannHypothesis`, for any `c > 0`, `C0' ≥ 1`, `C_M ≥ 1`, `C_t ≥ 1`, there exists `T_B`
such that uniformly for `T ≥ T_B`, `c / L_T T ≤ δ ≤ 1/2`, `60 * L_2 T ≤ V ≤ V0 C0' T`:
`exp V * P {t ∈ [T, 2T] | V < W_delta δ t ∧ ‖P_1‖ ≤ V / 2} ≤ (3 C_M + 8 C_t) e² δ^{-1/4} / (L_2 T)^8`. -/
theorem seam_c_case_b_engine {c C0' C_M C_t : ℝ}
    (hc : 0 < c) (hC0' : 1 ≤ C0') (hCM : 1 ≤ C_M) (hCt : 1 ≤ C_t) :
    ∃ T_B : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_B ∧
      (RiemannHypothesis → ∀ {T δ V : ℝ} {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ},
        T_B ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        60 * L_2 T ≤ V → V ≤ V0 C0' T →
        (∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B) →
        (∀ A B : Set ℝ, P (A ∪ B) ≤ P A + P B) →
        P ∅ = 0 →
        (∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
          Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a) →
        (∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
          (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ q : ℕ) : ℝ) ≤ T / (L_T T) ^ 4 →
          E (fun t => ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
            C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) →
        (∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
          (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ (2 * q) : ℕ) : ℝ) ≤ T / (L_T T) ^ 4 →
          E (fun t => ‖∑ p ∈ S, coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
            C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) →
        (∀ {Q : Finset ℕ}, (∀ p ∈ Q, Nat.Prime p) → Disjoint (primeSet (x0 T)) Q →
          ∀ {B_Q q : ℕ}, 1 ≤ B_Q → (∀ p ∈ Q, p ≤ B_Q) → ∀ coeff : ℕ → ℂ,
          ((⌊x0 T⌋₊ ^ ⌊2 * V⌋₊ * B_Q ^ q : ℕ) : ℝ) ≤ T / (L_T T) ^ 4 →
          E (fun t => ‖E1_hol ⌊2 * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
              ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
            C_t * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
              (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) →
        Real.exp V * P {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧
            ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
          (3 * C_M + 8 * C_t) * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 8) := by
  obtain ⟨C_U, hCU_pos, hWU⟩ := W_delta_le_prime_sq_uniform
  obtain ⟨C_v, T_v, hCv_pos, _, hvarP1⟩ := bfh_lemma23_variance_P1 hc
  set C_c : ℝ := |Real.log (1 + 2 / c)| + |Real.log (1 / c)| + 30
  set K_log : ℝ := (4 * 10 ^ 6 : ℝ) * (8 : ℝ) ^ 8 * Real.exp 5 + 10
  set L4_req : ℝ := max (max 100 K_log) (max (2 * C_c + 20) (Real.log (4 * C0' + C_U + C_v + 10 ^ 12) + 20))
  set T_B : ℝ := max T_v (Real.exp (Real.exp (Real.exp (Real.exp L4_req))))
  have hL4_100 : 100 ≤ L4_req := (le_max_left 100 K_log).trans (le_max_left _ _)
  have hTB_e4 : Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_B :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith only [hL4_100]))))).trans (le_max_right _ _)
  refine ⟨T_B, hTB_e4, fun hRH {T δ V P E} hT hδ_lb hδ_ub hV_lo hV_hi
      hP_mono hP_union hP_empty hMarkov hMomP hMomSq hTilt => ?_⟩
  have hTv_T : T_v ≤ T := (le_max_left _ _).trans hT
  have hTe4 : Real.exp (Real.exp (Real.exp (Real.exp L4_req))) ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe4
  have hLT_ge : Real.exp (Real.exp (Real.exp L4_req)) ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp (Real.exp (Real.exp L4_req)))]; exact Real.log_le_log (Real.exp_pos _) hTe4
  have hL2_ge : Real.exp (Real.exp L4_req) ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp (Real.exp (Real.exp L4_req))]; exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hL3_ge : Real.exp L4_req ≤ L_3 T := by
    unfold L_3 L_2 at *; rw [← Real.log_exp (Real.exp L4_req)]; exact Real.log_le_log (Real.exp_pos _) hL2_ge
  have hL4_ge : L4_req ≤ L_4 T := by
    unfold L_4 L_3 at *; rw [← Real.log_exp L4_req]; exact Real.log_le_log (Real.exp_pos _) hL3_ge
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos _) hL2_ge
  have hL3_pos : 0 < L_3 T := lt_of_lt_of_le (Real.exp_pos _) hL3_ge
  have hL4_K : K_log ≤ L4_req := (le_max_right 100 K_log).trans (le_max_left _ _)
  have hL4_Cc : 2 * C_c + 20 ≤ L4_req := (le_max_left _ _).trans (le_max_right _ _)
  have hL4_big : Real.log (4 * C0' + C_U + C_v + 10 ^ 12) + 20 ≤ L4_req := (le_max_right _ _).trans (le_max_right _ _)
  have hL3_big : 4 * C0' + C_U + C_v + 10 ^ 12 ≤ L_3 T :=
    (Real.exp_log (by positivity)).symm.le.trans ((Real.exp_le_exp.mpr (by linarith only [hL4_big])).trans hL3_ge)
  have hL3_200 : 200 ≤ L_3 T := by linarith only [hL3_big, hC0', hCU_pos, hCv_pos]
  obtain ⟨hL2_huge, hL3_6, hL2_31, hlogx0_L2⟩ := tower_bounds_of_L3 hT_pos hLT_pos hL2_pos hL3_200
  have hL3_ge1 : 1 ≤ L_3 T := by linarith only [hL3_200]
  have hL2_ge100 : 100 ≤ L_2 T := by linarith only [hL2_huge]
  have hLT_ge100 : 100 ≤ L_T T := by
    have := pow_le_pow_left₀ (by norm_num) hL2_ge100 31; norm_num at this; linarith only [this, hL2_31]
  have hT_ge12 : 12 ≤ T :=
    (by linarith only [Real.add_one_le_exp (100 : ℝ)] : (12 : ℝ) ≤ Real.exp 100).trans
      ((Real.exp_le_exp.mpr hLT_ge100).trans (show Real.exp (L_T T) ≤ T from (Real.exp_log hT_pos).le))
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hδ_rpow_ge1 : 1 ≤ δ ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
    exact Real.rpow_le_one hδ_pos.le (by linarith only [hδ_ub]) (by norm_num)
  have hlogx0_eq : Real.log (x0 T) = L_T T / (L_2 T) ^ 30 := by
    have hbeta0 : beta0 T = ((L_2 T) ^ 30)⁻¹ := by
      unfold beta0; rw [show (-30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast]
    unfold x0; rw [Real.log_rpow hT_pos, hbeta0, ← div_eq_inv_mul]; rfl
  have hx0_pos : 0 < x0 T := Real.rpow_pos_of_pos hT_pos _
  have hx0_e4 : Real.exp 4 ≤ x0 T := by
    rw [← Real.exp_log hx0_pos]; exact Real.exp_le_exp.mpr (by linarith only [hlogx0_L2, hL2_ge100])
  have hx0_ge2 : 2 ≤ x0 T := (by linarith only [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans hx0_e4
  have hδ_t : 1 / T ≤ δ := by
    have hinv : 1 / c ≤ L_3 T := by
      have h1' : Real.log (1 / c) ≤ C_c := by
        dsimp only [C_c]; linarith only [le_abs_self (Real.log (1 / c)), abs_nonneg (Real.log (1 + 2 / c))]
      have h2' : 1 / c ≤ Real.exp L4_req := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / c)]
        exact Real.exp_le_exp.mpr (by linarith only [h1', hL4_Cc, show 0 ≤ C_c by dsimp only [C_c]; positivity])
      exact h2'.trans hL3_ge
    have hT_big : L_T T * L_3 T ≤ T := by
      have h2 := pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (L_T T / 3)] : L_T T / 3 ≤ Real.exp (L_T T / 3)) 3
      rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (L_T T / 3) = L_T T by norm_num; ring,
        show Real.exp (L_T T) = T from Real.exp_log hT_pos, div_pow, div_le_iff₀ (by positivity)] at h2
      have h1' : (L_T T) ^ 2 ≤ T := by
        have h3 : (L_T T) ^ 2 * 27 ≤ (L_T T) ^ 3 := by
          rw [show (L_T T) ^ 3 = (L_T T) ^ 2 * L_T T by ring]; exact mul_le_mul_of_nonneg_left (by linarith only [hLT_ge100]) (sq_nonneg _)
        nlinarith only [h2, h3]
      have hL3_LT : L_3 T ≤ L_T T := by
        have a := pow_le_pow_right₀ hL3_ge1 (by norm_num : 1 ≤ 6); rw [pow_one] at a
        have b := pow_le_pow_right₀ (by linarith only [hL2_ge100] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 31); rw [pow_one] at b
        linarith only [a, b, hL3_6, hL2_31]
      nlinarith only [h1', hL3_LT, hLT_pos]
    have h1 : 1 / T ≤ c / L_T T := by
      rw [div_le_div_iff₀ hT_pos hLT_pos]
      have hmul := mul_le_mul_of_nonneg_left hinv hc.le; rw [mul_one_div_cancel hc.ne'] at hmul
      calc 1 * L_T T ≤ (c * L_3 T) * L_T T := mul_le_mul_of_nonneg_right hmul hLT_pos.le
        _ = c * (L_T T * L_3 T) := by ring
        _ ≤ c * T := mul_le_mul_of_nonneg_left hT_big hc.le
    exact h1.trans hδ_lb
  -- Bounds on `V`, `X_max`, `X_tilt`
  have hV_10 : 10 ≤ V := by linarith only [hV_lo, hL2_ge100]
  have h2V_le_L2sq : 2 * V ≤ (L_2 T) ^ 2 := by
    have hV_le : V ≤ C0' * L_2 T * (L_3 T) ^ 2 := by
      have hL4_1 : 1 ≤ L_4 T := by linarith only [hL4_ge, hL4_100]
      have hsq : (L_3 T / L_4 T) ^ 2 ≤ (L_3 T) ^ 2 := pow_le_pow_left₀ (by positivity) (div_le_self hL3_pos.le hL4_1) 2
      exact hV_hi.trans (by unfold V0; exact mul_le_mul_of_nonneg_left hsq (by positivity))
    have h2 : 2 * C0' * (L_3 T) ^ 2 ≤ L_2 T := by
      have h3 : 2 * C0' ≤ L_3 T := by linarith only [hL3_big, hC0', hCU_pos, hCv_pos]
      have h4 : 2 * C0' * (L_3 T) ^ 2 ≤ (L_3 T) ^ 3 := by
        rw [show (L_3 T) ^ 3 = L_3 T * (L_3 T) ^ 2 by ring]; exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      exact h4.trans ((pow_le_pow_right₀ hL3_ge1 (by norm_num : 3 ≤ 6)).trans hL3_6)
    nlinarith only [hV_le, mul_le_mul_of_nonneg_left h2 hL2_pos.le]
  set X_max : ℝ := T / (L_T T) ^ 4
  set N : ℕ := ⌊2 * V⌋₊
  set X_tilt : ℝ := X_max / (x0 T) ^ N
  have hXmax_pos : 0 < X_max := div_pos hT_pos (pow_pos hLT_pos 4)
  have hXtilt_pos : 0 < X_tilt := div_pos hXmax_pos (pow_pos hx0_pos N)
  have hlogXmax : Real.log X_max = L_T T - 4 * L_2 T := by
    dsimp only [X_max]; rw [Real.log_div hT_pos.ne' (pow_pos hLT_pos 4).ne', Real.log_pow]
    change L_T T - ((4 : ℕ) : ℝ) * L_2 T = _; norm_num
  have hlogXtilt : Real.log X_tilt = L_T T - 4 * L_2 T - (N : ℝ) * (L_T T / (L_2 T) ^ 30) := by
    dsimp only [X_tilt]; rw [Real.log_div hXmax_pos.ne' (pow_pos hx0_pos N).ne', hlogXmax, Real.log_pow, hlogx0_eq]
  have hlogXtilt_lb : (1 - 1 / (L_2 T) ^ 20) * L_T T ≤ Real.log X_tilt := by
    have hN_le : (N : ℝ) ≤ (L_2 T) ^ 2 := (Nat.floor_le (by linarith only [hV_10])).trans h2V_le_L2sq
    have hterm1 : (N : ℝ) * (L_T T / (L_2 T) ^ 30) ≤ L_T T / (L_2 T) ^ 28 := by
      calc _ ≤ (L_2 T) ^ 2 * (L_T T / (L_2 T) ^ 30) := mul_le_mul_of_nonneg_right hN_le (by positivity)
        _ = L_T T / (L_2 T) ^ 28 := by field_simp [hL2_pos.ne']
    have hterm2 : 4 * L_2 T ≤ L_T T / (L_2 T) ^ 28 := by
      rw [le_div_iff₀ (pow_pos hL2_pos 28)]
      have h1 : 4 * (L_2 T) ^ 29 ≤ (L_2 T) ^ 31 := by
        rw [show (L_2 T) ^ 31 = (L_2 T) ^ 2 * (L_2 T) ^ 29 by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hL2_ge100]) (pow_nonneg hL2_pos.le 29)
      linarith only [h1, hL2_31, show 4 * L_2 T * (L_2 T) ^ 28 = 4 * (L_2 T) ^ 29 by ring]
    have hcomb : 2 * (L_T T / (L_2 T) ^ 28) ≤ L_T T / (L_2 T) ^ 20 := by
      rw [show 2 * (L_T T / (L_2 T) ^ 28) = (2 / (L_2 T) ^ 8) * (L_T T / (L_2 T) ^ 20) by field_simp [hL2_pos.ne']]
      have h8 : (2 : ℝ) / (L_2 T) ^ 8 ≤ 1 := (div_le_one (pow_pos hL2_pos 8)).mpr (by
        have := pow_le_pow_left₀ (by norm_num) hL2_ge100 8; norm_num at this; linarith only [this])
      nlinarith only [h8, show 0 ≤ L_T T / (L_2 T) ^ 20 by positivity]
    rw [hlogXtilt]; linarith only [hterm1, hterm2, hcomb, show (1 - 1 / (L_2 T) ^ 20) * L_T T = L_T T - L_T T / (L_2 T) ^ 20 by ring]
  have hlogXtilt_half : L_T T / 2 ≤ Real.log X_tilt := by
    have h20 : (1 : ℝ) / (L_2 T) ^ 20 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (pow_pos hL2_pos 20) (by norm_num)]
      have := pow_le_pow_left₀ (by norm_num) hL2_ge100 20; norm_num at this; linarith only [this]
    nlinarith only [hlogXtilt_lb, h20, hLT_pos]
  have hlogXtilt_le_LT : Real.log X_tilt ≤ L_T T := by
    rw [hlogXtilt]
    have hnn : 0 ≤ (N : ℝ) * (L_T T / (L_2 T) ^ 30) := by positivity
    linarith only [hnn, hL2_pos]
  have hXtilt_gt1 : 1 < X_tilt := by
    rw [← Real.exp_log hXtilt_pos, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith only [hlogXtilt_half, hLT_pos])
  have hXtilt_le_Xmax : X_tilt ≤ X_max := div_le_self hXmax_pos.le (one_le_pow₀ (by linarith only [hx0_ge2]))
  have hlen_tilt : ((⌊x0 T⌋₊ ^ N : ℕ) : ℝ) * X_tilt ≤ X_max := by
    have h1 : ((⌊x0 T⌋₊ ^ N : ℕ) : ℝ) ≤ (x0 T) ^ N := by push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hx0_pos.le) N
    calc _ ≤ (x0 T) ^ N * X_tilt := mul_le_mul_of_nonneg_right h1 hXtilt_pos.le
      _ = X_max := by dsimp only [X_tilt]; field_simp [(pow_pos hx0_pos N).ne']
  have hZx0_le : Z_lam (δ * Real.log (x0 T)) ≤ 32 * L_3 T := by
    have hlam_ge : c / (L_2 T) ^ 30 ≤ δ * Real.log (x0 T) := by
      rw [hlogx0_eq]
      have h1 := mul_le_mul_of_nonneg_right hδ_lb (show 0 ≤ L_T T / (L_2 T) ^ 30 by positivity)
      have h2 : c / L_T T * (L_T T / (L_2 T) ^ 30) = c / (L_2 T) ^ 30 := by field_simp [hLT_pos.ne', (pow_pos hL2_pos 30).ne']
      linarith only [h1, h2]
    have hZ := (Z_lam_anti (by positivity) hlam_ge).trans (Z_lam_le_log_one_add_inv (by positivity))
    rw [show 1 / (c / (L_2 T) ^ 30) = (1 / c) * (L_2 T) ^ 30 by field_simp [hc.ne', (pow_pos hL2_pos 30).ne']] at hZ
    have h1add : 1 + (1 / c) * (L_2 T) ^ 30 ≤ (1 + 1 / c) * (L_2 T) ^ 30 := by
      have : (1 : ℝ) ≤ (L_2 T) ^ 30 := one_le_pow₀ (by linarith only [hL2_ge100]); nlinarith only [this, show 0 ≤ 1 / c by positivity]
    have hlog_c : Real.log (1 + 1 / c) ≤ |Real.log (1 / c)| + 2 := by
      have hlog2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      by_cases hc1 : 1 / c ≤ 1
      · exact (Real.log_le_log (by positivity) (show 1 + 1 / c ≤ 2 by linarith only [hc1])).trans
          (by linarith only [hlog2, abs_nonneg (Real.log (1 / c))])
      · push Not at hc1
        calc Real.log (1 + 1 / c) ≤ Real.log (2 * (1 / c)) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 2 + Real.log (1 / c) := Real.log_mul (by norm_num) (by positivity)
          _ ≤ |Real.log (1 / c)| + 2 := by linarith only [hlog2, le_abs_self (Real.log (1 / c))]
    have hZ_bd : Z_lam (δ * Real.log (x0 T)) ≤ |Real.log (1 / c)| + 2 + 30 * L_3 T := by
      calc Z_lam (δ * Real.log (x0 T)) ≤ Real.log ((1 + 1 / c) * (L_2 T) ^ 30) := hZ.trans (Real.log_le_log (by positivity) h1add)
        _ = Real.log (1 + 1 / c) + 30 * L_3 T := by rw [Real.log_mul (by positivity) (pow_pos hL2_pos 30).ne', Real.log_pow]; norm_num; rfl
        _ ≤ |Real.log (1 / c)| + 2 + 30 * L_3 T := by linarith only [hlog_c]
    have hCc_L3 : |Real.log (1 / c)| + 2 ≤ 2 * L_3 T := by
      have h1 : C_c ≤ L4_req := by linarith only [hL4_Cc, show 0 ≤ C_c by dsimp only [C_c]; positivity]
      have h2 : L4_req ≤ L_3 T := (by linarith only [Real.add_one_le_exp L4_req] : L4_req ≤ Real.exp L4_req).trans hL3_ge
      dsimp only [C_c] at h1; linarith only [h1, h2, hL3_pos, abs_nonneg (Real.log (1 + 2 / c))]
    linarith only [hZ_bd, hCc_L3]
  have hlen_x0_20V : (x0 T) ^ (2 * ⌊10 * V⌋₊) ≤ X_max := by
    rw [← Real.exp_log (pow_pos hx0_pos _), ← Real.exp_log hXmax_pos]; apply Real.exp_le_exp.mpr
    rw [Real.log_pow, hlogx0_eq, hlogXmax]
    have hfl : ((2 * ⌊10 * V⌋₊ : ℕ) : ℝ) ≤ 10 * (L_2 T) ^ 2 := by
      have h1 : ((2 * ⌊10 * V⌋₊ : ℕ) : ℝ) ≤ 20 * V := by push_cast; linarith only [Nat.floor_le (show 0 ≤ 10 * V by linarith only [hV_10])]
      linarith only [h1, h2V_le_L2sq]
    have h1 := mul_le_mul_of_nonneg_right hfl (show 0 ≤ L_T T / (L_2 T) ^ 30 by positivity)
    have h2 : 10 * (L_2 T) ^ 2 * (L_T T / (L_2 T) ^ 30) ≤ L_T T / 2 := by
      rw [show 10 * (L_2 T) ^ 2 * (L_T T / (L_2 T) ^ 30) = (10 / (L_2 T) ^ 28) * L_T T by field_simp [hL2_pos.ne']]
      have h28 : (10 : ℝ) / (L_2 T) ^ 28 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (pow_pos hL2_pos 28) (by norm_num)]
        have := pow_le_pow_left₀ (by norm_num) hL2_ge100 28; norm_num at this; linarith only [this]
      nlinarith only [h28, hLT_pos]
    have h4L2 : 4 * L_2 T ≤ L_T T / 2 := by
      have h1' : 8 * L_2 T ≤ (L_2 T) ^ 31 := by
        rw [show (L_2 T) ^ 31 = (L_2 T) ^ 30 * L_2 T by ring]
        have := pow_le_pow_left₀ (by norm_num) hL2_ge100 30; norm_num at this; nlinarith only [this, hL2_pos]
      linarith only [h1', hL2_31]
    linarith only [h1, h2, h4L2]
  have hlen_x0_10V : (x0 T) ^ ⌊10 * V⌋₊ ≤ X_max :=
    (pow_le_pow_right₀ (by linarith only [hx0_ge2]) (by omega : ⌊10 * V⌋₊ ≤ 2 * ⌊10 * V⌋₊)).trans hlen_x0_20V
  have hvar : ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) ≤ L_delta δ + C_v * (1 + (L_3 T) ^ 2) := by
    linarith only [hvarP1 hTv_T hδ_lb hδ_ub, min_le_left (L_delta δ) (L_2 T)]
  -- Integer bin cover `u ∈ Icc (-⌈V/2⌉₊) (⌈V/2⌉₊)`
  set M : ℕ := ⌈V / 2⌉₊
  set bins : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hcover : {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ⊆
      ⋃ u ∈ bins, {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧
        (u : ℝ) - 1 ≤ S_1 T δ t ∧ S_1 T δ t ≤ (u : ℝ) ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} := by
    rintro t ⟨htI, hW, hP1⟩
    set u : ℤ := ⌈S_1 T δ t⌉
    have hS_abs : |S_1 T δ t| ≤ V / 2 := (Complex.abs_re_le_norm _).trans hP1
    have hu_mem : u ∈ bins := by
      simp only [bins, Finset.mem_Icc]
      have hM : V / 2 ≤ (M : ℝ) := Nat.le_ceil (V / 2)
      exact ⟨Int.le_ceil_iff.mpr (by push_cast; linarith only [(abs_le.mp hS_abs).1, hM]),
             Int.ceil_le.mpr (by push_cast; linarith only [(abs_le.mp hS_abs).2, hM])⟩
    exact Set.mem_iUnion₂.mpr ⟨u, hu_mem, ⟨htI, hW, by linarith only [Int.ceil_lt_add_one (S_1 T δ t)], Int.le_ceil _, hP1⟩⟩
  have hbin_bound : ∀ u ∈ bins,
      Real.exp V * P {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧
          (u : ℝ) - 1 ≤ S_1 T δ t ∧ S_1 T δ t ≤ (u : ℝ) ∧
          ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
        (3 * C_M + 8 * C_t) * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10 := fun u hu => by
    have hu_abs : |(u : ℝ)| ≤ V / 2 + 1 := by
      have hI := Finset.mem_Icc.mp hu
      have hM_lt : (M : ℝ) < V / 2 + 1 := Nat.ceil_lt_add_one (by linarith only [hV_10])
      have hlo : -((M : ℤ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hI.1
      have hhi : (u : ℝ) ≤ ((M : ℤ) : ℝ) := by exact_mod_cast hI.2
      rw [abs_le]; push_cast at hlo hhi; constructor <;> linarith only [hlo, hhi, hM_lt]
    set W : ℝ := V - (u : ℝ)
    have hW_lo_V : V / 2 - 1 ≤ W := by dsimp only [W]; linarith only [(abs_le.mp hu_abs).2]
    have hW_lo : 29 * L_2 T ≤ W := by linarith only [hW_lo_V, hV_lo, hL2_ge100]
    have hW_hi : W ≤ 2 * V := by dsimp only [W]; linarith only [(abs_le.mp hu_abs).1, hV_10]
    have hW_pos : 0 < W := by linarith only [hW_lo, hL2_ge100]
    have hW_le_L2sq : W ≤ (L_2 T) ^ 2 := hW_hi.trans h2V_le_L2sq
    set J : ℕ := ⌊Real.log W⌋₊
    have hlogW_ge : L_3 T ≤ Real.log W := Real.log_le_log hL2_pos (show L_2 T ≤ W by linarith only [hW_lo, hL2_pos])
    have hlogW_le : Real.log W ≤ 2 * L_3 T := by
      calc Real.log W ≤ Real.log ((L_2 T) ^ 2) := Real.log_le_log hW_pos hW_le_L2sq
        _ = 2 * L_3 T := by rw [Real.log_pow]; norm_num; rfl
    have hJ_le_logW : (J : ℝ) ≤ Real.log W := Nat.floor_le (by linarith only [hlogW_ge, hL3_pos])
    have hJ_gt : Real.log W - 1 < (J : ℝ) := by linarith only [Nat.lt_floor_add_one (Real.log W)]
    have hJ_le_2L3 : (J : ℝ) ≤ 2 * L_3 T := hJ_le_logW.trans hlogW_le
    have hJ_ge_half : L_3 T / 2 ≤ (J : ℝ) := by linarith only [hJ_gt, hlogW_ge, hL3_200]
    have hJ_ge10 : 10 ≤ J := Nat.le_floor (by norm_num; linarith only [hlogW_ge, hL3_200])
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    have hlogJ_ge : L4_req - 1 ≤ Real.log (J : ℝ) := by
      have h1 : Real.exp (L4_req - 1) ≤ (J : ℝ) := by
        rw [Real.exp_sub]
        have h2 : Real.exp L4_req / Real.exp 1 ≤ Real.exp L4_req / 2 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith only [Real.exp_one_gt_d9])
        linarith only [h2, hL3_ge, hJ_ge_half]
      rw [← Real.log_exp (L4_req - 1)]; exact Real.log_le_log (Real.exp_pos _) h1
    have hlogJ_ge1 : 1 ≤ Real.log (J : ℝ) := by linarith only [hlogJ_ge, hL4_100]
    have hx0_y1 : x0 T ≤ X_tilt ^ (1 / W) := by
      rw [← Real.exp_log hx0_pos, ← Real.exp_log (Real.rpow_pos_of_pos hXtilt_pos _)]; apply Real.exp_le_exp.mpr
      rw [hlogx0_eq, Real.log_rpow hXtilt_pos, one_div, ← div_eq_inv_mul, div_le_div_iff₀ (pow_pos hL2_pos 30) hW_pos]
      have h1 : L_T T * W ≤ L_T T * (L_2 T) ^ 2 := mul_le_mul_of_nonneg_left hW_le_L2sq hLT_pos.le
      have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 30 / 2 := by
        rw [le_div_iff₀ (by norm_num), show (L_2 T) ^ 30 = (L_2 T) ^ 28 * (L_2 T) ^ 2 by ring]
        have := pow_le_pow_left₀ (by norm_num) hL2_ge100 28; norm_num at this; nlinarith only [this, sq_nonneg (L_2 T)]
      nlinarith only [h1, h2, hlogXtilt_half, hLT_pos, pow_pos hL2_pos 30]
    have hx0_sq : x0 T ≤ Real.sqrt (X_tilt ^ ((J : ℝ) / W)) := by
      have hsq_eq : Real.sqrt (X_tilt ^ ((J : ℝ) / W)) = X_tilt ^ (((J : ℝ) / 2) / W) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXtilt_pos.le]; congr 1; ring
      rw [hsq_eq]
      exact hx0_y1.trans (Real.rpow_le_rpow_of_exponent_le hXtilt_gt1.le
        (div_le_div_of_nonneg_right (by linarith only [show (10 : ℝ) ≤ (J : ℝ) by exact_mod_cast hJ_ge10]) hW_pos.le))
    have hL3_le_L2 : L_3 T ≤ L_2 T := by
      have a := pow_le_pow_right₀ hL3_ge1 (by norm_num : 1 ≤ 6); rw [pow_one] at a; linarith only [a, hL3_6]
    have hx_le_T : X_tilt ^ ((J : ℝ) / W) ≤ T := by
      have hJW1 : (J : ℝ) / W ≤ 1 := (div_le_one hW_pos).mpr (by linarith only [hJ_le_2L3, hW_lo, hL3_le_L2])
      calc _ ≤ X_tilt ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hXtilt_gt1.le hJW1
        _ = X_tilt := Real.rpow_one X_tilt
        _ ≤ X_max := hXtilt_le_Xmax
        _ ≤ T := div_le_self hT_pos.le (one_le_pow₀ (by linarith only [hLT_ge100]))
    have hZx_sharp : Z_lam (δ * Real.log (X_tilt ^ ((J : ℝ) / W))) ≤ (J : ℝ) - (1 / 2 : ℝ) * Real.log (J : ℝ) := by
      have hlam_ge : (c / 2) * ((J : ℝ) / W) ≤ δ * Real.log (X_tilt ^ ((J : ℝ) / W)) := by
        rw [Real.log_rpow hXtilt_pos]
        have h1 := mul_le_mul hδ_lb (mul_le_mul_of_nonneg_left hlogXtilt_half (div_nonneg hJ_pos.le hW_pos.le)) (by positivity) (by positivity)
        have h2 : (c / L_T T) * ((J : ℝ) / W * (L_T T / 2)) = (c / 2) * ((J : ℝ) / W) := by field_simp [hLT_pos.ne', hW_pos.ne']
        linarith only [h1, h2]
      have hZ := (Z_lam_anti (by positivity) hlam_ge).trans (Z_lam_le_log_one_add_inv (by positivity))
      rw [show 1 / ((c / 2) * ((J : ℝ) / W)) = (2 / c) * (W / (J : ℝ)) by field_simp [hc.ne', hJ_pos.ne', hW_pos.ne']] at hZ
      have hWJ1 : 1 ≤ W / (J : ℝ) := (one_le_div hJ_pos).mpr (by linarith only [hJ_le_2L3, hW_lo, hL3_le_L2])
      have h1add : 1 + (2 / c) * (W / (J : ℝ)) ≤ (1 + 2 / c) * (W / (J : ℝ)) := by nlinarith only [hWJ1, show 0 ≤ 2 / c by positivity]
      have hlog_bd : Real.log ((1 + 2 / c) * (W / (J : ℝ))) = Real.log (1 + 2 / c) + Real.log W - Real.log (J : ℝ) := by
        rw [Real.log_mul (by positivity) (div_pos hW_pos hJ_pos).ne', Real.log_div hW_pos.ne' hJ_pos.ne']; ring
      have h1 := hZ.trans ((Real.log_le_log (by positivity) h1add).trans hlog_bd.le)
      have habs : Real.log (1 + 2 / c) ≤ C_c := by dsimp only [C_c]; linarith only [le_abs_self (Real.log (1 + 2 / c)), abs_nonneg (Real.log (1 / c))]
      linarith only [h1, hJ_gt, habs, hL4_Cc, hlogJ_ge]
    exact seam_c_case_b_single_bin_le hRH hCM hCt hCU_pos hCv_pos hT_ge12 hLT_pos hL2_pos hL3_pos hL3_200 hL2_ge100
      hL2_huge hL3_6 hL2_31 (by linarith only [hL3_big, hC0']) hL4_K hδ_pos hδ_ub hδ_t
      hδ_rpow_ge1 hV_lo hV_10 rfl hW_lo_V hW_lo hW_hi hW_le_L2sq hJ_le_logW hJ_ge10 hJ_le_2L3 hlogJ_ge hlogJ_ge1
      hXtilt_gt1 hXtilt_le_Xmax hlogXtilt_lb hlogXtilt_half hlogXtilt_le_LT hx0_e4 hx0_ge2 hlogx0_eq hlogx0_L2
      hx0_y1 hx0_sq hx_le_T hZx0_le hZx_sharp hlen_tilt hlen_x0_10V hlen_x0_20V hvar hWU
      hP_mono hP_union hP_empty hMarkov hMomP hMomSq hTilt
  -- Sum over `u ∈ bins` (`card ≤ (L_2 T)^2`)
  have hP_total := (hP_mono hcover).trans (finset_union_bound hP_mono hP_union hP_empty bins _)
  have hcard_le : (bins.card : ℝ) ≤ (L_2 T) ^ 2 := by
    have hc_eq : (bins.card : ℝ) = 2 * (M : ℝ) + 1 := by
      dsimp only [bins]; rw [Int.card_Icc]; have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
      rw [this]; push_cast; ring
    linarith only [hc_eq, Nat.ceil_lt_add_one (show 0 ≤ V / 2 by linarith only [hV_10]), h2V_le_L2sq, hV_10]
  calc Real.exp V * P {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧
          ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2}
      ≤ Real.exp V * ∑ u ∈ bins, P {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧
          (u : ℝ) - 1 ≤ S_1 T δ t ∧ S_1 T δ t ≤ (u : ℝ) ∧
          ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} :=
        mul_le_mul_of_nonneg_left hP_total (Real.exp_pos V).le
    _ = ∑ u ∈ bins, Real.exp V * P {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧
          (u : ℝ) - 1 ≤ S_1 T δ t ∧ S_1 T δ t ≤ (u : ℝ) ∧
          ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} := Finset.mul_sum _ _ _
    _ ≤ ∑ _u ∈ bins, (3 * C_M + 8 * C_t) * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10 := Finset.sum_le_sum hbin_bound
    _ = (bins.card : ℝ) * ((3 * C_M + 8 * C_t) * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L_2 T) ^ 2 * ((3 * C_M + 8 * C_t) * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (3 * C_M + 8 * C_t) * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 8 := by
        field_simp [hL2_pos.ne']

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `seam_c_case_b_engine` produces an explicit finite threshold `T_B`. -/
example : ∃ T_B : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_B := by
  obtain ⟨T_B, hTB, _⟩ := seam_c_case_b_engine (c := 1) (C0' := 10 ^ 7) (C_M := 2) (C_t := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨T_B, hTB⟩

end MicroWindow.SeamC
