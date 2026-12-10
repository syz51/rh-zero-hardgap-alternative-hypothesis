/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.SeamCCaseBRemainders
import MicroWindow.Core

/-!
# companion Seam (c) — Case B Holomorphic Tilted Block Bounds (`Q_0_mid_base` & `Q_r_base`)

100% pure-Mathlib tilted prime-block bounds for Proposition 4.1 (`companion` §4 Step 2):
- `seam_c_tilted_Q0_prob_le`: middle block `Q_0_mid_base` on `(x₀(T), X_tilt^{1/W}]`
  (`≤ 4 * C_t * exp(1 - u) * exp(σ_P² / 4) * e² * exp(-2 W)`).
- `seam_c_tilted_Qr_prob_le`: upper blocks `Q_r_base` on `(X_tilt^{r/W}, X_tilt^{(r+1)/W}]`
  (`1 ≤ r < J`, via `sigma_r_sq_le` and `F141MicroWindow.multiscale_h_min_and_rj_bound.2.2.2`,
  giving `≤ 4 * C_t * exp(1 - u) * exp(σ_P² / 4) * exp(-W - 2 W / J)`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open HardGapBarrier1.HarperComb

namespace MicroWindow.SeamC

noncomputable section

/-- Tilted block 1 (`Q_0_mid_base` on `x₀(T) < p ≤ X_tilt^{1/W}`): variance `≤ 550 L_3 T`, giving
`≤ 4 * C_t * exp(1 - u) * exp(σ_P² / 4) * e² * exp(-2 W)`. -/
lemma seam_c_tilted_Q0_prob_le {T δ C_t V u W X_tilt X_max : ℝ} {J : ℕ}
    {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    (hV : 1 ≤ V) (hCt : 1 ≤ C_t) (hW : 1 ≤ W) (hδ_pos : 0 < δ)
    (hX_gt1 : 1 < X_tilt) (hJ : 10 ≤ J) (hlogJ : 1 ≤ Real.log (J : ℝ))
    (hL3_ge1 : 1 ≤ L_3 T)
    (hx0_e4 : Real.exp 4 ≤ x0 T) (hlogx0 : 10 ≤ Real.log (x0 T))
    (hx0_y1 : x0 T ≤ X_tilt ^ (1 / W))
    (hlog_rat : Real.log (X_tilt ^ (1 / W)) / Real.log (x0 T) ≤ (L_2 T) ^ 30)
    (hZx : Z_lam (δ * Real.log (X_tilt ^ ((J : ℝ) / W))) ≤ (J : ℝ))
    (hlen : ((⌊x0 T⌋₊ ^ ⌊2 * V⌋₊ : ℕ) : ℝ) * X_tilt ≤ X_max)
    (hsmall : W * (550 * L_3 T) ≤ Real.exp (-2) * ((W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 4) ^ 2)
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hTilt : ∀ {Q : Finset ℕ} (_hQ : ∀ p ∈ Q, Nat.Prime p) (_hdisj : Disjoint (primeSet (x0 T)) Q)
      {B_Q q : ℕ} (_hBQ : 1 ≤ B_Q) (_hQB : ∀ p ∈ Q, p ≤ B_Q) (coeff : ℕ → ℂ)
      (_hlen : ((⌊x0 T⌋₊ ^ ⌊2 * V⌋₊ * B_Q ^ q : ℕ) : ℝ) ≤ X_max),
      E (fun t => ‖E1_hol ⌊2 * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
          ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_t * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) :
    P {t ∈ Set.Icc T (2 * T) | u - 1 ≤ S_1 T δ t ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
        (W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 4 <
          ‖Q_0_mid_base T X_tilt (X_tilt ^ ((J : ℝ) / W)) W δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
      4 * C_t * Real.exp (1 - u) *
        Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        Real.exp 2 * Real.exp (-2 * W) := by
  set x := X_tilt ^ ((J : ℝ) / W)
  set y1 := X_tilt ^ (1 / W)
  set w := W * Real.log (J : ℝ) / (8 * (J : ℝ))
  set Q := primeIoc (x0 T) y1
  set B_Q : ℕ := ⌊y1⌋₊
  set q0 : ℕ := ⌊W⌋₊
  have hX_pos : 0 < X_tilt := lt_trans zero_lt_one hX_gt1
  have hW_pos : 0 < W := by linarith only [hW]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos (by linarith only [hlogJ])) (by positivity)
  have hy1_ge1 : 1 ≤ y1 := Real.one_le_rpow hX_gt1.le (by positivity)
  have hBQ : 1 ≤ B_Q := Nat.le_floor (by norm_num; exact hy1_ge1)
  have hq0 : 1 ≤ q0 := Nat.le_floor (by norm_num; exact hW)
  have hdisj : Disjoint (primeSet (x0 T)) Q := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hQB : ∀ p ∈ Q, p ≤ B_Q := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have hlen_Q : ((⌊x0 T⌋₊ ^ ⌊2 * V⌋₊ * B_Q ^ q0 : ℕ) : ℝ) ≤ X_max := by
    have hB_le : (B_Q : ℝ) ≤ y1 := Nat.floor_le (by positivity)
    have hBq : ((B_Q ^ q0 : ℕ) : ℝ) ≤ X_tilt := by
      calc ((B_Q ^ q0 : ℕ) : ℝ) = (B_Q : ℝ) ^ q0 := by push_cast; rfl
        _ ≤ y1 ^ q0 := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le q0
        _ = X_tilt ^ ((q0 : ℝ) / W) := by dsimp only [y1]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; ring
        _ ≤ X_tilt ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le ((div_le_one hW_pos).mpr (Nat.floor_le hW_pos.le))
        _ = X_tilt := Real.rpow_one X_tilt
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hBq (Nat.cast_nonneg _)).trans hlen
  have hm := tilted_markov_prime_block_le (T := T) (δ := δ) (V := V) (u := u) (C_t := C_t) (lam := w / 4)
    (Q := Q) (q := q0) (coeff := c_prime x δ)
    hV hCt (by positivity) hq0 (primeIoc_prime (x0 T) y1) hP_mono hMarkov
    (hTilt (primeIoc_prime (x0 T) y1) hdisj hBQ hQB (c_prime x δ) hlen_Q)
  have hlogx_eq : Real.log x = ((J : ℝ) / W) * Real.log X_tilt := Real.log_rpow hX_pos _
  have hlogx_pos : 0 < Real.log x := by rw [hlogx_eq]; exact mul_pos (div_pos hJ_pos hW_pos) (Real.log_pos hX_gt1)
  have hsig : ∑ p ∈ Q, ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ 550 * L_3 T := by
    have hterm : ∀ p ∈ Q, ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ 16 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeIoc_prime (x0 T) y1 p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hpy1 : (p : ℝ) ≤ y1 := le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
      have hpx : (p : ℝ) ≤ x := hpy1.trans (Real.rpow_le_rpow_of_exponent_le hX_gt1.le
        (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ J)) hW_pos.le))
      have hu_le : Real.log (p : ℝ) / Real.log x ≤ 1 / (J : ℝ) := by
        rw [div_le_div_iff₀ hlogx_pos hJ_pos, hlogx_eq]
        have hlp := Real.log_le_log hp_pos hpy1; rw [Real.log_rpow hX_pos] at hlp
        have h1 := mul_le_mul_of_nonneg_right hlp hJ_pos.le
        linarith only [h1, show (1 / W * Real.log X_tilt) * (J : ℝ) = 1 * ((J : ℝ) / W * Real.log X_tilt) by ring]
      have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x := div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hlogx_pos.le
      have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)
      have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).2
      have hb4 : |b_delta p x δ| ≤ 4 := by
        have h10 : 10 * (Real.log (p : ℝ) / Real.log x) ≤ 1 := by
          have hJ10 : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
          have h1 : 10 * (1 / (J : ℝ)) ≤ 1 := by rw [show 10 * (1 / (J : ℝ)) = 10 / (J : ℝ) by ring, div_le_one hJ_pos]; exact hJ10
          linarith only [hu_le, h1]
        have h2 : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) ≤ 2 := by
          have ha : (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ 1 / (J : ℝ) := by nlinarith only [hu_le, hu_nn]
          have hb' := mul_le_mul ha hZx hZ_nn (by positivity)
          rw [show 1 / (J : ℝ) * (J : ℝ) = 1 by field_simp [hJ_pos.ne']] at hb'
          linarith only [hb', show 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) =
            2 * ((Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x)) by ring]
        linarith only [hb, h10, h2]
      have hnorm : ‖c_prime x δ p‖ ≤ 4 := by
        unfold c_prime
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
        have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith only [hδ_pos])
        exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans hb4
      calc ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ 4 ^ 2 / (p : ℝ) := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hp_pos.le
        _ = 16 * ((1 : ℝ) / (p : ℝ)) := by ring
    have hmert := sum_inv_prime_Ioc_le hx0_e4 hx0_y1
    have hlog_le : Real.log (Real.log y1 / Real.log (x0 T)) ≤ 30 * L_3 T := by
      have hpos : 0 < Real.log y1 / Real.log (x0 T) :=
        div_pos (lt_of_lt_of_le (by linarith only [hlogx0]) (Real.log_le_log (Real.exp_pos 4 |>.trans_le hx0_e4) hx0_y1)) (by linarith only [hlogx0])
      calc Real.log (Real.log y1 / Real.log (x0 T)) ≤ Real.log ((L_2 T) ^ 30) := Real.log_le_log hpos hlog_rat
        _ = 30 * L_3 T := by rw [Real.log_pow]; norm_num; rfl
    have h32 : 32 / Real.log (x0 T) ≤ 4 := by rw [div_le_iff₀ (by linarith only [hlogx0])]; linarith only [hlogx0]
    have hsum_le : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ≤ 30 * L_3 T + 4 := hmert.trans (by linarith only [hlog_le, h32])
    calc _ ≤ 16 * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ 16 * (30 * L_3 T + 4) := mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ ≤ 550 * L_3 T := by linarith only [hL3_ge1]
  have hbase : (q0 : ℝ) * (∑ p ∈ Q, ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2 ≤ Real.exp (-2) := by
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
    exact (mul_le_mul (Nat.floor_le hW_pos.le) hsig
      (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) hW_pos.le).trans hsmall
  have hpow_le : ((q0 : ℝ) * (∑ p ∈ Q, ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) / (w / 4) ^ 2) ^ q0 ≤ Real.exp 2 * Real.exp (-2 * W) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase q0
    rw [← Real.exp_nat_mul] at h1
    have hq_gt : W - 1 < (q0 : ℝ) := by linarith only [Nat.lt_floor_add_one W]
    exact h1.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hq_gt]))
  have hres := hm.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  unfold Q_0_mid_base
  linarith only [hres, show 4 * C_t * Real.exp (1 - u) *
      Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
      (Real.exp 2 * Real.exp (-2 * W)) =
    4 * C_t * Real.exp (1 - u) *
      Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
      Real.exp 2 * Real.exp (-2 * W) by ring]

/-- Tilted block 2 (`Q_r_base` for `1 ≤ r < J`): uses `sigma_r_sq_le` and
`F141MicroWindow.multiscale_h_min_and_rj_bound.2.2.2` to give
`≤ 4 * C_t * exp(1 - u) * exp(σ_P² / 4) * exp(-W - 2 W / J)`. -/
lemma seam_c_tilted_Qr_prob_le {T δ C_t V u W X_tilt X_max : ℝ} {J r : ℕ}
    {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    (hV : 1 ≤ V) (hCt : 1 ≤ C_t) (hW_pos : 0 < W) (hδ_pos : 0 < δ)
    (hX_gt1 : 1 < X_tilt) (hr1 : 1 ≤ r) (hrJ : r < J)
    (hJ_exp : Real.exp (J : ℝ) ≤ W)
    (hJ_sq : 2 * (J : ℝ) ^ 2 + 5 * (J : ℝ) ≤ W)
    (hlogJ_big : (4 * 10 ^ 6 : ℝ) * (8 : ℝ) ^ 8 * Real.exp 5 ≤ (Real.log (J : ℝ)) ^ 2)
    (hlogJ_pos : 0 < Real.log (J : ℝ))
    (h32W : 32 * W ≤ Real.log X_tilt)
    (hx0_e4 : Real.exp 4 ≤ x0 T) (hx0_y1 : x0 T ≤ X_tilt ^ (1 / W))
    (hZx : Z_lam (δ * Real.log (X_tilt ^ ((J : ℝ) / W))) ≤ 2 * (J : ℝ))
    (hlen : ((⌊x0 T⌋₊ ^ ⌊2 * V⌋₊ : ℕ) : ℝ) * X_tilt ≤ X_max)
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hTilt : ∀ {Q : Finset ℕ} (_hQ : ∀ p ∈ Q, Nat.Prime p) (_hdisj : Disjoint (primeSet (x0 T)) Q)
      {B_Q q : ℕ} (_hBQ : 1 ≤ B_Q) (_hQB : ∀ p ∈ Q, p ≤ B_Q) (coeff : ℕ → ℂ)
      (_hlen : ((⌊x0 T⌋₊ ^ ⌊2 * V⌋₊ * B_Q ^ q : ℕ) : ℝ) ≤ X_max),
      E (fun t => ‖E1_hol ⌊2 * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
          ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_t * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) :
    P {t ∈ Set.Icc T (2 * T) | u - 1 ≤ S_1 T δ t ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
        (W * Real.log (J : ℝ) / (8 * (J : ℝ))) / (8 * ((J - r : ℕ) : ℝ) ^ 2) <
          ‖Q_r_base X_tilt (X_tilt ^ ((J : ℝ) / W)) W δ r (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
      4 * C_t * Real.exp (1 - u) *
        Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        Real.exp (-W - 2 * W / (J : ℝ)) := by
  set x := X_tilt ^ ((J : ℝ) / W)
  set y := X_tilt ^ ((r : ℝ) / W)
  set z := X_tilt ^ (((r + 1 : ℕ) : ℝ) / W)
  set w := W * Real.log (J : ℝ) / (8 * (J : ℝ))
  set m : ℕ := J - r
  set Q := primeIoc y z
  set B_Q : ℕ := ⌊z⌋₊
  set q_r : ℕ := ⌊W / ((r + 1 : ℕ) : ℝ)⌋₊
  have hX_pos : 0 < X_tilt := lt_trans zero_lt_one hX_gt1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < J - r by omega)
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos hlogJ_pos) (by positivity)
  have hz_ge1 : 1 ≤ z := Real.one_le_rpow hX_gt1.le (by positivity)
  have hBQ : 1 ≤ B_Q := Nat.le_floor (by norm_num; exact hz_ge1)
  have hr1_le_J : ((r + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast hrJ
  have hqr_ge1 : 1 ≤ q_r := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ hr1_pos]
    nlinarith only [hr1_le_J, hJ_sq, hJ_pos, show (1 : ℝ) ≤ (J : ℝ) by exact_mod_cast (by omega : 1 ≤ J)])
  have hx0_y : x0 T ≤ y := hx0_y1.trans (Real.rpow_le_rpow_of_exponent_le hX_gt1.le
    (div_le_div_of_nonneg_right (by exact_mod_cast hr1) hW_pos.le))
  have hdisj : Disjoint (primeSet (x0 T)) Q := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    have hfl := Nat.floor_mono hx0_y; omega
  have hQB : ∀ p ∈ Q, p ≤ B_Q := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have hlen_Q : ((⌊x0 T⌋₊ ^ ⌊2 * V⌋₊ * B_Q ^ q_r : ℕ) : ℝ) ≤ X_max := by
    have hBq : ((B_Q ^ q_r : ℕ) : ℝ) ≤ X_tilt := by
      calc ((B_Q ^ q_r : ℕ) : ℝ) = (B_Q : ℝ) ^ q_r := by push_cast; rfl
        _ ≤ z ^ q_r := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) q_r
        _ = X_tilt ^ ((((r + 1 : ℕ) : ℝ) * (q_r : ℝ)) / W) := by
            dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; ring
        _ ≤ X_tilt ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by
            rw [div_le_one hW_pos]
            have h1 := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity) : (q_r : ℝ) ≤ W / ((r + 1 : ℕ) : ℝ)) hr1_pos.le
            rwa [mul_div_cancel₀ _ hr1_pos.ne'] at h1)
        _ = X_tilt := Real.rpow_one X_tilt
    rw [Nat.cast_mul]; exact (mul_le_mul_of_nonneg_left hBq (Nat.cast_nonneg _)).trans hlen
  have hm_markov := tilted_markov_prime_block_le (T := T) (δ := δ) (V := V) (u := u) (C_t := C_t)
    (lam := w / (8 * (m : ℝ) ^ 2)) (Q := Q) (q := q_r) (coeff := c_prime x δ)
    hV hCt (by positivity) hqr_ge1 (primeIoc_prime y z) hP_mono hMarkov
    (hTilt (primeIoc_prime y z) hdisj hBQ hQB (c_prime x δ) hlen_Q)
  have hsig_r : ∑ p ∈ Q, ‖c_prime x δ p‖ ^ 2 / (p : ℝ) ≤ 900 * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) := by
    have h1 := sigma_r_sq_le hX_gt1 hW_pos hδ_pos hr1 hrJ hZx (hx0_e4.trans hx0_y)
    have h32_le : 32 * W / ((r : ℝ) * Real.log X_tilt) ≤ 1 / (r : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hr_pos (Real.log_pos hX_gt1)) hr_pos]
      nlinarith only [h32W, hr_pos]
    have h2r : 2 / (r : ℝ) ≤ 4 / ((r + 1 : ℕ) : ℝ) := by
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      rw [div_le_div_iff₀ hr_pos hr1_pos]; push_cast; linarith only [hr_ge1]
    have hbr : 1 / (r : ℝ) + 32 * W / ((r : ℝ) * Real.log X_tilt) ≤ 4 / ((r + 1 : ℕ) : ℝ) := by
      linarith only [h32_le, h2r, show (1 : ℝ) / (r : ℝ) + 1 / (r : ℝ) = 2 / (r : ℝ) by ring]
    exact h1.trans (by
      have h2 := mul_le_mul_of_nonneg_left hbr (sq_nonneg (15 * (m : ℝ)))
      linarith only [h2, show (15 * (m : ℝ)) ^ 2 * (4 / ((r + 1 : ℕ) : ℝ)) = 900 * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) by ring])
  have hbase : (q_r : ℝ) * (∑ p ∈ Q, ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) / (w / (8 * (m : ℝ) ^ 2)) ^ 2 ≤
      Real.exp (-(((r + 1 : ℕ) : ℝ) + 4)) := by
    have hJ_rj : (J : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast (F141MicroWindow.multiscale_h_min_and_rj_bound.2.2.2 r J hr1 hrJ).2
    have hJ_div : (J : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := (div_le_iff₀ hr1_pos).mpr (by linarith only [hJ_rj])
    have hm8 : (m : ℝ) ^ 8 ≤ (8 : ℝ) ^ 8 * Real.exp (m : ℝ) := by
      have h1 : (m : ℝ) / 8 ≤ Real.exp ((m : ℝ) / 8) := by linarith only [Real.add_one_le_exp ((m : ℝ) / 8)]
      have h2 := pow_le_pow_left₀ (by positivity) h1 8
      rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_nat_mul,
        show ((8 : ℕ) : ℝ) * ((m : ℝ) / 8) = (m : ℝ) by norm_num; ring] at h2
      linarith only [h2]
    have hqr_le : (q_r : ℝ) ≤ W / ((r + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
    have hsig_nn : 0 ≤ ∑ p ∈ Q, ‖c_prime x δ p‖ ^ 2 / (p : ℝ) := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hratio : (q_r : ℝ) * (∑ p ∈ Q, ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) / (w / (8 * (m : ℝ) ^ 2)) ^ 2 ≤
        (4 * 10 ^ 6 : ℝ) * (m : ℝ) ^ 8 / (W * (Real.log (J : ℝ)) ^ 2) := by
      have hnum : (q_r : ℝ) * (∑ p ∈ Q, ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) ≤
          900 * W * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 := mul_le_mul hqr_le hsig_r hsig_nn (by positivity)
        linarith only [h1, show (W / ((r + 1 : ℕ) : ℝ)) * (900 * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ)) =
          900 * W * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) ^ 2 by ring]
      have h1 := div_le_div_of_nonneg_right hnum (sq_nonneg (w / (8 * (m : ℝ) ^ 2)))
      have halg : (900 * W * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) ^ 2) / (w / (8 * (m : ℝ) ^ 2)) ^ 2 =
          3686400 * ((J : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 * (m : ℝ) ^ 6 / (W * (Real.log (J : ℝ)) ^ 2) := by
        dsimp only [w]; field_simp [hW_pos.ne', hlogJ_pos.ne', hJ_pos.ne', hr1_pos.ne', hm_pos.ne']; ring
      rw [halg] at h1
      have hJsq : ((J : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hJ_div 2
      have h2 : 3686400 * ((J : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 * (m : ℝ) ^ 6 ≤ (4 * 10 ^ 6 : ℝ) * (m : ℝ) ^ 8 := by
        have h3 := mul_le_mul_of_nonneg_left hJsq (by norm_num : (0 : ℝ) ≤ 3686400)
        have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hm_pos.le 6)
        nlinarith only [h4, pow_nonneg hm_pos.le 8, show (m : ℝ) ^ 2 * (m : ℝ) ^ 6 = (m : ℝ) ^ 8 by ring]
      exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
    refine hratio.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hrm : ((r + 1 : ℕ) : ℝ) + 4 + (m : ℝ) = (J : ℝ) + 5 := by
      have : r + m = J := Nat.add_sub_of_le hrJ.le
      have hcast : (r : ℝ) + (m : ℝ) = (J : ℝ) := by exact_mod_cast this
      push_cast; linarith only [hcast]
    have hmul_exp : (4 * 10 ^ 6 : ℝ) * (m : ℝ) ^ 8 ≤
        (4 * 10 ^ 6 : ℝ) * (8 : ℝ) ^ 8 * Real.exp (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm8 (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 6); linarith only [this]
    have hrhs_eq : Real.exp (-(((r + 1 : ℕ) : ℝ) + 4)) * (W * (Real.log (J : ℝ)) ^ 2) =
        (W / Real.exp (J : ℝ)) * (Real.log (J : ℝ)) ^ 2 * Real.exp (-5) * Real.exp (m : ℝ) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      have he : Real.exp (-(J : ℝ)) * Real.exp (-5) * Real.exp (m : ℝ) = Real.exp (-(((r + 1 : ℕ) : ℝ) + 4)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith only [hrm]
      linear_combination -(W * (Real.log (J : ℝ)) ^ 2) * he
    rw [hrhs_eq]
    have hW_rat : 1 ≤ W / Real.exp (J : ℝ) := (one_le_div (Real.exp_pos _)).mpr hJ_exp
    have hlog_step : (4 * 10 ^ 6 : ℝ) * (8 : ℝ) ^ 8 ≤ (Real.log (J : ℝ)) ^ 2 * Real.exp (-5) := by
      have h1 := mul_le_mul_of_nonneg_right hlogJ_big (Real.exp_pos (-5)).le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
      linarith only [h1]
    have hstep1 : (4 * 10 ^ 6 : ℝ) * (8 : ℝ) ^ 8 ≤ (W / Real.exp (J : ℝ)) * (Real.log (J : ℝ)) ^ 2 * Real.exp (-5) := by
      nlinarith only [hW_rat, hlog_step, show (0 : ℝ) ≤ (Real.log (J : ℝ)) ^ 2 * Real.exp (-5) by positivity]
    have hstep2 := mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos (m : ℝ)).le
    linarith only [hmul_exp, hstep2]
  have hpow_le : ((q_r : ℝ) * (∑ p ∈ Q, ‖c_prime x δ p‖ ^ 2 / (p : ℝ)) / (w / (8 * (m : ℝ) ^ 2)) ^ 2) ^ q_r ≤
      Real.exp (-W - 2 * W / (J : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase q_r
    rw [← Real.exp_nat_mul] at h1
    have hqr_gt : W / ((r + 1 : ℕ) : ℝ) - 1 < (q_r : ℝ) := by linarith only [Nat.lt_floor_add_one (W / ((r + 1 : ℕ) : ℝ))]
    have hexp : (q_r : ℝ) * -(((r + 1 : ℕ) : ℝ) + 4) ≤ -W - 2 * W / (J : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hqr_gt.le (show 0 ≤ ((r + 1 : ℕ) : ℝ) + 4 by positivity)
      have h3 : (((r + 1 : ℕ) : ℝ) + 4) * (W / ((r + 1 : ℕ) : ℝ) - 1) =
          W + 4 * W / ((r + 1 : ℕ) : ℝ) - (((r + 1 : ℕ) : ℝ) + 4) := by field_simp [hr1_pos.ne']
      have h4 : 4 * W / (J : ℝ) ≤ 4 * W / ((r + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hr1_pos hr1_le_J
      have h5 : ((r + 1 : ℕ) : ℝ) + 4 ≤ 2 * W / (J : ℝ) := by
        rw [le_div_iff₀ hJ_pos]
        have h6 : (((r + 1 : ℕ) : ℝ) + 4) * (J : ℝ) ≤ ((J : ℝ) + 4) * (J : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hr1_le_J]) hJ_pos.le
        nlinarith only [h6, hJ_sq, hJ_pos]
      have hneg : (q_r : ℝ) * -(((r + 1 : ℕ) : ℝ) + 4) = -((((r + 1 : ℕ) : ℝ) + 4) * (q_r : ℝ)) := by ring
      linarith only [h2, h3, h4, h5, hneg, show 4 * W / (J : ℝ) - 2 * W / (J : ℝ) = 2 * W / (J : ℝ) by ring]
    exact h1.trans (Real.exp_le_exp.mpr hexp)
  have hres := hm_markov.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  unfold Q_r_base; exact hres

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `multiscale_h_min_and_rj_bound` at `r = 2, J = 5` gives `5 ≤ 3 * 3`. -/
example : (2 + 1) * (5 - 2) = 5 + 2 * (5 - 1 - 2) ∧ 5 ≤ (2 + 1) * (5 - 2) :=
  F141MicroWindow.multiscale_h_min_and_rj_bound.2.2.2 2 5 (by norm_num) (by norm_num)

end MicroWindow.SeamC
