/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.SeamCCaseBTiltedBlocks
import MicroWindow.SeamC.BFHLemma21Uniform

/-!
# companion Seam (c) — Case B Tower Bounds, Main-Term Gap & Pointwise Bin Decomposition

100% pure-Mathlib setup helpers for `seam_c_case_b_engine`:
- `tower_bounds_of_L3`: iterated-log tower inequalities (`10^26 ≤ L_2`, `L_3^6 ≤ L_2`, `L_2^31 ≤ L_T`, `L_2 ≤ log x₀`).
- `seam_c_case_b_bin_pointwise`: single-bin main-term gap (`W_delta_le_prime_sq_uniform` +
  `P_x_sub_P_1_eq_base` + `Q_sq_x_eq_add`) decomposing each Case B `u`-bin into the 5 block events
  (`Delta_P`, `P_2_x0`, `Q_sq_gt_x0`, `Q_0_mid_base`, `⋃_{1 ≤ r < J} Q_r_base`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter

namespace MicroWindow.SeamC

noncomputable section

/-- Tower helper: for `200 ≤ L_3 T`, `10^26 ≤ L_2 T`, `(L_3 T)^6 ≤ L_2 T`, `(L_2 T)^31 ≤ L_T T`,
and `L_2 T ≤ Real.log (x0 T)`. -/
lemma tower_bounds_of_L3 {T : ℝ} (hT_pos : 0 < T) (hLT_pos : 0 < L_T T)
    (hL2_pos : 0 < L_2 T) (hL3_200 : 200 ≤ L_3 T) :
    (10 ^ 26 : ℝ) ≤ L_2 T ∧ (L_3 T) ^ 6 ≤ L_2 T ∧ (L_2 T) ^ 31 ≤ L_T T ∧ L_2 T ≤ Real.log (x0 T) := by
  have hL3_pos : 0 < L_3 T := by linarith only [hL3_200]
  have hL2_huge : (10 ^ 26 : ℝ) ≤ L_2 T := by
    have he20 : (1000 : ℝ) ≤ Real.exp 20 := by
      have hs4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hs4; norm_num at hs4; linarith only [hs4]
    have he200 : (10 ^ 26 : ℝ) ≤ Real.exp 200 := by
      have h1 := pow_le_pow_left₀ (by norm_num) he20 10
      rw [← Real.exp_nat_mul] at h1; norm_num at h1; linarith only [h1]
    exact he200.trans ((Real.exp_le_exp.mpr hL3_200).trans (show Real.exp (L_3 T) ≤ L_2 T from (Real.exp_log hL2_pos).le))
  have hL3_6 : (L_3 T) ^ 6 ≤ L_2 T := by
    have h12 := pow_le_pow_left₀ (by positivity)
      (by linarith only [Real.add_one_le_exp (L_3 T / 12)] : L_3 T / 12 ≤ Real.exp (L_3 T / 12)) 12
    rw [← Real.exp_nat_mul, show ((12 : ℕ) : ℝ) * (L_3 T / 12) = L_3 T by norm_num; ring,
      show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos, div_pow, div_le_iff₀ (by positivity)] at h12
    have h200_6 : (12 : ℝ) ^ 12 ≤ (L_3 T) ^ 6 := by
      have := pow_le_pow_left₀ (by norm_num) hL3_200 6; norm_num at this; linarith only [this]
    have hmul : (L_3 T) ^ 6 * (12 : ℝ) ^ 12 ≤ (L_3 T) ^ 12 := by
      rw [show (L_3 T) ^ 12 = (L_3 T) ^ 6 * (L_3 T) ^ 6 by ring]
      exact mul_le_mul_of_nonneg_left h200_6 (pow_nonneg hL3_pos.le 6)
    nlinarith only [hmul, h12, show (0 : ℝ) < (12 : ℝ) ^ 12 by positivity]
  have hL2_31 : (L_2 T) ^ 31 ≤ L_T T := by
    have h33 := pow_le_pow_left₀ (by positivity)
      (by linarith only [Real.add_one_le_exp (L_2 T / 33)] : L_2 T / 33 ≤ Real.exp (L_2 T / 33)) 33
    rw [← Real.exp_nat_mul, show ((33 : ℕ) : ℝ) * (L_2 T / 33) = L_2 T by norm_num; ring,
      show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos, div_pow, div_le_iff₀ (by positivity)] at h33
    have h33_le : (33 : ℝ) ^ 33 ≤ (L_2 T) ^ 2 := by
      have h1 : (33 : ℝ) ^ 33 ≤ (10 ^ 26 : ℝ) ^ 2 := by norm_num
      have h2 := pow_le_pow_left₀ (by positivity) hL2_huge 2
      linarith only [h1, h2]
    have hmul : (L_2 T) ^ 31 * (33 : ℝ) ^ 33 ≤ (L_2 T) ^ 33 := by
      rw [show (L_2 T) ^ 33 = (L_2 T) ^ 31 * (L_2 T) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left h33_le (pow_nonneg hL2_pos.le 31)
    nlinarith only [hmul, h33, show (0 : ℝ) < (33 : ℝ) ^ 33 by positivity]
  have hlogx0 : L_2 T ≤ Real.log (x0 T) := by
    have hbeta0 : beta0 T = ((L_2 T) ^ 30)⁻¹ := by
      unfold beta0; rw [show (-30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast]
    unfold x0; rw [Real.log_rpow hT_pos, hbeta0, ← div_eq_inv_mul]
    change L_2 T ≤ L_T T / (L_2 T) ^ 30
    rw [le_div_iff₀ (pow_pos hL2_pos 30)]
    linarith only [hL2_31, show L_2 T * (L_2 T) ^ 30 = (L_2 T) ^ 31 by ring]
  exact ⟨hL2_huge, hL3_6, hL2_31, hlogx0⟩

/-- Single-bin pointwise decomposition for Case B: under RH, on a bin `S₁ ∈ [u - 1, u]`, `‖P₁‖ ≤ V/2`,
`W_δ > V`, at least one of the 5 block events (`Delta_P`, `P_2_x0`, `Q_sq_gt_x0`, `Q_0_mid_base`,
or `Q_r_base` for some `1 ≤ r < J`) occurs. -/
lemma seam_c_case_b_bin_pointwise {T δ V u W X_tilt C_U : ℝ} {J : ℕ}
    (hRH : RiemannHypothesis)
    (hT_ge12 : 12 ≤ T) (hLT_pos : 0 < L_T T) (hL2_pos : 0 < L_2 T) (hL3_pos : 0 < L_3 T)
    (hL3_200 : 200 ≤ L_3 T) (hL2_ge100 : 100 ≤ L_2 T) (hL3_6 : (L_3 T) ^ 6 ≤ L_2 T)
    (hCU_L3 : C_U + 2 ≤ 2 * L_3 T) (hδ_pos : 0 < δ) (hδ_ub : δ ≤ 1 / 2) (hδ_t : 1 / T ≤ δ)
    (hW_eq : W = V - u) (hW_lo : 29 * L_2 T ≤ W) (hW_le_L2sq : W ≤ (L_2 T) ^ 2)
    (hJ_ge10 : 10 ≤ J) (hJ_le_2L3 : (J : ℝ) ≤ 2 * L_3 T) (hlogJ_ge1 : 1 ≤ Real.log (J : ℝ))
    (hXtilt_gt1 : 1 < X_tilt) (hlogXtilt_lb : (1 - 1 / (L_2 T) ^ 20) * L_T T ≤ Real.log X_tilt)
    (hlogXtilt_half : L_T T / 2 ≤ Real.log X_tilt)
    (hx0_ge2 : 2 ≤ x0 T) (hx0_y1 : x0 T ≤ X_tilt ^ (1 / W))
    (hx0_sq : x0 T ≤ Real.sqrt (X_tilt ^ ((J : ℝ) / W)))
    (hx_le_T : X_tilt ^ ((J : ℝ) / W) ≤ T)
    (hZx_sharp : Z_lam (δ * Real.log (X_tilt ^ ((J : ℝ) / W))) ≤ (J : ℝ) - (1 / 2 : ℝ) * Real.log (J : ℝ))
    (hWU : ∀ {t x' δ' : ℝ}, RiemannHypothesis → 12 ≤ t → 2 ≤ x' → x' ≤ t → 1 / t ≤ δ' → δ' ≤ 3 / 2 →
      W_delta δ' t ≤ (P_x x' δ' (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        Q_sq_x x' δ' (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
        (Real.log (t / (2 * Real.pi)) / Real.log x' + 6) * Z_lam (δ' * Real.log x') + C_U) :
    {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧ u - 1 ≤ S_1 T δ t ∧ S_1 T δ t ≤ u ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ⊆
      {t ∈ Set.Icc T (2 * T) | (W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 8 <
          ‖Delta_P T (X_tilt ^ ((J : ℝ) / W)) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ∪
      {t ∈ Set.Icc T (2 * T) | (W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 8 <
          ‖P_2_x0 T (X_tilt ^ ((J : ℝ) / W)) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ∪
      {t ∈ Set.Icc T (2 * T) | (W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 8 <
          ‖Q_sq_gt_x0 T (X_tilt ^ ((J : ℝ) / W)) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ∪
      {t ∈ Set.Icc T (2 * T) | u - 1 ≤ S_1 T δ t ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
        (W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 4 <
          ‖Q_0_mid_base T X_tilt (X_tilt ^ ((J : ℝ) / W)) W δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ∪
      (⋃ r ∈ Finset.Ico 1 J, {t ∈ Set.Icc T (2 * T) | u - 1 ≤ S_1 T δ t ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
        (W * Real.log (J : ℝ) / (8 * (J : ℝ))) / (8 * ((J - r : ℕ) : ℝ) ^ 2) <
          ‖Q_r_base X_tilt (X_tilt ^ ((J : ℝ) / W)) W δ r (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}) := by
  set x : ℝ := X_tilt ^ ((J : ℝ) / W)
  set w : ℝ := W * Real.log (J : ℝ) / (8 * (J : ℝ))
  have hT_pos : 0 < T := by linarith only [hT_ge12]
  have hXtilt_pos : 0 < X_tilt := lt_trans zero_lt_one hXtilt_gt1
  have hW_pos : 0 < W := by linarith only [hW_lo, hL2_pos]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hlogJ_pos : 0 < Real.log (J : ℝ) := by linarith only [hlogJ_ge1]
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos hlogJ_pos) (by positivity)
  have hlogx_eq : Real.log x = ((J : ℝ) / W) * Real.log X_tilt := Real.log_rpow hXtilt_pos _
  have hlogx_pos : 0 < Real.log x := by rw [hlogx_eq]; exact mul_pos (div_pos hJ_pos hW_pos) (by linarith only [hlogXtilt_half, hLT_pos])
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)
  have hZx_le_J : Z_lam (δ * Real.log x) ≤ (J : ℝ) := by linarith only [hZx_sharp, hlogJ_pos]
  have hx0_x : x0 T ≤ x := hx0_y1.trans (Real.rpow_le_rpow_of_exponent_le hXtilt_gt1.le
    (div_le_div_of_nonneg_right (by linarith only [show (10 : ℝ) ≤ (J : ℝ) by exact_mod_cast hJ_ge10]) hW_pos.le))
  -- Main-term gap: `(L_T T / log x + 6) * Z_lam (δ log x) + C_U ≤ W - 1 - w`
  have hmain_gap : (L_T T / Real.log x + 6) * Z_lam (δ * Real.log x) + C_U ≤ W - 1 - w := by
    have hLT_div_Xtilt : L_T T / Real.log X_tilt ≤ 1 + 2 / (L_2 T) ^ 20 := by
      rw [div_le_iff₀ (by linarith only [hlogXtilt_half, hLT_pos])]
      have h1 : (1 + 2 / (L_2 T) ^ 20) * (1 - 1 / (L_2 T) ^ 20) = 1 + 1 / (L_2 T) ^ 20 - 2 / (L_2 T) ^ 40 := by
        field_simp [hL2_pos.ne']; ring
      have h2 : 2 / (L_2 T) ^ 40 ≤ 1 / (L_2 T) ^ 20 := by
        rw [div_le_div_iff₀ (pow_pos hL2_pos 40) (pow_pos hL2_pos 20), show (L_2 T) ^ 40 = (L_2 T) ^ 20 * (L_2 T) ^ 20 by ring]
        have := pow_le_pow_left₀ (by norm_num) hL2_ge100 20; norm_num at this; nlinarith only [this, pow_pos hL2_pos 20]
      have h3 := mul_le_mul_of_nonneg_left hlogXtilt_lb (show 0 ≤ 1 + 2 / (L_2 T) ^ 20 by positivity)
      nlinarith only [h1, h2, h3, hLT_pos]
    have hterm1 : (L_T T / Real.log x) * Z_lam (δ * Real.log x) ≤ W - 4 * w + 1 := by
      have heq : L_T T / Real.log x = (W / (J : ℝ)) * (L_T T / Real.log X_tilt) := by
        rw [hlogx_eq]; field_simp [hJ_pos.ne', hW_pos.ne', (by linarith only [hlogXtilt_half, hLT_pos] : Real.log X_tilt ≠ 0)]
      rw [heq]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hLT_div_Xtilt (div_nonneg hW_pos.le hJ_pos.le)) hZx_sharp hZ_nn (by positivity)
      have hsub : (W / (J : ℝ)) * (1 + 2 / (L_2 T) ^ 20) * ((J : ℝ) - (1 / 2 : ℝ) * Real.log (J : ℝ)) =
          W - 4 * w + (2 * W / (L_2 T) ^ 20) - (W * Real.log (J : ℝ) / ((J : ℝ) * (L_2 T) ^ 20)) := by
        dsimp only [w]; field_simp [hJ_pos.ne', (pow_pos hL2_pos 20).ne']; ring
      have hnn : 0 ≤ W * Real.log (J : ℝ) / ((J : ℝ) * (L_2 T) ^ 20) := by positivity
      have h2W : 2 * W / (L_2 T) ^ 20 ≤ 1 := by
        rw [div_le_one (pow_pos hL2_pos 20)]
        have := pow_le_pow_left₀ (by norm_num) hL2_ge100 18; norm_num at this
        rw [show (L_2 T) ^ 20 = (L_2 T) ^ 18 * (L_2 T) ^ 2 by ring]
        nlinarith only [this, hW_le_L2sq, hW_pos]
      linarith only [h1, hsub, hnn, h2W]
    have hterm2 : 6 * Z_lam (δ * Real.log x) + C_U + 2 ≤ 3 * w := by
      have hw_lb : L_2 T / L_3 T ≤ w := by
        dsimp only [w]
        rw [div_le_div_iff₀ hL3_pos (by positivity)]
        have h1 : L_2 T * (8 * (J : ℝ)) ≤ L_2 T * (16 * L_3 T) :=
          mul_le_mul_of_nonneg_left (by linarith only [hJ_le_2L3]) hL2_pos.le
        have h2 : 29 * L_2 T * 1 ≤ W * Real.log (J : ℝ) := mul_le_mul hW_lo hlogJ_ge1 zero_le_one hW_pos.le
        have h3 := mul_le_mul_of_nonneg_right h2 hL3_pos.le
        linarith only [h1, h3, show 29 * L_2 T * 1 * L_3 T = 29 * (L_2 T * L_3 T) by ring,
          show L_2 T * (16 * L_3 T) = 16 * (L_2 T * L_3 T) by ring, mul_pos hL2_pos hL3_pos]
      have h1 : 12 * L_3 T + C_U + 2 ≤ 3 * (L_2 T / L_3 T) := by
        rw [show 3 * (L_2 T / L_3 T) = 3 * L_2 T / L_3 T by ring, le_div_iff₀ hL3_pos]
        have h2 : (12 * L_3 T + C_U + 2) * L_3 T ≤ 14 * (L_3 T) ^ 2 := by nlinarith only [hCU_L3, hL3_pos]
        have h3 : 14 * (L_3 T) ^ 2 ≤ 3 * (L_3 T) ^ 6 := by
          have := pow_le_pow_left₀ (by norm_num) hL3_200 4; norm_num at this
          rw [show (L_3 T) ^ 6 = (L_3 T) ^ 4 * (L_3 T) ^ 2 by ring]; nlinarith only [this, sq_nonneg (L_3 T)]
        linarith only [h2, h3, hL3_6]
      linarith only [h1, hw_lb, hZx_le_J, hJ_le_2L3]
    linarith only [hterm1, hterm2, show (L_T T / Real.log x + 6) * Z_lam (δ * Real.log x) =
      (L_T T / Real.log x) * Z_lam (δ * Real.log x) + 6 * Z_lam (δ * Real.log x) by ring]
  -- Pointwise inclusion
  rintro t ⟨htI, hWt, hu_lo, hu_hi, hP1⟩
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
  obtain ⟨⟨⟨⟨hD, hP2⟩, hQsq⟩, hQ0⟩, hQr⟩ := hnot
  have hD' := hD htI; have hP2' := hP2 htI; have hQsq' := hQsq htI
  have hQ0' := hQ0 htI hu_lo hP1
  have hQr' : ∀ r ∈ Finset.Ico 1 J, ‖Q_r_base X_tilt x W δ r (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      w / (8 * ((J - r : ℕ) : ℝ) ^ 2) := fun r hr => hQr r hr htI hu_lo hP1
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have ht_ge12 : 12 ≤ t := hT_ge12.trans htI.1
  have hδ_t' : 1 / t ≤ δ := (one_div_le_one_div_of_le hT_pos htI.1).trans hδ_t
  have hW_bd := hWU hRH ht_ge12 (hx0_ge2.trans hx0_x) (hx_le_T.trans htI.1) hδ_t' (by linarith only [hδ_ub])
  have hlogt_le : Real.log (t / (2 * Real.pi)) ≤ L_T T := by
    have h1 : t / (2 * Real.pi) ≤ T := by
      have hpi : 2 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
      rw [div_le_iff₀ (by positivity)]; nlinarith only [htI.2, hpi, hT_pos]
    exact Real.log_le_log (div_pos (by linarith only [ht_ge12]) (by positivity)) h1
  have hpart := P_x_sub_P_1_eq_base (T := T) (X_tilt := X_tilt) (W := W) (δ := δ) (J := J)
    hXtilt_gt1 hW_pos (by omega) hx0_ge2 hx0_y1 s
  have hqsq := Q_sq_x_eq_add (T := T) (x := x) (δ := δ) hx0_ge2 hx0_sq s
  have hdiff_re : (P_x x δ s + Q_sq_x x δ s).re - S_1 T δ t ≤
      ‖Delta_P T x δ s‖ + ‖P_2_x0 T x δ s‖ + ‖Q_sq_gt_x0 T x δ s‖ +
        ‖Q_0_mid_base T X_tilt x W δ s‖ + ∑ r ∈ Finset.Ico 1 J, ‖Q_r_base X_tilt x W δ r s‖ := by
    have h1 : (P_x x δ s + Q_sq_x x δ s).re - S_1 T δ t =
        (Delta_P T x δ s + Q_0_mid_base T X_tilt x W δ s +
          (∑ r ∈ Finset.Ico 1 J, Q_r_base X_tilt x W δ r s) + P_2_x0 T x δ s + Q_sq_gt_x0 T x δ s).re := by
      unfold S_1
      have h2 : P_x x δ s + Q_sq_x x δ s - P_1 T δ s =
          Delta_P T x δ s + Q_0_mid_base T X_tilt x W δ s +
            (∑ r ∈ Finset.Ico 1 J, Q_r_base X_tilt x W δ r s) + P_2_x0 T x δ s + Q_sq_gt_x0 T x δ s := by
        linear_combination hpart + hqsq
      rw [← Complex.sub_re, h2]
    rw [h1]
    calc _ ≤ ‖Delta_P T x δ s + Q_0_mid_base T X_tilt x W δ s +
          (∑ r ∈ Finset.Ico 1 J, Q_r_base X_tilt x W δ r s) + P_2_x0 T x δ s + Q_sq_gt_x0 T x δ s‖ :=
          (Complex.abs_re_le_norm _).trans' (le_abs_self _)
      _ ≤ ‖Delta_P T x δ s‖ + ‖Q_0_mid_base T X_tilt x W δ s‖ +
          ‖∑ r ∈ Finset.Ico 1 J, Q_r_base X_tilt x W δ r s‖ + ‖P_2_x0 T x δ s‖ + ‖Q_sq_gt_x0 T x δ s‖ := by
          linarith only [norm_add_le (Delta_P T x δ s + Q_0_mid_base T X_tilt x W δ s +
              (∑ r ∈ Finset.Ico 1 J, Q_r_base X_tilt x W δ r s) + P_2_x0 T x δ s) (Q_sq_gt_x0 T x δ s),
            norm_add_le (Delta_P T x δ s + Q_0_mid_base T X_tilt x W δ s +
              ∑ r ∈ Finset.Ico 1 J, Q_r_base X_tilt x W δ r s) (P_2_x0 T x δ s),
            norm_add_le (Delta_P T x δ s + Q_0_mid_base T X_tilt x W δ s) (∑ r ∈ Finset.Ico 1 J, Q_r_base X_tilt x W δ r s),
            norm_add_le (Delta_P T x δ s) (Q_0_mid_base T X_tilt x W δ s)]
      _ ≤ _ := by linarith only [norm_sum_le (Finset.Ico 1 J) (fun r => Q_r_base X_tilt x W δ r s)]
  have hsum_Qr : ∑ r ∈ Finset.Ico 1 J, ‖Q_r_base X_tilt x W δ r s‖ ≤ w / 4 := by
    calc _ ≤ ∑ r ∈ Finset.Ico 1 J, w / (8 * ((J - r : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum hQr'
      _ = (w / 8) * ∑ r ∈ Finset.Ico 1 J, (1 : ℝ) / ((J - r : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ (w / 8) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_two J) (by positivity)
      _ = w / 4 := by ring
  have hmain_t : (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) + C_U ≤ W - 1 - w := by
    have h1 : Real.log (t / (2 * Real.pi)) / Real.log x + 6 ≤ L_T T / Real.log x + 6 := by
      linarith only [div_le_div_of_nonneg_right hlogt_le hlogx_pos.le]
    have h2 := mul_le_mul_of_nonneg_right h1 hZ_nn
    linarith only [h2, hmain_gap]
  have hW_lt : W < W_delta δ t - S_1 T δ t := by linarith only [hW_eq, hWt, hu_hi]
  linarith only [hW_lt, hW_bd, hdiff_re, hmain_t, hD', hP2', hQsq', hQ0', hsum_Qr, hw_pos]

/-- Single-bin probability bound (factored cleanly to keep heartbeats low):
for fixed `u` with `W = V - u ∈ [29 L_2, (L_2)^2]`, multiplies the 5-block union bound by `exp V`
and applies `bfh_lemma23_variance_P1` + exact `u`-cancellation (`range2_fubini_and_endpoint_algebra.2.2`). -/
lemma seam_c_case_b_single_bin_le
    {T δ V u W X_tilt X_max C_M C_t C_U C_v L4_req : ℝ} {J : ℕ}
    {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    (hRH : RiemannHypothesis)
    (hCM : 1 ≤ C_M) (hCt : 1 ≤ C_t) (hCU_pos : 0 < C_U) (hCv_pos : 0 < C_v)
    (hT_ge12 : 12 ≤ T) (hLT_pos : 0 < L_T T) (hL2_pos : 0 < L_2 T) (hL3_pos : 0 < L_3 T)
    (hL3_200 : 200 ≤ L_3 T) (hL2_ge100 : 100 ≤ L_2 T) (hL2_huge : (10 ^ 26 : ℝ) ≤ L_2 T)
    (hL3_6 : (L_3 T) ^ 6 ≤ L_2 T) (hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hL3_big : C_U + C_v + 10 ^ 12 ≤ L_3 T) (hL4_K : (4 * 10 ^ 6 : ℝ) * (8 : ℝ) ^ 8 * Real.exp 5 + 10 ≤ L4_req)
    (hc_pos : 0 < δ) (hδ_ub : δ ≤ 1 / 2) (hδ_t : 1 / T ≤ δ) (hδ_rpow_ge1 : 1 ≤ δ ^ (-(1 / 4 : ℝ)))
    (hV_lo : 60 * L_2 T ≤ V) (hV_10 : 10 ≤ V)
    (hW_eq : W = V - u) (hW_lo_V : V / 2 - 1 ≤ W) (hW_lo : 29 * L_2 T ≤ W)
    (hW_hi : W ≤ 2 * V) (hW_le_L2sq : W ≤ (L_2 T) ^ 2)
    (hJ_le_logW : (J : ℝ) ≤ Real.log W) (hJ_ge10 : 10 ≤ J) (hJ_le_2L3 : (J : ℝ) ≤ 2 * L_3 T)
    (hlogJ_ge : L4_req - 1 ≤ Real.log (J : ℝ)) (hlogJ_ge1 : 1 ≤ Real.log (J : ℝ))
    (hXtilt_gt1 : 1 < X_tilt) (hXtilt_le_Xmax : X_tilt ≤ X_max)
    (hlogXtilt_lb : (1 - 1 / (L_2 T) ^ 20) * L_T T ≤ Real.log X_tilt)
    (hlogXtilt_half : L_T T / 2 ≤ Real.log X_tilt) (hlogXtilt_le_LT : Real.log X_tilt ≤ L_T T)
    (hx0_e4 : Real.exp 4 ≤ x0 T) (hx0_ge2 : 2 ≤ x0 T)
    (hlogx0_eq : Real.log (x0 T) = L_T T / (L_2 T) ^ 30) (hlogx0_L2 : L_2 T ≤ Real.log (x0 T))
    (hx0_y1 : x0 T ≤ X_tilt ^ (1 / W)) (hx0_sq : x0 T ≤ Real.sqrt (X_tilt ^ ((J : ℝ) / W)))
    (hx_le_T : X_tilt ^ ((J : ℝ) / W) ≤ T)
    (hZx0_le : Z_lam (δ * Real.log (x0 T)) ≤ 32 * L_3 T)
    (hZx_sharp : Z_lam (δ * Real.log (X_tilt ^ ((J : ℝ) / W))) ≤ (J : ℝ) - (1 / 2 : ℝ) * Real.log (J : ℝ))
    (hlen_tilt : ((⌊x0 T⌋₊ ^ ⌊2 * V⌋₊ : ℕ) : ℝ) * X_tilt ≤ X_max)
    (hlen_x0_10V : (x0 T) ^ ⌊10 * V⌋₊ ≤ X_max) (hlen_x0_20V : (x0 T) ^ (2 * ⌊10 * V⌋₊) ≤ X_max)
    (hvar : ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) ≤ L_delta δ + C_v * (1 + (L_3 T) ^ 2))
    (hWU : ∀ {t x' δ' : ℝ}, RiemannHypothesis → 12 ≤ t → 2 ≤ x' → x' ≤ t → 1 / t ≤ δ' → δ' ≤ 3 / 2 →
      W_delta δ' t ≤ (P_x x' δ' (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        Q_sq_x x' δ' (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
        (Real.log (t / (2 * Real.pi)) / Real.log x' + 6) * Z_lam (δ' * Real.log x') + C_U)
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B)
    (hP_union : ∀ A B : Set ℝ, P (A ∪ B) ≤ P A + P B) (hP_empty : P ∅ = 0)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hMomP : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
      (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ q : ℕ) : ℝ) ≤ X_max →
      E (fun t => ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q)
    (hMomSq : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
      (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ (2 * q) : ℕ) : ℝ) ≤ X_max →
      E (fun t => ‖∑ p ∈ S, coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)
    (hTilt : ∀ {Q : Finset ℕ}, (∀ p ∈ Q, Nat.Prime p) → Disjoint (primeSet (x0 T)) Q →
      ∀ {B_Q q : ℕ}, 1 ≤ B_Q → (∀ p ∈ Q, p ≤ B_Q) → ∀ coeff : ℕ → ℂ,
      ((⌊x0 T⌋₊ ^ ⌊2 * V⌋₊ * B_Q ^ q : ℕ) : ℝ) ≤ X_max →
      E (fun t => ‖E1_hol ⌊2 * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
          ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_t * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) :
    Real.exp V * P {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧ u - 1 ≤ S_1 T δ t ∧ S_1 T δ t ≤ u ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
      (3 * C_M + 8 * C_t) * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10 := by
  set x : ℝ := X_tilt ^ ((J : ℝ) / W)
  set w : ℝ := W * Real.log (J : ℝ) / (8 * (J : ℝ))
  have hXtilt_pos : 0 < X_tilt := lt_trans zero_lt_one hXtilt_gt1
  have hx0_pos : 0 < x0 T := by linarith only [hx0_ge2]
  have hW_pos : 0 < W := by linarith only [hW_lo, hL2_pos]
  have hW_ge1 : 1 ≤ W := by linarith only [hW_lo, hL2_ge100]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hL3_ge1 : 1 ≤ L_3 T := by linarith only [hL3_200]
  have hlogJ_pos : 0 < Real.log (J : ℝ) := by linarith only [hlogJ_ge1]
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos hlogJ_pos) (by positivity)
  have hlogx0_10 : 10 ≤ Real.log (x0 T) := by linarith only [hlogx0_L2, hL2_ge100]
  have hZx_le_J : Z_lam (δ * Real.log x) ≤ (J : ℝ) := by linarith only [hZx_sharp, hlogJ_pos]
  have hx0_x : x0 T ≤ x := hx0_y1.trans (Real.rpow_le_rpow_of_exponent_le hXtilt_gt1.le
    (div_le_div_of_nonneg_right (by linarith only [show (10 : ℝ) ≤ (J : ℝ) by exact_mod_cast hJ_ge10]) hW_pos.le))
  have hL3_le_L2 : L_3 T ≤ L_2 T := by
    have h1 := pow_le_pow_right₀ hL3_ge1 (by norm_num : 1 ≤ 6); rw [pow_one] at h1; linarith only [h1, hL3_6]
  have hbin_sub := seam_c_case_b_bin_pointwise (T := T) (δ := δ) (V := V) (u := u) (W := W)
    (X_tilt := X_tilt) (C_U := C_U) (J := J) hRH hT_ge12 hLT_pos hL2_pos hL3_pos hL3_200 hL2_ge100
    hL3_6 (by linarith only [hL3_big, hCv_pos, hL3_pos]) hc_pos hδ_ub hδ_t hW_eq hW_lo hW_le_L2sq hJ_ge10 hJ_le_2L3
    hlogJ_ge1 hXtilt_gt1 hlogXtilt_lb hlogXtilt_half hx0_ge2 hx0_y1 hx0_sq hx_le_T hZx_sharp hWU
  -- Smallness bounds for the 5 blocks
  have hsm_base : 10 * V * (30000 * (L_3 T) ^ 2) ≤ Real.exp (-2) * (w / 8) ^ 2 := by
    have hw8 : W / (128 * L_3 T) ≤ w / 8 := by
      dsimp only [w]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : W * (8 * (J : ℝ) * 8) ≤ W * (128 * L_3 T) := mul_le_mul_of_nonneg_left (by linarith only [hJ_le_2L3]) hW_pos.le
      have h2 : W * 1 ≤ W * Real.log (J : ℝ) := mul_le_mul_of_nonneg_left hlogJ_ge1 hW_pos.le
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 128 * L_3 T)
      linarith only [h1, h3, show W * 1 * (128 * L_3 T) = W * (128 * L_3 T) by ring]
    have hsq : (W / (128 * L_3 T)) ^ 2 ≤ (w / 8) ^ 2 := pow_le_pow_left₀ (by positivity) hw8 2
    have he2 : Real.exp 2 ≤ 10 := by
      have h := Real.exp_one_lt_d9
      have hsq' : (Real.exp 1) ^ 2 ≤ 10 := by nlinarith only [h, Real.exp_pos 1]
      rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at hsq'
    have h1 : 10 * V * (30000 * (L_3 T) ^ 2) * Real.exp 2 ≤ (W / (128 * L_3 T)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hW_half : V / 3 ≤ W := by linarith only [hW_lo_V, hV_10]
      have hWsq : (V / 3) * (29 * L_2 T) ≤ W ^ 2 := by
        rw [sq]; exact mul_le_mul hW_half hW_lo (by positivity) hW_pos.le
      have hL2_L3 : 3 * 10 ^ 6 * 128 ^ 2 * (L_3 T) ^ 4 ≤ 9 * L_2 T := by
        have h1' : (3 * 10 ^ 6 * 128 ^ 2 : ℝ) ≤ (L_3 T) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num) (show (10 ^ 12 : ℝ) ≤ L_3 T by linarith only [hL3_big, hCU_pos, hCv_pos]) 2
          norm_num at this; linarith only [this]
        have h2' : (L_3 T) ^ 2 * (L_3 T) ^ 4 = (L_3 T) ^ 6 := by ring
        nlinarith only [h1', h2', hL3_6, pow_nonneg hL3_pos.le 4]
      have h4 : 10 * V * (30000 * (L_3 T) ^ 2) * 10 * (128 * L_3 T) ^ 2 ≤ (V / 3) * (29 * L_2 T) := by
        have h5 : 10 * V * (30000 * (L_3 T) ^ 2) * 10 * (128 * L_3 T) ^ 2 =
            V * (3 * 10 ^ 6 * 128 ^ 2 * (L_3 T) ^ 4) := by ring
        rw [h5]; nlinarith only [hL2_L3, hV_10, hL2_pos]
      have h6 : 10 * V * (30000 * (L_3 T) ^ 2) * Real.exp 2 * (128 * L_3 T) ^ 2 ≤
          10 * V * (30000 * (L_3 T) ^ 2) * 10 * (128 * L_3 T) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he2 (by positivity)) (sq_nonneg _)
      linarith only [h6, h4, hWsq]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2)).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    nlinarith only [h2, hsq, Real.exp_pos (-2)]
  have hD_bd := seam_c_delta_P_prob_le (T := T) (δ := δ) (C_M := C_M) (V := V) (W := W) (X_tilt := X_tilt) (X_max := X_max) (J := J)
    hCM hV_10 hW_pos hc_pos (by omega) hJ_le_2L3 hL3_ge1 hlogJ_ge1 hx0_ge2 hlogx0_10 hx0_x hZx0_le hZx_le_J
    hlen_x0_10V hsm_base hP_mono hP_empty hMarkov hMomP
  have hP2_bd := seam_c_P2_x0_prob_le (T := T) (δ := δ) (C_M := C_M) (V := V) (W := W) (X_tilt := X_tilt) (X_max := X_max) (J := J)
    hCM hV_10 hW_pos hc_pos (by omega) hJ_le_2L3 hL3_ge1 hlogJ_ge1 hx0_ge2 hx0_sq hZx_le_J
    hlen_x0_20V (by nlinarith only [hsm_base, hV_10, sq_nonneg (L_3 T)]) hP_mono hP_empty hMarkov hMomSq
  have hsm_Qsq : (W / (2 * (J : ℝ))) * (450 * (J : ℝ) ^ 2 / x0 T) ≤ Real.exp (-10 * (J : ℝ)) * (w / 8) ^ 2 := by
    rw [show (W / (2 * (J : ℝ))) * (450 * (J : ℝ) ^ 2 / x0 T) = 225 * W * (J : ℝ) / x0 T by field_simp [hJ_pos.ne', hx0_pos.ne']; ring]
    have hw8_lb : 1 ≤ w / 8 := by
      dsimp only [w]; rw [div_div, one_le_div (by positivity)]
      have h1 : 8 * (J : ℝ) * 8 ≤ 128 * L_3 T := by linarith only [hJ_le_2L3]
      have h2 : 128 * L_3 T ≤ 29 * L_2 T := by
        have := pow_le_pow_left₀ (by norm_num) hL3_200 5; norm_num at this
        have h3 : (L_3 T) ^ 5 * L_3 T = (L_3 T) ^ 6 := by ring
        nlinarith only [this, h3, hL3_pos, hL3_6]
      have h3 : W * 1 ≤ W * Real.log (J : ℝ) := mul_le_mul_of_nonneg_left hlogJ_ge1 hW_pos.le
      linarith only [h1, h2, hW_lo, h3]
    have hx0_exp : Real.exp (10 * (J : ℝ)) * (225 * W * (J : ℝ)) / (w / 8) ^ 2 ≤ x0 T := by
      have hnum_le : Real.exp (10 * (J : ℝ)) * (225 * W * (J : ℝ)) ≤ x0 T := by
        rw [← Real.exp_log hx0_pos]
        have h225 : 225 * W * (J : ℝ) ≤ Real.exp (L_2 T / 2) := by
          have h1 : 225 * W * (J : ℝ) ≤ (L_2 T) ^ 3 := by
            have hJ_L2 : 225 * (J : ℝ) ≤ L_2 T := by
              have := pow_le_pow_left₀ (by norm_num) hL3_200 5; norm_num at this
              have h3 : (L_3 T) ^ 5 * L_3 T = (L_3 T) ^ 6 := by ring
              nlinarith only [this, h3, hL3_pos, hJ_le_2L3, hL3_6]
            nlinarith only [hW_le_L2sq, hJ_L2, hW_pos, hL2_pos]
          have h2 := pow_le_pow_left₀ (by positivity)
            (by linarith only [Real.add_one_le_exp (L_2 T / 8)] : L_2 T / 8 ≤ Real.exp (L_2 T / 8)) 4
          rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (L_2 T / 8) = L_2 T / 2 by norm_num; ring,
            div_pow, div_le_iff₀ (by positivity)] at h2
          have h3 : (L_2 T) ^ 3 * (8 : ℝ) ^ 4 ≤ (L_2 T) ^ 4 := by
            rw [show (L_2 T) ^ 4 = (L_2 T) ^ 3 * L_2 T by ring]
            exact mul_le_mul_of_nonneg_left (by linarith only [hL2_huge]) (pow_nonneg hL2_pos.le 3)
          nlinarith only [h1, h2, h3, show (0 : ℝ) < (8 : ℝ) ^ 4 by positivity]
        have h10J : 10 * (J : ℝ) + L_2 T / 2 ≤ Real.log (x0 T) := by
          have h1 : 20 * (2 * L_3 T) ≤ (L_3 T) ^ 6 := by
            have := pow_le_pow_left₀ (by norm_num) hL3_200 5; norm_num at this
            rw [show (L_3 T) ^ 6 = (L_3 T) ^ 5 * L_3 T by ring]; nlinarith only [this, hL3_pos]
          linarith only [h1, hJ_le_2L3, hL3_6, hlogx0_L2]
        calc Real.exp (10 * (J : ℝ)) * (225 * W * (J : ℝ))
            ≤ Real.exp (10 * (J : ℝ)) * Real.exp (L_2 T / 2) := mul_le_mul_of_nonneg_left h225 (Real.exp_pos _).le
          _ = Real.exp (10 * (J : ℝ) + L_2 T / 2) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (Real.log (x0 T)) := Real.exp_le_exp.mpr h10J
      exact (div_le_self (by positivity) (one_le_pow₀ hw8_lb)).trans hnum_le
    rw [div_le_iff₀ hx0_pos]
    have h1 := mul_le_mul_of_nonneg_right hx0_exp (show 0 ≤ Real.exp (-10 * (J : ℝ)) * (w / 8) ^ 2 by positivity)
    have h2 : Real.exp (10 * (J : ℝ)) * (225 * W * (J : ℝ)) / (w / 8) ^ 2 * (Real.exp (-10 * (J : ℝ)) * (w / 8) ^ 2) =
        225 * W * (J : ℝ) := by
      rw [show Real.exp (10 * (J : ℝ)) * (225 * W * (J : ℝ)) / (w / 8) ^ 2 * (Real.exp (-10 * (J : ℝ)) * (w / 8) ^ 2) =
        (Real.exp (10 * (J : ℝ)) * Real.exp (-10 * (J : ℝ))) * (225 * W * (J : ℝ)) * ((w / 8) ^ 2 / (w / 8) ^ 2) by ring,
        ← Real.exp_add, show 10 * (J : ℝ) + -10 * (J : ℝ) = 0 by ring, Real.exp_zero, div_self (sq_pos_of_pos (by positivity)).ne']
      ring
    linarith only [h1, h2]
  have hQsq_bd := seam_c_Qsq_gt_x0_prob_le (T := T) (δ := δ) (C_M := C_M) (W := W) (X_tilt := X_tilt) (X_max := X_max) (J := J)
    hCM hW_pos hc_pos hXtilt_gt1 hXtilt_le_Xmax (by omega) hlogJ_ge1 (by linarith only [hJ_le_2L3, hW_lo, hL3_le_L2])
    hx0_ge2 hZx_le_J hsm_Qsq hP_mono hP_empty hMarkov hMomSq
  have hlog_rat : Real.log (X_tilt ^ (1 / W)) / Real.log (x0 T) ≤ (L_2 T) ^ 30 := by
    rw [Real.log_rpow hXtilt_pos, hlogx0_eq, div_le_iff₀ (by positivity)]
    have h1 : 1 / W * Real.log X_tilt ≤ 1 * L_T T :=
      mul_le_mul ((div_le_one hW_pos).mpr hW_ge1) hlogXtilt_le_LT (by linarith only [hlogXtilt_half, hLT_pos]) zero_le_one
    have h2 : (L_2 T) ^ 30 * (L_T T / (L_2 T) ^ 30) = L_T T := by field_simp [(pow_pos hL2_pos 30).ne']
    linarith only [h1, h2]
  have hsm_Q0 : W * (550 * L_3 T) ≤ Real.exp (-2) * (w / 4) ^ 2 := by
    have h1 : W * (550 * L_3 T) ≤ 10 * V * (30000 * (L_3 T) ^ 2) :=
      mul_le_mul (by linarith only [hW_hi, hV_10]) (by nlinarith only [hL3_ge1]) (by positivity) (by linarith only [hV_10])
    have h2 : (w / 8) ^ 2 ≤ (w / 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hw_pos]) 2
    exact h1.trans (hsm_base.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-2)).le))
  have hQ0_bd := seam_c_tilted_Q0_prob_le (T := T) (δ := δ) (C_t := C_t) (V := V) (u := u) (W := W)
    (X_tilt := X_tilt) (X_max := X_max) (J := J)
    (by linarith only [hV_10]) hCt hW_ge1 hc_pos hXtilt_gt1 hJ_ge10 hlogJ_ge1 hL3_ge1
    hx0_e4 hlogx0_10 hx0_y1 hlog_rat hZx_le_J hlen_tilt hsm_Q0 hP_mono hMarkov hTilt
  have hJ_exp : Real.exp (J : ℝ) ≤ W := (Real.exp_le_exp.mpr hJ_le_logW).trans (Real.exp_log hW_pos).le
  have hJ_sq : 2 * (J : ℝ) ^ 2 + 5 * (J : ℝ) ≤ W := by
    have h1 : 2 * (2 * L_3 T) ^ 2 + 5 * (2 * L_3 T) ≤ 29 * (L_3 T) ^ 6 := by
      have hlin : L_3 T ≤ (L_3 T) ^ 2 := by nlinarith only [hL3_ge1]
      have h4 := pow_le_pow_left₀ (by norm_num) hL3_200 4; norm_num at h4
      rw [show (L_3 T) ^ 6 = (L_3 T) ^ 4 * (L_3 T) ^ 2 by ring]
      nlinarith only [h4, hlin, sq_nonneg (L_3 T)]
    nlinarith only [h1, hJ_le_2L3, hJ_pos, hL3_6, hW_lo]
  have hlogJ_big : (4 * 10 ^ 6 : ℝ) * (8 : ℝ) ^ 8 * Real.exp 5 ≤ (Real.log (J : ℝ)) ^ 2 := by
    have h1 : (4 * 10 ^ 6 : ℝ) * (8 : ℝ) ^ 8 * Real.exp 5 ≤ Real.log (J : ℝ) := by linarith only [hL4_K, hlogJ_ge]
    nlinarith only [h1, hlogJ_ge1]
  have h32W : 32 * W ≤ Real.log X_tilt := by
    have h1 : 64 * (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := by
      rw [show (L_2 T) ^ 31 = (L_2 T) ^ 29 * (L_2 T) ^ 2 by ring]
      have := pow_le_pow_left₀ (by norm_num) hL2_ge100 29; norm_num at this; nlinarith only [this, sq_nonneg (L_2 T)]
    linarith only [h1, hW_le_L2sq, hL2_31, hlogXtilt_half]
  have hQr_sum : P (⋃ r ∈ Finset.Ico 1 J, {t ∈ Set.Icc T (2 * T) | u - 1 ≤ S_1 T δ t ∧
      ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
      w / (8 * ((J - r : ℕ) : ℝ) ^ 2) < ‖Q_r_base X_tilt x W δ r (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}) ≤
      4 * C_t * Real.exp (1 - u) *
        Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        ((J : ℝ) * Real.exp (-W - 2 * W / (J : ℝ))) := by
    refine (finset_union_bound hP_mono hP_union hP_empty (Finset.Ico 1 J) _).trans ?_
    have hterm : ∀ r ∈ Finset.Ico 1 J,
        P {t ∈ Set.Icc T (2 * T) | u - 1 ≤ S_1 T δ t ∧
          ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
          w / (8 * ((J - r : ℕ) : ℝ) ^ 2) < ‖Q_r_base X_tilt x W δ r (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
        4 * C_t * Real.exp (1 - u) *
          Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          Real.exp (-W - 2 * W / (J : ℝ)) := fun r hr =>
      seam_c_tilted_Qr_prob_le (T := T) (δ := δ) (C_t := C_t) (V := V) (u := u) (W := W)
        (X_tilt := X_tilt) (X_max := X_max) (J := J) (r := r)
        (by linarith only [hV_10]) hCt hW_pos hc_pos hXtilt_gt1 (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2
        hJ_exp hJ_sq hlogJ_big hlogJ_pos h32W hx0_e4 hx0_y1 (by linarith only [hZx_le_J, hJ_pos])
        hlen_tilt hP_mono hMarkov hTilt
    calc _ ≤ ∑ _r ∈ Finset.Ico 1 J, 4 * C_t * Real.exp (1 - u) *
            Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
            Real.exp (-W - 2 * W / (J : ℝ)) := Finset.sum_le_sum hterm
      _ = ((Finset.Ico 1 J).card : ℝ) * (4 * C_t * Real.exp (1 - u) *
            Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
            Real.exp (-W - 2 * W / (J : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (J : ℝ) * (4 * C_t * Real.exp (1 - u) *
            Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
            Real.exp (-W - 2 * W / (J : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le J 1
      _ = _ := by ring
  have hP_bin : P {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧ u - 1 ≤ S_1 T δ t ∧ S_1 T δ t ≤ u ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
      (C_M * Real.exp 2 * Real.exp (-20 * V) + C_M * Real.exp 2 * Real.exp (-20 * V) +
        C_M * Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W)) +
      4 * C_t * Real.exp (1 - u) *
        Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        (Real.exp 2 * Real.exp (-2 * W) + (J : ℝ) * Real.exp (-W - 2 * W / (J : ℝ))) := by
    have h5 : ∀ A1 A2 A3 A4 A5 : Set ℝ, P (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5) ≤ P A1 + P A2 + P A3 + P A4 + P A5 :=
      fun A1 A2 A3 A4 A5 => by
        linarith only [hP_union (A1 ∪ A2 ∪ A3 ∪ A4) A5, hP_union (A1 ∪ A2 ∪ A3) A4, hP_union (A1 ∪ A2) A3, hP_union A1 A2]
    have hu := (hP_mono hbin_sub).trans (h5 _ _ _ _ _)
    linarith only [hu, hD_bd, hP2_bd, hQsq_bd, hQ0_bd, hQr_sum]
  -- Multiply by `exp V`: remainders + exact `u`-cancellation via `range2_fubini_and_endpoint_algebra.2.2`
  have hL2_10_exp : (L_2 T) ^ 10 ≤ Real.exp (10 * L_2 T) := by
    have h' := pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (L_2 T)] : L_2 T ≤ Real.exp (L_2 T)) 10
    rwa [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * L_2 T = 10 * L_2 T by norm_num] at h'
  have hrem_exp : Real.exp V * (C_M * Real.exp 2 * Real.exp (-20 * V) + C_M * Real.exp 2 * Real.exp (-20 * V) +
        C_M * Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W)) ≤
      3 * C_M * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10 := by
    have h1 : Real.exp V * Real.exp (-20 * V) ≤ 1 / (L_2 T) ^ 10 := by
      rw [← Real.exp_add, show V + -20 * V = -(19 * V) by ring, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (pow_pos hL2_pos 10) (hL2_10_exp.trans (Real.exp_le_exp.mpr (by linarith only [hV_lo, hL2_pos])))
    have h2 : Real.exp V * (Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W)) ≤ Real.exp 2 / (L_2 T) ^ 10 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have hexp : V + (10 * (J : ℝ) + -5 * W) ≤ -(10 * L_2 T) := by
        have h10J : 10 * (J : ℝ) ≤ L_2 T := by
          have := pow_le_pow_left₀ (by norm_num) hL3_200 5; norm_num at this
          have h3 : (L_3 T) ^ 5 * L_3 T = (L_3 T) ^ 6 := by ring
          nlinarith only [this, h3, hL3_pos, hJ_le_2L3, hL3_6]
        linarith only [hW_lo_V, hV_lo, h10J, hL2_ge100]
      calc Real.exp (V + (10 * (J : ℝ) + -5 * W)) ≤ Real.exp (-(10 * L_2 T)) := Real.exp_le_exp.mpr hexp
        _ = 1 / Real.exp (10 * L_2 T) := by rw [Real.exp_neg, one_div]
        _ ≤ 1 / (L_2 T) ^ 10 := one_div_le_one_div_of_le (pow_pos hL2_pos 10) hL2_10_exp
        _ ≤ Real.exp 2 / (L_2 T) ^ 10 := div_le_div_of_nonneg_right (by linarith only [Real.add_one_le_exp (2 : ℝ)]) (pow_nonneg hL2_pos.le 10)
    have hcomb : Real.exp V * (C_M * Real.exp 2 * Real.exp (-20 * V) + C_M * Real.exp 2 * Real.exp (-20 * V) +
          C_M * Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W)) ≤ 3 * C_M * Real.exp 2 / (L_2 T) ^ 10 := by
      have ha : Real.exp V * (C_M * Real.exp 2 * Real.exp (-20 * V)) ≤ C_M * Real.exp 2 / (L_2 T) ^ 10 := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_M * Real.exp 2 by positivity)
        linarith only [this, show Real.exp V * (C_M * Real.exp 2 * Real.exp (-20 * V)) =
          C_M * Real.exp 2 * (Real.exp V * Real.exp (-20 * V)) by ring,
          show C_M * Real.exp 2 * (1 / (L_2 T) ^ 10) = C_M * Real.exp 2 / (L_2 T) ^ 10 by ring]
      have hb : Real.exp V * (C_M * Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W)) ≤ C_M * Real.exp 2 / (L_2 T) ^ 10 := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_M by linarith only [hCM])
        linarith only [this, show Real.exp V * (C_M * Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W)) =
          C_M * (Real.exp V * (Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W))) by ring,
          show C_M * (Real.exp 2 / (L_2 T) ^ 10) = C_M * Real.exp 2 / (L_2 T) ^ 10 by ring]
      linarith only [ha, hb, show Real.exp V * (C_M * Real.exp 2 * Real.exp (-20 * V) + C_M * Real.exp 2 * Real.exp (-20 * V) +
          C_M * Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W)) =
        Real.exp V * (C_M * Real.exp 2 * Real.exp (-20 * V)) + Real.exp V * (C_M * Real.exp 2 * Real.exp (-20 * V)) +
          Real.exp V * (C_M * Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W)) by ring,
        show 3 * C_M * Real.exp 2 / (L_2 T) ^ 10 =
          C_M * Real.exp 2 / (L_2 T) ^ 10 + C_M * Real.exp 2 / (L_2 T) ^ 10 + C_M * Real.exp 2 / (L_2 T) ^ 10 by ring]
    exact hcomb.trans (div_le_div_of_nonneg_right (by
      have := mul_le_mul_of_nonneg_left hδ_rpow_ge1 (show 0 ≤ 3 * C_M * Real.exp 2 by positivity); linarith only [this]) (pow_nonneg hL2_pos.le 10))
  have htilt_exp : Real.exp V * (4 * C_t * Real.exp (1 - u) *
        Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        (Real.exp 2 * Real.exp (-2 * W) + (J : ℝ) * Real.exp (-W - 2 * W / (J : ℝ)))) ≤
      8 * C_t * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10 := by
    have hpar : Real.exp 2 * Real.exp (-2 * W) + (J : ℝ) * Real.exp (-W - 2 * W / (J : ℝ)) ≤
        2 * Real.exp (-W - W / (J : ℝ)) := by
      have ha : Real.exp 2 * Real.exp (-2 * W) ≤ Real.exp (-W - W / (J : ℝ)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hWJ : W / (J : ℝ) ≤ W / 2 := div_le_div_of_nonneg_left hW_pos.le (by norm_num) (by linarith only [show (10 : ℝ) ≤ (J : ℝ) by exact_mod_cast hJ_ge10])
        linarith only [hWJ, hW_lo, hL2_ge100]
      have hb : (J : ℝ) * Real.exp (-W - 2 * W / (J : ℝ)) ≤ Real.exp (-W - W / (J : ℝ)) := by
        have hJ_le_div : (J : ℝ) ≤ W / (J : ℝ) :=
          (le_div_iff₀ hJ_pos).mpr (by rw [← sq]; linarith only [hJ_sq, hJ_pos, sq_nonneg (J : ℝ)])
        have hJ_e : (J : ℝ) ≤ Real.exp (W / (J : ℝ)) :=
          hJ_le_div.trans (by linarith only [Real.add_one_le_exp (W / (J : ℝ))])
        calc _ ≤ Real.exp (W / (J : ℝ)) * Real.exp (-W - 2 * W / (J : ℝ)) := mul_le_mul_of_nonneg_right hJ_e (Real.exp_pos _).le
          _ = Real.exp (-W - W / (J : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      linarith only [ha, hb]
    set R_val : ℝ := W / (J : ℝ) - (1 / 4 : ℝ) * (C_v * (1 + (L_3 T) ^ 2))
    have hcancel := F141MicroWindow.range2_fubini_and_endpoint_algebra.2.2 V u (L_delta δ) R_val
    have hexp_Ldelta : Real.exp ((1 / 4 : ℝ) * L_delta δ) = δ ^ (-(1 / 4 : ℝ)) := by
      unfold L_delta; rw [Real.log_div one_ne_zero hc_pos.ne', Real.log_one, zero_sub, Real.rpow_def_of_pos hc_pos]
      congr 1; ring
    have hR_big : 10 * L_3 T ≤ R_val := by
      dsimp only [R_val]
      have hWJ_lb : 14 * (L_2 T / L_3 T) ≤ W / (J : ℝ) := by
        rw [show 14 * (L_2 T / L_3 T) = 14 * L_2 T / L_3 T by ring, div_le_div_iff₀ hL3_pos hJ_pos]
        have h1 : 14 * L_2 T * (J : ℝ) ≤ 14 * L_2 T * (2 * L_3 T) := mul_le_mul_of_nonneg_left hJ_le_2L3 (by positivity)
        have h2 := mul_le_mul_of_nonneg_right hW_lo hL3_pos.le
        linarith only [h1, h2, mul_pos hL2_pos hL3_pos]
      have hCv_bd : 10 * L_3 T + (1 / 4 : ℝ) * (C_v * (1 + (L_3 T) ^ 2)) ≤ 14 * (L_2 T / L_3 T) := by
        rw [show 14 * (L_2 T / L_3 T) = 14 * L_2 T / L_3 T by ring, le_div_iff₀ hL3_pos]
        have hCv_L3 : C_v ≤ L_3 T := by linarith only [hL3_big, hCU_pos]
        have h2 : C_v * (1 + (L_3 T) ^ 2) ≤ 2 * (L_3 T) ^ 3 := by
          have : 1 + (L_3 T) ^ 2 ≤ 2 * (L_3 T) ^ 2 := by nlinarith only [hL3_ge1]
          nlinarith only [this, hCv_L3, hCv_pos, sq_nonneg (L_3 T)]
        have h3 : (10 * L_3 T + (1 / 4 : ℝ) * (2 * (L_3 T) ^ 3)) * L_3 T ≤ (L_3 T) ^ 6 := by
          have h11 : 10 * L_3 T + (1 / 4 : ℝ) * (2 * (L_3 T) ^ 3) ≤ 11 * (L_3 T) ^ 3 := by
            have hcube : L_3 T ≤ (L_3 T) ^ 3 := by
              have := pow_le_pow_right₀ hL3_ge1 (by norm_num : 1 ≤ 3); rwa [pow_one] at this
            linarith only [hcube, pow_nonneg hL3_pos.le 3]
          have h200 : (11 : ℝ) ≤ (L_3 T) ^ 2 := by
            have := pow_le_pow_left₀ (by norm_num) hL3_200 2; norm_num at this; linarith only [this]
          calc (10 * L_3 T + (1 / 4 : ℝ) * (2 * (L_3 T) ^ 3)) * L_3 T
              ≤ (11 * (L_3 T) ^ 3) * L_3 T := mul_le_mul_of_nonneg_right h11 hL3_pos.le
            _ = 11 * (L_3 T) ^ 4 := by ring
            _ ≤ (L_3 T) ^ 2 * (L_3 T) ^ 4 := mul_le_mul_of_nonneg_right h200 (pow_nonneg hL3_pos.le 4)
            _ = (L_3 T) ^ 6 := by ring
        nlinarith only [h2, h3, hL3_pos, hL3_6, hL2_pos]
      linarith only [hWJ_lb, hCv_bd]
    have hcomb_exp : Real.exp V * Real.exp (1 - u) *
          Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          Real.exp (-W - W / (J : ℝ)) ≤
        Real.exp 1 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10 := by
      have hstep1 := Real.exp_le_exp.mpr (show (1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) ≤
          (1 / 4 : ℝ) * L_delta δ + (1 / 4 : ℝ) * (C_v * (1 + (L_3 T) ^ 2)) by linarith only [hvar])
      have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ Real.exp V * Real.exp (1 - u))) (Real.exp_pos (-W - W / (J : ℝ))).le
      refine hprod.trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      have hsum_eq : V + (1 - u) + ((1 / 4 : ℝ) * L_delta δ + (1 / 4 : ℝ) * (C_v * (1 + (L_3 T) ^ 2))) + (-W - W / (J : ℝ)) =
          1 + (V - u + (1 / 4 : ℝ) * L_delta δ - (V - u) - R_val) := by
        dsimp only [R_val]; rw [hW_eq]; ring
      rw [hsum_eq, hcancel, Real.exp_add, Real.exp_sub, hexp_Ldelta, mul_div_assoc]
      have hR_exp : (L_2 T) ^ 10 ≤ Real.exp R_val := by
        calc (L_2 T) ^ 10 = Real.exp (10 * L_3 T) := by
              rw [show 10 * L_3 T = ((10 : ℕ) : ℝ) * L_3 T by norm_num, Real.exp_nat_mul,
                show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos]
          _ ≤ Real.exp R_val := Real.exp_le_exp.mpr hR_big
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg hc_pos.le _) (pow_pos hL2_pos 10) hR_exp) (Real.exp_pos 1).le
    have h1 := mul_le_mul_of_nonneg_left hpar (by positivity : 0 ≤ Real.exp V * (4 * C_t * Real.exp (1 - u) *
      Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ))))
    have h2 := mul_le_mul_of_nonneg_left hcomb_exp (by positivity : 0 ≤ 8 * C_t)
    have h3 : 8 * C_t * (Real.exp 1 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10) ≤
        8 * C_t * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10 := by
      rw [show 8 * C_t * (Real.exp 1 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10) =
        (8 * C_t * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10) * Real.exp 1 by ring,
        show 8 * C_t * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10 =
        (8 * C_t * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10) * Real.exp 2 by ring]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) (by positivity)
    linarith only [h1, h2, h3, show Real.exp V * (4 * C_t * Real.exp (1 - u) *
        Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ))) *
        (2 * Real.exp (-W - W / (J : ℝ))) =
      8 * C_t * (Real.exp V * Real.exp (1 - u) *
        Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        Real.exp (-W - W / (J : ℝ))) by ring]
  have hmul := mul_le_mul_of_nonneg_left hP_bin (Real.exp_pos V).le
  linarith only [hmul, hrem_exp, htilt_exp,
    show (3 * C_M + 8 * C_t) * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10 =
      3 * C_M * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10 +
      8 * C_t * Real.exp 2 * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 10 by ring]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `tower_bounds_of_L3` applies at `T = exp (exp (exp 200))`. -/
example : (10 ^ 26 : ℝ) ≤ L_2 (Real.exp (Real.exp (Real.exp 200))) := by
  set T := Real.exp (Real.exp (Real.exp 200))
  have hT_pos : 0 < T := Real.exp_pos _
  have hLT : L_T T = Real.exp (Real.exp 200) := by unfold L_T; dsimp only [T]; exact Real.log_exp _
  have hL2 : L_2 T = Real.exp 200 := by unfold L_2; dsimp only [T]; rw [Real.log_exp, Real.log_exp]
  have hL3 : L_3 T = 200 := by unfold L_3; dsimp only [T]; rw [Real.log_exp, Real.log_exp, Real.log_exp]
  exact (tower_bounds_of_L3 hT_pos (by rw [hLT]; exact Real.exp_pos _) (by rw [hL2]; exact Real.exp_pos _) (by rw [hL3])).1

end MicroWindow.SeamC
