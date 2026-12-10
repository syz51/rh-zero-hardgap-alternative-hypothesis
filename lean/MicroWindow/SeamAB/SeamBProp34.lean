/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.SeamAProp33
import MicroWindow.SeamAB.SeamBHelpers
import Mathlib.Tactic

/-!
# companion Seam (b) — Proposition 3.4: Upgraded BFH Lemmas 6.3–6.4 (`SeamBProp34`)

100% pure-Mathlib proof of **Proposition 3.4 / Seam (b)** (`S01` Prop. 3.1, upgraded BFH
Lemmas 6.3–6.4, `this-series`, Wave 2A-2), proving for BOTH continuous `P_cont` and
discrete `P_disc` under `RiemannHypothesis`, uniformly over the full range
`c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T) ^ 13`, `0 < V ≤ B * L_2 T`, `1 ≤ ℓ ≤ j ≤ K_bfh θ T`:
`P_*({V < W_δ} ∩ G_ℓ^{(j)}(u)) ≤ C * (L_δ)^{-1/2} * exp(-u² / L_δ - W - W / (2 log W) + C' * z_ℓ²)`.

Exports:
- `f141_prop34_seam_b_both` (joint `P_cont ∧ P_disc`)
- `f141_prop34_seam_b_cont` (standalone continuous)
- `f141_prop34_seam_b_disc` (standalone discrete)
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open MicroWindow.Core
open MicroWindow.RationalMVT
open MicroWindow.SeamC
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## Master Proposition 3.4 / Seam (b) (`P_cont` & `P_disc` under RH) -/

/-- **Master Proposition 3.4 / Seam (b) (`S01` Prop. 3.1, Upgraded BFH Lemmas 6.3–6.4):**
Under `RiemannHypothesis`, uniformly over the full micro-window range
`c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T) ^ 13`, `0 < V ≤ B * L_2 T`, `1 ≤ ℓ ≤ j ≤ K_bfh θ T`,
for `u ∈ [L_ℓ', L_ℓ]` (`ℓ ≥ 2`) and `u ∈ [-C₀ L_2, L_1 + 1]` (`ℓ = 1`),
both `P_cont` and `P_disc` satisfy
`P_*({V < W_δ} ∩ G_ℓ^{(j)}(u)) ≤ C * (L_δ)^{-1/2} * exp(-u² / L_δ - W - W / (2 log W) + C' * z_ℓ²)`. -/
theorem f141_prop34_seam_b_both {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        RiemannHypothesis →
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        P_cont T ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤
          C * (Real.sqrt (L_delta δ))⁻¹ *
            Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C' * (z_bfh ℓ T) ^ 2) ∧
        P_disc T ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤
          C * (Real.sqrt (L_delta δ))⁻¹ *
            Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C' * (z_bfh ℓ T) ^ 2) := by
  obtain ⟨C_U, hCU_pos, hWU⟩ := W_delta_le_prime_sq_uniform
  obtain ⟨C_32, θ_32, T_32, hC32_pos, hθ32_pos, hθ32_le, hT32_ge, hprop32⟩ :=
    prop32_G_ell_j_both hc hB hC0
  obtain ⟨C_33, θ_33, T_33, hC33_pos, hθ33_pos, hθ33_le, hT33_ge, hprop33⟩ :=
    f141_prop33_seam_a_both hc hB hC0
  obtain ⟨θ_ms, T_ms, hθms_pos, hθms_le, hTms_ge, hsetup⟩ :=
    exists_T0_multiscale hc hB hC0 one_pos (by norm_num : (10 : ℝ) ≤ 12)
  set K_W : ℝ := 2 * max (Real.exp (Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 2)))
    (max (10 ^ 50 : ℝ) (1000 * (C_U + 10) ^ 2))
  have hKW_ge1 : 1 ≤ K_W := by
    have h1 : (1 : ℝ) ≤ Real.exp (Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 2)) :=
      Real.one_le_exp (Real.exp_pos _).le
    have h2 := le_max_left (Real.exp (Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 2)))
      (max (10 ^ 50 : ℝ) (1000 * (C_U + 10) ^ 2))
    dsimp only [K_W]; linarith only [h1, h2]
  set θ₀ : ℝ := min (min θ_32 θ_33) (min θ_ms (K_W ^ (-(90 : ℝ))))
  have hθ₀_pos : 0 < θ₀ :=
    lt_min (lt_min hθ32_pos hθ33_pos) (lt_min hθms_pos (Real.rpow_pos_of_pos (by linarith only [hKW_ge1]) _))
  have hθ₀_le : θ₀ ≤ 1 / 100 := ((min_le_left _ _).trans (min_le_left _ _)).trans hθ32_le
  set T₀ : ℝ := max (max T_32 T_33) (max T_ms (max (Real.exp (Real.exp (K_W ^ 3)))
    (Real.exp (Real.exp ((100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10)))))
  set C_final : ℝ := 6 * (C_33 + 3 * C_32)
  set C'_final : ℝ := 4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / c)|) ^ 2)
  have hC_pos : 0 < C_final := by dsimp only [C_final]; linarith only [hC32_pos, hC33_pos]
  have hC'_pos : 0 < C'_final := by
    have h1 : (1 : ℝ) ≤ 1 + |Real.log (1 / c)| := by linarith only [abs_nonneg (Real.log (1 / c))]
    have h2 : (1 : ℝ) ≤ B + C0 + 10 := by linarith only [hB, hC0]
    dsimp only [C'_final]; positivity
  refine ⟨C_final, C'_final, θ₀, T₀, hC_pos, hC'_pos, hθ₀_pos, hθ₀_le,
    hT32_ge.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro θ T δ V u ℓ j hRH hθ_pos hθ_le hT_ge hδ_lb hδ_ub hV0 hVB hℓ1 hℓj hjK hu_ge2 hu_1 W
  have hθ_32 : θ ≤ θ_32 := hθ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθ_33 : θ ≤ θ_33 := hθ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθ_ms : θ ≤ θ_ms := hθ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_KW : θ ≤ K_W ^ (-(90 : ℝ)) := hθ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT_32 : T_32 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT_ge
  have hT_33 : T_33 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT_ge
  have hT_ms : T_ms ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_ge
  have hT_KW3 : Real.exp (Real.exp (K_W ^ 3)) ≤ T :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_ge
  have hT_C1_22 : Real.exp (Real.exp ((100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10)) ≤ T :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT_ge
  obtain ⟨hT_gt1, hL3_200, _, hL2_26, _, hL2_31, hT1_e6, hL3_sm, _, _, hC1_L2, _, _, _, _, ha_half⟩ :=
    hsetup hθ_pos hθ_ms hT_ms hℓ1 (hℓj.trans hjK)
  have hT_12 : 12 ≤ T := ((le_max_left (12 : ℝ) _).trans hTms_ge).trans hT_ms
  have hT_pos : 0 < T := by linarith only [hT_12]
  have hLT_pos : 0 < L_T T := Real.log_pos hT_gt1
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_1000 : (1000 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  -- Verify `β_ℓ ≤ K_W^{-90}`, hence `c_bfh ℓ T ≥ K_W` and `W ≥ (1/2) K_W`
  have hβ_le_KW : β_j ℓ T ≤ K_W ^ (-(90 : ℝ)) := by
    by_cases hβ0 : beta0 T ≤ θ
    · exact (β_j_le_theta hθ_pos hL2_pos hβ0 (hℓj.trans hjK)).trans hθ_KW
    · push Not at hβ0
      have hK1 : K_bfh θ T = 1 := by
        unfold K_bfh
        have hneg : Real.log (θ / beta0 T) / Real.log (101 / 100) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (Real.log_nonpos (div_pos hθ_pos (beta0_pos hL2_pos)).le ((div_le_one (beta0_pos hL2_pos)).mpr hβ0.le))
            (Real.log_nonneg (by norm_num))
        rw [Nat.floor_eq_zero.mpr (lt_of_le_of_lt hneg one_pos)]
      have hℓeq1 : ℓ = 1 := by omega
      rw [hℓeq1, β_j_one]; unfold beta0
      have hL2_KW3 : K_W ^ 3 ≤ L_2 T := by
        have h1 : Real.exp (K_W ^ 3) ≤ L_T T := by
          rw [← Real.log_exp (Real.exp (K_W ^ 3))]; exact Real.log_le_log (Real.exp_pos _) hT_KW3
        rw [← Real.log_exp (K_W ^ 3)]; exact Real.log_le_log (Real.exp_pos _) h1
      calc (L_2 T) ^ (-(30 : ℝ)) ≤ (K_W ^ 3) ^ (-(30 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (pow_pos (by linarith only [hKW_ge1]) 3) hL2_KW3 (by norm_num)
        _ = K_W ^ (-(90 : ℝ)) := by
            rw [← Real.rpow_natCast K_W 3, ← Real.rpow_mul (by linarith only [hKW_ge1])]; norm_num
  have hβ_le1 : β_j ℓ T ≤ 1 := hβ_le_KW.trans (Real.rpow_le_one_of_one_le_of_nonpos hKW_ge1 (by norm_num))
  have hc_ge_KW : K_W ≤ c_bfh ℓ T := by
    unfold c_bfh
    have h1 := Real.rpow_le_rpow_of_nonpos (β_j_pos ℓ hL2_pos) hβ_le_KW (show -(1 / 90 : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul (by linarith only [hKW_ge1]), show -(90 : ℝ) * -(1 / 90 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have hc_ge_1e7 : (10 ^ 7 : ℝ) ≤ c_bfh ℓ T := by
    have h1 : (10 ^ 7 : ℝ) ≤ (10 ^ 50 : ℝ) := pow_le_pow_right₀ (by norm_num) (by decide)
    have h2 : (10 ^ 50 : ℝ) ≤ K_W := by
      have ha := le_max_left (10 ^ 50 : ℝ) (1000 * (C_U + 10) ^ 2)
      have hb := le_max_right (Real.exp (Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 2))) (max (10 ^ 50 : ℝ) (1000 * (C_U + 10) ^ 2))
      dsimp only [K_W]; linarith only [ha, hb]
    exact h1.trans (h2.trans hc_ge_KW)
  -- Uniform `W` bounds for both `ℓ = 1` and `ℓ ≥ 2`
  have hW_lb_half : (1 / 2 : ℝ) * c_bfh ℓ T ≤ W := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hu := (hu_ge2 hℓ2).2; unfold L_ell at hu; dsimp only [W]; linarith only [hu, hc_ge_1e7]
    · have hℓeq1 : ℓ = 1 := by omega
      subst hℓeq1; have hu := (hu_1 rfl).2; unfold L_ell at hu; dsimp only [W]; linarith only [hu, hc_ge_1e7]
  have hW_ub : W ≤ (B + C0 + 5) * L_2 T := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hu := (hu_ge2 hℓ2).1; unfold L_ell' at hu
      have hc_le_L2 : c_bfh ℓ T ≤ L_2 T := by
        have h1 := c_bfh_anti hℓ1 hL2_pos; rw [c_bfh_one hL2_pos] at h1
        exact h1.trans (show (L_2 T) ^ (1 / 3 : ℝ) ≤ L_2 T by
          conv_rhs => rw [← Real.rpow_one (L_2 T)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_100]) (by norm_num))
      dsimp only [W]; nlinarith only [hu, hVB, hc_le_L2, hB, hC0, hL2_pos]
    · have hℓeq1 : ℓ = 1 := by omega
      subst hℓeq1; have hu := (hu_1 rfl).1; dsimp only [W]; nlinarith only [hu, hVB, hL2_pos]
  have hW_ge_max : max (Real.exp (Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 2)))
      (max (10 ^ 50 : ℝ) (1000 * (C_U + 10) ^ 2)) ≤ W := by
    have h1 := (mul_le_mul_of_nonneg_left hc_ge_KW (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hW_lb_half
    rwa [show (1 / 2 : ℝ) * K_W = max (Real.exp (Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 2)))
      (max (10 ^ 50 : ℝ) (1000 * (C_U + 10) ^ 2)) by dsimp only [K_W]; ring] at h1
  have hW_exp10 : Real.exp (Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 2)) ≤ W :=
    (le_max_left _ _).trans hW_ge_max
  have hW_50 : (10 ^ 50 : ℝ) ≤ W :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hW_ge_max
  have hW_CU : 1000 * (C_U + 10) ^ 2 ≤ W :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hW_ge_max
  have hW_100 : (100 : ℝ) ≤ W := le_trans (by norm_num) hW_50
  have hW_pos : 0 < W := by linarith only [hW_100]
  have hW_main_ge : max (Real.exp (Real.exp (105 + |Real.log c|))) (1000 * (C_U + 10) ^ 2) ≤ W :=
    max_le ((Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith [show (105 : ℝ) ≤ (10 ^ 10 : ℝ) by norm_num]))).trans hW_exp10) hW_CU
  -- Main gap `(3.2)` & `M_val ≥ 10 ^ 10`
  set J : ℕ := ⌊Real.log W⌋₊
  set x : ℝ := T ^ ((J : ℝ) / W)
  set M_val : ℝ := min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T))
  set w₀ : ℝ := W * M_val / (4 * (J : ℝ))
  obtain ⟨hJ_ge100, hM_ge100, hZ_2J, hgap⟩ := seam_b_main_gap_ineq hc hCU_pos hT_12 hδ_lb hW_main_ge rfl
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hM_ge10 : (10 ^ 10 : ℝ) ≤ M_val := by
    have hlogW_ge : Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 2) ≤ Real.log W := by
      rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (Real.exp_pos _) hW_exp10
    have hlogW_lt : Real.log W < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    have he_gt2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hJ_exp : Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 1) ≤ (J : ℝ) := by
      have h1 : Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 1) * Real.exp 1 =
          Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 2) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : (2 : ℝ) ≤ Real.exp ((10 ^ 10 : ℝ) + |Real.log c| + 1) :=
        he_gt2.trans (Real.exp_le_exp.mpr (by linarith only [abs_nonneg (Real.log c)]))
      nlinarith only [h1, h2, he_gt2, hlogW_ge, hlogW_lt]
    refine le_min ?_ ?_
    · have h1 := Real.add_one_le_exp ((10 ^ 10 : ℝ) + |Real.log c| + 1)
      linarith only [h1, hJ_exp, abs_nonneg (Real.log c)]
    · have hlogJ : (10 ^ 10 : ℝ) + |Real.log c| + 1 ≤ Real.log (J : ℝ) := by
        rw [← Real.log_exp ((10 ^ 10 : ℝ) + |Real.log c| + 1)]; exact Real.log_le_log (Real.exp_pos _) hJ_exp
      have hlogΛ : Real.log c ≤ Real.log (δ * L_T T) :=
        Real.log_le_log hc (by rw [← div_le_iff₀ hLT_pos]; exact hδ_lb)
      linarith only [hlogJ, hlogΛ, neg_abs_le (Real.log c)]
  -- Verify `T_ℓ ≤ T^{1/W}`, `T_ℓ ≤ √x`, `e^4 ≤ T^{1/W}`, `2 ≤ x ≤ T`, `(1 - a_ℓ) W ≤ 1`
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith only [hW_100])
  have hJ_le_logW : (J : ℝ) ≤ Real.log W := Nat.floor_le hlogW_pos.le
  have hJ_div_W : (J : ℝ) / W ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hW_pos (by norm_num : (0 : ℝ) < 2)]
    have := log_le_ten_rpow_tenth hW_pos
    have hW910 : (20 : ℝ) ≤ W ^ ((9 : ℝ) / 10) := by
      calc (20 : ℝ) ≤ (10 : ℝ) ^ 45 := by
            have : (20 : ℝ) ≤ (10 : ℝ) ^ 2 := by norm_num
            exact this.trans (pow_le_pow_right₀ (by norm_num) (by decide))
        _ = ((10 : ℝ) ^ 50) ^ ((9 : ℝ) / 10) := by
            rw [← Real.rpow_natCast (10 : ℝ) 50, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ W ^ ((9 : ℝ) / 10) := Real.rpow_le_rpow (pow_nonneg (by norm_num) 50) hW_50 (by norm_num)
    have hm := mul_le_mul hW910 (hJ_le_logW.trans this) hJ_pos.le (by positivity)
    rw [mul_left_comm, ← Real.rpow_add hW_pos, show (9 : ℝ) / 10 + 1 / 10 = 1 by norm_num, Real.rpow_one] at hm
    linarith only [hm]
  have hW_c6 : W ≤ (c_bfh ℓ T) ^ 6 := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hu := (hu_ge2 hℓ2).1; unfold L_ell' at hu
      have h5 : W ≤ 5 * c_bfh ℓ T := by dsimp only [W]; linarith only [hu]
      have h1 : (5 : ℝ) ≤ (c_bfh ℓ T) ^ 5 :=
        (by linarith only [hc_ge_1e7] : (5 : ℝ) ≤ c_bfh ℓ T).trans (le_self_pow₀ (by linarith only [hc_ge_1e7]) (by decide))
      have hm := mul_le_mul_of_nonneg_right h1 (by linarith only [hc_ge_1e7] : 0 ≤ c_bfh ℓ T)
      rw [← pow_succ] at hm; exact h5.trans hm
    · have hℓeq1 : ℓ = 1 := by omega
      subst hℓeq1; rw [c_bfh_one hL2_pos, ← Real.rpow_natCast, ← Real.rpow_mul hL2_pos.le,
        show (1 / 3 : ℝ) * (6 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have hBC : B + C0 + 5 ≤ L_2 T := by
        have h1 : B + C0 + 5 ≤ (100 * (B + C0 + 10)) ^ 12 :=
          (by linarith only [hB, hC0] : B + C0 + 5 ≤ 100 * (B + C0 + 10)).trans
            (le_self_pow₀ (by linarith only [hB, hC0]) (by decide))
        have h2 : (100 * (B + C0 + 10)) ^ 12 ≤ (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / c)|) :=
          le_mul_of_one_le_right (by positivity) (by linarith only [abs_nonneg (Real.log (1 / c))])
        exact h1.trans (h2.trans hC1_L2)
      have hm := mul_le_mul_of_nonneg_right hBC hL2_pos.le; rw [← sq] at hm; exact hW_ub.trans hm
  have hβW_le1 : β_j ℓ T * W ≤ 1 := by
    have hβ_eq : β_j ℓ T = (c_bfh ℓ T) ^ (-(90 : ℝ)) := by
      unfold c_bfh; rw [← Real.rpow_mul (β_j_pos ℓ hL2_pos).le]; norm_num
    rw [hβ_eq, show -(90 : ℝ) = -((90 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith only [hc_ge_1e7]),
      Real.rpow_natCast, inv_mul_le_iff₀ (pow_pos (by linarith only [hc_ge_1e7]) 90), mul_one]
    exact hW_c6.trans (pow_le_pow_right₀ (by linarith only [hc_ge_1e7]) (by decide))
  have hTℓ_y1 : T_j ℓ T ≤ T ^ (1 / W) := by
    unfold T_j; simp only [show ℓ ≠ 0 by omega, ↓reduceIte]
    exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by rw [le_div_iff₀ hW_pos]; exact hβW_le1)
  have hTℓ_sqrtx : T_j ℓ T ≤ Real.sqrt x := by
    have hsq : Real.sqrt x = T ^ (((J : ℝ) / W) / 2) := by
      dsimp only [x]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; congr 1; ring
    rw [hsq]; refine hTℓ_y1.trans (Real.rpow_le_rpow_of_exponent_le hT_gt1.le ?_)
    have hJ2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 2 ≤ J)
    rw [div_div, div_le_div_iff₀ hW_pos (by positivity)]
    nlinarith only [hJ2, hW_pos]
  have hW_LT : 32 * W ≤ L_T T := by
    have hL2_sq : W ≤ (L_2 T) ^ 2 := by
      have hBC : B + C0 + 5 ≤ L_2 T := by
        have h1 : B + C0 + 5 ≤ (100 * (B + C0 + 10)) ^ 12 :=
          (by linarith only [hB, hC0] : B + C0 + 5 ≤ 100 * (B + C0 + 10)).trans
            (le_self_pow₀ (by linarith only [hB, hC0]) (by decide))
        have h2 : (100 * (B + C0 + 10)) ^ 12 ≤ (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / c)|) :=
          le_mul_of_one_le_right (by positivity) (by linarith only [abs_nonneg (Real.log (1 / c))])
        exact h1.trans (h2.trans hC1_L2)
      have hm := mul_le_mul_of_nonneg_right hBC hL2_pos.le; rw [← sq] at hm; exact hW_ub.trans hm
    have h29 : (32 : ℝ) ≤ (L_2 T) ^ 29 :=
      (by linarith only [hL2_100] : (32 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_100]) (by decide))
    have hm : 32 * (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := by
      simpa only [← pow_add] using mul_le_mul_of_nonneg_right h29 (sq_nonneg (L_2 T))
    linarith only [hL2_sq, hm, hL2_31]
  have hy1_e4 : Real.exp 4 ≤ T ^ (1 / W) := by
    rw [← Real.exp_log hT_pos, ← Real.exp_mul]; refine Real.exp_le_exp.mpr ?_
    rw [mul_one_div, le_div_iff₀ hW_pos]; unfold L_T at hW_LT; linarith only [hW_LT, hW_pos]
  have hx_ge2 : 2 ≤ x :=
    (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans (hy1_e4.trans
      (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ J)) hW_pos.le)))
  have hx_le_T : x ≤ T := by
    conv_rhs => rw [← Real.rpow_one T]
    exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by linarith only [hJ_div_W])
  have hlogc_L2 : |Real.log c| + 13 * L_3 T ≤ (1 / 2 : ℝ) * L_2 T := by
    have h1 : |Real.log c| = |Real.log (1 / c)| := by rw [one_div, Real.log_inv, abs_neg]
    have hlogc_sm : |Real.log (1 / c)| ≤ (1 / 4 : ℝ) * L_2 T := by
      have hC1_ge : (4 : ℝ) ≤ (100 * (B + C0 + 10)) ^ 12 :=
        (by linarith only [hB, hC0] : (4 : ℝ) ≤ 100 * (B + C0 + 10)).trans
          (le_self_pow₀ (by linarith only [hB, hC0]) (by decide))
      nlinarith only [hC1_ge, hC1_L2, abs_nonneg (Real.log (1 / c))]
    have hL3_sm2 : 13 * L_3 T ≤ (1 / 4 : ℝ) * L_2 T := by
      have hlog_nn : 0 ≤ Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) :=
        Real.log_nonneg (by nlinarith only [hL3_200, abs_nonneg (Real.log (1 / c))])
      linarith only [hL3_sm, hlog_nn, hL3_200]
    linarith only [h1, hlogc_sm, hL3_sm2]
  have hLδ_bds := L_delta_bounds hc hLT_pos hL2_pos hL3_200 hlogc_L2 hδ_lb hδ_ub
  have hδ_1T : 1 / T ≤ δ := by
    refine le_trans ?_ hδ_lb
    rw [div_le_div_iff₀ hT_pos hLT_pos, one_mul]
    have hLT_le : L_T T ≤ c * T := by
      have hlog_inv : |Real.log c| ≤ L_2 T / 2 := by linarith only [hlogc_L2, hL3_200]
      have hc_lb : Real.exp (-(L_2 T / 2)) ≤ c := by
        rw [← Real.exp_log hc]; exact Real.exp_le_exp.mpr (by linarith only [neg_abs_le (Real.log c), hlog_inv])
      have hLT_exp : L_T T = Real.exp (L_2 T) := (Real.exp_log hLT_pos).symm
      have hprod : L_T T ≤ Real.exp (-(L_2 T / 2)) * T := by
        have h1 : 2 * L_2 T ≤ L_T T := by
          have h30 : (2 : ℝ) ≤ (L_2 T) ^ 30 :=
            (by linarith only [hL2_100] : (2 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_100]) (by decide))
          have hm : 2 * L_2 T ≤ (L_2 T) ^ 31 := by
            simpa only [← pow_succ] using mul_le_mul_of_nonneg_right h30 hL2_pos.le
          exact hm.trans hL2_31
        calc L_T T = Real.exp (L_2 T) := hLT_exp
          _ ≤ Real.exp (-(L_2 T / 2) + L_T T) := Real.exp_le_exp.mpr (by linarith only [h1, hL2_pos])
          _ = Real.exp (-(L_2 T / 2)) * Real.exp (L_T T) := Real.exp_add _ _
          _ = Real.exp (-(L_2 T / 2)) * T := by rw [L_T, Real.exp_log hT_pos]
      exact hprod.trans (mul_le_mul_of_nonneg_right hc_lb hT_pos.le)
    exact hLT_le
  -- Invoke Prop. 3.2, Seam (a) Prop. 3.3, `Q_sq`, `Q_0`, `Q_r`
  have hu_prop32_2 : 2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (U_ell' V ℓ T) := fun hℓ2 =>
    ⟨(hu_ge2 hℓ2).1, (hu_ge2 hℓ2).2.trans (by unfold L_ell U_ell'; linarith only [hc_ge_1e7])⟩
  have hu_prop32_1 : ℓ = 1 → |u| ≤ (B + C0 + 2) * L_2 T := fun hℓeq1 => by
    subst hℓeq1; have hu := hu_1 rfl; unfold L_ell at hu
    have hc1_nn : 0 ≤ c_bfh 1 T := by linarith only [hc_ge_1e7]
    exact abs_le.mpr ⟨by nlinarith only [hu.1, hB, hC0, hL2_pos], by nlinarith only [hu.2, hVB, hc1_nn, hC0, hL2_100]⟩
  have hE32 : ∀ {X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q_c : ℕ → ℂ},
      1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ (a_ell (100 * (B + C0 + 10)) ℓ T) →
      (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactors ⊆ S_Q) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactorsList.length = q₀) →
      E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ∧
      E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C_32 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) :=
    fun hXQ1 hXQl hSQp hsupp hhom => by
      have h := hprop32 hθ_pos hθ_32 hT_32 hδ_lb hδ_ub hV0 hVB hℓ1 hℓj hjK hu_prop32_2 hu_prop32_1
        hXQ1 hXQl hSQp hsupp hhom
      exact ⟨h.1, h.2 hRH⟩
  have hSeamA := hprop33 hθ_pos hθ_33 hT_33 hδ_lb hδ_ub hV0 hVB hℓ1 hℓj hjK hu_ge2 hu_1
  have hC1'_1 : (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / 1)|) ≤ L_2 T := by
    have h1 : (1 + |Real.log (1 / 1)| : ℝ) = 1 := by simp
    rw [h1, mul_one]
    exact (le_mul_of_one_le_right (by positivity) (by linarith only [abs_nonneg (Real.log (1 / c))])).trans hC1_L2
  have hQsq := seam_b_Qsq_prob_le hC32_pos.le hB hC0 hT_12 hL2_26 hL2_31 hδ_pos hC1'_1 hℓ1
    hW_pos hW_ub (by omega) hJ_le_logW hJ_div_W (by linarith only [hM_ge100]) hZ_2J hT1_ge2 ha_half hE32
  have hz_100 : z_bfh ℓ T ≤ 100 * Real.log W := z_bfh_le_100_log_W hL2_pos hc_ge_1e7 hW_lb_half
  have ha_le1 : a_ell (100 * (B + C0 + 10)) ℓ T ≤ 1 := by
    unfold a_ell
    have hδ_nn : 0 ≤ δ_ell (100 * (B + C0 + 10)) ℓ T :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (β_j_pos i hL2_pos).le
    linarith only [hδ_nn, div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hL2_pos.le) hLT_pos.le]
  have hQ0 := seam_b_Q0_prob_le hC32_pos.le hT_12 hL2_pos hδ_pos hℓ1 hW_50 (by omega)
    hJ_le_logW (by linarith only [hM_ge100]) hZ_2J hT1_e6 hTℓ_y1 hz_100 ha_half ha_le1 hE32
  have hL2_C1'_22 : (100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10 ≤ L_2 T := by
    have h1 : Real.exp ((100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10) ≤ L_T T := by
      rw [← Real.log_exp (Real.exp ((100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10))]
      exact Real.log_le_log (Real.exp_pos _) hT_C1_22
    rw [← Real.log_exp ((100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have ha_W : (1 - a_ell (100 * (B + C0 + 10)) ℓ T) * W ≤ 1 :=
    one_sub_a_ell_mul_W_le_one hB hC0 hℓ1 hL2_100 hL2_31 hL2_C1'_22 hc_ge_1e7 hW_pos hW_ub hW_c6
  have hQr : ∀ r ∈ Finset.Ico 1 J,
      P_cont T (G_ell_j V T δ ℓ j u ∩ {t | w₀ / (4 * ((J - r : ℕ) : ℝ) ^ 2) <
        ‖∑ p ∈ primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W)),
          (c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}) ≤
        C_32 * (1 / (J : ℝ)) * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - W - W / (2 * Real.log W)) ∧
      P_disc T (G_ell_j V T δ ℓ j u ∩ {t | w₀ / (4 * ((J - r : ℕ) : ℝ) ^ 2) <
        ‖∑ p ∈ primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W)),
          (c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}) ≤
        C_32 * (1 / (J : ℝ)) * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - W - W / (2 * Real.log W)) := fun r hr =>
    seam_b_Qr_prob_le hC32_pos.le hT_12 hδ_pos hW_50 hW_LT (by omega) rfl
      (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2 hM_ge10 hZ_2J hTℓ_y1 hy1_e4 ha_half ha_le1 ha_W hE32
  -- Union bound + `(0.1)` conversion
  have hsplit := seam_b_pointwise_split (j := j) hRH hT_12 hδ_pos hδ_1T (by linarith only [hLδ_bds.2.2.2])
    rfl hW_pos (by omega) hTℓ_y1 hTℓ_sqrtx hx_ge2 hx_le_T hT1_ge2 hℓ1 hL2_pos (by linarith only [hM_ge100]) hgap hWU
  have hu_le : |u| ≤ (B + C0 + 10) * L_2 T := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hu := hu_prop32_2 hℓ2; unfold L_ell' U_ell' at hu
      have hc1 : c_bfh ℓ T ≤ L_2 T := by
        have h1 := c_bfh_anti hℓ1 hL2_pos; rw [c_bfh_one hL2_pos] at h1
        exact h1.trans (show (L_2 T) ^ (1 / 3 : ℝ) ≤ L_2 T by
          conv_rhs => rw [← Real.rpow_one (L_2 T)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_100]) (by norm_num))
      exact abs_le.mpr ⟨by nlinarith only [hu.1, hV0, hc1, hB, hC0, hL2_pos],
        by nlinarith only [hu.2, hVB, hc1, hB, hC0, hL2_pos]⟩
    · have hℓeq1 : ℓ = 1 := by omega
      linarith only [hu_prop32_1 hℓeq1, hL2_pos]
  have hz1 : 1 ≤ z_bfh ℓ T := by
    rw [z_bfh_eq_90_log_c ℓ hL2_pos]
    have : (1 : ℝ) ≤ Real.log (c_bfh ℓ T) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (10 ^ 7 : ℝ)).trans hc_ge_1e7)
    linarith only [this]
  have hconv := seam_b_sigma_to_Ldelta hc hB hC0 hℓ1 hℓj hT_gt1 hL3_200 hL2_1000 hL2_31 hT1_e6
    hL3_sm hlogc_L2 hβ_le1 hz1 hδ_lb hδ_ub hu_le
  dsimp only [C_final, C'_final]
  exact seam_b_union_collapse hT_pos hW_100 hJ_pos hC32_pos hC33_pos hsplit
    ⟨hSeamA.1, hSeamA.2 hRH⟩ hQsq hQ0 hQr hconv

/-- Standalone Continuous Proposition 3.4 / Seam (b). -/
theorem f141_prop34_seam_b_cont {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        RiemannHypothesis →
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        P_cont T ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤
          C * (Real.sqrt (L_delta δ))⁻¹ *
            Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C' * (z_bfh ℓ T) ^ 2) := by
  obtain ⟨C, C', θ₀, T₀, hC, hC', hθ₀, hθ₁, hT₀, h⟩ := f141_prop34_seam_b_both hc hB hC0
  exact ⟨C, C', θ₀, T₀, hC, hC', hθ₀, hθ₁, hT₀, fun hRH hθ hθ' hT hδ1 hδ2 hV1 hV2 hℓ1 hℓj hjK hu2 hu1 =>
    (h hRH hθ hθ' hT hδ1 hδ2 hV1 hV2 hℓ1 hℓj hjK hu2 hu1).1⟩

/-- Standalone Discrete Proposition 3.4 / Seam (b). -/
theorem f141_prop34_seam_b_disc {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        RiemannHypothesis →
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        P_disc T ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤
          C * (Real.sqrt (L_delta δ))⁻¹ *
            Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C' * (z_bfh ℓ T) ^ 2) := by
  obtain ⟨C, C', θ₀, T₀, hC, hC', hθ₀, hθ₁, hT₀, h⟩ := f141_prop34_seam_b_both hc hB hC0
  exact ⟨C, C', θ₀, T₀, hC, hC', hθ₀, hθ₁, hT₀, fun hRH hθ hθ' hT hδ1 hδ2 hV1 hV2 hℓ1 hℓj hjK hu2 hu1 =>
    (h hRH hθ hθ' hT hδ1 hδ2 hV1 hV2 hℓ1 hℓj hjK hu2 hu1).2⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `f141_prop34_seam_b_both` at `c = 1, B = 60, C0 = 100`. -/
example :
    ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ := by
  obtain ⟨C, C', θ₀, T₀, hC, hC', hθ₀, hθ₁, hT₀, _⟩ :=
    f141_prop34_seam_b_both (c := 1) (B := 60) (C0 := 100) one_pos (by norm_num) (by norm_num)
  exact ⟨C, C', θ₀, T₀, hC, hC', hθ₀, hθ₁, hT₀⟩

end MicroWindow.SeamAB
