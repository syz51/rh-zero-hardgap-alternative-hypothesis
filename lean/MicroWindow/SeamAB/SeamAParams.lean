/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.SeamACumulant
import MicroWindow.SeamAB.Prop32MultiscaleSetup
import Mathlib.Tactic

/-!
# companion Seam (a) — Parameter Thresholds, Length Budget & Tilted MGF (`SeamAParams`)

100% pure-Mathlib parameter engine for **Proposition 3.3 / Seam (a)** (`S01` Prop. 2.3,
`this-series`, Wave 2A-2):
1. `log_le_ten_rpow_tenth`: elementary `Real.log y ≤ 10 * y ^ (1 / 10 : ℝ)` for `y ≥ 1`.
2. `z_bfh_le_100_log_W` & `C1_seamA_ge_10000`: scale comparisons for `z_bfh` and `C1_seamA`.
3. `seam_a_params_verify`: verifies `W ≥ (1/2) c_ℓ`, `T_ℓ ≤ √x`, `q ≥ 1`, `80 C₁ W z_ℓ² + 4 C₁² z_ℓ⁴ ≤ w₀²`,
   `2 q β_ℓ ≤ 1/8`, the `k = 1` F-shift sum `≤ 1`, and the 3 `multiscale_sigma_grid_collapse`
   hypotheses (`hsmall`, `hcross`, `hWF`) at `μ_s = ±μ`!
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

/-! ## 1. Elementary Log-Power & `z_ℓ` Comparisons -/

/-- Elementary `log y ≤ 10 * y^{1/10}` for all `y > 0`. -/
lemma log_le_ten_rpow_tenth {y : ℝ} (hy : 0 < y) : Real.log y ≤ 10 * y ^ ((1 : ℝ) / 10) := by
  have h1 : Real.log (y ^ ((1 : ℝ) / 10)) ≤ y ^ ((1 : ℝ) / 10) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy _)).trans (by linarith)
  rw [Real.log_rpow hy] at h1
  linarith only [h1]

/-- `z_bfh ℓ T ≤ 100 * Real.log W` whenever `(1/2) c_bfh ℓ T ≤ W` and `10 ^ 7 ≤ c_bfh ℓ T`. -/
lemma z_bfh_le_100_log_W {ℓ : ℕ} {T W : ℝ} (hL2 : 0 < L_2 T)
    (hc : (10 ^ 7 : ℝ) ≤ c_bfh ℓ T) (hW : (1 / 2 : ℝ) * c_bfh ℓ T ≤ W) :
    z_bfh ℓ T ≤ 100 * Real.log W := by
  rw [z_bfh_eq_90_log_c ℓ hL2]
  have hc_pos : 0 < c_bfh ℓ T := by linarith only [hc]
  have hW_pos : 0 < W := by linarith only [hc, hW]
  have hlogc_le : Real.log (c_bfh ℓ T) ≤ Real.log W + Real.log 2 := by
    have h1 : c_bfh ℓ T ≤ 2 * W := by linarith only [hW]
    calc Real.log (c_bfh ℓ T) ≤ Real.log (2 * W) := Real.log_le_log hc_pos h1
      _ = Real.log 2 + Real.log W := Real.log_mul (by norm_num) hW_pos.ne'
      _ = Real.log W + Real.log 2 := add_comm _ _
  have hlogW_ge : 10 ≤ Real.log W := by
    have hW_ge : Real.exp 10 ≤ W := by
      have he10 : Real.exp 10 ≤ (3 : ℝ) ^ 10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 10
      have h310 : (3 : ℝ) ^ 10 ≤ (1 / 2 : ℝ) * (10 ^ 7 : ℝ) := by norm_num
      linarith only [he10, h310, hc, hW]
    rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos 10) hW_ge
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith only [hlogc_le, hlogW_ge, hlog2]

/-- Core Seam (a) constant `C₁(c, B, C₀)` absorbing the `|lam| * exp(4 |lam|) * K_z²` factor in `(2.8)`. -/
def C1_seamA (c B C0 : ℝ) : ℝ :=
  let A_B := 16 * (B + C0 + 10)
  10000 * (2 + |Real.log (1 / c)|) ^ 2 * (1 + A_B * Real.exp (4 * A_B))

lemma C1_seamA_ge_10000 {c B C0 : ℝ} (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    10000 ≤ C1_seamA c B C0 := by
  unfold C1_seamA
  have h1 : (1 : ℝ) ≤ (2 + |Real.log (1 / c)|) ^ 2 := by
    have : (1 : ℝ) ≤ 2 + |Real.log (1 / c)| := by linarith only [abs_nonneg (Real.log (1 / c))]
    exact one_le_pow₀ this
  have h2 : (1 : ℝ) ≤ 1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by
    have : 0 ≤ 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by positivity
    linarith only [this]
  nlinarith only [h1, h2]

/-! ## 2. Seam (a) `W`, `J`, `M`, `w₀`, `q`, Length Budget, `k = 1` F-Shift & Collapse Bounds -/

private lemma seam_a_params_core {c B C0 T δ V u : ℝ} {ℓ : ℕ}
    (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0)
    (hT : 1 < T) (hL2_26 : (10 ^ 26 : ℝ) ≤ L_2 T)
    (hδ_lb : c / L_T T ≤ δ) (hVB : V ≤ B * L_2 T)
    (hℓ1 : 1 ≤ ℓ) (hβℓ_le : β_j ℓ T ≤ 1 / 100)
    (hC1'_L2 : (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / c)|) ≤ L_2 T)
    (hW_c_big : 2 * max (Real.exp (Real.exp (10 + |Real.log c|)))
      ((10 ^ 12 * C1_seamA c B C0 * (2 + |Real.log (1 / c)|)) ^ 5) ≤ c_bfh ℓ T)
    (hu_ge2 : 2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T))
    (hu_eq1 : ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) :
    let W := V - u
    let J := ⌊Real.log W⌋₊
    let x := T ^ ((J : ℝ) / W)
    let M_val := min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T))
    let w₀ := W * M_val / (4 * (J : ℝ))
    let C₁ := C1_seamA c B C0
    let μ := w₀ / (2 * C₁ * (z_bfh ℓ T) ^ 2)
    let q := ⌊μ * w₀ / 2⌋₊
    (10 ^ 7 : ℝ) ≤ c_bfh ℓ T ∧
    (1 / 2 : ℝ) * c_bfh ℓ T ≤ W ∧ W ≤ (B + C0 + 5) * L_2 T ∧
    10 ≤ J ∧ 1 ≤ M_val ∧ 0 < w₀ ∧ w₀ ≤ W / 4 ∧ 1 ≤ z_bfh ℓ T ∧ 0 < μ ∧ μ ≤ W ∧
    W ^ 2 * β_j ℓ T ≤ (10 ^ 8 * (2 + |Real.log (1 / c)|))⁻¹ ∧
    T_j ℓ T ≤ Real.sqrt x ∧ 1 ≤ q ∧
    80 * C₁ * W * (z_bfh ℓ T) ^ 2 + 4 * C₁ ^ 2 * (z_bfh ℓ T) ^ 4 ≤ w₀ ^ 2 ∧
    (2 * (q : ℝ)) * β_j ℓ T ≤ 1 / 8 := by
  intro W J x M_val w₀ C₁ μ q
  have hT_pos : 0 < T := by linarith only [hT]
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_1e9 : (10 ^ 9 : ℝ) ≤ L_2 T := le_trans (pow_le_pow_right₀ (by norm_num) (by decide)) hL2_26
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hC1_ge : 10000 ≤ C₁ := C1_seamA_ge_10000 hB hC0
  have hC1_pos : 0 < C₁ := by linarith only [hC1_ge]
  have h2logc : 2 ≤ 2 + |Real.log (1 / c)| := by linarith only [abs_nonneg (Real.log (1 / c))]
  have hc_big_exp : 2 * Real.exp (Real.exp (10 + |Real.log c|)) ≤ c_bfh ℓ T :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hW_c_big
  have hc_big_C1 : 2 * (10 ^ 12 * C₁ * (2 + |Real.log (1 / c)|)) ^ 5 ≤ c_bfh ℓ T :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans hW_c_big
  have hbase_ge : (10 ^ 12 : ℝ) ≤ 10 ^ 12 * C₁ * (2 + |Real.log (1 / c)|) := by
    have h1 : (1 : ℝ) ≤ C₁ * (2 + |Real.log (1 / c)|) := by nlinarith only [hC1_ge, h2logc]
    have h12 : (0 : ℝ) ≤ (10 ^ 12 : ℝ) := by norm_num
    have hm := mul_le_mul_of_nonneg_left h1 h12
    linarith only [hm, show (10 ^ 12 : ℝ) * (C₁ * (2 + |Real.log (1 / c)|)) = 10 ^ 12 * C₁ * (2 + |Real.log (1 / c)|) by ring]
  have hbase_ge1 : (1 : ℝ) ≤ 10 ^ 12 * C₁ * (2 + |Real.log (1 / c)|) :=
    (by norm_num : (1 : ℝ) ≤ 10 ^ 12).trans hbase_ge
  have hc_ge_1e7 : (10 ^ 7 : ℝ) ≤ c_bfh ℓ T := by
    have h1 : (10 ^ 7 : ℝ) ≤ (10 ^ 12 * C₁ * (2 + |Real.log (1 / c)|)) ^ 5 :=
      (by norm_num : (10 ^ 7 : ℝ) ≤ 10 ^ 12).trans (hbase_ge.trans (le_self_pow₀ hbase_ge1 (by decide)))
    linarith only [h1, hc_big_C1]
  have hW_lb : (1 / 2 : ℝ) * c_bfh ℓ T ≤ W := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hu := (hu_ge2 hℓ2).2; unfold L_ell at hu; dsimp only [W]; linarith only [hu, hc_ge_1e7]
    · have hℓeq1 : ℓ = 1 := by omega
      have hu := (hu_eq1 hℓeq1).2; unfold L_ell at hu; subst hℓeq1; dsimp only [W]; linarith only [hu, hc_ge_1e7]
  have hW_ub : W ≤ (B + C0 + 5) * L_2 T := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hu := (hu_ge2 hℓ2).1; unfold L_ell' at hu
      have hc_le_L2 : c_bfh ℓ T ≤ L_2 T := by
        have h1 := c_bfh_anti hℓ1 hL2_pos
        have h2 : c_bfh 1 T ≤ L_2 T := by
          unfold c_bfh; rw [β_j_one]; unfold beta0
          rw [← Real.rpow_mul hL2_pos.le]
          calc (L_2 T) ^ (-(30 : ℝ) * -(1 / 90 : ℝ)) ≤ (L_2 T) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_100]) (by norm_num)
            _ = L_2 T := Real.rpow_one _
        exact h1.trans h2
      dsimp only [W]; nlinarith only [hu, hc_le_L2, hB, hC0, hL2_pos]
    · have hℓeq1 : ℓ = 1 := by omega
      have hu := (hu_eq1 hℓeq1).1; dsimp only [W]; nlinarith only [hu, hVB, hL2_pos]
  have hW_exp : Real.exp (Real.exp (10 + |Real.log c|)) ≤ W := by linarith only [hc_big_exp, hW_lb]
  have hW_C1 : (10 ^ 12 * C₁ * (2 + |Real.log (1 / c)|)) ^ 5 ≤ W := by linarith only [hc_big_C1, hW_lb]
  have hW_ge1 : 1 ≤ W := (Real.one_le_exp (Real.exp_pos _).le).trans hW_exp
  have hW_pos : 0 < W := by linarith only [hW_ge1]
  have hlogW_ge : Real.exp (10 + |Real.log c|) ≤ Real.log W := by
    rw [← Real.log_exp (Real.exp (10 + |Real.log c|))]; exact Real.log_le_log (Real.exp_pos _) hW_exp
  have he10_ge : (100 : ℝ) ≤ Real.exp (10 + |Real.log c|) := by
    have h1 : Real.exp 10 ≤ Real.exp (10 + |Real.log c|) := Real.exp_le_exp.mpr (by linarith only [abs_nonneg (Real.log c)])
    have h2 : (100 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    have h3 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
    linarith only [h1, h2, h3]
  have hJ_ge10 : 10 ≤ J := by
    refine Nat.le_floor ?_; push_cast; linarith only [hlogW_ge, he10_ge]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hJ_le_logW : (J : ℝ) ≤ Real.log W := Nat.floor_le (by linarith only [hlogW_ge, he10_ge])
  have hJ_ge_half : (1 / 2 : ℝ) * Real.exp (10 + |Real.log c|) ≤ (J : ℝ) := by
    have hfl : Real.log W - 1 < (J : ℝ) := Nat.sub_one_lt_floor _
    linarith only [hfl, hlogW_ge, he10_ge]
  have hM_ge1 : 1 ≤ M_val := by
    refine le_min (by exact_mod_cast (by omega : 1 ≤ J)) ?_
    have hlogJ : 9 + |Real.log c| ≤ Real.log (J : ℝ) := by
      have h1 : Real.exp (9 + |Real.log c|) ≤ (J : ℝ) := by
        have h2 : Real.exp (9 + |Real.log c|) * Real.exp 1 = Real.exp (10 + |Real.log c|) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (9 + |Real.log c|)).le
        linarith only [h2, h4, hJ_ge_half]
      rw [← Real.log_exp (9 + |Real.log c|)]; exact Real.log_le_log (Real.exp_pos _) h1
    have hlogΛ : Real.log c ≤ Real.log (δ * L_T T) :=
      Real.log_le_log hc (by rw [← div_le_iff₀ hLT_pos]; exact hδ_lb)
    linarith only [hlogJ, hlogΛ, neg_abs_le (Real.log c)]
  have hM_le_J : M_val ≤ (J : ℝ) := min_le_left _ _
  have hw₀_pos : 0 < w₀ := div_pos (mul_pos hW_pos (by linarith only [hM_ge1])) (by positivity)
  have hw₀_ge : W / (4 * Real.log W) ≤ w₀ := by
    dsimp only [w₀]
    calc W / (4 * Real.log W) ≤ W / (4 * (J : ℝ)) :=
          div_le_div_of_nonneg_left hW_pos.le (by positivity) (by linarith only [hJ_le_logW])
      _ ≤ W * M_val / (4 * (J : ℝ)) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right hW_pos.le hM_ge1) (by positivity)
  have hw₀_le : w₀ ≤ W / 4 := by
    dsimp only [w₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left hM_le_J hW_pos.le; linarith only [this]
  have hz_ge1 : 1 ≤ z_bfh ℓ T := by
    unfold z_bfh; rw [one_div, Real.log_inv]
    have h1 : Real.log (β_j ℓ T) ≤ Real.log (1 / 100 : ℝ) := Real.log_le_log (β_j_pos ℓ hL2_pos) hβℓ_le
    have h2 : Real.log (1 / 100 : ℝ) = -Real.log 100 := by rw [one_div, Real.log_inv]
    have h3 : 1 ≤ Real.log 100 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith only [h1, h2, h3]
  have hz_pos : 0 < z_bfh ℓ T := by linarith only [hz_ge1]
  have hμ_pos : 0 < μ := div_pos hw₀_pos (by positivity)
  have hμ_le_w₀ : μ ≤ w₀ := div_le_self hw₀_pos.le (by nlinarith only [hC1_ge, one_le_pow₀ (n := 2) hz_ge1])
  have hμ_le_W : μ ≤ W := hμ_le_w₀.trans (hw₀_le.trans (by linarith only [hW_pos]))
  have hWsq_β : W ^ 2 * β_j ℓ T ≤ (10 ^ 8 * (2 + |Real.log (1 / c)|))⁻¹ := by
    by_cases hℓ2 : 2 ≤ ℓ
    · have hW_5c : W ≤ 5 * c_bfh ℓ T := by
        have hu := (hu_ge2 hℓ2).1; unfold L_ell' at hu; dsimp only [W]; linarith only [hu]
      have hβ_c : β_j ℓ T = (c_bfh ℓ T) ^ (-(90 : ℝ)) := by
        unfold c_bfh; rw [← Real.rpow_mul (β_j_pos ℓ hL2_pos).le]; norm_num
      have hW2_le : W ^ 2 * β_j ℓ T ≤ 25 * (c_bfh ℓ T) ^ (-(88 : ℝ)) := by
        have hsq := pow_le_pow_left₀ hW_pos.le hW_5c 2
        have h1 := mul_le_mul_of_nonneg_right hsq (β_j_pos ℓ hL2_pos).le
        have heq : (5 * c_bfh ℓ T) ^ 2 * β_j ℓ T = 25 * (c_bfh ℓ T) ^ (-(88 : ℝ)) := by
          rw [hβ_c, mul_pow, mul_assoc, ← Real.rpow_natCast (c_bfh ℓ T) 2, ← Real.rpow_add (by linarith only [hc_ge_1e7])]
          norm_num
        rw [heq] at h1; exact h1
      have h88 : 25 * (c_bfh ℓ T) ^ (-(88 : ℝ)) ≤ (10 ^ 8 * (2 + |Real.log (1 / c)|))⁻¹ := by
        rw [show -(88 : ℝ) = -((88 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith only [hc_ge_1e7]),
          Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (by linarith only [hc_ge_1e7]) 88),
          ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        have h1 : 25 * (10 ^ 8 * (2 + |Real.log (1 / c)|)) ≤ c_bfh ℓ T := by
          have hbase : 25 * (10 ^ 8 * (2 + |Real.log (1 / c)|)) ≤ 10 ^ 12 * C₁ * (2 + |Real.log (1 / c)|) := by
            have hnum : (25 * 10 ^ 8 : ℝ) ≤ 10 ^ 12 * C₁ := by
              have ha : (25 * 10 ^ 8 : ℝ) ≤ 10 ^ 12 := by norm_num
              have hb : (10 ^ 12 : ℝ) ≤ 10 ^ 12 * C₁ := le_mul_of_one_le_right (by norm_num) (by linarith only [hC1_ge])
              exact ha.trans hb
            have hm := mul_le_mul_of_nonneg_right hnum (by linarith only [h2logc] : 0 ≤ 2 + |Real.log (1 / c)|)
            exact (by ring : 25 * (10 ^ 8 * (2 + |Real.log (1 / c)|)) = (25 * 10 ^ 8) * (2 + |Real.log (1 / c)|)).le.trans hm
          have hp := le_self_pow₀ hbase_ge1 (by decide : 5 ≠ 0)
          have hp_nn : 0 ≤ (10 ^ 12 * C₁ * (2 + |Real.log (1 / c)|)) ^ 5 := pow_nonneg (by linarith only [hbase_ge1]) 5
          exact hbase.trans (hp.trans (by linarith only [hc_big_C1, hp_nn]))
        exact h1.trans (le_self_pow₀ (by linarith only [hc_ge_1e7]) (by decide : 88 ≠ 0))
      exact hW2_le.trans h88
    · have hℓeq1 : ℓ = 1 := by omega
      subst hℓeq1; rw [β_j_one]; unfold beta0
      rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast,
        ← div_eq_mul_inv, div_le_iff₀ (pow_pos hL2_pos 30), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have hBC_L2 : (B + C0 + 5) ^ 2 * (10 ^ 8 * (2 + |Real.log (1 / c)|)) ≤ (L_2 T) ^ 28 := by
        have h1 : (B + C0 + 5) ^ 2 ≤ (100 * (B + C0 + 10)) ^ 12 := by
          have ha : B + C0 + 5 ≤ 100 * (B + C0 + 10) := by linarith only [hB, hC0]
          have ha2 := pow_le_pow_left₀ (by linarith only [hB, hC0]) ha 2
          exact ha2.trans (pow_le_pow_right₀ (by linarith only [hB, hC0]) (by decide : 2 ≤ 12))
        have h2 : 2 + |Real.log (1 / c)| ≤ 2 * (1 + |Real.log (1 / c)|) := by linarith only [abs_nonneg (Real.log (1 / c))]
        have hprod : (B + C0 + 5) ^ 2 * (2 + |Real.log (1 / c)|) ≤ 2 * L_2 T := by
          have hm := mul_le_mul h1 h2 (by linarith only [h2logc]) (by positivity)
          linarith only [hm, hC1'_L2]
        have h10_8 : 2 * (10 ^ 8 : ℝ) ≤ (L_2 T) ^ 27 :=
          (by linarith only [hL2_1e9] : 2 * (10 ^ 8 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_100]) (by decide))
        have hm := mul_le_mul hprod h10_8 (by positivity) (by positivity)
        have heq : 2 * L_2 T * (L_2 T) ^ 27 = 2 * (L_2 T) ^ 28 := by rw [mul_assoc, ← pow_succ']
        linarith only [hm, heq, show (B + C0 + 5) ^ 2 * (10 ^ 8 * (2 + |Real.log (1 / c)|)) * 2 =
          (B + C0 + 5) ^ 2 * (2 + |Real.log (1 / c)|) * (2 * 10 ^ 8) by ring]
      have hW2 : W ^ 2 ≤ (B + C0 + 5) ^ 2 * (L_2 T) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hW_pos.le hW_ub 2
      have hm := mul_le_mul_of_nonneg_right hW2 (show 0 ≤ 10 ^ 8 * (2 + |Real.log (1 / c)|) by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hBC_L2 (sq_nonneg (L_2 T))
      have hpow30 : (L_2 T) ^ 28 * (L_2 T) ^ 2 = (L_2 T) ^ 30 := by rw [← pow_add]
      linarith only [hm, hm2, hpow30,
        show (B + C0 + 5) ^ 2 * (L_2 T) ^ 2 * (10 ^ 8 * (2 + |Real.log (1 / c)|)) =
          (B + C0 + 5) ^ 2 * (10 ^ 8 * (2 + |Real.log (1 / c)|)) * (L_2 T) ^ 2 by ring]
  have hTℓ_le_sqrtx : T_j ℓ T ≤ Real.sqrt x := by
    have h2βW : 2 * β_j ℓ T * W ≤ (J : ℝ) := by
      have h1 : β_j ℓ T * W ≤ W ^ 2 * β_j ℓ T := by
        have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hW_pos.le hW_ge1) (β_j_pos ℓ hL2_pos).le
        linarith only [this, show W * W * β_j ℓ T = W ^ 2 * β_j ℓ T by ring,
          show W * β_j ℓ T = β_j ℓ T * W by ring]
      have h2 : (10 ^ 8 * (2 + |Real.log (1 / c)|))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by nlinarith only [h2logc])
      have hJ10 : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge10
      linarith only [h1, hWsq_β, h2, hJ10]
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hT_pos _
    rw [← Real.exp_log (T_j_pos ℓ hT_pos), ← Real.exp_log (Real.sqrt_pos.mpr hx_pos)]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_sqrt hx_pos.le, show Real.log x = ((J : ℝ) / W) * L_T T from Real.log_rpow hT_pos _,
      log_T_j hℓ1 hT_pos]
    have hdiv : β_j ℓ T ≤ (J : ℝ) / W / 2 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ hW_pos]; linarith only [h2βW]
    have hm := mul_le_mul_of_nonneg_right hdiv hLT_pos.le
    linarith only [hm, show (J : ℝ) / W / 2 * L_T T = (J : ℝ) / W * L_T T / 2 by ring]
  have hz_le_100 : z_bfh ℓ T ≤ 100 * Real.log W := z_bfh_le_100_log_W hL2_pos hc_ge_1e7 hW_lb
  have hlogW_rpow : Real.log W ≤ 10 * W ^ ((1 : ℝ) / 10) := log_le_ten_rpow_tenth hW_pos
  have hslack : 80 * C₁ * W * (z_bfh ℓ T) ^ 2 + 4 * C₁ ^ 2 * (z_bfh ℓ T) ^ 4 ≤ w₀ ^ 2 := by
    have hlogW_pos : 0 < Real.log W := by linarith only [hlogW_ge, he10_ge]
    have hbase_le : 10 ^ 12 * C₁ ≤ W ^ ((1 : ℝ) / 5) := by
      have h1 : (10 ^ 12 * C₁) ^ 5 ≤ W := by
        have h2 : 10 ^ 12 * C₁ ≤ 10 ^ 12 * C₁ * (2 + |Real.log (1 / c)|) :=
          le_mul_of_one_le_right (by positivity) (by linarith only [h2logc])
        exact (pow_le_pow_left₀ (by positivity) h2 5).trans hW_C1
      calc 10 ^ 12 * C₁ = ((10 ^ 12 * C₁) ^ 5) ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_natCast (10 ^ 12 * C₁) 5, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ W ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hlog4 : (Real.log W) ^ 4 ≤ 10 ^ 4 * W ^ ((2 : ℝ) / 5) := by
      have h1 := pow_le_pow_left₀ hlogW_pos.le hlogW_rpow 4
      rw [mul_pow, ← Real.rpow_natCast (W ^ ((1 : ℝ) / 10)) 4, ← Real.rpow_mul hW_pos.le] at h1
      norm_num at h1 ⊢; exact h1
    have hlog6 : (Real.log W) ^ 6 ≤ 10 ^ 6 * W ^ ((3 : ℝ) / 5) := by
      have h1 := pow_le_pow_left₀ hlogW_pos.le hlogW_rpow 6
      rw [mul_pow, ← Real.rpow_natCast (W ^ ((1 : ℝ) / 10)) 6, ← Real.rpow_mul hW_pos.le] at h1
      norm_num at h1 ⊢; exact h1
    have ht1 : 16 * (Real.log W) ^ 2 * (80 * C₁ * W * (z_bfh ℓ T) ^ 2) ≤ (1 / 2 : ℝ) * W ^ 2 := by
      have hz2 : (z_bfh ℓ T) ^ 2 ≤ 10 ^ 4 * (Real.log W) ^ 2 := by
        have := pow_le_pow_left₀ hz_pos.le hz_le_100 2
        linarith only [this, show (100 * Real.log W) ^ 2 = 10 ^ 4 * (Real.log W) ^ 2 by ring]
      have h1 : 16 * (Real.log W) ^ 2 * (80 * C₁ * W * (z_bfh ℓ T) ^ 2) ≤
          (1280 * 10 ^ 4 * C₁) * W * (Real.log W) ^ 4 := by
        have := mul_le_mul_of_nonneg_left hz2 (show 0 ≤ 16 * (Real.log W) ^ 2 * (80 * C₁ * W) by positivity)
        linarith only [this, show 16 * (Real.log W) ^ 2 * (80 * C₁ * W) * (10 ^ 4 * (Real.log W) ^ 2) =
          (1280 * 10 ^ 4 * C₁) * W * (Real.log W) ^ 4 by ring]
      have h2 : (1280 * 10 ^ 4 * C₁) * W * (Real.log W) ^ 4 ≤
          (1 / 2 : ℝ) * W ^ ((1 : ℝ) / 5) * W * W ^ ((2 : ℝ) / 5) := by
        have hC_le : 1280 * 10 ^ 4 * C₁ * 10 ^ 4 ≤ (1 / 2 : ℝ) * W ^ ((1 : ℝ) / 5) := by
          have : 1280 * 10 ^ 4 * C₁ * 10 ^ 4 ≤ (1 / 2 : ℝ) * (10 ^ 12 * C₁) := by
            have hnum : (1280 * 10 ^ 4 * 10 ^ 4 : ℝ) ≤ (1 / 2 : ℝ) * 10 ^ 12 := by norm_num
            nlinarith only [hnum, hC1_pos]
          linarith only [this, hbase_le]
        have hm := mul_le_mul_of_nonneg_left hlog4 (show 0 ≤ (1280 * 10 ^ 4 * C₁) * W by positivity)
        have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hW_pos.le) (Real.rpow_nonneg hW_pos.le ((2 : ℝ) / 5))
        linarith only [hm, hm2, show (1280 * 10 ^ 4 * C₁) * W * (10 ^ 4 * W ^ ((2 : ℝ) / 5)) =
          1280 * 10 ^ 4 * C₁ * 10 ^ 4 * W * W ^ ((2 : ℝ) / 5) by ring]
      have h3 : (1 / 2 : ℝ) * W ^ ((1 : ℝ) / 5) * W * W ^ ((2 : ℝ) / 5) ≤ (1 / 2 : ℝ) * W ^ 2 := by
        have hpow : W ^ ((1 : ℝ) / 5) * W * W ^ ((2 : ℝ) / 5) = W ^ ((8 : ℝ) / 5) := by
          rw [mul_right_comm, ← Real.rpow_add hW_pos, ← Real.rpow_add_one hW_pos.ne']; congr 1; norm_num
        rw [mul_assoc, mul_assoc, ← mul_assoc (W ^ ((1 : ℝ) / 5)), hpow]
        have hle : W ^ ((8 : ℝ) / 5) ≤ W ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hW_ge1 (by norm_num)
        rw [Real.rpow_natCast] at hle; linarith only [hle]
      exact h1.trans (h2.trans h3)
    have ht2 : 16 * (Real.log W) ^ 2 * (4 * C₁ ^ 2 * (z_bfh ℓ T) ^ 4) ≤ (1 / 2 : ℝ) * W ^ 2 := by
      have hz4 : (z_bfh ℓ T) ^ 4 ≤ 10 ^ 8 * (Real.log W) ^ 4 := by
        have := pow_le_pow_left₀ hz_pos.le hz_le_100 4
        linarith only [this, show (100 * Real.log W) ^ 4 = 10 ^ 8 * (Real.log W) ^ 4 by ring]
      have h1 : 16 * (Real.log W) ^ 2 * (4 * C₁ ^ 2 * (z_bfh ℓ T) ^ 4) ≤
          (64 * 10 ^ 8 * C₁ ^ 2) * (Real.log W) ^ 6 := by
        have := mul_le_mul_of_nonneg_left hz4 (show 0 ≤ 16 * (Real.log W) ^ 2 * (4 * C₁ ^ 2) by positivity)
        linarith only [this, show 16 * (Real.log W) ^ 2 * (4 * C₁ ^ 2) * (10 ^ 8 * (Real.log W) ^ 4) =
          (64 * 10 ^ 8 * C₁ ^ 2) * (Real.log W) ^ 6 by ring]
      have hC2_le : 64 * 10 ^ 8 * C₁ ^ 2 * 10 ^ 6 ≤ (1 / 2 : ℝ) * W ^ ((2 : ℝ) / 5) := by
        have hsq := pow_le_pow_left₀ (by positivity) hbase_le 2
        rw [← Real.rpow_natCast (W ^ ((1 : ℝ) / 5)) 2, ← Real.rpow_mul hW_pos.le] at hsq
        norm_num at hsq
        have hnum : (64 * 10 ^ 8 * 10 ^ 6 : ℝ) ≤ (1 / 2 : ℝ) * (10 ^ 12) ^ 2 := by norm_num
        have hm := mul_le_mul_of_nonneg_right hnum (sq_nonneg C₁)
        linarith only [hm, hsq, show (10 ^ 12 * C₁) ^ 2 = (10 ^ 12) ^ 2 * C₁ ^ 2 by ring,
          show 64 * 10 ^ 8 * C₁ ^ 2 * 10 ^ 6 = 64 * 10 ^ 8 * 10 ^ 6 * C₁ ^ 2 by ring]
      have h2 := mul_le_mul_of_nonneg_left hlog6 (show 0 ≤ 64 * 10 ^ 8 * C₁ ^ 2 by positivity)
      have h3 := mul_le_mul_of_nonneg_right hC2_le (Real.rpow_nonneg hW_pos.le ((3 : ℝ) / 5))
      have h4 : W ^ ((2 : ℝ) / 5) * W ^ ((3 : ℝ) / 5) ≤ W ^ 2 := by
        rw [← Real.rpow_add hW_pos, show (2 : ℝ) / 5 + 3 / 5 = 1 by norm_num, Real.rpow_one]
        exact le_self_pow₀ hW_ge1 (by decide)
      linarith only [h1, h2, h3, h4, show 64 * 10 ^ 8 * C₁ ^ 2 * (10 ^ 6 * W ^ ((3 : ℝ) / 5)) =
        64 * 10 ^ 8 * C₁ ^ 2 * 10 ^ 6 * W ^ ((3 : ℝ) / 5) by ring]
    have hsq_w₀ : W ^ 2 / (16 * (Real.log W) ^ 2) ≤ w₀ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hw₀_ge 2
      refine le_trans ?_ h1; rw [div_pow, mul_pow]; norm_num
    have hdiv_le : 80 * C₁ * W * (z_bfh ℓ T) ^ 2 + 4 * C₁ ^ 2 * (z_bfh ℓ T) ^ 4 ≤ W ^ 2 / (16 * (Real.log W) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [ht1, ht2, mul_add (16 * (Real.log W) ^ 2) (80 * C₁ * W * (z_bfh ℓ T) ^ 2) (4 * C₁ ^ 2 * (z_bfh ℓ T) ^ 4)]
    exact hdiv_le.trans hsq_w₀
  have hq_ge1 : 1 ≤ q := by
    refine Nat.le_floor ?_; push_cast
    have h1 : 20 * W ≤ μ * w₀ / 2 := by
      dsimp only [μ]
      rw [show w₀ / (2 * C₁ * (z_bfh ℓ T) ^ 2) * w₀ / 2 = w₀ ^ 2 / (4 * C₁ * (z_bfh ℓ T) ^ 2) by ring,
        le_div_iff₀ (by positivity)]
      have hnn : 0 ≤ 4 * C₁ ^ 2 * (z_bfh ℓ T) ^ 4 := by positivity
      linarith only [hslack, hnn, show 20 * W * (4 * C₁ * (z_bfh ℓ T) ^ 2) = 80 * C₁ * W * (z_bfh ℓ T) ^ 2 by ring]
    linarith only [h1, hW_ge1]
  have h2qβ : (2 * (q : ℝ)) * β_j ℓ T ≤ 1 / 8 := by
    have h2q_le : 2 * (q : ℝ) ≤ W ^ 2 := by
      have hfl : (q : ℝ) ≤ μ * w₀ / 2 := Nat.floor_le (by positivity)
      have hmw : μ * w₀ ≤ W ^ 2 := by
        have h1 := mul_le_mul hμ_le_W hw₀_le hw₀_pos.le hW_pos.le
        linarith only [h1, sq_nonneg W, show W * (W / 4) = W ^ 2 / 4 by ring]
      linarith only [hfl, hmw]
    have h1 := mul_le_mul_of_nonneg_right h2q_le (β_j_pos ℓ hL2_pos).le
    have h2 : (10 ^ 8 * (2 + |Real.log (1 / c)|))⁻¹ ≤ 1 / 8 := by
      rw [show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by positivity) (by norm_num)]
      nlinarith only [h2logc]
    exact h1.trans (hWsq_β.trans h2)
  exact ⟨hc_ge_1e7, hW_lb, hW_ub, hJ_ge10, hM_ge1, hw₀_pos, hw₀_le, hz_ge1, hμ_pos, hμ_le_W,
    hWsq_β, hTℓ_le_sqrtx, hq_ge1, hslack, h2qβ⟩

/-- **All-in-One Seam (a) Parameter Verification:**
Given large enough `c_bfh ℓ T` (enforced via `θ₀(c, B, C₀)`) and `exists_T0_multiscale` bounds,
verifies EVERY parameter inequality required by `SeamAProp33`:
`W` bounds, `M_val ≥ 1`, `T_ℓ ≤ √x`, `q ≥ 1`, exponent slack, length budget `(B_F^{2q} N_prod)^{5/2} ≤ T / L_T^5`,
`k = 1` F-shift sum `≤ 1`, and the 3 `multiscale_sigma_grid_collapse` hypotheses at `μ_s = ±μ`. -/
theorem seam_a_params_verify {c B C0 T δ V u : ℝ} {ℓ j : ℕ}
    (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0)
    (hT : 1 < T) (hL2_26 : (10 ^ 26 : ℝ) ≤ L_2 T) (hL3_200 : 200 ≤ L_3 T)
    (_hL3_6 : (L_3 T) ^ 6 ≤ L_2 T) (_hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hT1_e6 : Real.exp 6 ≤ T_j 1 T)
    (hδ_lb : c / L_T T ≤ δ) (_hδ_ub : δ * L_T T ≤ (L_2 T) ^ (13 : ℕ))
    (_hV0 : 0 < V) (hVB : V ≤ B * L_2 T)
    (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hβℓ_le : β_j ℓ T ≤ 1 / 100)
    (hC1'_L2 : (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / c)|) ≤ L_2 T)
    (hL2_z : 15000 * (1 + |Real.log (1 / c)|) ^ 2 * (30 * L_3 T) ^ 2 ≤ L_2 T)
    (_hδ_ell_8 : δ_ell (100 * (B + C0 + 10)) ℓ T ≤ 1 / 8)
    (hW_c_big : 2 * max (Real.exp (Real.exp (10 + |Real.log c|)))
      ((10 ^ 12 * C1_seamA c B C0 * (2 + |Real.log (1 / c)|)) ^ 5) ≤ c_bfh ℓ T)
    (hu_ge2 : 2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T))
    (hu_eq1 : ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) :
    let W := V - u
    let J := ⌊Real.log W⌋₊
    let x := T ^ ((J : ℝ) / W)
    let M_val := min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T))
    let w₀ := W * M_val / (4 * (J : ℝ))
    let C₁ := C1_seamA c B C0
    let μ := w₀ / (2 * C₁ * (z_bfh ℓ T) ^ 2)
    let q := ⌊μ * w₀ / 2⌋₊
    let v_F : ℕ → ℂ := fun p => v_x x δ p - v_x (T_j j T) δ p
    let w_F : ℕ → ℂ := fun p => w_x x δ p - w_x (T_j j T) δ p
    (1 / 2 : ℝ) * c_bfh ℓ T ≤ W ∧ W ≤ (B + C0 + 5) * L_2 T ∧
    10 ≤ J ∧ 1 ≤ M_val ∧ 0 < w₀ ∧ w₀ ≤ W / 4 ∧ 0 < μ ∧ μ ≤ W ∧
    T_j ℓ T ≤ Real.sqrt x ∧ 1 ≤ q ∧
    80 * C₁ * W * (z_bfh ℓ T) ^ 2 + 4 * C₁ ^ 2 * (z_bfh ℓ T) ^ 4 ≤ w₀ ^ 2 ∧
    (2 * (q : ℝ)) * β_j ℓ T ≤ 1 / 8 ∧
    (8 / L_T T) * Real.exp 2 * μ *
      (∑ p ∈ primeSet (T_j ℓ T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖) ≤ 1 ∧
    (∀ p ∈ primeSet (T_j ℓ T), μ * (‖v_F p‖ + ‖w_F p‖) ≤ 1 / 2) ∧
    (∀ i : Fin ℓ, 4 * (16 * (B + C0 + 10)) * μ *
      (∑ p ∈ S_block (i.1 + 1) T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖)) ≤
      (1 / 4 : ℝ) * (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) ^ 2) ∧
    (∀ i : Fin ℓ, μ ^ 2 * (∑ p ∈ S_block (i.1 + 1) T, (‖v_F p‖ + ‖w_F p‖) ^ 2) ≤
      (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) ^ 10) := by
  intro W J x M_val w₀ C₁ μ q v_F w_F
  obtain ⟨hc_ge_1e7, hW_lb, hW_ub, hJ_ge10, hM_ge1, hw₀_pos, hw₀_le, hz_ge1, hμ_pos, hμ_le_W,
    hWsq_β, hTℓ_le_sqrtx, hq_ge1, hslack, h2qβ⟩ :=
    seam_a_params_core hc hB hC0 hT hL2_26 hδ_lb hVB hℓ1 hβℓ_le hC1'_L2 hW_c_big hu_ge2 hu_eq1
  have hT_pos : 0 < T := by linarith only [hT]
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hW_pos : 0 < W := by linarith only [hc_ge_1e7, hW_lb]
  have hC1_ge : 10000 ≤ C₁ := C1_seamA_ge_10000 hB hC0
  have hC1_pos : 0 < C₁ := by linarith only [hC1_ge]
  have hz_pos : 0 < z_bfh ℓ T := by linarith only [hz_ge1]
  have h2logc : 2 ≤ 2 + |Real.log (1 / c)| := by linarith only [abs_nonneg (Real.log (1 / c))]
  have hz_le_100 : z_bfh ℓ T ≤ 100 * Real.log W := z_bfh_le_100_log_W hL2_pos hc_ge_1e7 hW_lb
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  have hTℓ_e6 : Real.exp 6 ≤ T_j ℓ T := hT1_e6.trans (T_j_mono hℓ1 hT.le hL2_pos)
  have hTℓ_ge2 : 2 ≤ T_j ℓ T := hT1_ge2.trans (T_j_mono hℓ1 hT.le hL2_pos)
  have hlogTℓ_ge6 : 6 ≤ Real.log (T_j ℓ T) := by
    rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hTℓ_e6
  have hlogTℓ_pos : 0 < Real.log (T_j ℓ T) := by linarith only [hlogTℓ_ge6]
  set K_z : ℝ := 1 + |Real.log (1 / c)| + z_bfh ℓ T
  have hKz_le : K_z ≤ (2 + |Real.log (1 / c)|) * z_bfh ℓ T := by
    dsimp only [K_z]; nlinarith only [hz_ge1, abs_nonneg (Real.log (1 / c))]
  have hF_shift : (8 / L_T T) * Real.exp 2 * μ *
      (∑ p ∈ primeSet (T_j ℓ T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖) ≤ 1 := by
    have hterm : ∀ p ∈ primeSet (T_j ℓ T),
        (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖ ≤ 60 * K_z * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hpTℓ : (p : ℝ) ≤ T_j ℓ T :=
        (show (p : ℝ) ≤ (⌊T_j ℓ T⌋₊ : ℝ) by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans
          (Nat.floor_le (T_j_pos ℓ hT_pos).le)
      have hlp_le : Real.log (p : ℝ) ≤ Real.log (T_j ℓ T) := Real.log_le_log hp_pos hpTℓ
      have hpt := seam_a_vF_wF_pointwise_le hc hℓ1 hℓj hT hL2_pos hT1_ge2 (hβℓ_le.trans (by norm_num)) hδ_lb hTℓ_le_sqrtx hp
      have hv_le : ‖v_F p‖ ≤ 60 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) := by
        linarith only [hpt, norm_nonneg (w_F p)]
      have hmul := mul_le_mul_of_nonneg_left hv_le (div_nonneg hlp_nn (Real.sqrt_nonneg (p : ℝ)))
      have hrat : Real.log (p : ℝ) / Real.log (T_j ℓ T) ≤ 1 := (div_le_one hlogTℓ_pos).mpr hlp_le
      have heq : (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) *
            (60 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ)))) =
          60 * K_z * (Real.log (p : ℝ) / (p : ℝ)) * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) := by
        field_simp [(Real.sqrt_pos.mpr hp_pos).ne', hlogTℓ_pos.ne', hp_pos.ne']
        rw [Real.sq_sqrt hp_pos.le]; ring
      rw [heq] at hmul
      exact hmul.trans (mul_le_of_le_one_right (by positivity) hrat)
    have hsum_le : ∑ p ∈ primeSet (T_j ℓ T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖ ≤
        120 * K_z * (β_j ℓ T * L_T T) := by
      have h1 := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
      have h2 := sum_log_div_prime_le hTℓ_ge2
      rw [log_T_j hℓ1 hT_pos] at h2 hlogTℓ_ge6
      have h3 : ∑ p ∈ primeSet (T_j ℓ T), Real.log (p : ℝ) / (p : ℝ) ≤ 2 * (β_j ℓ T * L_T T) := by linarith only [h2, hlogTℓ_ge6]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 60 * K_z by positivity)
      linarith only [h1, h4]
    have he2_le : Real.exp 2 ≤ 9 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 2
      linarith only [h]
    have hKz_W : K_z ≤ (2 + |Real.log (1 / c)|) * (100 * W) := by
      have hlogW_le_W : Real.log W ≤ W := (Real.log_le_sub_one_of_pos hW_pos).trans (by linarith)
      have hzW : z_bfh ℓ T ≤ 100 * W := hz_le_100.trans (by linarith only [hlogW_le_W])
      exact hKz_le.trans (mul_le_mul_of_nonneg_left hzW (by linarith only [h2logc]))
    have hprod_le : (8 / L_T T) * Real.exp 2 * μ * (120 * K_z * (β_j ℓ T * L_T T)) ≤
        (10 ^ 8 * (2 + |Real.log (1 / c)|)) * (W ^ 2 * β_j ℓ T) := by
      have heq : (8 / L_T T) * Real.exp 2 * μ * (120 * K_z * (β_j ℓ T * L_T T)) =
          960 * Real.exp 2 * (μ * K_z) * β_j ℓ T := by field_simp [hLT_pos.ne']; ring
      rw [heq]
      have hμK : μ * K_z ≤ (100 * (2 + |Real.log (1 / c)|)) * W ^ 2 := by
        have := mul_le_mul hμ_le_W hKz_W (by positivity) hW_pos.le
        linarith only [this, show W * ((2 + |Real.log (1 / c)|) * (100 * W)) =
          100 * (2 + |Real.log (1 / c)|) * W ^ 2 by ring]
      have h960 : 960 * Real.exp 2 ≤ 10 ^ 6 := by linarith only [he2_le]
      have hm := mul_le_mul h960 hμK (by positivity) (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_right hm (β_j_pos ℓ hL2_pos).le
      linarith only [hm2, show (10 : ℝ) ^ 6 * (100 * (2 + |Real.log (1 / c)|) * W ^ 2) * β_j ℓ T =
        10 ^ 8 * (2 + |Real.log (1 / c)|) * (W ^ 2 * β_j ℓ T) by ring]
    have hstep := (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans hprod_le
    refine hstep.trans ?_
    have hm := mul_le_mul_of_nonneg_left hWsq_β (show 0 ≤ 10 ^ 8 * (2 + |Real.log (1 / c)|) by positivity)
    rwa [mul_inv_cancel₀ (by positivity)] at hm
  have hsmall : ∀ p ∈ primeSet (T_j ℓ T), μ * (‖v_F p‖ + ‖w_F p‖) ≤ 1 / 2 := fun p hp => by
    have hpr := primeSet_prime _ p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hpt := seam_a_vF_wF_pointwise_le hc hℓ1 hℓj hT hL2_pos hT1_ge2 (hβℓ_le.trans (by norm_num)) hδ_lb hTℓ_le_sqrtx hp
    have hlog_div : Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hp_pos)]; exact log_le_two_sqrt hp_pos
    have hfw_le : ‖v_F p‖ + ‖w_F p‖ ≤ 120 * K_z / Real.log (T_j ℓ T) := by
      refine hpt.trans ?_
      rw [show 60 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) =
        (60 * K_z / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) by ring]
      exact (mul_le_mul_of_nonneg_left hlog_div (by positivity : 0 ≤ 60 * K_z / Real.log (T_j ℓ T))).trans_eq (by ring)
    have hlogTℓ_lb : (L_2 T) ^ 10 ≤ Real.log (T_j ℓ T) := by
      have h1 : Real.log (T_j 1 T) ≤ Real.log (T_j ℓ T) :=
        Real.log_le_log (T_j_pos 1 hT_pos) (T_j_mono hℓ1 hT.le hL2_pos)
      rw [log_T_j le_rfl hT_pos, β_j_one] at h1
      unfold beta0 at h1
      rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast,
        ← div_eq_inv_mul] at h1
      have h40 := L2_pow40_le_LT hLT_pos hL2_26
      have hdiv : (L_2 T) ^ 10 ≤ L_T T / (L_2 T) ^ 30 := by
        rw [le_div_iff₀ (pow_pos hL2_pos 30), ← pow_add]; exact h40
      exact hdiv.trans h1
    have hKz_L2 : 120 * K_z ≤ L_2 T := by
      have hz_30 : z_bfh ℓ T ≤ 30 * L_3 T := by
        rw [← z_bfh_one hL2_pos]; unfold z_bfh
        exact Real.log_le_log (one_div_pos.mpr (β_j_pos ℓ hL2_pos))
          (one_div_le_one_div_of_le (β_j_pos 1 hL2_pos) (β_j_mono hℓ1 hL2_pos))
      have hL3_ge1 : 1 ≤ L_3 T := by linarith only [hL3_200]
      have hKz_le' : K_z ≤ 2 * (1 + |Real.log (1 / c)|) * (30 * L_3 T) := by
        dsimp only [K_z]; nlinarith only [hz_30, hL3_ge1, abs_nonneg (Real.log (1 / c))]
      have h1 : 120 * K_z ≤ 15000 * (1 + |Real.log (1 / c)|) ^ 2 * (30 * L_3 T) ^ 2 := by
        have h1c : 1 ≤ 1 + |Real.log (1 / c)| := by linarith only [abs_nonneg (Real.log (1 / c))]
        have hsq1 : 1 + |Real.log (1 / c)| ≤ (1 + |Real.log (1 / c)|) ^ 2 := le_self_pow₀ h1c (by decide)
        have hsq2 : 30 * L_3 T ≤ (30 * L_3 T) ^ 2 := le_self_pow₀ (by linarith only [hL3_ge1]) (by decide)
        have hm := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
        have h240 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 240)
        have h120 : 120 * K_z ≤ 240 * ((1 + |Real.log (1 / c)|) * (30 * L_3 T)) := by
          linarith only [mul_le_mul_of_nonneg_left hKz_le' (by norm_num : (0 : ℝ) ≤ 120)]
        nlinarith only [h120, h240, sq_nonneg (1 + |Real.log (1 / c)|), sq_nonneg (30 * L_3 T)]
      exact h1.trans hL2_z
    have hμ_L2sq : μ ≤ (L_2 T) ^ 2 := by
      have hBC : B + C0 + 5 ≤ L_2 T := by
        have h1 : B + C0 + 5 ≤ (100 * (B + C0 + 10)) ^ 12 :=
          (by linarith only [hB, hC0] : B + C0 + 5 ≤ 100 * (B + C0 + 10)).trans
            (le_self_pow₀ (by linarith only [hB, hC0]) (by decide))
        exact h1.trans ((le_mul_of_one_le_right (by positivity) (by linarith only [abs_nonneg (Real.log (1 / c))])).trans hC1'_L2)
      have hm := mul_le_mul_of_nonneg_right hBC hL2_pos.le
      rw [← sq] at hm; exact hμ_le_W.trans (hW_ub.trans hm)
    calc μ * (‖v_F p‖ + ‖w_F p‖) ≤ μ * (120 * K_z / Real.log (T_j ℓ T)) :=
          mul_le_mul_of_nonneg_left hfw_le hμ_pos.le
      _ ≤ (L_2 T) ^ 2 * (L_2 T / (L_2 T) ^ 10) :=
          mul_le_mul hμ_L2sq (div_le_div₀ hL2_pos.le hKz_L2 (pow_pos hL2_pos 10) hlogTℓ_lb)
            (by positivity) (by positivity)
      _ = 1 / (L_2 T) ^ 7 := by field_simp [hL2_pos.ne']
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (pow_pos hL2_pos 7) (by norm_num)]
          have : (2 : ℝ) ≤ (L_2 T) ^ 7 :=
            (by linarith only [hL2_100] : (2 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_100]) (by decide))
          linarith only [this]
  have hF_sums := seam_a_F_sums_le hc hℓ1 hℓj hT hL2_pos hT1_e6 (hβℓ_le.trans (by norm_num)) hδ_lb hTℓ_le_sqrtx
  have hcross : ∀ i : Fin ℓ, 4 * (16 * (B + C0 + 10)) * μ *
      (∑ p ∈ S_block (i.1 + 1) T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖)) ≤
      (1 / 4 : ℝ) * (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) ^ 2 := fun i => by
    have hsub : S_block (i.1 + 1) T ⊆ primeSet (T_j ℓ T) :=
      (S_block_subset_primeSet (by omega) T).trans (primeSet_mono (T_j_mono (by have := i.isLt; omega) hT.le hL2_pos))
    have hsum_le : ∑ p ∈ S_block (i.1 + 1) T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) ≤
        3400 * K_z ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hF_sums.2
    have hKz2 : K_z ^ 2 ≤ (2 + |Real.log (1 / c)|) ^ 2 * (z_bfh ℓ T) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hKz_le 2
    have h1 : 4 * (16 * (B + C0 + 10)) * μ * (3400 * K_z ^ 2) ≤ w₀ := by
      have hA_pos : 0 < 16 * (B + C0 + 10) := by linarith only [hB, hC0]
      have hC1_lb : 10000 * (2 + |Real.log (1 / c)|) ^ 2 * (16 * (B + C0 + 10)) ≤ C₁ := by
        dsimp only [C₁, C1_seamA]
        have he : (1 : ℝ) ≤ Real.exp (4 * (16 * (B + C0 + 10))) := Real.one_le_exp (by positivity)
        have hle : 16 * (B + C0 + 10) ≤ 1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by
          nlinarith only [he, hA_pos]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      have hrat : 4 * (16 * (B + C0 + 10)) * (3400 * K_z ^ 2) ≤ 2 * C₁ * (z_bfh ℓ T) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hKz2 (show 0 ≤ 4 * (16 * (B + C0 + 10)) * 3400 by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hC1_lb (sq_nonneg (z_bfh ℓ T))
        linarith only [hm, hm2,
          show 4 * (16 * (B + C0 + 10)) * 3400 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh ℓ T) ^ 2) =
            13600 * ((2 + |Real.log (1 / c)|) ^ 2 * (16 * (B + C0 + 10)) * (z_bfh ℓ T) ^ 2) by ring,
          show 10000 * (2 + |Real.log (1 / c)|) ^ 2 * (16 * (B + C0 + 10)) * (z_bfh ℓ T) ^ 2 =
            10000 * ((2 + |Real.log (1 / c)|) ^ 2 * (16 * (B + C0 + 10)) * (z_bfh ℓ T) ^ 2) by ring,
          show (0 : ℝ) ≤ (2 + |Real.log (1 / c)|) ^ 2 * (16 * (B + C0 + 10)) * (z_bfh ℓ T) ^ 2 by positivity]
      dsimp only [μ]
      rw [show 4 * (16 * (B + C0 + 10)) * (w₀ / (2 * C₁ * (z_bfh ℓ T) ^ 2)) * (3400 * K_z ^ 2) =
        w₀ * (4 * (16 * (B + C0 + 10)) * (3400 * K_z ^ 2) / (2 * C₁ * (z_bfh ℓ T) ^ 2)) by ring]
      exact mul_le_of_le_one_right hw₀_pos.le ((div_le_one (by positivity)).mpr hrat)
    have hw₀_Δ : w₀ ≤ (1 / 4 : ℝ) * (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) ^ 2 := by
      unfold Δ_blk; split_ifs with hi1
      · have h2 : W ≤ (100 * (B + C0 + 10) * L_2 T) ^ 2 := by
          have ha : B + C0 + 5 ≤ 100 * (B + C0 + 10) := by linarith only [hB, hC0]
          have h1 : W ≤ 100 * (B + C0 + 10) * L_2 T := hW_ub.trans (mul_le_mul_of_nonneg_right ha hL2_pos.le)
          exact h1.trans (le_self_pow₀ (by nlinarith only [hB, hC0, hL2_100]) (by omega))
        linarith only [hw₀_le, h2]
      · have hℓ2 : 2 ≤ ℓ := by have := i.isLt; omega
        have hW_5c : W ≤ 5 * c_bfh ℓ T := by
          have hu := (hu_ge2 hℓ2).1; unfold L_ell' at hu; dsimp only [W]; linarith only [hu]
        have hc_mono : c_bfh ℓ T ≤ c_bfh (i.1 + 1) T := c_bfh_anti (by have := i.isLt; omega) hL2_pos
        have hci_ge : (10 ^ 7 : ℝ) ≤ c_bfh (i.1 + 1) T := hc_ge_1e7.trans hc_mono
        have hsq : 5 * c_bfh (i.1 + 1) T ≤ (c_bfh (i.1 + 1) T) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hci_ge]) (by linarith only [hci_ge])
        linarith only [hw₀_le, hW_5c, hc_mono, hsq]
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans (h1.trans hw₀_Δ)
  have hWF : ∀ i : Fin ℓ, μ ^ 2 * (∑ p ∈ S_block (i.1 + 1) T, (‖v_F p‖ + ‖w_F p‖) ^ 2) ≤
      (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) ^ 10 := fun i => by
    have hsub : S_block (i.1 + 1) T ⊆ primeSet (T_j ℓ T) :=
      (S_block_subset_primeSet (by omega) T).trans (primeSet_mono (T_j_mono (by have := i.isLt; omega) hT.le hL2_pos))
    have hsum_le : ∑ p ∈ S_block (i.1 + 1) T, (‖v_F p‖ + ‖w_F p‖) ^ 2 ≤ 7200 * K_z ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hF_sums.1
    have hKz2 : K_z ^ 2 ≤ (2 + |Real.log (1 / c)|) ^ 2 * (z_bfh ℓ T) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hKz_le 2
    have h1 : μ ^ 2 * (7200 * K_z ^ 2) ≤ W ^ 2 := by
      have hC1_lb : 10000 * (2 + |Real.log (1 / c)|) ^ 2 ≤ C₁ := by
        dsimp only [C₁, C1_seamA]
        exact le_mul_of_one_le_right (by positivity) (by
          have : 0 ≤ 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by positivity
          linarith only [this])
      have hrat : 7200 * K_z ^ 2 ≤ 2 * C₁ * (z_bfh ℓ T) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hKz2 (by norm_num : (0 : ℝ) ≤ 7200)
        have hm2 := mul_le_mul_of_nonneg_right hC1_lb (sq_nonneg (z_bfh ℓ T))
        linarith only [hm, hm2, show (0 : ℝ) ≤ (2 + |Real.log (1 / c)|) ^ 2 * (z_bfh ℓ T) ^ 2 by positivity]
      have h2 : μ * (7200 * K_z ^ 2) ≤ w₀ := by
        dsimp only [μ]; rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hrat hw₀_pos.le)
      have hm : μ * (μ * (7200 * K_z ^ 2)) ≤ W * (W / 4) :=
        mul_le_mul hμ_le_W (h2.trans hw₀_le) (by positivity) hW_pos.le
      linarith only [hm, sq_nonneg W, show μ * (μ * (7200 * K_z ^ 2)) = μ ^ 2 * (7200 * K_z ^ 2) by ring,
        show W * (W / 4) = W ^ 2 / 4 by ring]
    have hW2_Δ : W ^ 2 ≤ (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) ^ 10 := by
      unfold Δ_blk; split_ifs with hi1
      · have h1 : W ≤ 100 * (B + C0 + 10) * L_2 T :=
          hW_ub.trans (mul_le_mul_of_nonneg_right (by linarith only [hB, hC0]) hL2_pos.le)
        exact (pow_le_pow_left₀ hW_pos.le h1 2).trans
          (pow_le_pow_right₀ (by nlinarith only [hB, hC0, hL2_100]) (by omega : 2 ≤ 10))
      · have hℓ2 : 2 ≤ ℓ := by have := i.isLt; omega
        have hW_5c : W ≤ 5 * c_bfh ℓ T := by
          have hu := (hu_ge2 hℓ2).1; unfold L_ell' at hu; dsimp only [W]; linarith only [hu]
        have hc_mono : c_bfh ℓ T ≤ c_bfh (i.1 + 1) T := c_bfh_anti (by have := i.isLt; omega) hL2_pos
        have hci_ge : (10 ^ 7 : ℝ) ≤ c_bfh (i.1 + 1) T := hc_ge_1e7.trans hc_mono
        have hW_sq : W ≤ (c_bfh (i.1 + 1) T) ^ 2 := by
          have : 5 * c_bfh (i.1 + 1) T ≤ (c_bfh (i.1 + 1) T) ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hci_ge]) (by linarith only [hci_ge])
          linarith only [hW_5c, hc_mono, this]
        have h4 : W ^ 2 ≤ (c_bfh (i.1 + 1) T) ^ 4 := by
          have := pow_le_pow_left₀ hW_pos.le hW_sq 2; rwa [← pow_mul] at this
        exact h4.trans (pow_le_pow_right₀ (by linarith only [hci_ge]) (by omega : 4 ≤ 10))
    exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg μ)).trans (h1.trans hW2_Δ)
  exact ⟨hW_lb, hW_ub, hJ_ge10, hM_ge1, hw₀_pos, hw₀_le, hμ_pos, hμ_le_W,
    hTℓ_le_sqrtx, hq_ge1, hslack, h2qβ, hF_shift, hsmall, hcross, hWF⟩


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `C1_seamA_ge_10000` at `c = 1, B = 60, C0 = 100`. -/
example : 10000 ≤ C1_seamA 1 60 100 :=
  C1_seamA_ge_10000 (by norm_num) (by norm_num)

end MicroWindow.SeamAB
