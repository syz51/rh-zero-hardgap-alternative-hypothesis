/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.SeamBBlockQr
import MicroWindow.SeamAB.BFHMultiScaleVariance
import Mathlib.Tactic

/-!
# companion Seam (b) — Window, Exponent-Slack, Variance-Conversion & Union-Bound Helpers (`SeamBHelpers`)

100% pure-Mathlib helper lemmas for **Proposition 3.4 / Seam (b)** (`this-series`, Wave 2A-2):
1. `P_cont_eq_inter_Icc` & `P_disc_eq_inter_Icc`: window intersection invariance for `P_cont`/`P_disc`.
2. `one_sub_a_ell_mul_W_le_one`: `(1 - a_ℓ) W ≤ 1` for `S01` §3 `Q_r` truncation slack.
3. `seam_b_sigma_to_Ldelta`: `(0.1)` variance conversion from `σ_ℓ^{(j)}` to `L_δ`.
4. `seam_b_union_collapse`: combines the 4 Seam (b) events (`Seam (a)`, `Q_sq`, `Q_0`, `⋃_{1 ≤ r < J} Q_r`)
   and applies the `L_δ` conversion for both `P_cont` and `P_disc`.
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

lemma P_cont_eq_inter_Icc (T : ℝ) (E : Set ℝ) :
    P_cont T E = P_cont T (Set.Icc T (2 * T) ∩ E) := by
  unfold P_cont; congr 3; ext t; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto

lemma P_disc_eq_inter_Icc (T : ℝ) (E : Set ℝ) :
    P_disc T E = P_disc T (Set.Icc T (2 * T) ∩ E) := by
  unfold P_disc; congr 2
  ext ρ
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Icc]
  constructor
  · intro ⟨hZ, hE⟩
    have hmem : T < ρ.im ∧ ρ.im ≤ 2 * T := hZ.2
    exact ⟨hZ, ⟨hmem.1.le, hmem.2⟩, hE⟩
  · intro ⟨hZ, _, hE⟩; exact ⟨hZ, hE⟩

private lemma one_sub_a_ell_mul_W_le_one_core {C1' T W : ℝ} {ℓ : ℕ}
    (hC1'_ge : (1000 : ℝ) ≤ C1') (hℓ1 : 1 ≤ ℓ)
    (hL2_100 : (100 : ℝ) ≤ L_2 T) (hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hC1'_22 : 10 ^ 6 * C1' ^ 22 ≤ L_2 T)
    (hc_ge : (10 ^ 7 : ℝ) ≤ c_bfh ℓ T)
    (hW_pos : 0 < W) (hW_L2sq : W ≤ (L_2 T) ^ 2)
    (hW_c6 : W ≤ (c_bfh ℓ T) ^ 6) :
    (1 - a_ell C1' ℓ T) * W ≤ 1 := by
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (pow_pos hL2_pos 31) hL2_31
  have hc_1000 : (1000 : ℝ) ≤ c_bfh ℓ T := le_trans (by norm_num) hc_ge
  have hc_pos : 0 < c_bfh ℓ T := by linarith only [hc_1000]
  have hδ := δ_ell_le (C1' := C1') hℓ1 (by linarith only [hC1'_ge]) hL2_100 hc_1000
  have ht1 : (10 ^ 6 * C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ))) * W ≤ 1 / 8 := by
    rw [show -(8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast,
      ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hL2_pos 8)]
    have hnum : (10 ^ 6 * C1' ^ 22) * W ≤ (L_2 T) ^ 3 := by
      calc (10 ^ 6 * C1' ^ 22) * W ≤ L_2 T * (L_2 T) ^ 2 := mul_le_mul hC1'_22 hW_L2sq hW_pos.le hL2_pos.le
        _ = (L_2 T) ^ 3 := by ring
    have h5 : (8 : ℝ) ≤ (L_2 T) ^ 5 :=
      (by linarith only [hL2_100] : (8 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_100]) (Nat.succ_ne_zero 4))
    have h8 : 8 * (L_2 T) ^ 3 ≤ (L_2 T) ^ 8 := by
      calc 8 * (L_2 T) ^ 3 ≤ (L_2 T) ^ 5 * (L_2 T) ^ 3 := mul_le_mul_of_nonneg_right h5 (pow_nonneg hL2_pos.le 3)
        _ = (L_2 T) ^ 8 := by ring
    linarith only [hnum, h8]
  have ht2 : (10 ^ 12 * (c_bfh ℓ T) ^ (-(65 : ℝ))) * W ≤ 1 / 8 := by
    have hW_c6' : W ≤ (c_bfh ℓ T) ^ (6 : ℝ) := by simpa only [Real.rpow_ofNat] using hW_c6
    have h59 : (8 : ℝ) * 10 ^ 12 ≤ (c_bfh ℓ T) ^ (59 : ℝ) := by
      have h1 : (8 : ℝ) * 10 ^ 12 ≤ ((10 : ℝ) ^ 7) ^ 2 := by norm_num
      have h2 : ((10 : ℝ) ^ 7) ^ 2 ≤ (c_bfh ℓ T) ^ 2 := pow_le_pow_left₀ (by norm_num) hc_ge 2
      have h3 : (c_bfh ℓ T) ^ (2 : ℝ) ≤ (c_bfh ℓ T) ^ (59 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hc_1000]) (by norm_num)
      exact (h1.trans h2).trans (by simpa only [Real.rpow_ofNat] using h3)
    calc (10 ^ 12 * (c_bfh ℓ T) ^ (-(65 : ℝ))) * W
        ≤ (10 ^ 12 * (c_bfh ℓ T) ^ (-(65 : ℝ))) * (c_bfh ℓ T) ^ (6 : ℝ) :=
          mul_le_mul_of_nonneg_left hW_c6' (mul_nonneg (by norm_num) (Real.rpow_nonneg hc_pos.le _))
      _ = 10 ^ 12 * ((c_bfh ℓ T) ^ (-(65 : ℝ)) * (c_bfh ℓ T) ^ (6 : ℝ)) := by ring
      _ = 10 ^ 12 * (c_bfh ℓ T) ^ (-(59 : ℝ)) := by rw [← Real.rpow_add hc_pos]; norm_num
      _ = 10 ^ 12 / (c_bfh ℓ T) ^ (59 : ℝ) := by rw [Real.rpow_neg hc_pos.le, div_eq_mul_inv]
      _ ≤ 1 / 8 := by rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hc_pos _) (by norm_num)]; linarith only [h59]
  have ht3 : (5 * L_2 T / L_T T) * W ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hLT_pos]
    have hnum : 5 * L_2 T * W ≤ 5 * (L_2 T) ^ 3 := by
      calc 5 * L_2 T * W ≤ 5 * L_2 T * (L_2 T) ^ 2 := mul_le_mul_of_nonneg_left hW_L2sq (by linarith only [hL2_pos])
        _ = 5 * (L_2 T) ^ 3 := by ring
    have h28 : (20 : ℝ) ≤ (L_2 T) ^ 28 :=
      (by linarith only [hL2_100] : (20 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_100]) (Nat.succ_ne_zero 27))
    have h31 : 20 * (L_2 T) ^ 3 ≤ (L_2 T) ^ 31 := by
      calc 20 * (L_2 T) ^ 3 ≤ (L_2 T) ^ 28 * (L_2 T) ^ 3 := mul_le_mul_of_nonneg_right h28 (pow_nonneg hL2_pos.le 3)
        _ = (L_2 T) ^ 31 := by rw [← pow_add]
    linarith only [hnum, h31, hL2_31]
  have ha_sub : 1 - a_ell C1' ℓ T = 2 * δ_ell C1' ℓ T + 5 * L_2 T / L_T T := by unfold a_ell; ring
  rw [ha_sub, add_mul, mul_assoc]
  have hδW := mul_le_mul_of_nonneg_right hδ hW_pos.le
  rw [add_mul] at hδW
  linarith only [hδW, ht1, ht2, ht3]

lemma one_sub_a_ell_mul_W_le_one {c B C0 T W : ℝ} {ℓ : ℕ}
    (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hℓ1 : 1 ≤ ℓ)
    (hL2_100 : (100 : ℝ) ≤ L_2 T) (hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hL2_C1' : (100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10 ≤ L_2 T)
    (hc_ge : (10 ^ 7 : ℝ) ≤ c_bfh ℓ T)
    (hW_pos : 0 < W) (hW_ub : W ≤ (B + C0 + 5) * L_2 T)
    (hW_c6 : W ≤ (c_bfh ℓ T) ^ 6) :
    (1 - a_ell (100 * (B + C0 + 10)) ℓ T) * W ≤ 1 := by
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hC1'_ge : (1000 : ℝ) ≤ 100 * (B + C0 + 10) := by linarith only [hB, hC0]
  have hC1'_22 : 10 ^ 6 * (100 * (B + C0 + 10)) ^ 22 ≤ L_2 T := by
    have hpos : (0 : ℝ) ≤ (100 * (B + C0 + 10)) ^ 22 := pow_nonneg (by linarith only [hC1'_ge]) 22
    have h1 : (100 * (B + C0 + 10)) ^ 22 ≤ (100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) :=
      le_mul_of_one_le_right hpos (by linarith only [abs_nonneg (Real.log (1 / c))])
    rw [mul_comm (10 ^ 6 : ℝ)]
    exact (mul_le_mul h1 (by norm_num : (10 : ℝ) ^ 6 ≤ 10 ^ 10) (by norm_num)
      (mul_nonneg hpos (by linarith only [abs_nonneg (Real.log (1 / c))]))).trans hL2_C1'
  have hW_L2sq : W ≤ (L_2 T) ^ 2 := by
    have hBC : B + C0 + 5 ≤ L_2 T := by
      have h1 : B + C0 + 5 ≤ 100 * (B + C0 + 10) := by linarith only [hB, hC0]
      have h2 : 100 * (B + C0 + 10) ≤ (100 * (B + C0 + 10)) ^ 22 :=
        le_self_pow₀ (by linarith only [hC1'_ge]) (Nat.succ_ne_zero 21)
      have h3 : (100 * (B + C0 + 10)) ^ 22 ≤ 10 ^ 6 * (100 * (B + C0 + 10)) ^ 22 :=
        le_mul_of_one_le_left (pow_nonneg (by linarith only [hC1'_ge]) 22) (by norm_num)
      exact h1.trans (h2.trans (h3.trans hC1'_22))
    have hm := mul_le_mul_of_nonneg_right hBC hL2_pos.le; rw [← sq] at hm; exact hW_ub.trans hm
  exact one_sub_a_ell_mul_W_le_one_core hC1'_ge hℓ1 hL2_100 hL2_31 hC1'_22 hc_ge hW_pos hW_L2sq hW_c6

lemma seam_b_sigma_to_Ldelta {c B C0 T δ u : ℝ} {ℓ j : ℕ}
    (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j)
    (hT_gt1 : 1 < T) (hL3_200 : 200 ≤ L_3 T) (hL2_1000 : 1000 ≤ L_2 T)
    (hL2_31 : (L_2 T) ^ 31 ≤ L_T T) (hT1_e6 : Real.exp 6 ≤ T_j 1 T)
    (hL3_sm : 100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T)
    (hlogc_L2 : |Real.log c| + 13 * L_3 T ≤ (1 / 2 : ℝ) * L_2 T)
    (hβ_le1 : β_j ℓ T ≤ 1) (hz1 : 1 ≤ z_bfh ℓ T)
    (hδ_lb : c / L_T T ≤ δ) (hδ_ub : δ * L_T T ≤ (L_2 T) ^ (13 : ℕ))
    (hu_le : |u| ≤ (B + C0 + 10) * L_2 T) :
    (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ≤
      6 * (Real.sqrt (L_delta δ))⁻¹ *
        Real.exp (-(u ^ 2 / L_delta δ) +
          (4 * (B + C0 + 10) ^ 2 * (15000 * (1 + |Real.log (1 / c)|) ^ 2)) * (z_bfh ℓ T) ^ 2) := by
  have hLT_pos : 0 < L_T T := Real.log_pos hT_gt1
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_1000]
  have hLδ := L_delta_bounds hc hLT_pos hL2_pos hL3_200 hlogc_L2 hδ_lb hδ_ub
  have hLδ_pos : 0 < L_delta δ := by linarith only [hLδ.1, hL2_pos]
  have hσ_lo := sigma_sq_block1_lower hc hℓ1 hℓj hT_gt1 hL2_1000 hL2_31 hL3_sm hδ_lb hδ_ub
  have hσ_pos : 0 < sigma_sq_ell_j ℓ j T δ := by linarith only [hσ_lo.2, hL2_pos]
  have h2σ := two_sigma_sq_upper hc hℓ1 hℓj hT_gt1 hL2_pos hT1_e6 hβ_le1 hz1 hδ_lb hLδ.2.2.2
  have h2σ_Lδ : 2 * sigma_sq_ell_j ℓ j T δ ≤
      L_delta δ + (15000 * (1 + |Real.log (1 / c)|) ^ 2) * (z_bfh ℓ T) ^ 2 :=
    h2σ.trans (add_le_add (min_le_left _ _) le_rfl)
  have hexp := neg_u_sq_div_two_sigma_sq_le hLδ_pos hσ_pos hLδ.1 (by positivity) h2σ_Lδ
    (by linarith only [hB, hC0]) hu_le
  have hinv : (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ ≤ 6 * (Real.sqrt (L_delta δ))⁻¹ := by
    have hLδ_le : L_delta δ ≤ 36 * sigma_sq_ell_j ℓ j T δ := by
      have h1 : L_delta δ ≤ 2 * L_2 T := by linarith only [hLδ.2.1, hlogc_L2, hL3_200, hL2_pos]
      linarith only [h1, hσ_lo.2, hL2_pos]
    have hsqrt : Real.sqrt (L_delta δ) ≤ 6 * Real.sqrt (sigma_sq_ell_j ℓ j T δ) := by
      calc Real.sqrt (L_delta δ) ≤ Real.sqrt (36 * sigma_sq_ell_j ℓ j T δ) := Real.sqrt_le_sqrt hLδ_le
        _ = 6 * Real.sqrt (sigma_sq_ell_j ℓ j T δ) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 36 = 6 by norm_num]
    rw [← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.sqrt_pos.mpr hσ_pos) (Real.sqrt_pos.mpr hLδ_pos)]
    linarith only [hsqrt]
  exact mul_le_mul hinv (Real.exp_le_exp.mpr (hexp.trans_eq (by ring))) (Real.exp_pos _).le (by positivity)

/-- Combines the 4 Seam (b) events (`E_A`, `E_sq`, `E_0`, `⋃_{r ∈ Ico 1 J} E_r`) under `P_cont`
and `P_disc`, and converts `(√σ²)⁻¹ exp(-u²/(2σ²))` to `6 (√L_δ)⁻¹ exp(-u²/L_δ + C' z_ℓ²)`. -/
lemma seam_b_union_collapse {T δ u W C_32 C_33 C'_final : ℝ} {ℓ j J : ℕ}
    {E_main E_A E_sq E_0 : Set ℝ} {E_r : ℕ → Set ℝ}
    (hT_pos : 0 < T) (hW_100 : (100 : ℝ) ≤ W) (hJ_pos : (0 : ℝ) < (J : ℝ))
    (hC32 : 0 < C_32) (hC33 : 0 < C_33)
    (hsplit : Set.Icc T (2 * T) ∩ E_main ⊆ E_A ∪ E_sq ∪ E_0 ∪ (⋃ r ∈ Finset.Ico 1 J, E_r r))
    (hA : P_cont T E_A ≤ C_33 * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W) ∧
      P_disc T E_A ≤ C_33 * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W))
    (hsq : P_cont T E_sq ≤ C_32 * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W) ∧
      P_disc T E_sq ≤ C_32 * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W))
    (h0 : P_cont T E_0 ≤ C_32 * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W) ∧
      P_disc T E_0 ≤ C_32 * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W))
    (hQr : ∀ r ∈ Finset.Ico 1 J,
      P_cont T (E_r r) ≤ C_32 * (1 / (J : ℝ)) * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - W - W / (2 * Real.log W)) ∧
      P_disc T (E_r r) ≤ C_32 * (1 / (J : ℝ)) * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - W - W / (2 * Real.log W)))
    (hconv : (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ≤
      6 * (Real.sqrt (L_delta δ))⁻¹ * Real.exp (-(u ^ 2 / L_delta δ) + C'_final * (z_bfh ℓ T) ^ 2)) :
    P_cont T E_main ≤ 6 * (C_33 + 3 * C_32) * (Real.sqrt (L_delta δ))⁻¹ *
        Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C'_final * (z_bfh ℓ T) ^ 2) ∧
    P_disc T E_main ≤ 6 * (C_33 + 3 * C_32) * (Real.sqrt (L_delta δ))⁻¹ *
        Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C'_final * (z_bfh ℓ T) ^ 2) := by
  have hW_pos : 0 < W := by linarith only [hW_100]
  have hexp_10W : Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W) ≤
      Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - W - W / (2 * Real.log W)) := by
    refine Real.exp_le_exp.mpr ?_
    have hlog1 : (1 : ℝ) ≤ 2 * Real.log W := by
      have : (1 : ℝ) ≤ Real.log W := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, hW_100])
      linarith only [this]
    have hdiv : W / (2 * Real.log W) ≤ W := div_le_self hW_pos.le hlog1
    linarith only [hdiv, hW_pos]
  have hcard_J : ((Finset.Ico 1 J).card : ℝ) * (1 / (J : ℝ)) ≤ 1 := by
    rw [Nat.card_Ico, mul_one_div, div_le_one hJ_pos]; exact_mod_cast Nat.sub_le J 1
  set E_tail : ℝ := Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - W - W / (2 * Real.log W))
  set invσ : ℝ := (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹
  have hinvσ_nn : 0 ≤ invσ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hEt_pos : 0 < E_tail := Real.exp_pos _
  have hconv_full : (C_33 + 3 * C_32) * invσ * E_tail ≤
      6 * (C_33 + 3 * C_32) * (Real.sqrt (L_delta δ))⁻¹ *
        Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C'_final * (z_bfh ℓ T) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hconv (Real.exp_pos (-W - W / (2 * Real.log W))).le)
      (by linarith only [hC32, hC33] : 0 ≤ C_33 + 3 * C_32)
    have hlhs : (C_33 + 3 * C_32) * invσ * E_tail =
        (C_33 + 3 * C_32) * (invσ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) *
          Real.exp (-W - W / (2 * Real.log W))) := by
      dsimp only [E_tail, invσ]
      rw [mul_assoc (C_33 + 3 * C_32), mul_assoc (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹, ← Real.exp_add]
      congr 2; congr 1; ring
    have hrhs : (C_33 + 3 * C_32) * (6 * (Real.sqrt (L_delta δ))⁻¹ *
          Real.exp (-(u ^ 2 / L_delta δ) + C'_final * (z_bfh ℓ T) ^ 2) * Real.exp (-W - W / (2 * Real.log W))) =
        6 * (C_33 + 3 * C_32) * (Real.sqrt (L_delta δ))⁻¹ *
          Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C'_final * (z_bfh ℓ T) ^ 2) := by
      rw [mul_assoc (6 * (Real.sqrt (L_delta δ))⁻¹), ← Real.exp_add]
      have : -(u ^ 2 / L_delta δ) + C'_final * (z_bfh ℓ T) ^ 2 + (-W - W / (2 * Real.log W)) =
          -(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C'_final * (z_bfh ℓ T) ^ 2 := by ring
      rw [this]; ring
    exact hlhs.le.trans (hmul.trans hrhs.le)
  have h4' : ((Finset.Ico 1 J).card : ℝ) * (C_32 * (1 / (J : ℝ)) * invσ * E_tail) ≤ C_32 * invσ * E_tail := by
    have hm := mul_le_mul_of_nonneg_right hcard_J (mul_nonneg (mul_nonneg hC32.le hinvσ_nn) hEt_pos.le)
    linarith only [hm, show ((Finset.Ico 1 J).card : ℝ) * (C_32 * (1 / (J : ℝ)) * invσ * E_tail) =
      ((Finset.Ico 1 J).card : ℝ) * (1 / (J : ℝ)) * (C_32 * invσ * E_tail) by ring]
  have hsum_eq : (C_33 + 3 * C_32) * invσ * E_tail = C_33 * invσ * E_tail + 3 * (C_32 * invσ * E_tail) := by ring
  constructor
  · rw [P_cont_eq_inter_Icc]
    have h1 := (P_cont_mono hT_pos hsplit).trans (P_cont_union_le hT_pos _ _)
    have h2 := P_cont_union_le hT_pos (E_A ∪ E_sq) E_0
    have h3 := P_cont_union_le hT_pos E_A E_sq
    have h4 := (P_cont_iUnion_finset_le (Finset.Ico 1 J) hT_pos E_r).trans (Finset.sum_le_sum fun r hr => (hQr r hr).1)
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    have hA' := hA.1.trans (mul_le_mul_of_nonneg_left hexp_10W (mul_nonneg hC33.le hinvσ_nn))
    have hsq' := hsq.1.trans (mul_le_mul_of_nonneg_left hexp_10W (mul_nonneg hC32.le hinvσ_nn))
    have h0' := h0.1.trans (mul_le_mul_of_nonneg_left hexp_10W (mul_nonneg hC32.le hinvσ_nn))
    have hsum : P_cont T (Set.Icc T (2 * T) ∩ E_main) ≤ (C_33 + 3 * C_32) * invσ * E_tail := by
      linarith only [h1, h2, h3, h4, h4', hA', hsq', h0', hsum_eq]
    exact hsum.trans hconv_full
  · rw [P_disc_eq_inter_Icc]
    have h1 := (P_disc_mono T hsplit).trans (P_disc_union_le T _ _)
    have h2 := P_disc_union_le T (E_A ∪ E_sq) E_0
    have h3 := P_disc_union_le T E_A E_sq
    have h4 := (P_disc_iUnion_finset_le (Finset.Ico 1 J) T E_r).trans (Finset.sum_le_sum fun r hr => (hQr r hr).2)
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    have hA' := hA.2.trans (mul_le_mul_of_nonneg_left hexp_10W (mul_nonneg hC33.le hinvσ_nn))
    have hsq' := hsq.2.trans (mul_le_mul_of_nonneg_left hexp_10W (mul_nonneg hC32.le hinvσ_nn))
    have h0' := h0.2.trans (mul_le_mul_of_nonneg_left hexp_10W (mul_nonneg hC32.le hinvσ_nn))
    have hsum : P_disc T (Set.Icc T (2 * T) ∩ E_main) ≤ (C_33 + 3 * C_32) * invσ * E_tail := by
      linarith only [h1, h2, h3, h4, h4', hA', hsq', h0', hsum_eq]
    exact hsum.trans hconv_full

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `P_cont_eq_inter_Icc` at `T = 10, E = ∅`. -/
example : P_cont 10 (∅ : Set ℝ) = P_cont 10 (Set.Icc 10 (2 * 10) ∩ ∅) :=
  P_cont_eq_inter_Icc 10 ∅

end MicroWindow.SeamAB
