/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Main.Range2Assembly
import Mathlib.Tactic

/-!
# companion Wave 2B-2 — Raw-Mathlib Headline Theorem 1 & Corollary 2 (`HeadlineTheorems`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) proof of the full-range
Paper B2-3 (`companion`) headline theorems across ALL `c / L_T T ≤ δ ≤ 1 / 2` under `RiemannHypothesis`:
1. **Theorem 1 (`f141_theorem1_micro_window_cont`, `f141_theorem1_micro_window_disc`,
   `f141_theorem1_micro_window_Jhor`):**
   - `I_neg_half δ T ≤ C_1 * δ ^ (-(1 / 4 : ℝ))`
   - `M_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (-(1 / 4 : ℝ))`
   - `J_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (3 / 4 : ℝ)`
   Assembled by splitting `δ * L_T T ≤ (L_2 T) ^ 13` (Layer-Cake at `A = (1/8) L_δ`, `V_* = C_BF L_T`
   combining Range 1 + Range 2 + Seam (c) Prop. 4.1 + BFH Lem. 7.1 + `Ncount_upper_bound_of_RvM`)
   vs. `(L_2 T) ^ 13 / L_T T ≤ δ` (`large_lambda_thm1_cont`, `large_lambda_thm1_disc`).
2. **Corollary 2 (`f141_corollary2_endpoint_kappa_half_cont`,
   `f141_corollary2_endpoint_kappa_half_disc`):**
   Closed endpoint `κ = 1 / 2` Gaussian large deviations for ALL `κ₀ ∈ (0, 1/2)`, ALL
   `c / L_T T ≤ δ ≤ 1 / 2`, and ALL `κ₀ * L_delta δ ≤ V ≤ (1 / 2) * L_delta δ`, with threshold
   `T_2(c)` strictly **independent of `κ₀`**.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open MicroWindow.Core
open MicroWindow.SeamC
open MicroWindow.LargeLambda

namespace MicroWindow.Main

noncomputable section

/-! ## 1. Elementary Helpers for Theorem 1 & Corollary 2 Assembly -/

private lemma exp_exp_exp_200_ge_100 : (100 : ℝ) ≤ Real.exp (Real.exp (Real.exp 200)) := by
  have h1 : (201 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
  have h2 : (202 : ℝ) ≤ Real.exp (Real.exp 200) := by linarith [Real.add_one_le_exp (Real.exp 200)]
  have h3 : (203 : ℝ) ≤ Real.exp (Real.exp (Real.exp 200)) := by
    linarith [Real.add_one_le_exp (Real.exp (Real.exp 200))]
  linarith

private lemma exp_one_eighth_L_delta_le {δ : ℝ} (hδ_pos : 0 < δ) (hδ_ub : δ ≤ 1 / 2) :
    Real.exp ((1 / 8 : ℝ) * L_delta δ) ≤ δ ^ (-(1 / 4 : ℝ)) ∧ (1 : ℝ) ≤ δ ^ (-(1 / 4 : ℝ)) := by
  have h1 : Real.exp ((1 / 8 : ℝ) * L_delta δ) = δ ^ (-(1 / 8 : ℝ)) := by
    unfold L_delta
    rw [mul_comm, ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 / δ),
      one_div, Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le]
  have h2 : δ ^ (-(1 / 8 : ℝ)) ≤ δ ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hδ_pos.le, Real.rpow_neg hδ_pos.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos hδ_pos _) ?_
    exact Real.rpow_le_rpow_of_exponent_ge hδ_pos (by linarith) (by norm_num)
  have h3 : (1 : ℝ) ≤ δ ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
    exact Real.rpow_le_one hδ_pos.le (by linarith) (by norm_num)
  exact ⟨h1.le.trans h2, h3⟩

private lemma small_lambda_A_le_Vstar {c C_BF T δ : ℝ} (hc : 0 < c) (hCBF : 1 ≤ C_BF)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hL2_c : |Real.log (1 / c)| ≤ L_2 T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) :
    (1 / 8 : ℝ) * L_delta δ ≤ C_BF * L_T T := by
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, hL2_31, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨_, hLδ_hi, _⟩ := LargeLambda.bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hLδ_2 : L_delta δ ≤ 2 * L_2 T := by linarith only [hLδ_hi, hL2_c]
  have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
  have h2 : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 31)
  nlinarith only [hLδ_2, h2, hL2_31, hCBF, hL2_pos]

/-! ## 2. Headline Theorem 1 (`I_{-1/2}`, `M_{-1/2}^{hor}`, `J_{-1/2}^{hor}`) -/

/-- **Theorem 1 (Continuous `I_{-1/2}` across ALL `c / L_T T ≤ δ ≤ 1 / 2`):**
Under `RiemannHypothesis`, for every `c > 0`, there exist `C_1 > 0` and `T_1 ≥ 100` such that
for ALL `T ≥ T_1` and ALL `c / L_T T ≤ δ ≤ 1 / 2`:
`I_neg_half δ T ≤ C_1 * δ ^ (-(1 / 4 : ℝ))`. -/
theorem f141_theorem1_micro_window_cont {c : ℝ} (hc : 0 < c) :
    ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ (100 : ℝ) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        I_neg_half δ T ≤ C_1 * δ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_BF, T_BF, hCBF, _, hBF⟩ := bf_lemma22_pointwise_littlewood hc
  obtain ⟨_, C_r2, T_r2, hCr2, hTr2_200, hr2⟩ := range2_assembly_cont hc
  obtain ⟨T_41, _, h41⟩ := seam_c_prop41_cont hc (C0' := 10 ^ 7) (ε := 1) (by norm_num) one_pos
  obtain ⟨T_71, _, h71⟩ := bfh_lemma71_tail_integral_cont hc hCBF one_pos
  obtain ⟨C_lg, T_lg, hClg, _, hlg⟩ := LargeLambda.large_lambda_thm1_cont
  set T_small : ℝ := max (max (max T_r2 T_BF) (max T_41 T_71))
    (Real.exp (Real.exp (|Real.log (1 / c)| + 10)))
  set T_1 : ℝ := max T_small T_lg
  set C_1 : ℝ := max (C_r2 + 3) C_lg
  have hT1_200 : Real.exp (Real.exp (Real.exp 200)) ≤ T_1 :=
    hTr2_200.trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨C_1, T_1, lt_of_lt_of_le hClg (le_max_right _ _), exp_exp_exp_200_ge_100.trans hT1_200,
    fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hT1_200.trans hT
  obtain ⟨hT_pos, hLT_pos, _, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lo
  rcases le_total (δ * L_T T) ((L_2 T) ^ 13) with hsmall | hlarge
  · -- Small-to-intermediate regime `δ * L_T T ≤ (L_2 T)^13`
    have hT_sm : T_small ≤ T := (le_max_left _ _).trans hT
    have hTr2 : T_r2 ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT_sm
    have hTBF : T_BF ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT_sm
    have hT41 : T_41 ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT_sm
    have hT71 : T_71 ≤ T := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT_sm
    have hTLc : Real.exp (Real.exp (|Real.log (1 / c)| + 10)) ≤ T := (le_max_right _ _).trans hT_sm
    have hL2_c : |Real.log (1 / c)| ≤ L_2 T := by
      have h1 : Real.exp (|Real.log (1 / c)| + 10) ≤ Real.log T := by
        rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (Real.exp_pos _) hTLc
      have h2 : |Real.log (1 / c)| + 10 ≤ L_2 T := by
        unfold L_2; rw [← Real.log_exp (|Real.log (1 / c)| + 10)]; exact Real.log_le_log (Real.exp_pos _) h1
      linarith
    have hAV : (1 / 8 : ℝ) * L_delta δ ≤ C_BF * L_T T :=
      small_lambda_A_le_Vstar hc hCBF hT200 hL2_c hδ_lo hsmall
    have hlc := I_neg_half_le_layer_cake hRH hT_pos hδ_pos hAV
      (fun t ht => hBF hRH hTBF hδ_lo hδ_ub ht)
    have hf_anti : Antitone (fun V : ℝ => P_cont T {t | V < W_delta δ t}) := fun V₁ V₂ hV =>
      P_cont_mono hT_pos fun t ht => lt_of_le_of_lt hV ht
    have hf_nn : ∀ V : ℝ, 0 ≤ P_cont T {t | V < W_delta δ t} := fun V => P_cont_nonneg hT_pos _
    have hsplit : ∫ V in ((1 / 8 : ℝ) * L_delta δ)..(C_BF * L_T T),
          Real.exp V * P_cont T {t | V < W_delta δ t} =
        (∫ V in ((1 / 8 : ℝ) * L_delta δ)..(60 * L_2 T), Real.exp V * P_cont T {t | V < W_delta δ t}) +
        (∫ V in (60 * L_2 T)..(V0 (10 ^ 7) T), Real.exp V * P_cont T {t | V < W_delta δ t}) +
        (∫ V in (V0 (10 ^ 7) T)..(C_BF * L_T T), Real.exp V * P_cont T {t | V < W_delta δ t}) := by
      have hs1 := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_mul_antitone hf_anti hf_nn ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T))
        (intervalIntegrable_exp_mul_antitone hf_anti hf_nn (60 * L_2 T) (V0 (10 ^ 7) T))).symm
      have hs2 := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_mul_antitone hf_anti hf_nn ((1 / 8 : ℝ) * L_delta δ) (V0 (10 ^ 7) T))
        (intervalIntegrable_exp_mul_antitone hf_anti hf_nn (V0 (10 ^ 7) T) (C_BF * L_T T))).symm
      rw [hs2, hs1]
    have h1 := exp_one_eighth_L_delta_le hδ_pos hδ_ub
    have h2 := hr2 hRH hTr2 hδ_lo hsmall hδ_ub
    have h3 := h41 hRH hT41 hδ_lo hδ_ub
    have h4 := h71 hRH hT71 hδ_lo hδ_ub le_rfl
    have hsum : I_neg_half δ T ≤ (C_r2 + 3) * δ ^ (-(1 / 4 : ℝ)) := by
      rw [hsplit] at hlc
      calc I_neg_half δ T
          ≤ Real.exp ((1 / 8 : ℝ) * L_delta δ) +
              ((∫ V in ((1 / 8 : ℝ) * L_delta δ)..(60 * L_2 T), Real.exp V * P_cont T {t | V < W_delta δ t}) +
               (∫ V in (60 * L_2 T)..(V0 (10 ^ 7) T), Real.exp V * P_cont T {t | V < W_delta δ t}) +
               (∫ V in (V0 (10 ^ 7) T)..(C_BF * L_T T), Real.exp V * P_cont T {t | V < W_delta δ t})) := hlc
        _ ≤ δ ^ (-(1 / 4 : ℝ)) + (C_r2 * δ ^ (-(1 / 4 : ℝ)) + 1 * δ ^ (-(1 / 4 : ℝ)) + δ ^ (-(1 / 4 : ℝ))) :=
              add_le_add h1.1 (add_le_add (add_le_add h2 h3) (h4.trans h1.2))
        _ = (C_r2 + 3) * δ ^ (-(1 / 4 : ℝ)) := by ring
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ_pos.le _))
  · -- Large-`Λ` regime `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`
    have hδ_lg : (L_2 T) ^ 13 / L_T T ≤ δ := (div_le_iff₀ hLT_pos).mpr hlarge
    have hTlg : T_lg ≤ T := (le_max_right _ _).trans hT
    exact (hlg hRH hTlg hδ_lg hδ_ub).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ_pos.le _))

/-- **Theorem 1 (Discrete RH `M_{-1/2}^{hor}` across ALL `c / L_T T ≤ δ ≤ 1 / 2`):**
Under `RiemannHypothesis`, for every `c > 0`, there exist `C_1 > 0` and `T_1 ≥ 100` such that
for ALL `T ≥ T_1` and ALL `c / L_T T ≤ δ ≤ 1 / 2`:
`M_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (-(1 / 4 : ℝ))`. -/
theorem f141_theorem1_micro_window_disc {c : ℝ} (hc : 0 < c) :
    ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ (100 : ℝ) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        M_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_BF, T_BF, hCBF, _, hBF⟩ := bf_lemma22_pointwise_littlewood hc
  obtain ⟨_, C_r2, T_r2, hCr2, hTr2_200, hr2⟩ := range2_assembly_disc hc
  obtain ⟨T_41, _, h41⟩ := seam_c_prop41_disc hc (C0' := 10 ^ 7) (ε := 1) (by norm_num) one_pos
  obtain ⟨T_71, _, h71⟩ := bfh_lemma71_tail_integral_disc hc hCBF one_pos
  obtain ⟨T_Nlo, _, hNlo⟩ := Ncount_lower_bound_of_RvM
  obtain ⟨T_Nhi, _, hNhi⟩ := LargeLambda.Ncount_upper_bound_of_RvM
  obtain ⟨C_lg, T_lg, hClg, _, hlg⟩ := LargeLambda.large_lambda_thm1_disc
  set T_small : ℝ := max (max (max T_r2 T_BF) (max T_41 T_71))
    (max (max T_Nlo T_Nhi) (Real.exp (Real.exp (|Real.log (1 / c)| + 10))))
  set T_1 : ℝ := max T_small T_lg
  set C_1 : ℝ := max (C_r2 + 3) C_lg
  have hT1_200 : Real.exp (Real.exp (Real.exp 200)) ≤ T_1 :=
    hTr2_200.trans ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨C_1, T_1, lt_of_lt_of_le hClg (le_max_right _ _), exp_exp_exp_200_ge_100.trans hT1_200,
    fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hT1_200.trans hT
  obtain ⟨hT_pos, hLT_pos, _, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lo
  have hlog_pos : 0 < Real.log T := hLT_pos
  rcases le_total (δ * L_T T) ((L_2 T) ^ 13) with hsmall | hlarge
  · -- Small-to-intermediate regime `δ * L_T T ≤ (L_2 T)^13`
    have hT_sm : T_small ≤ T := (le_max_left _ _).trans hT
    have hTr2 : T_r2 ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT_sm
    have hTBF : T_BF ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT_sm
    have hT41 : T_41 ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT_sm
    have hT71 : T_71 ≤ T := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT_sm
    have hTNlo : T_Nlo ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hT_sm
    have hTNhi : T_Nhi ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hT_sm
    have hTLc : Real.exp (Real.exp (|Real.log (1 / c)| + 10)) ≤ T :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hT_sm
    have hL2_c : |Real.log (1 / c)| ≤ L_2 T := by
      have h1 : Real.exp (|Real.log (1 / c)| + 10) ≤ Real.log T := by
        rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (Real.exp_pos _) hTLc
      have h2 : |Real.log (1 / c)| + 10 ≤ L_2 T := by
        unfold L_2; rw [← Real.log_exp (|Real.log (1 / c)| + 10)]; exact Real.log_le_log (Real.exp_pos _) h1
      linarith
    have hN_pos_R : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) :=
      lt_of_lt_of_le (by positivity) (hNlo hTNlo)
    have hN_pos : 0 < Zeta23.Ncount T (2 * T) := by exact_mod_cast hN_pos_R
    have hN_ub : (Zeta23.Ncount T (2 * T) : ℝ) ≤ T * L_T T := hNhi hTNhi
    have hAV : (1 / 8 : ℝ) * L_delta δ ≤ C_BF * L_T T :=
      small_lambda_A_le_Vstar hc hCBF hT200 hL2_c hδ_lo hsmall
    have hlc := M_neg_half_hor_div_Ncount_le_layer_cake hRH hδ_pos hAV hN_pos
      (fun ρ hρ => by
        have hρ' := (Set.Finite.mem_toFinset (Zeta23.zerosIn_finite T (2 * T))).mp hρ
        exact hBF hRH hTBF hδ_lo hδ_ub ⟨hρ'.2.1.le, hρ'.2.2⟩)
    have hf_anti : Antitone (fun V : ℝ => P_disc T {t | V < W_delta δ t}) := fun V₁ V₂ hV =>
      P_disc_mono T fun t ht => lt_of_le_of_lt hV ht
    have hf_nn : ∀ V : ℝ, 0 ≤ P_disc T {t | V < W_delta δ t} := fun V => P_disc_nonneg T _
    have hsplit : ∫ V in ((1 / 8 : ℝ) * L_delta δ)..(C_BF * L_T T),
          Real.exp V * P_disc T {t | V < W_delta δ t} =
        (∫ V in ((1 / 8 : ℝ) * L_delta δ)..(60 * L_2 T), Real.exp V * P_disc T {t | V < W_delta δ t}) +
        (∫ V in (60 * L_2 T)..(V0 (10 ^ 7) T), Real.exp V * P_disc T {t | V < W_delta δ t}) +
        (∫ V in (V0 (10 ^ 7) T)..(C_BF * L_T T), Real.exp V * P_disc T {t | V < W_delta δ t}) := by
      have hs1 := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_mul_antitone hf_anti hf_nn ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T))
        (intervalIntegrable_exp_mul_antitone hf_anti hf_nn (60 * L_2 T) (V0 (10 ^ 7) T))).symm
      have hs2 := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_exp_mul_antitone hf_anti hf_nn ((1 / 8 : ℝ) * L_delta δ) (V0 (10 ^ 7) T))
        (intervalIntegrable_exp_mul_antitone hf_anti hf_nn (V0 (10 ^ 7) T) (C_BF * L_T T))).symm
      rw [hs2, hs1]
    have h1 := exp_one_eighth_L_delta_le hδ_pos hδ_ub
    have h2 := hr2 hRH hTr2 hδ_lo hsmall hδ_ub
    have h3 := h41 hRH hT41 hδ_lo hδ_ub
    have h4 := h71 hRH hT71 hδ_lo hδ_ub le_rfl
    have havg : M_neg_half_hor T δ / (Zeta23.Ncount T (2 * T) : ℝ) ≤ (C_r2 + 3) * δ ^ (-(1 / 4 : ℝ)) := by
      rw [hsplit] at hlc
      calc M_neg_half_hor T δ / (Zeta23.Ncount T (2 * T) : ℝ)
          ≤ Real.exp ((1 / 8 : ℝ) * L_delta δ) +
              ((∫ V in ((1 / 8 : ℝ) * L_delta δ)..(60 * L_2 T), Real.exp V * P_disc T {t | V < W_delta δ t}) +
               (∫ V in (60 * L_2 T)..(V0 (10 ^ 7) T), Real.exp V * P_disc T {t | V < W_delta δ t}) +
               (∫ V in (V0 (10 ^ 7) T)..(C_BF * L_T T), Real.exp V * P_disc T {t | V < W_delta δ t})) := hlc
        _ ≤ δ ^ (-(1 / 4 : ℝ)) + (C_r2 * δ ^ (-(1 / 4 : ℝ)) + 1 * δ ^ (-(1 / 4 : ℝ)) + δ ^ (-(1 / 4 : ℝ))) :=
              add_le_add h1.1 (add_le_add (add_le_add h2 h3) (h4.trans h1.2))
        _ = (C_r2 + 3) * δ ^ (-(1 / 4 : ℝ)) := by ring
    have hmul := (div_le_iff₀ hN_pos_R).mp havg
    calc M_neg_half_hor T δ
        ≤ (C_r2 + 3) * δ ^ (-(1 / 4 : ℝ)) * (Zeta23.Ncount T (2 * T) : ℝ) := hmul
      _ ≤ (C_r2 + 3) * δ ^ (-(1 / 4 : ℝ)) * (T * Real.log T) :=
          mul_le_mul_of_nonneg_left hN_ub (by positivity)
      _ = (C_r2 + 3) * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ C_1 * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = C_1 * T * Real.log T * δ ^ (-(1 / 4 : ℝ)) := by ring
  · -- Large-`Λ` regime `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`
    have hδ_lg : (L_2 T) ^ 13 / L_T T ≤ δ := (div_le_iff₀ hLT_pos).mpr hlarge
    have hTlg : T_lg ≤ T := (le_max_right _ _).trans hT
    have h1 := hlg hRH hTlg hδ_lg hδ_ub
    calc M_neg_half_hor T δ
        ≤ C_lg * T * Real.log T * δ ^ (-(1 / 4 : ℝ)) := h1
      _ = C_lg * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ C_1 * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = C_1 * T * Real.log T * δ ^ (-(1 / 4 : ℝ)) := by ring

/-- **Theorem 1 (Weighted Discrete RH `J_{-1/2}^{hor}` across ALL `c / L_T T ≤ δ ≤ 1 / 2`):**
Under `RiemannHypothesis`, for every `c > 0`, there exist `C_1 > 0` and `T_1 ≥ 100` such that
for ALL `T ≥ T_1` and ALL `c / L_T T ≤ δ ≤ 1 / 2`:
`J_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (3 / 4 : ℝ)`. -/
theorem f141_theorem1_micro_window_Jhor {c : ℝ} (hc : 0 < c) :
    ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ (100 : ℝ) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        J_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (3 / 4 : ℝ)) := by
  obtain ⟨C_1, T_1, hC1, hT1, hdisc⟩ := f141_theorem1_micro_window_disc hc
  refine ⟨C_1, T_1, hC1, hT1, fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  have hLT_pos : 0 < L_T T := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lo
  have h1 := mul_le_mul_of_nonneg_left (hdisc hRH hT hδ_lo hδ_ub) hδ_pos.le
  have hpow : δ * δ ^ (-(1 / 4 : ℝ)) = δ ^ (3 / 4 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one δ]
    rw [← Real.rpow_add hδ_pos]; norm_num
  unfold J_neg_half_hor
  calc δ * M_neg_half_hor T δ
      ≤ δ * (C_1 * T * Real.log T * δ ^ (-(1 / 4 : ℝ))) := h1
    _ = C_1 * T * Real.log T * (δ * δ ^ (-(1 / 4 : ℝ))) := by ring
    _ = C_1 * T * Real.log T * δ ^ (3 / 4 : ℝ) := by rw [hpow]

/-! ## 3. Headline Corollary 2 (Endpoint `κ = 1/2`, `T_2` Independent of `κ₀`) -/

/-- **Corollary 2 (Continuous Endpoint `κ = 1/2` across ALL `c / L_T T ≤ δ ≤ 1 / 2`):**
Under `RiemannHypothesis`, for every `c > 0`, there exists `T_2 ≥ 100` (**independent of `κ₀`**)
such that for every `κ₀ ∈ (0, 1/2)`, there exists `C_2 > 0` such that for ALL `T ≥ T_2`,
ALL `c / L_T T ≤ δ ≤ 1 / 2`, and ALL `κ₀ * L_delta δ ≤ V ≤ (1 / 2) * L_delta δ`:
`P_cont T {t | V < W_delta δ t} ≤ C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)`. -/
theorem f141_corollary2_endpoint_kappa_half_cont {c : ℝ} (hc : 0 < c) :
    ∃ T_2 : ℝ, (100 : ℝ) ≤ T_2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C_2 : ℝ, 0 < C_2 ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T_2 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
          P_cont T {t | V < W_delta δ t} ≤
            C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) := by
  obtain ⟨⟨T_r2, hTr2_200, hr2⟩, _⟩ := range2_assembly_cont hc
  obtain ⟨T_lg, _, hlg⟩ := LargeLambda.large_lambda_cor2_cont
  set T_2 : ℝ := max T_r2 T_lg
  have hT2_200 : Real.exp (Real.exp (Real.exp 200)) ≤ T_2 := hTr2_200.trans (le_max_left _ _)
  refine ⟨T_2, exp_exp_exp_200_ge_100.trans hT2_200, fun {κ₀} hκ₀ hκ₀_lt => ?_⟩
  obtain ⟨C_r2, hCr2, hr2_κ⟩ := hr2 hκ₀ hκ₀_lt
  obtain ⟨C_lg, hClg, hlg_κ⟩ := hlg hκ₀ hκ₀_lt
  set C_2 : ℝ := max C_r2 C_lg
  refine ⟨C_2, lt_of_lt_of_le hCr2 (le_max_left _ _), fun hRH {T δ V} hT hδ_lo hδ_ub hV_lo hV_hi => ?_⟩
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hT2_200.trans hT
  have hLT_pos : 0 < L_T T := (large_lambda_tower_L3 hT200).2.1
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lo
  have hLδ_pos : 0 < L_delta δ := Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
  have henv_nn : 0 ≤ (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by positivity
  rcases le_total (δ * L_T T) ((L_2 T) ^ 13) with hsmall | hlarge
  · have h1 := hr2_κ hRH ((le_max_left _ _).trans hT) hδ_lo hsmall hδ_ub hV_lo hV_hi
    have h2 : C_r2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) ≤
        C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) henv_nn
    exact h1.trans h2
  · have hδ_lg : (L_2 T) ^ 13 / L_T T ≤ δ := (div_le_iff₀ hLT_pos).mpr hlarge
    have h1 := hlg_κ hRH ((le_max_right _ _).trans hT) hδ_lg hδ_ub hV_lo hV_hi
    have h2 : C_lg * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) ≤
        C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) henv_nn
    exact h1.trans h2

/-- **Corollary 2 (Discrete RH Endpoint `κ = 1/2` across ALL `c / L_T T ≤ δ ≤ 1 / 2`):**
Under `RiemannHypothesis`, for every `c > 0`, there exists `T_2 ≥ 100` (**independent of `κ₀`**)
such that for every `κ₀ ∈ (0, 1/2)`, there exists `C_2 > 0` such that for ALL `T ≥ T_2`,
ALL `c / L_T T ≤ δ ≤ 1 / 2`, and ALL `κ₀ * L_delta δ ≤ V ≤ (1 / 2) * L_delta δ`:
`P_disc T {t | V < W_delta δ t} ≤ C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)`. -/
theorem f141_corollary2_endpoint_kappa_half_disc {c : ℝ} (hc : 0 < c) :
    ∃ T_2 : ℝ, (100 : ℝ) ≤ T_2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C_2 : ℝ, 0 < C_2 ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T_2 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
          P_disc T {t | V < W_delta δ t} ≤
            C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) := by
  obtain ⟨⟨T_r2, hTr2_200, hr2⟩, _⟩ := range2_assembly_disc hc
  obtain ⟨T_lg, _, hlg⟩ := LargeLambda.large_lambda_cor2_disc
  set T_2 : ℝ := max T_r2 T_lg
  have hT2_200 : Real.exp (Real.exp (Real.exp 200)) ≤ T_2 := hTr2_200.trans (le_max_left _ _)
  refine ⟨T_2, exp_exp_exp_200_ge_100.trans hT2_200, fun {κ₀} hκ₀ hκ₀_lt => ?_⟩
  obtain ⟨C_r2, hCr2, hr2_κ⟩ := hr2 hκ₀ hκ₀_lt
  obtain ⟨C_lg, hClg, hlg_κ⟩ := hlg hκ₀ hκ₀_lt
  set C_2 : ℝ := max C_r2 C_lg
  refine ⟨C_2, lt_of_lt_of_le hCr2 (le_max_left _ _), fun hRH {T δ V} hT hδ_lo hδ_ub hV_lo hV_hi => ?_⟩
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hT2_200.trans hT
  have hLT_pos : 0 < L_T T := (large_lambda_tower_L3 hT200).2.1
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lo
  have hLδ_pos : 0 < L_delta δ := Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
  have henv_nn : 0 ≤ (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by positivity
  rcases le_total (δ * L_T T) ((L_2 T) ^ 13) with hsmall | hlarge
  · have h1 := hr2_κ hRH ((le_max_left _ _).trans hT) hδ_lo hsmall hδ_ub hV_lo hV_hi
    have h2 : C_r2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) ≤
        C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) henv_nn
    exact h1.trans h2
  · have hδ_lg : (L_2 T) ^ 13 / L_T T ≤ δ := (div_le_iff₀ hLT_pos).mpr hlarge
    have h1 := hlg_κ hRH ((le_max_right _ _).trans hT) hδ_lg hδ_ub hV_lo hV_hi
    have h2 : C_lg * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) ≤
        C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) henv_nn
    exact h1.trans h2

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Theorem 1 (`I_{-1/2}`, `M_{-1/2}^{hor}`, `J_{-1/2}^{hor}`) and
Corollary 2 (`κ₀ = 1/4`) yield explicit positive constants and finite thresholds at `c = 1`. -/
example :
    (∃ C_1 T_1 : ℝ, 0 < C_1 ∧ (100 : ℝ) ≤ T_1) ∧
    (∃ C_1d T_1d : ℝ, 0 < C_1d ∧ (100 : ℝ) ≤ T_1d) ∧
    (∃ T_2 C_2 : ℝ, (100 : ℝ) ≤ T_2 ∧ 0 < C_2) := by
  obtain ⟨C_1, T_1, hC1, hT1, _⟩ := f141_theorem1_micro_window_cont (c := 1) one_pos
  obtain ⟨C_1d, T_1d, hC1d, hT1d, _⟩ := f141_theorem1_micro_window_Jhor (c := 1) one_pos
  obtain ⟨T_2, hT2, hcor⟩ := f141_corollary2_endpoint_kappa_half_cont (c := 1) one_pos
  obtain ⟨C_2, hC2, _⟩ := hcor (κ₀ := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨⟨C_1, T_1, hC1, hT1⟩, ⟨C_1d, T_1d, hC1d, hT1d⟩, ⟨T_2, C_2, hT2, hC2⟩⟩

end MicroWindow.Main
