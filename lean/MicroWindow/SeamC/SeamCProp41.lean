/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.SeamCCaseA
import MicroWindow.SeamC.SeamCCaseBEngine
import MicroWindow.SeamC.BFHLemma71

/-!
# companion Seam (c) — Headline Proposition 4.1 (`SeamCProp41`)

100% pure-Mathlib proof of **Proposition 4.1 (Seam (c))** from `companion` (`S01-three-seams-proof.md` §4)
for BOTH the continuous measure `P_cont` and the discrete RH zero measure `P_disc`:

- `seam_c_prop41_cont`: under `RiemannHypothesis`, for any `c > 0`, `C0' ≥ 1`, `ε > 0`, `∃ T₀`,
  uniformly for `T ≥ T₀`, `c / L_T T ≤ δ ≤ 1/2`:
  `∫ V in (60 * L_2 T)..(V0 C0' T), Real.exp V * P_cont T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))`.
- `seam_c_prop41_disc`: same bound for `P_disc T`.
- `seam_c_prop41_both`: joint continuous + discrete theorem in the exact Paper B2-3 micro-window
  regime `c / L_T T ≤ δ` and `δ * L_T T ≤ (L_2 T) ^ (1 / 2 : ℝ)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter

namespace MicroWindow.SeamC

noncomputable section

/-! ## 1. Unified Integral Assembly (Case A + Pointwise Case B → Proposition 4.1) -/

private lemma prop41_integral_of_case_a_and_case_b {c C0' C_B T_A T_B ε : ℝ}
    (hc : 0 < c) (hC0' : 1 ≤ C0') (hCB : 0 < C_B) (hε : 0 < ε)
    {P : ℝ → Set ℝ → ℝ}
    (hP_nn : ∀ T, 0 < T → ∀ E, 0 ≤ P T E)
    (hP_mono : ∀ T, 0 < T → ∀ {A B : Set ℝ}, A ⊆ B → P T A ≤ P T B)
    (hP_union : ∀ T, 0 < T → ∀ A B : Set ℝ, P T (A ∪ B) ≤ P T A + P T B)
    (hCaseA : RiemannHypothesis → ∀ {T δ : ℝ}, T_A ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
      ∫ V in (60 * L_2 T)..(V0 C0' T),
        Real.exp V * P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤ ε / 2)
    (hCaseB : RiemannHypothesis → ∀ {T δ V : ℝ}, T_B ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
      60 * L_2 T ≤ V → V ≤ V0 C0' T →
      Real.exp V * P T {t | V < W_delta δ t ∧
          ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} ≤
        C_B * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 8) :
    ∃ T₀ : ℝ, max (max T_A T_B) (Real.exp (Real.exp (Real.exp (Real.exp 3)))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        ∫ V in (60 * L_2 T)..(V0 C0' T),
          Real.exp V * P T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))) := by
  set L2_req : ℝ := max (Real.exp (Real.exp 3)) (max (2 * C_B * C0' / ε + 10) 100)
  set T₀ : ℝ := max (max T_A T_B) (Real.exp (Real.exp L2_req))
  have hT₀_ge : max (max T_A T_B) (Real.exp (Real.exp (Real.exp (Real.exp 3)))) ≤ T₀ :=
    max_le_max_left _ (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _)))
  refine ⟨T₀, hT₀_ge, fun hRH {T δ} hT hδ_lb hδ_ub => ?_⟩
  have hTA : T_A ≤ T := ((le_max_left T_A T_B).trans (le_max_left _ _)).trans hT
  have hTB : T_B ≤ T := ((le_max_right T_A T_B).trans (le_max_left _ _)).trans hT
  have hTe2 : Real.exp (Real.exp L2_req) ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe2
  have hLT_ge : Real.exp L2_req ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp L2_req)]; exact Real.log_le_log (Real.exp_pos _) hTe2
  have hL2_ge : L2_req ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp L2_req]; exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hL2_100 : 100 ≤ L_2 T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2_ge
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hL3_ge : Real.exp 3 ≤ L_3 T := by
    unfold L_3 L_2 at *; rw [← Real.log_exp (Real.exp 3)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hL2_ge)
  have hL4_ge : 3 ≤ L_4 T := by
    unfold L_4 L_3 at *; rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos _) hL3_ge
  have hf_anti : Antitone (fun V : ℝ => P T {t | V < W_delta δ t}) := fun V₁ V₂ hV =>
    hP_mono T hT_pos fun t ht => lt_of_le_of_lt hV ht
  have hf_nn : ∀ V : ℝ, 0 ≤ P T {t | V < W_delta δ t} := fun V => hP_nn T hT_pos _
  have hA_anti : Antitone (fun V : ℝ => P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}) :=
    fun V₁ V₂ hV => hP_mono T hT_pos fun t ht => lt_of_le_of_lt (show V₁ / 2 ≤ V₂ / 2 by linarith only [hV]) ht
  have hA_nn : ∀ V : ℝ, 0 ≤ P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} :=
    fun V => hP_nn T hT_pos _
  by_cases hord : 60 * L_2 T ≤ V0 C0' T
  · have hpt : ∀ V ∈ Set.Icc (60 * L_2 T) (V0 C0' T),
        Real.exp V * P T {t | V < W_delta δ t} ≤
          Real.exp V * P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} +
            C_B * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 8 := fun V hV => by
      have hsub : {t | V < W_delta δ t} ⊆
          {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ∪
          {t | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} := fun t ht => by
        by_cases h : V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        · exact Or.inl h
        · exact Or.inr ⟨ht, le_of_not_gt h⟩
      have hu := (hP_mono T hT_pos hsub).trans (hP_union T hT_pos _ _)
      have hmul := mul_le_mul_of_nonneg_left hu (Real.exp_pos V).le
      have hB := hCaseB hRH hTB hδ_lb hδ_ub hV.1 hV.2
      linarith only [hmul, hB, show Real.exp V * (P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} +
        P T {t | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2}) =
        Real.exp V * P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} +
        Real.exp V * P T {t | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} by ring]
    have hint1 := intervalIntegral.integral_mono_on hord
      (intervalIntegrable_exp_mul_antitone hf_anti hf_nn _ _)
      ((intervalIntegrable_exp_mul_antitone hA_anti hA_nn _ _).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_add (intervalIntegrable_exp_mul_antitone hA_anti hA_nn _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hint1
    have hA_bd := hCaseA hRH hTA hδ_lb hδ_ub
    have hV0_le : V0 C0' T - 60 * L_2 T ≤ C0' * (L_2 T) ^ 3 := by
      have hL3_le_L2 : L_3 T ≤ L_2 T := by
        linarith only [Real.add_one_le_exp (L_3 T), show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos]
      have hL3_div : L_3 T / L_4 T ≤ L_2 T := (div_le_self (by linarith only [Real.exp_pos 3, hL3_ge]) (by linarith only [hL4_ge])).trans hL3_le_L2
      have hsq : (L_3 T / L_4 T) ^ 2 ≤ (L_2 T) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (by linarith only [Real.exp_pos 3, hL3_ge]) (by linarith only [hL4_ge])) hL3_div 2
      unfold V0
      have h1 : C0' * L_2 T * (L_3 T / L_4 T) ^ 2 ≤ C0' * L_2 T * (L_2 T) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith only [h1, hL2_pos, show C0' * L_2 T * (L_2 T) ^ 2 = C0' * (L_2 T) ^ 3 by ring]
    have hB_int : (V0 C0' T - 60 * L_2 T) * (C_B * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 8) ≤ (ε / 2) * δ ^ (-(1 / 4 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hV0_le (show 0 ≤ C_B * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 8 by positivity)
      have h2 : C0' * (L_2 T) ^ 3 * (C_B * δ ^ (-(1 / 4 : ℝ)) / (L_2 T) ^ 8) =
          (C_B * C0' / (L_2 T) ^ 5) * δ ^ (-(1 / 4 : ℝ)) := by field_simp [hL2_pos.ne']
      rw [h2] at h1
      have hcoef : C_B * C0' / (L_2 T) ^ 5 ≤ ε / 2 := by
        have hL2_eps : 2 * C_B * C0' / ε ≤ L_2 T := by
          linarith only [hL2_ge, le_trans (le_max_left (2 * C_B * C0' / ε + 10) 100) (le_max_right (Real.exp (Real.exp 3)) _)]
        have hpow : L_2 T ≤ (L_2 T) ^ 5 := by
          simpa using pow_le_pow_right₀ (by linarith only [hL2_100] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 5)
        rw [div_le_iff₀ (pow_pos hL2_pos 5)]
        have h3 := (div_le_iff₀ hε).mp hL2_eps
        nlinarith only [h3, hpow, hε]
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hδ_pos.le _))
    have hδ_rpow_ge1 : 1 ≤ δ ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
      exact Real.rpow_le_one hδ_pos.le (by linarith only [hδ_ub]) (by norm_num)
    have hA_rpow : ε / 2 ≤ (ε / 2) * δ ^ (-(1 / 4 : ℝ)) := by nlinarith only [hδ_rpow_ge1, hε]
    linarith only [hint1, hA_bd, hB_int, hA_rpow]
  · push Not at hord
    rw [intervalIntegral.integral_symm]
    have hnn : 0 ≤ ∫ V in (V0 C0' T)..(60 * L_2 T), Real.exp V * P T {t | V < W_delta δ t} :=
      intervalIntegral.integral_nonneg hord.le fun V _ => mul_nonneg (Real.exp_pos V).le (hf_nn V)
    have hrhs_nn : 0 ≤ ε * δ ^ (-(1 / 4 : ℝ)) := mul_nonneg hε.le (Real.rpow_nonneg hδ_pos.le _)
    linarith only [hnn, hrhs_nn]

/-! ## 2. Headline Proposition 4.1 (Continuous, Discrete RH, and Joint Micro-Window Form) -/

private lemma bfm_len_cond_prop41 {T : ℝ} {X : ℕ}
    (hT : Real.exp 4 ≤ T) (hX1 : 1 ≤ X) (hX : (X : ℝ) ≤ T / (L_T T) ^ 4) :
    (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 4) hT
  have hLT4 : 4 ≤ L_T T := by unfold L_T; rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hT
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_le_T : (X : ℝ) ≤ T := hX.trans (div_le_self hT_pos.le (one_le_pow₀ (by linarith only [hLT4])))
  have hlogXT : Real.log ((X : ℝ) * T) ≤ 2 * L_T T := by
    rw [Real.log_mul hX_pos.ne' hT_pos.ne']
    have hlogX : Real.log (X : ℝ) ≤ L_T T := Real.log_le_log hX_pos hX_le_T
    change Real.log (X : ℝ) + L_T T ≤ 2 * L_T T; linarith only [hlogX]
  have hlogXT_nn : 0 ≤ Real.log ((X : ℝ) * T) :=
    Real.log_nonneg (by nlinarith only [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX1,
      show (1 : ℝ) ≤ T by linarith only [hT, Real.add_one_le_exp (4 : ℝ)]])
  have hsq : (Real.log ((X : ℝ) * T)) ^ 2 ≤ 4 * (L_T T) ^ 2 := by
    have := pow_le_pow_left₀ hlogXT_nn hlogXT 2; linarith only [this]
  calc (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2
      ≤ (T / (L_T T) ^ 4) * (4 * (L_T T) ^ 2) := mul_le_mul hX hsq (sq_nonneg _) (by positivity)
    _ = T * (4 / (L_T T) ^ 2) := by field_simp [(by linarith only [hLT4] : L_T T ≠ 0)]
    _ ≤ T * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith only [hLT4])) hT_pos.le
    _ = T := mul_one T

/-- **Proposition 4.1 (Seam (c) — Continuous Measure `P_cont`):**
Under `RiemannHypothesis`, for any `c > 0`, `C0' ≥ 1`, `ε > 0`, there exists `T₀` such that
uniformly for `T ≥ T₀` and `c / L_T T ≤ δ ≤ 1/2`:
`∫ V in (60 * L_2 T)..(V0 C0' T), Real.exp V * P_cont T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))`. -/
theorem seam_c_prop41_cont {c C0' ε : ℝ} (hc : 0 < c) (hC0' : 1 ≤ C0') (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        ∫ V in (60 * L_2 T)..(V0 C0' T),
          Real.exp V * P_cont T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨T_A, _, hCaseA⟩ := seam_c_case_a_integral_cont hc hC0' (half_pos hε)
  obtain ⟨C_mv1, hC1, hmv1⟩ := bfh_lemma24_cont_moment
  obtain ⟨C_mv2, hC2, hmv2⟩ := bfh_lemma24_sq_cont_moment
  obtain ⟨C_t, hCt, htilt⟩ := seam_c_tilted_moment_cont
  set C_M : ℝ := 1 + max C_mv1 C_mv2
  have hCM : 1 ≤ C_M := by dsimp only [C_M]; linarith only [le_max_left C_mv1 C_mv2, hC1]
  obtain ⟨T_B, hTBe, hCaseB_eng⟩ := seam_c_case_b_engine hc hC0' hCM hCt
  set T_B' : ℝ := max T_B (Real.exp (Real.exp (Real.exp 200)))
  set C_B : ℝ := (3 * C_M + 8 * C_t) * Real.exp 2
  obtain ⟨T₀, hT₀, hint⟩ := prop41_integral_of_case_a_and_case_b (c := c) (C0' := C0') (C_B := C_B)
    (T_A := T_A) (T_B := T_B') (ε := ε) hc hC0' (by dsimp only [C_B]; positivity) hε
    (fun T hT E => P_cont_nonneg hT E) (fun T hT _ _ hsub => P_cont_mono hT hsub) (fun T hT => P_cont_union_le hT)
    hCaseA (fun hRH {T δ V} hT hδ_lb hδ_ub hV_lo hV_hi => by
      have hTB : T_B ≤ T := (le_max_left _ _).trans hT
      have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := (le_max_right _ _).trans hT
      have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT200
      have hT_gt1 : 1 < T := lt_of_lt_of_le (by linarith only [Real.add_one_le_exp (Real.exp (Real.exp 200)), Real.exp_pos (Real.exp 200)]) hT200
      have hLT_ge : Real.exp (Real.exp 200) ≤ L_T T := by
        unfold L_T; rw [← Real.log_exp (Real.exp (Real.exp 200))]; exact Real.log_le_log (Real.exp_pos _) hT200
      have hL2_ge : Real.exp 200 ≤ L_2 T := by
        unfold L_2 L_T at *; rw [← Real.log_exp (Real.exp 200)]; exact Real.log_le_log (Real.exp_pos _) hLT_ge
      have hL3_ge : 200 ≤ L_3 T := by
        unfold L_3 L_2 at *; rw [← Real.log_exp 200]; exact Real.log_le_log (Real.exp_pos _) hL2_ge
      have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
      have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos _) hL2_ge
      have hLT1 : 1 ≤ L_T T := (by linarith only [Real.add_one_le_exp (Real.exp 200), Real.exp_pos 200] : (1 : ℝ) ≤ Real.exp (Real.exp 200)).trans hLT_ge
      have htow := tower_bounds_of_L3 hT_pos hLT_pos hL2_pos hL3_ge
      have hx0_ge2 : 2 ≤ x0 T := by
        have hx0_pos : 0 < x0 T := Real.rpow_pos_of_pos hT_pos _
        rw [← Real.exp_log hx0_pos]
        exact (by linarith only [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans
          (Real.exp_le_exp.mpr (by linarith only [htow.1, htow.2.2.2]))
      have hred : P_cont T {t | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} =
          P_cont T {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} := by
        unfold P_cont; congr 3; ext t; simp
      rw [hred]
      refine hCaseB_eng (E := E_cont T) hRH hTB hδ_lb hδ_ub hV_lo hV_hi
        (fun hsub => P_cont_mono hT_pos hsub) (P_cont_union_le hT_pos) (by unfold P_cont; simp)
        (fun f a ha hf_nn hf_cont => markov_cont hT_pos hf_nn hf_cont.continuousOn.integrableOn_Icc
          (measurableSet_Icc.inter (measurableSet_Icc.inter (measurableSet_lt measurable_const hf_cont.measurable)))
          ha (fun _ _ ht => ht.2.le)) ?_ ?_ ?_
      · intro S hS B q hB hSB coeff hq hBq
        have h1 := hmv1 hS hB hSB coeff hT_pos (q := q)
        have hrat : ((B ^ q : ℕ) : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr (hBq.trans (div_le_self hT_pos.le (one_le_pow₀ hLT1)))
        have hfac : 1 + C_mv1 * ((B ^ q : ℕ) : ℝ) / T ≤ C_M := by
          rw [mul_div_assoc]; dsimp only [C_M]; nlinarith only [le_max_left C_mv1 C_mv2, mul_le_mul_of_nonneg_left hrat hC1.le]
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _))
          (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q))
      · intro S hS B q hB hSB coeff hq hBq
        have h1 := hmv2 hS hB hSB coeff hT_pos (q := q)
        have hrat : ((B ^ (2 * q) : ℕ) : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr (hBq.trans (div_le_self hT_pos.le (one_le_pow₀ hLT1)))
        have hfac : 1 + C_mv2 * ((B ^ (2 * q) : ℕ) : ℝ) / T ≤ C_M := by
          rw [mul_div_assoc]; dsimp only [C_M]; nlinarith only [le_max_right C_mv1 C_mv2, mul_le_mul_of_nonneg_left hrat hC2.le]
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _))
          (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q))
      · intro Q hQ hdisj B_Q q hBQ hQB coeff hlen
        exact htilt hT_gt1 hx0_ge2 hQ hdisj hBQ hQB coeff (hlen.trans (div_le_self hT_pos.le (one_le_pow₀ hLT1))))
  exact ⟨T₀, (le_max_right _ _).trans hT₀, hint⟩

/-- **Proposition 4.1 (Seam (c) — Discrete RH Measure `P_disc`):**
Under `RiemannHypothesis`, for any `c > 0`, `C0' ≥ 1`, `ε > 0`, there exists `T₀` such that
uniformly for `T ≥ T₀` and `c / L_T T ≤ δ ≤ 1/2`:
`∫ V in (60 * L_2 T)..(V0 C0' T), Real.exp V * P_disc T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))`. -/
theorem seam_c_prop41_disc {c C0' ε : ℝ} (hc : 0 < c) (hC0' : 1 ≤ C0') (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        ∫ V in (60 * L_2 T)..(V0 C0' T),
          Real.exp V * P_disc T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨T_A, _, hCaseA⟩ := seam_c_case_a_integral_disc hc hC0' (half_pos hε)
  obtain ⟨C_d1, T_d1, hCd1, _, hdisc1⟩ := bfh_lemma24_disc_moment
  obtain ⟨C_d2, T_d2, hCd2, _, hdisc2⟩ := bfh_lemma24_sq_disc_moment
  obtain ⟨C_t, T_t, hCt, _, htilt⟩ := seam_c_tilted_moment_disc hc
  set C_M : ℝ := max 1 (max C_d1 C_d2)
  obtain ⟨T_B, hTBe, hCaseB_eng⟩ := seam_c_case_b_engine hc hC0' (le_max_left _ _) hCt
  set T_B' : ℝ := max (max T_B T_t) (max T_d1 T_d2)
  set C_B : ℝ := (3 * C_M + 8 * C_t) * Real.exp 2
  obtain ⟨T₀, hT₀, hint⟩ := prop41_integral_of_case_a_and_case_b (c := c) (C0' := C0') (C_B := C_B)
    (T_A := T_A) (T_B := T_B') (ε := ε) hc hC0' (by dsimp only [C_B, C_M]; positivity) hε
    (fun T _ E => P_disc_nonneg T E) (fun T _ _ _ hsub => P_disc_mono T hsub) (fun T _ => P_disc_union_le T)
    hCaseA (fun hRH {T δ V} hT hδ_lb hδ_ub hV_lo hV_hi => by
      have hTB : T_B ≤ T := ((le_max_left T_B T_t).trans (le_max_left _ _)).trans hT
      have hTt : T_t ≤ T := ((le_max_right T_B T_t).trans (le_max_left _ _)).trans hT
      have hTd1 : T_d1 ≤ T := ((le_max_left T_d1 T_d2).trans (le_max_right _ _)).trans hT
      have hTd2 : T_d2 ≤ T := ((le_max_right T_d1 T_d2).trans (le_max_right _ _)).trans hT
      have hTe4 : Real.exp 4 ≤ T := by
        have h1 : (4 : ℝ) ≤ Real.exp (Real.exp (Real.exp 3)) := by
          linarith only [Real.add_one_le_exp (Real.exp (Real.exp 3)), Real.add_one_le_exp (Real.exp 3), Real.add_one_le_exp (3 : ℝ)]
        exact (Real.exp_le_exp.mpr h1).trans (hTBe.trans hTB)
      have hred : P_disc T {t | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} =
          P_disc T {t ∈ Set.Icc T (2 * T) | V < W_delta δ t ∧ ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2} := by
        unfold P_disc; congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ρ; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun ⟨hρ, hlt⟩ => ⟨hρ, ⟨⟨hρ.2.1.le, hρ.2.2⟩, hlt⟩⟩, fun ⟨hρ, ⟨_, hlt⟩⟩ => ⟨hρ, hlt⟩⟩
      rw [hred]
      refine hCaseB_eng (E := E_disc T) hRH hTB hδ_lb hδ_ub hV_lo hV_hi
        (fun hsub => P_disc_mono T hsub) (P_disc_union_le T) (by unfold P_disc; simp)
        (fun f a ha hf_nn _ => ?_) ?_ ?_ ?_
      · have hsub : {t ∈ Set.Icc T (2 * T) | a < f t} ⊆ {t | a < max (f t) 0} := fun t ht => lt_of_lt_of_le ht.2 (le_max_left _ _)
        have hm := (P_disc_mono T hsub).trans (markov_disc T (f := fun t => max (f t) 0)
          (fun _ => le_max_right _ _) ha (fun _ ht => ht.le))
        have heq : E_disc T (fun t => max (f t) 0) = E_disc T f := by
          unfold E_disc; congr 1
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          have hρ' := (Set.Finite.mem_toFinset (Zeta23.zerosIn_finite T (2 * T))).mp hρ
          dsimp only; rw [max_eq_left (hf_nn ρ.im ⟨hρ'.2.1.le, hρ'.2.2⟩)]
        rwa [heq] at hm
      · intro S hS B q hB hSB coeff hq hBq
        by_cases hB2 : 2 ≤ B
        · have hX2 : 2 ≤ B ^ q := le_trans hB2 (Nat.le_self_pow (by omega) B)
          have h1 := hdisc1 hRH hS hB hSB coeff hTd1 hX2 (bfm_len_cond_prop41 hTe4 (one_le_pow₀ hB) hBq)
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((le_max_left C_d1 C_d2).trans (le_max_right 1 _)) (Nat.cast_nonneg _))
            (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q))
        · have hemp : S = ∅ := by
            ext p; simp only [Finset.notMem_empty, iff_false]; intro hp
            have := (hS p hp).two_le; have := hSB p hp; omega
          subst hemp
          have hzero : E_disc T (fun t => ‖∑ p ∈ (∅ : Finset ℕ), coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) = 0 := by
            unfold E_disc; simp [zero_pow (by omega : 2 * q ≠ 0)]
          rw [hzero]; positivity
      · intro S hS B q hB hSB coeff hq hBq
        by_cases hB2 : 2 ≤ B
        · have hX2 : 2 ≤ B ^ (2 * q) := le_trans hB2 (Nat.le_self_pow (by omega) B)
          have h1 := hdisc2 hRH hS hB hSB coeff hTd2 hX2 (bfm_len_cond_prop41 hTe4 (one_le_pow₀ hB) hBq)
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((le_max_right C_d1 C_d2).trans (le_max_right 1 _)) (Nat.cast_nonneg _))
            (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q))
        · have hemp : S = ∅ := by
            ext p; simp only [Finset.notMem_empty, iff_false]; intro hp
            have := (hS p hp).two_le; have := hSB p hp; omega
          subst hemp
          have hzero : E_disc T (fun t => ‖∑ p ∈ (∅ : Finset ℕ), coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) = 0 := by
            unfold E_disc; simp [zero_pow (by omega : 2 * q ≠ 0)]
          rw [hzero]; positivity
      · intro Q hQ hdisj B_Q q hBQ hQB coeff hlen
        exact htilt hRH hTt hδ_lb hδ_ub hQ hdisj hBQ hQB coeff hlen)
  exact ⟨T₀, (le_max_right _ _).trans hT₀, hint⟩

/-- **Proposition 4.1 (Seam (c) — Joint Continuous + Discrete RH Micro-Window Form):**
Under `RiemannHypothesis`, for any `c > 0`, `C0' ≥ 1`, `ε > 0`, there exists `T₀` such that
uniformly for `T ≥ T₀` and every `δ` in the companion micro-window `c / L_T T ≤ δ`,
`δ * L_T T ≤ (L_2 T) ^ (1 / 2 : ℝ)`, BOTH the continuous and discrete Range-3 tail integrals satisfy:
`∫ V in (60 * L_2 T)..(V0 C0' T), Real.exp V * P_* T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))`. -/
theorem seam_c_prop41_both {c C0' ε : ℝ} (hc : 0 < c) (hC0' : 1 ≤ C0') (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (1 / 2 : ℝ) →
        (∫ V in (60 * L_2 T)..(V0 C0' T),
            Real.exp V * P_cont T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))) ∧
        (∫ V in (60 * L_2 T)..(V0 C0' T),
            Real.exp V * P_disc T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ)))) := by
  obtain ⟨T_c, hTc, hcont⟩ := seam_c_prop41_cont hc hC0' hε
  obtain ⟨T_d, hTd, hdisc⟩ := seam_c_prop41_disc hc hC0' hε
  set T₀ : ℝ := max (max T_c T_d) (Real.exp (Real.exp 100))
  refine ⟨T₀, hTc.trans ((le_max_left _ _).trans (le_max_left _ _)), fun hRH {T δ} hT hδ_lb hδ_mw => ?_⟩
  have hTe2 : Real.exp (Real.exp 100) ≤ T := (le_max_right _ _).trans hT
  have hLT_ge : Real.exp 100 ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp 100)]; exact Real.log_le_log (Real.exp_pos _) hTe2
  have hL2_ge : 100 ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_ge]
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hδ_ub : δ ≤ 1 / 2 := by
    have hsqrt : (L_2 T) ^ (1 / 2 : ℝ) ≤ L_2 T :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_ge]) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (Real.rpow_one _).le
    have h2L2 : 2 * L_2 T ≤ L_T T := by
      have h1 := Real.sum_le_exp_of_nonneg hL2_pos.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1
      rw [show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos] at h1
      nlinarith only [h1, hL2_ge]
    nlinarith only [hδ_mw, hsqrt, h2L2, hLT_pos]
  exact ⟨hcont hRH (((le_max_left _ _).trans (le_max_left _ _)).trans hT) hδ_lb hδ_ub,
         hdisc hRH (((le_max_right _ _).trans (le_max_left _ _)).trans hT) hδ_lb hδ_ub⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `seam_c_prop41_both` yields an explicit finite threshold `T₀` for
`(c, C0', ε) = (1, 10^7, 1/100)`. -/
example : ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ := by
  obtain ⟨T₀, hT₀, _⟩ := seam_c_prop41_both (c := 1) (C0' := 10 ^ 7) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨T₀, hT₀⟩

end MicroWindow.SeamC
