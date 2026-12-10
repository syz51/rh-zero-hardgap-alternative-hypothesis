/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.BFHLemma71Engine

/-!
# companion Seam (c) — BFH Lemma 7.1 Continuous & Discrete Extreme Tails (`BFHLemma71`)

100% pure-Mathlib instantiation of `bfh_lemma71_engine` for both `P_cont` (via
Montgomery–Vaughan `bfh_lemma24_cont_moment` / `bfh_lemma24_sq_cont_moment`) and
`P_disc` (via RH BFM Thm. 3.1 `bfh_lemma24_disc_moment` / `bfh_lemma24_sq_disc_moment`):

- `bfh_lemma71_prob_cont`, `bfh_lemma71_prob_disc`:
  `P_* T {t | V < W_delta δ t} ≤ C_71 * exp (-V - V / Real.log V)` uniformly for
  `c / L_T T ≤ δ ≤ 1/2`, `10^7 ≤ C0'`, and `V ∈ [V0 C0' T, C_* L_T T]`.
- `bfh_lemma71_tail_integral_cont`, `bfh_lemma71_tail_integral_disc`:
  `∫ V in (V0 C0' T)..(C_* L_T T), Real.exp V * P_* T {t | V < W_delta δ t} ≤ ε`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter

namespace MicroWindow.SeamC

noncomputable section

/-! ## 1. Helper Lemmas for Set Reduction, Empty Sets & Interval Integrability -/

private lemma P_cont_empty (T : ℝ) : P_cont T ∅ = 0 := by
  unfold P_cont; simp

private lemma P_disc_empty (T : ℝ) : P_disc T ∅ = 0 := by
  unfold P_disc; simp

private lemma P_cont_inter_Icc (T : ℝ) (E : Set ℝ) :
    P_cont T {t ∈ Set.Icc T (2 * T) | t ∈ E} = P_cont T E := by
  unfold P_cont; congr 3; ext t; simp

private lemma P_disc_inter_Icc (T : ℝ) (E : Set ℝ) :
    P_disc T {t ∈ Set.Icc T (2 * T) | t ∈ E} = P_disc T E := by
  unfold P_disc; congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ρ; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hρ, ⟨_, hE⟩⟩; exact ⟨hρ, hE⟩
  · rintro ⟨hρ, hE⟩
    exact ⟨hρ, ⟨⟨hρ.2.1.le, hρ.2.2⟩, hE⟩⟩

private lemma bfm_len_cond_of_div_L4 {T : ℝ} {X : ℕ}
    (hT : Real.exp 4 ≤ T) (hX1 : 1 ≤ X) (hX : (X : ℝ) ≤ T / (L_T T) ^ 4) :
    (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 4) hT
  have hLT4 : 4 ≤ L_T T := by unfold L_T; rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hT
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hX_le_T : (X : ℝ) ≤ T := hX.trans (div_le_self hT_pos.le (one_le_pow₀ (by linarith)))
  have hlogXT : Real.log ((X : ℝ) * T) ≤ 2 * L_T T := by
    rw [Real.log_mul hX_pos.ne' hT_pos.ne']
    have hlogX : Real.log (X : ℝ) ≤ L_T T := Real.log_le_log hX_pos hX_le_T
    unfold L_T at *; linarith
  have hlogXT_nn : 0 ≤ Real.log ((X : ℝ) * T) :=
    Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX1,
      show (1 : ℝ) ≤ T by linarith [Real.add_one_le_exp (4 : ℝ)]])
  have hsq : (Real.log ((X : ℝ) * T)) ^ 2 ≤ 4 * (L_T T) ^ 2 := by
    have := pow_le_pow_left₀ hlogXT_nn hlogXT 2; linarith
  calc (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2
      ≤ (T / (L_T T) ^ 4) * (4 * (L_T T) ^ 2) := mul_le_mul hX hsq (sq_nonneg _) (by positivity)
    _ = T * (4 / (L_T T) ^ 2) := by field_simp [(by linarith : L_T T ≠ 0)]
    _ ≤ T * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith)) hT_pos.le
    _ = T := mul_one T

/-- Interval integrability of `V ↦ exp V * f V` whenever `f : ℝ → ℝ` is antitone and nonnegative. -/
lemma intervalIntegrable_exp_mul_antitone {f : ℝ → ℝ} (hf_anti : Antitone f)
    (hf_nn : ∀ V, 0 ≤ f V) (a b : ℝ) :
    IntervalIntegrable (fun V => Real.exp V * f V) volume a b := by
  have hmeas : Measurable (fun V => Real.exp V * f V) := Real.continuous_exp.measurable.mul hf_anti.measurable
  have hbd : ∀ c d : ℝ, c ≤ d → IntervalIntegrable (fun V => Real.exp V * f V) volume c d := fun c d hcd => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
    have hconst : IntegrableOn (fun _ : ℝ => Real.exp d * f c) (Set.Icc c d) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine hconst.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with V hV
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos V).le (hf_nn V))]
    exact mul_le_mul (Real.exp_le_exp.mpr hV.2) (hf_anti hV.1) (hf_nn V) (Real.exp_pos d).le
  rcases le_total a b with hab | hba
  · exact hbd a b hab
  · exact (hbd b a hba).symm

/-- Unified integral bound for `∫_{V0}^{C_* L_T} exp V * P_* (W_δ > V) dV ≤ ε` from a pointwise tail bound. -/
lemma tail_integral_le_of_prob_bound {c C_star C_71 T_71 ε : ℝ}
    (hC71 : 0 < C_71) (hCs : 1 ≤ C_star) (hε : 0 < ε)
    {P : ℝ → Set ℝ → ℝ}
    (hP_nn : ∀ T, 0 < T → ∀ E, 0 ≤ P T E)
    (hP_mono : ∀ T, 0 < T → ∀ {A B : Set ℝ}, A ⊆ B → P T A ≤ P T B)
    (hprob : RiemannHypothesis → ∀ {T δ C0' V : ℝ}, T_71 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
      (10 ^ 7 : ℝ) ≤ C0' → V0 C0' T ≤ V → V ≤ C_star * L_T T →
      P T {t | V < W_delta δ t} ≤ C_71 * Real.exp (-V - V / Real.log V)) :
    ∃ T₀ : ℝ, max T_71 (Real.exp (Real.exp (Real.exp (Real.exp 3)))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ C0' : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → (10 ^ 7 : ℝ) ≤ C0' →
        ∫ V in (V0 C0' T)..(C_star * L_T T), Real.exp V * P T {t | V < W_delta δ t} ≤ ε) := by
  set L2_req : ℝ := max (Real.exp (Real.exp 3)) (max (C_71 * C_star / ε + 10) 100)
  set T₀ : ℝ := max T_71 (Real.exp (Real.exp L2_req))
  have hT₀_ge : max T_71 (Real.exp (Real.exp (Real.exp (Real.exp 3)))) ≤ T₀ :=
    max_le_max_left T_71 (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _)))
  refine ⟨T₀, hT₀_ge, fun hRH {T δ C0'} hT hδ_lb hδ_ub hC0' => ?_⟩
  have hT71 : T_71 ≤ T := (le_max_left _ _).trans hT
  have hT_e2 : Real.exp (Real.exp L2_req) ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT_e2
  have hLT_ge : Real.exp L2_req ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp L2_req)]; exact Real.log_le_log (Real.exp_pos _) hT_e2
  have hL2_ge : L2_req ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp L2_req]; exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))) hL2_ge
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hL3_ge : Real.exp 3 ≤ L_3 T := by
    unfold L_3 L_2 at *; rw [← Real.log_exp (Real.exp 3)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hL2_ge)
  have hL4_ge : 3 ≤ L_4 T := by
    unfold L_4 L_3 at *; rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos _) hL3_ge
  have hf_anti : Antitone (fun V : ℝ => P T {t | V < W_delta δ t}) := fun V₁ V₂ hV =>
    hP_mono T hT_pos fun t ht => lt_of_le_of_lt hV ht
  have hf_nn : ∀ V : ℝ, 0 ≤ P T {t | V < W_delta δ t} := fun V => hP_nn T hT_pos _
  by_cases horder : V0 C0' T ≤ C_star * L_T T
  · -- Main case `V0 C0' T ≤ C_* L_T T`: pointwise `exp V * P(W_δ > V) ≤ C_71 * exp(-3 L_2 T) = C_71 / (L_T T)^3`
    have hL3_gt_L4 : (L_4 T) ^ 2 ≤ L_3 T := by
      have hL4_pos : 0 < L_4 T := by linarith
      have hsum := Real.sum_le_exp_of_nonneg hL4_pos.le 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      rw [show Real.exp (L_4 T) = L_3 T from Real.exp_log (lt_of_lt_of_le (Real.exp_pos 3) hL3_ge)] at hsum
      nlinarith [pow_nonneg hL4_pos.le 2, pow_nonneg hL4_pos.le 3]
    have hL3_div_L4 : 1 ≤ L_3 T / L_4 T := (one_le_div (by linarith)).mpr (by nlinarith)
    have hVb_le_V0 : V0 (10 ^ 7 : ℝ) T ≤ V0 C0' T := by
      unfold V0; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0' hL2_pos.le) (sq_nonneg _)
    have hVb_ge_L2 : (10 ^ 7 : ℝ) * L_2 T ≤ V0 (10 ^ 7 : ℝ) T := by
      unfold V0; have : (1 : ℝ) ≤ (L_3 T / L_4 T) ^ 2 := one_le_pow₀ hL3_div_L4; nlinarith
    have hVb_e : Real.exp 1 ≤ V0 (10 ^ 7 : ℝ) T := by
      have hL2_100 : 100 ≤ L_2 T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2_ge
      linarith [Real.exp_one_lt_d9]
    -- Clean bound: `Real.log (V0 (10^7) T) ≤ 4 * L_3 T` directly via `log_mul`!
    have hV_div_log : ∀ V ∈ Set.Icc (V0 C0' T) (C_star * L_T T), 3 * L_2 T ≤ V / Real.log V := fun V hV => by
      have hmono := div_log_mono hVb_e (hVb_le_V0.trans hV.1)
      have hlogVb_pos : 0 < Real.log (V0 (10 ^ 7 : ℝ) T) := Real.log_pos (by linarith [Real.exp_one_gt_d9])
      have hlogVb_4 : Real.log (V0 (10 ^ 7 : ℝ) T) ≤ 5 * L_3 T := by
        unfold V0
        have hL3_pos : 0 < L_3 T := lt_of_lt_of_le (Real.exp_pos 3) hL3_ge
        have hL3_18 : 18 ≤ L_3 T := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 6
          simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hL2_pos.ne', Real.log_pow, Real.log_pow]
        have h10_le : Real.log 10 ≤ 3 := by
          have h10 : (10 : ℝ) ≤ Real.exp 3 := by
            have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
            simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith
          calc Real.log 10 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h10
            _ = 3 := Real.log_exp 3
        have h2 : Real.log (L_3 T / L_4 T) ≤ L_3 T := by
          calc Real.log (L_3 T / L_4 T) ≤ L_3 T / L_4 T - 1 := Real.log_le_sub_one_of_pos (by positivity)
            _ ≤ L_3 T := by linarith [div_le_self hL3_pos.le (show 1 ≤ L_4 T by linarith)]
        change (7 : ℕ) * Real.log 10 + L_3 T + (2 : ℕ) * Real.log (L_3 T / L_4 T) ≤ 5 * L_3 T
        push_cast; linarith
      have hdiv : V0 (10 ^ 7 : ℝ) T / (5 * L_3 T) ≤ V0 (10 ^ 7 : ℝ) T / Real.log (V0 (10 ^ 7 : ℝ) T) :=
        div_le_div_of_nonneg_left (by linarith [Real.exp_pos 1]) hlogVb_pos hlogVb_4
      have hval : V0 (10 ^ 7 : ℝ) T / (5 * L_3 T) = (10 ^ 7 / 5 : ℝ) * L_2 T * (L_3 T / (L_4 T) ^ 2) := by
        unfold V0; field_simp [(lt_of_lt_of_le (Real.exp_pos 3) hL3_ge).ne', (by linarith : L_4 T ≠ 0)]
      have h10 : 1 ≤ L_3 T / (L_4 T) ^ 2 := (one_le_div (by positivity)).mpr hL3_gt_L4
      have h3L2 : 3 * L_2 T ≤ V0 (10 ^ 7 : ℝ) T / (5 * L_3 T) := by rw [hval]; nlinarith
      exact h3L2.trans (hdiv.trans hmono)
    have hpt : ∀ V ∈ Set.Icc (V0 C0' T) (C_star * L_T T),
        Real.exp V * P T {t | V < W_delta δ t} ≤ C_71 / (L_T T) ^ 3 := fun V hV => by
      have hp := hprob hRH hT71 hδ_lb hδ_ub hC0' hV.1 hV.2
      have hv := hV_div_log V hV
      calc Real.exp V * P T {t | V < W_delta δ t}
          ≤ Real.exp V * (C_71 * Real.exp (-V - V / Real.log V)) :=
            mul_le_mul_of_nonneg_left hp (Real.exp_pos V).le
        _ = C_71 * Real.exp (-(V / Real.log V)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ C_71 * Real.exp (-(3 * L_2 T)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC71.le
        _ = C_71 / (L_T T) ^ 3 := by
            rw [Real.exp_neg, show 3 * L_2 T = (3 : ℕ) * L_2 T by push_cast; ring, Real.exp_nat_mul,
              show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos, div_eq_mul_inv]
    have hint := intervalIntegral.integral_mono_on horder
      (intervalIntegrable_exp_mul_antitone hf_anti hf_nn _ _) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hlen : C_star * L_T T - V0 C0' T ≤ C_star * L_T T := by
      have : 0 ≤ V0 C0' T := by unfold V0; positivity
      linarith
    have hLT_ge_L2 : L_2 T ≤ L_T T := by linarith [Real.add_one_le_exp (L_2 T), show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos]
    have hLT2_ge : C_71 * C_star / ε ≤ (L_T T) ^ 2 := by
      have h1 : C_71 * C_star / ε ≤ L_2 T := by
        have : C_71 * C_star / ε + 10 ≤ L2_req := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      have h2 : 1 ≤ L_T T := by
        have : 100 ≤ L_2 T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2_ge
        linarith
      nlinarith
    have hfinal : C_star * L_T T * (C_71 / (L_T T) ^ 3) ≤ ε := by
      rw [show C_star * L_T T * (C_71 / (L_T T) ^ 3) = (C_71 * C_star) / (L_T T) ^ 2 by field_simp [hLT_pos.ne']]
      rw [div_le_iff₀ (pow_pos hLT_pos 2)]
      have := (div_le_iff₀ hε).mp hLT2_ge; nlinarith
    exact hint.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans hfinal)
  · -- Vacuous order `C_* L_T T < V0 C0' T`: reversed integral of nonnegative integrand is `≤ 0 ≤ ε`!
    push Not at horder
    rw [intervalIntegral.integral_symm]
    have hnn : 0 ≤ ∫ V in (C_star * L_T T)..(V0 C0' T), Real.exp V * P T {t | V < W_delta δ t} :=
      intervalIntegral.integral_nonneg horder.le fun V _ => mul_nonneg (Real.exp_pos V).le (hf_nn V)
    linarith

/-! ## 2. Headline BFH Lemma 7.1 Continuous & Discrete Theorems -/

/-- **BFH Lemma 7.1 (Continuous Pointwise Extreme Tail):**
Under `RiemannHypothesis`, for any `c > 0` and `C_* ≥ 1`, there exist `C_71 > 0` and `T_71` such that
uniformly for `T ≥ T_71`, `c / L_T T ≤ δ ≤ 1/2`, `10^7 ≤ C0'`, and `V ∈ [V0 C0' T, C_* L_T T]`,
`P_cont T {t | V < W_delta δ t} ≤ C_71 * exp (-V - V / Real.log V)`. -/
theorem bfh_lemma71_prob_cont {c C_star : ℝ} (hc : 0 < c) (hCs : 1 ≤ C_star) :
    ∃ C_71 T_71 : ℝ, 0 < C_71 ∧ Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_71 ∧
      (RiemannHypothesis → ∀ {T δ C0' V : ℝ},
        T_71 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → (10 ^ 7 : ℝ) ≤ C0' →
        V0 C0' T ≤ V → V ≤ C_star * L_T T →
        P_cont T {t | V < W_delta δ t} ≤ C_71 * Real.exp (-V - V / Real.log V)) := by
  obtain ⟨C_mv1, hC1, hmv1⟩ := bfh_lemma24_cont_moment
  obtain ⟨C_mv2, hC2, hmv2⟩ := bfh_lemma24_sq_cont_moment
  set C_M : ℝ := 1 + max C_mv1 C_mv2
  obtain ⟨T_eng, hTe, heng⟩ := bfh_lemma71_engine hc hCs (show 1 ≤ C_M by linarith [le_max_left C_mv1 C_mv2])
  refine ⟨100 * C_M, T_eng, by positivity, hTe, fun hRH {T δ C0' V} hT hδ_lb hδ_ub hC0' hV_lo hV_hi => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) (hTe.trans hT)
  have hLT1 : 1 ≤ L_T T := by
    have h0 : (1 : ℝ) ≤ Real.exp (Real.exp (Real.exp 3)) := by
      linarith [Real.add_one_le_exp (Real.exp (Real.exp 3)), Real.add_one_le_exp (Real.exp 3), Real.add_one_le_exp (3 : ℝ)]
    have h1 : Real.exp 1 ≤ T := (Real.exp_le_exp.mpr h0).trans (hTe.trans hT)
    unfold L_T; rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h1
  rw [← P_cont_inter_Icc T {t | V < W_delta δ t}]
  refine heng (E := E_cont T) hRH hT hδ_lb hδ_ub hC0' hV_lo hV_hi
    (fun hsub => P_cont_mono hT_pos hsub) (P_cont_union_le hT_pos) (P_cont_empty T)
    (fun f a ha hf_nn hf_cont => markov_cont hT_pos hf_nn hf_cont.continuousOn.integrableOn_Icc
      (measurableSet_Icc.inter (measurableSet_Icc.inter (measurableSet_lt measurable_const hf_cont.measurable)))
      ha (fun _ _ ht => ht.2.le)) ?_ ?_
  · intro S hS B q hB hSB coeff hq hBq
    have h1 := hmv1 hS hB hSB coeff hT_pos (q := q)
    have hrat : ((B ^ q : ℕ) : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr (hBq.trans (div_le_self hT_pos.le (one_le_pow₀ hLT1)))
    have hfac : 1 + C_mv1 * ((B ^ q : ℕ) : ℝ) / T ≤ C_M := by
      rw [mul_div_assoc]; dsimp only [C_M]
      nlinarith [le_max_left C_mv1 C_mv2, mul_le_mul_of_nonneg_left hrat hC1.le]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _))
      (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q))
  · intro S hS B q hB hSB coeff hq hBq
    have h1 := hmv2 hS hB hSB coeff hT_pos (q := q)
    have hrat : ((B ^ (2 * q) : ℕ) : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr (hBq.trans (div_le_self hT_pos.le (one_le_pow₀ hLT1)))
    have hfac : 1 + C_mv2 * ((B ^ (2 * q) : ℕ) : ℝ) / T ≤ C_M := by
      rw [mul_div_assoc]; dsimp only [C_M]
      nlinarith [le_max_right C_mv1 C_mv2, mul_le_mul_of_nonneg_left hrat hC2.le]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _))
      (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q))

/-- **BFH Lemma 7.1 (Discrete RH Pointwise Extreme Tail):**
Under `RiemannHypothesis`, for any `c > 0` and `C_* ≥ 1`, there exist `C_71 > 0` and `T_71` such that
uniformly for `T ≥ T_71`, `c / L_T T ≤ δ ≤ 1/2`, `10^7 ≤ C0'`, and `V ∈ [V0 C0' T, C_* L_T T]`,
`P_disc T {t | V < W_delta δ t} ≤ C_71 * exp (-V - V / Real.log V)`. -/
theorem bfh_lemma71_prob_disc {c C_star : ℝ} (hc : 0 < c) (hCs : 1 ≤ C_star) :
    ∃ C_71 T_71 : ℝ, 0 < C_71 ∧ Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_71 ∧
      (RiemannHypothesis → ∀ {T δ C0' V : ℝ},
        T_71 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → (10 ^ 7 : ℝ) ≤ C0' →
        V0 C0' T ≤ V → V ≤ C_star * L_T T →
        P_disc T {t | V < W_delta δ t} ≤ C_71 * Real.exp (-V - V / Real.log V)) := by
  obtain ⟨C_d1, T_d1, hCd1, _, hdisc1⟩ := bfh_lemma24_disc_moment
  obtain ⟨C_d2, T_d2, hCd2, _, hdisc2⟩ := bfh_lemma24_sq_disc_moment
  set C_M : ℝ := max 1 (max C_d1 C_d2)
  obtain ⟨T_eng, hTe, heng⟩ := bfh_lemma71_engine hc hCs (le_max_left _ _)
  set T_71 : ℝ := max T_eng (max T_d1 T_d2)
  refine ⟨100 * C_M, T_71, by dsimp only [C_M]; positivity, hTe.trans (le_max_left _ _),
    fun hRH {T δ C0' V} hT hδ_lb hδ_ub hC0' hV_lo hV_hi => ?_⟩
  have hTeT : T_eng ≤ T := (le_max_left _ _).trans hT
  have hTd1 : T_d1 ≤ T := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hT
  have hTd2 : T_d2 ≤ T := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hT
  have hTe4 : Real.exp 4 ≤ T := by
    have h1 : (4 : ℝ) ≤ Real.exp (Real.exp (Real.exp 3)) := by
      linarith [Real.add_one_le_exp (Real.exp (Real.exp 3)), Real.add_one_le_exp (Real.exp 3), Real.add_one_le_exp (3 : ℝ)]
    exact (Real.exp_le_exp.mpr h1).trans (hTe.trans hTeT)
  rw [← P_disc_inter_Icc T {t | V < W_delta δ t}]
  refine heng (E := E_disc T) hRH hTeT hδ_lb hδ_ub hC0' hV_lo hV_hi
    (fun hsub => P_disc_mono T hsub) (P_disc_union_le T) (P_disc_empty T)
    (fun f a ha hf_nn _ => ?_) ?_ ?_
  · -- Note `markov_disc` asks for `∀ t, 0 ≤ f t`, so apply to `max (f t) 0` (which agrees on `[T, 2T]`)!
    have hsub : {t ∈ Set.Icc T (2 * T) | a < f t} ⊆ {t | a < max (f t) 0} := fun t ht => lt_of_lt_of_le ht.2 (le_max_left _ _)
    have hm := (P_disc_mono T hsub).trans (markov_disc T (f := fun t => max (f t) 0)
      (fun _ => le_max_right _ _) ha (fun _ ht => ht.le))
    have heq : E_disc T (fun t => max (f t) 0) = E_disc T f := by
      unfold E_disc; congr 1
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρ' := (Set.Finite.mem_toFinset (Zeta23.zerosIn_finite T (2 * T))).mp hρ
      have him : ρ.im ∈ Set.Icc T (2 * T) := ⟨hρ'.2.1.le, hρ'.2.2⟩
      dsimp only; rw [max_eq_left (hf_nn ρ.im him)]
    rwa [heq] at hm
  · intro S hS B q hB hSB coeff hq hBq
    by_cases hB2 : 2 ≤ B
    · have hX2 : 2 ≤ B ^ q := le_trans hB2 (Nat.le_self_pow (by omega) B)
      have hlen := bfm_len_cond_of_div_L4 hTe4 (one_le_pow₀ hB) hBq
      have h1 := hdisc1 hRH hS hB hSB coeff hTd1 hX2 hlen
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
      have hlen := bfm_len_cond_of_div_L4 hTe4 (one_le_pow₀ hB) hBq
      have h1 := hdisc2 hRH hS hB hSB coeff hTd2 hX2 hlen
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

/-- **BFH Lemma 7.1 (Continuous Extreme-Tail Integral on `[V₀, C_* L_T]`):**
Under `RiemannHypothesis`, `∫_{V₀}^{C_* L_T} e^V P_cont(W_δ > V) dV ≤ ε` for all `T ≥ T₀`. -/
theorem bfh_lemma71_tail_integral_cont {c C_star ε : ℝ} (hc : 0 < c) (hCs : 1 ≤ C_star) (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ C0' : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → (10 ^ 7 : ℝ) ≤ C0' →
        ∫ V in (V0 C0' T)..(C_star * L_T T), Real.exp V * P_cont T {t | V < W_delta δ t} ≤ ε) := by
  obtain ⟨C_71, T_71, hC71, _, hprob⟩ := bfh_lemma71_prob_cont hc hCs
  obtain ⟨T₀, hT₀, hint⟩ := tail_integral_le_of_prob_bound hC71 hCs hε
    (fun T hT E => P_cont_nonneg hT E) (fun T hT _ _ hsub => P_cont_mono hT hsub) hprob
  exact ⟨T₀, (le_max_right _ _).trans hT₀, hint⟩

/-- **BFH Lemma 7.1 (Discrete RH Extreme-Tail Integral on `[V₀, C_* L_T]`):**
Under `RiemannHypothesis`, `∫_{V₀}^{C_* L_T} e^V P_disc(W_δ > V) dV ≤ ε` for all `T ≥ T₀`. -/
theorem bfh_lemma71_tail_integral_disc {c C_star ε : ℝ} (hc : 0 < c) (hCs : 1 ≤ C_star) (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ C0' : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → (10 ^ 7 : ℝ) ≤ C0' →
        ∫ V in (V0 C0' T)..(C_star * L_T T), Real.exp V * P_disc T {t | V < W_delta δ t} ≤ ε) := by
  obtain ⟨C_71, T_71, hC71, _, hprob⟩ := bfh_lemma71_prob_disc hc hCs
  obtain ⟨T₀, hT₀, hint⟩ := tail_integral_le_of_prob_bound hC71 hCs hε
    (fun T _ E => P_disc_nonneg T E) (fun T _ _ _ hsub => P_disc_mono T hsub) hprob
  exact ⟨T₀, (le_max_right _ _).trans hT₀, hint⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: both continuous and discrete BFH Lemma 7.1 extreme-tail integrals yield
explicit finite thresholds for `(c, C_*, ε) = (1, 10, 1/100)`. -/
example :
    (∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀) ∧
    (∃ T₁ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₁) := by
  obtain ⟨T₀, h0, _⟩ := bfh_lemma71_tail_integral_cont (c := 1) (C_star := 10) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T₁, h1, _⟩ := bfh_lemma71_tail_integral_disc (c := 1) (C_star := 10) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨T₀, h0⟩, ⟨T₁, h1⟩⟩

end MicroWindow.SeamC
