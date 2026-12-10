/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.BFHLemma71Blocks

/-!
# companion Seam (c) — Unified BFH Lemma 7.1 Probabilistic Engine (`BFHLemma71Engine`)

100% pure-Mathlib unified engine for `BFH` (`2610.27591v1`) Lemma 7.1 on `[V₀, C_* L_T]`.
Shared by both `P_cont` (via Montgomery–Vaughan) and `P_disc` (via RH BFM Thm. 3.1) in
`BFHLemma71.lean`, assembling the deterministic small prime-square bound and the three
standalone block bounds from `BFHLemma71Blocks`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter

namespace MicroWindow.SeamC

noncomputable section

/-- **Unified BFH Lemma 7.1 Probabilistic Engine:**
Under `RiemannHypothesis`, for any `c > 0`, `C_* ≥ 1`, `C_M ≥ 1`, there exists `T_eng` such that
uniformly for ALL `T ≥ T_eng`, `c / L_T T ≤ δ ≤ 1/2`, `C0' ≥ 10^7`, and `V ∈ [V0 C0' T, C_* L_T T]`,
any `(P, E)` satisfying the standard moment bounds yields
`P {t ∈ [T, 2T] | V < W_delta δ t} ≤ 100 * C_M * exp (-V - V / Real.log V)`. -/
theorem bfh_lemma71_engine {c C_star C_M : ℝ} (hc : 0 < c) (hCs : 1 ≤ C_star) (hCM : 1 ≤ C_M) :
    ∃ T_eng : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_eng ∧
      (RiemannHypothesis →
        ∀ {T δ C0' V : ℝ} {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ},
          T_eng ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          (10 ^ 7 : ℝ) ≤ C0' → V0 C0' T ≤ V → V ≤ C_star * L_T T →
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
          P {t ∈ Set.Icc T (2 * T) | V < W_delta δ t} ≤
            100 * C_M * Real.exp (-V - V / Real.log V)) := by
  obtain ⟨C_U, hC_U, hU⟩ := W_delta_le_prime_sq_uniform
  set K_sig : ℝ := 225 * 3000 * (8 * C_star + 1)
  set L4_min : ℝ := max 100 (max (4 * (|Real.log (1 / c)| + C_U + C_star * 100 + 200))
    (2 * Real.sqrt (4096 * K_sig * Real.exp 5 * (8 : ℝ) ^ 8) + 20))
  have htend_u : Tendsto (fun u : ℝ => u / (Real.log u) ^ (2 : ℕ)) atTop atTop := by
    have hinv : Tendsto (fun u : ℝ => (Real.log u) ^ 2 / u) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hpos : ∀ᶠ u : ℝ in atTop, 0 < (Real.log u) ^ 2 / u := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      exact div_pos (pow_pos (Real.log_pos hu) 2) (by linarith)
    have h2 := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv hpos)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u _; simp [inv_div]
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp
    (htend_u.eventually_ge_atTop (1000 * (C_star + C_U + |Real.log (1 / c)| + 100)))
  set L4_req : ℝ := max L4_min (max (Real.log (max U₀ 10)) (Real.log (2 / c + 100)))
  set T_eng : ℝ := Real.exp (Real.exp (Real.exp (Real.exp L4_req)))
  have hL4_ge3 : 3 ≤ L4_req := le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hTe4 : Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_eng :=
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hL4_ge3)))
  refine ⟨T_eng, hTe4, fun hRH {T δ C0' V P E} hT hδ_lb hδ_ub hC0' hV_lo hV_hi
    hP_mono hP_union hP_empty hMarkov hMomP hMomSq => ?_⟩
  -- Iterated log tower bounds
  have hLT_ge : Real.exp (Real.exp (Real.exp L4_req)) ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp (Real.exp (Real.exp L4_req)))]
    exact Real.log_le_log (Real.exp_pos _) hT
  have hL2_ge : Real.exp (Real.exp L4_req) ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp (Real.exp (Real.exp L4_req))]
    exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hL3_ge : Real.exp L4_req ≤ L_3 T := by
    unfold L_3 L_2 at *; rw [← Real.log_exp (Real.exp L4_req)]
    exact Real.log_le_log (Real.exp_pos _) hL2_ge
  have hL4_ge : L4_req ≤ L_4 T := by
    unfold L_4 L_3 at *; rw [← Real.log_exp L4_req]
    exact Real.log_le_log (Real.exp_pos _) hL3_ge
  have hL4_L4min : L4_min ≤ L_4 T := le_trans (le_max_left _ _) hL4_ge
  have hL4_100 : 100 ≤ L_4 T := le_trans (le_max_left _ _) hL4_L4min
  have hL3_pos : 0 < L_3 T := lt_of_lt_of_le (Real.exp_pos _) hL3_ge
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos _) hL2_ge
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL3_ge6000 : 6000 ≤ L_3 T := by
    have h1 : (6000 : ℝ) ≤ Real.exp 100 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hs; linarith
    exact h1.trans ((Real.exp_le_exp.mpr (le_trans (le_max_left _ _) (le_max_left _ _))).trans hL3_ge)
  have hL3_U0 : max U₀ 10 ≤ L_3 T := by
    have h1 : Real.log (max U₀ 10) ≤ L_4 T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL4_ge
    have h2 : max U₀ 10 ≤ Real.exp (L_4 T) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < max U₀ 10)]; exact Real.exp_le_exp.mpr h1
    rwa [show Real.exp (L_4 T) = L_3 T from Real.exp_log hL3_pos] at h2
  have hL3_c : 2 / c + 100 ≤ L_3 T := by
    have h1 : Real.log (2 / c + 100) ≤ L_4 T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL4_ge
    have h2 : 2 / c + 100 ≤ Real.exp (L_4 T) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 / c + 100)]; exact Real.exp_le_exp.mpr h1
    rwa [show Real.exp (L_4 T) = L_3 T from Real.exp_log hL3_pos] at h2
  have hL3_ratio : 1000 * (C_star + C_U + |Real.log (1 / c)| + 100) ≤ L_3 T / (L_4 T) ^ (2 : ℕ) :=
    hU₀ (L_3 T) (le_trans (le_max_left _ _) hL3_U0)
  have hL3_div_L4 : 1000 * (C_star + C_U + |Real.log (1 / c)| + 100) ≤ L_3 T / L_4 T := by
    have hL4_ne : L_4 T ≠ 0 := by linarith only [hL4_100]
    have h1 : (L_3 T / (L_4 T) ^ (2 : ℕ)) * L_4 T = L_3 T / L_4 T := by field_simp [hL4_ne]
    nlinarith only [hL3_ratio, h1, hL4_100, show 0 ≤ L_3 T / (L_4 T) ^ (2 : ℕ) by positivity]
  have hL2_gt_L3 : 1000 * (L_3 T) ^ 2 ≤ L_2 T := by
    have hsum := Real.sum_le_exp_of_nonneg hL3_pos.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos] at hsum
    nlinarith only [hsum, hL3_ge6000, hL3_pos, sq_nonneg (L_3 T)]
  have hL2_ge6000 : 6000 ≤ L_2 T := by nlinarith only [hL2_gt_L3, hL3_ge6000]
  have hLT_gt_L2 : 1000 * (L_2 T) ^ 2 ≤ L_T T := by
    have hsum := Real.sum_le_exp_of_nonneg hL2_pos.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos] at hsum
    nlinarith only [hsum, hL2_ge6000, hL2_pos, sq_nonneg (L_2 T)]
  -- Parameters `X_max`, `V_base`, `J`, `x`, `w`
  set X_max : ℝ := T / (L_T T) ^ 4
  have hXmax_pos : 0 < X_max := div_pos hT_pos (pow_pos hLT_pos 4)
  have hlogX_eq : Real.log X_max = L_T T - 4 * L_2 T := by
    dsimp only [X_max]
    rw [Real.log_div hT_pos.ne' (pow_pos hLT_pos 4).ne', Real.log_pow]
    unfold L_T L_2; push_cast; ring
  have hlogX_ge : (1 / 2 : ℝ) * L_T T ≤ Real.log X_max := by rw [hlogX_eq]; nlinarith only [hLT_gt_L2, hL2_ge6000]
  have hlogX_le : Real.log X_max ≤ L_T T := by rw [hlogX_eq]; linarith only [hL2_pos]
  have hXmax_gt1 : 1 < X_max := by
    rw [← Real.exp_log hXmax_pos, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith only [hlogX_ge, hLT_pos])
  set V_base : ℝ := V0 (10 ^ 7 : ℝ) T
  have hVb_le_V : V_base ≤ V := by
    refine le_trans ?_ hV_lo
    unfold V_base V0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0' hL2_pos.le) (sq_nonneg _)
  have hVb_ge_L2 : (10 ^ 7 : ℝ) * L_2 T ≤ V_base := by
    unfold V_base V0
    have h1 : (1 : ℝ) ≤ (L_3 T / L_4 T) ^ 2 :=
      one_le_pow₀ (by linarith only [hL3_div_L4, hCs, hC_U, abs_nonneg (Real.log (1 / c))])
    nlinarith only [h1, hL2_pos]
  have hV_pos : 0 < V := by linarith only [hVb_le_V, hVb_ge_L2, hL2_pos]
  have hVb_e : Real.exp 1 ≤ V_base := by linarith only [hVb_ge_L2, hL2_ge6000, Real.exp_one_lt_d9]
  have hlogVb_le : Real.log V_base ≤ 2 * L_3 T := by
    unfold V_base V0
    have h1 : (10 ^ 7 : ℝ) * (L_3 T / L_4 T) ^ 2 ≤ L_2 T := by
      have h2 : (L_3 T / L_4 T) ^ 2 ≤ (L_3 T) ^ 2 / 10000 := by
        rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith only [hL4_100])
      nlinarith only [h2, hL2_gt_L3]
    have h2 : (10 ^ 7 : ℝ) * L_2 T * (L_3 T / L_4 T) ^ 2 ≤ (L_2 T) ^ 2 := by nlinarith only [h1, hL2_pos]
    calc Real.log ((10 ^ 7 : ℝ) * L_2 T * (L_3 T / L_4 T) ^ 2)
        ≤ Real.log ((L_2 T) ^ 2) := Real.log_le_log (by positivity) h2
      _ = 2 * L_3 T := by rw [Real.log_pow]; change (2 : ℕ) * L_3 T = 2 * L_3 T; push_cast; ring
  have hV_div_logV_lb : (10 ^ 7 / 2 : ℝ) * L_2 T * (L_3 T / (L_4 T) ^ 2) ≤ V / Real.log V := by
    have hmono := div_log_mono hVb_e hVb_le_V
    have hlogVb_pos : 0 < Real.log V_base := Real.log_pos (by linarith only [hVb_e, Real.exp_one_gt_d9])
    have h1 : V_base / (2 * L_3 T) ≤ V_base / Real.log V_base :=
      div_le_div_of_nonneg_left (by linarith only [hVb_e, Real.exp_pos 1]) hlogVb_pos hlogVb_le
    have hL4_ne : L_4 T ≠ 0 := by linarith only [hL4_100]
    have h2 : V_base / (2 * L_3 T) = (10 ^ 7 / 2 : ℝ) * L_2 T * (L_3 T / (L_4 T) ^ 2) := by
      unfold V_base V0; field_simp [hL3_pos.ne', hL4_ne]
    linarith only [hmono, h1, h2]
  have hlogV_ge_L3 : L_3 T ≤ Real.log V := by
    change Real.log (L_2 T) ≤ Real.log V
    exact Real.log_le_log hL2_pos (by linarith only [hVb_le_V, hVb_ge_L2, hL2_pos])
  set J : ℕ := ⌊Real.log V⌋₊
  have hJ_ge500 : 500 ≤ J :=
    Nat.le_floor (show ((500 : ℕ) : ℝ) ≤ Real.log V by push_cast; linarith only [hlogV_ge_L3, hL3_ge6000])
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hJ_le_logV : (J : ℝ) ≤ Real.log V := Nat.floor_le (by linarith only [hlogV_ge_L3, hL3_pos])
  have hlogV_lt_J1 : Real.log V < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlogJ_ge : (1 / 2 : ℝ) * L_4 T ≤ Real.log (J : ℝ) := by
    have h1 : (1 / 2 : ℝ) * L_3 T ≤ (J : ℝ) := by linarith only [hlogV_ge_L3, hlogV_lt_J1, hL3_ge6000]
    have h2 : Real.log ((1 / 2 : ℝ) * L_3 T) ≤ Real.log (J : ℝ) := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hL3_pos.ne', one_div, Real.log_inv] at h2
    change -Real.log 2 + L_4 T ≤ Real.log (J : ℝ) at h2
    have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    linarith only [h2, hlog2, hL4_100]
  have hlogJ_ge50 : 50 ≤ Real.log (J : ℝ) := by linarith only [hlogJ_ge, hL4_100]
  set x : ℝ := X_max ^ ((J : ℝ) / V)
  have hlogx_eq : Real.log x = ((J : ℝ) / V) * Real.log X_max := by dsimp only [x]; rw [Real.log_rpow hXmax_pos]
  have hJ_div_V_le : (J : ℝ) / V ≤ 1 / 100 := by
    rw [div_le_iff₀ hV_pos]
    have h1 : Real.log V ≤ 2 * Real.sqrt V := log_le_two_sqrt hV_pos
    have h2 : (10 ^ 6 : ℝ) ≤ V := by linarith only [hVb_le_V, hVb_ge_L2, hL2_ge6000]
    have h3 : 200 * Real.sqrt V ≤ V := by
      have hsq : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV_pos.le
      have h200 : 200 ≤ Real.sqrt V := (Real.le_sqrt (by norm_num) hV_pos.le).mpr (by linarith only [h2])
      nlinarith only [hsq, h200, Real.sqrt_nonneg V]
    linarith only [hJ_le_logV, h1, h3]
  have hlogx_ge10 : 10 ≤ Real.log x := by
    rw [hlogx_eq]
    have h1 : 1 / (2 * C_star) ≤ Real.log X_max / V := by
      rw [div_le_div_iff₀ (by positivity) hV_pos]; nlinarith only [hlogX_ge, hV_hi, hCs]
    have h2 : 20 * C_star ≤ (J : ℝ) := by
      have h3 : 1000 * C_star ≤ L_3 T / L_4 T := by
        linarith only [hL3_div_L4, hC_U, abs_nonneg (Real.log (1 / c))]
      have h4 := (le_div_iff₀ (by linarith only [hL4_100] : 0 < L_4 T)).mp h3
      have h5 : 1000 * C_star ≤ L_3 T := by nlinarith only [h4, hL4_100, hCs]
      linarith only [h5, hlogV_ge_L3, hlogV_lt_J1, hCs]
    rw [show ((J : ℝ) / V) * Real.log X_max = (J : ℝ) * (Real.log X_max / V) by ring]
    have hCs_ne : C_star ≠ 0 := by linarith only [hCs]
    calc (10 : ℝ) = (20 * C_star) * (1 / (2 * C_star)) := by field_simp [hCs_ne]; ring
      _ ≤ (J : ℝ) * (Real.log X_max / V) := mul_le_mul h2 h1 (by positivity) (by positivity)
  have hx_ge2 : 2 ≤ x := by
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hXmax_pos _
    rw [← Real.exp_log hx_pos]
    exact (by linarith only [Real.add_one_le_exp (10 : ℝ)] : (2 : ℝ) ≤ Real.exp 10).trans (Real.exp_le_exp.mpr hlogx_ge10)
  have hx_le_T : x ≤ T := by
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hXmax_pos _
    rw [← Real.exp_log hx_pos, ← Real.exp_log hT_pos]
    apply Real.exp_le_exp.mpr; rw [hlogx_eq]
    have h1 : ((J : ℝ) / V) * Real.log X_max ≤ 1 * L_T T :=
      mul_le_mul (by linarith only [hJ_div_V_le]) hlogX_le (by linarith only [hlogX_ge, hLT_pos]) zero_le_one
    change ((J : ℝ) / V) * Real.log X_max ≤ L_T T; linarith only [h1]
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hZ_le : Z_lam (δ * Real.log x) ≤ (J : ℝ) + 1 - Real.log (J : ℝ) + |Real.log (1 / c)| + 3 := by
    have hlam_ge : (c / 2) * (J : ℝ) / V ≤ δ * Real.log x := by
      rw [hlogx_eq]
      have h2 : c / 2 ≤ δ * Real.log X_max := by
        have hmul := mul_le_mul hδ_lb hlogX_ge (by positivity) (by positivity)
        have hrew : c / L_T T * ((1 / 2 : ℝ) * L_T T) = c / 2 := by field_simp [hLT_pos.ne']
        linarith only [hmul, hrew]
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (J : ℝ) / V by positivity)
      linarith only [h3, show c / 2 * ((J : ℝ) / V) = (c / 2) * (J : ℝ) / V by ring,
        show δ * Real.log X_max * ((J : ℝ) / V) = δ * ((J : ℝ) / V * Real.log X_max) by ring]
    have h1 := (Z_lam_anti (by positivity) hlam_ge).trans (Z_lam_le_log_one_add_inv (by positivity))
    have hinv : 1 / ((c / 2) * (J : ℝ) / V) = (2 / c) * (V / (J : ℝ)) := by field_simp [hc.ne', hJ_pos.ne', hV_pos.ne']
    rw [hinv] at h1
    have hVJ_ge1 : 1 ≤ V / (J : ℝ) := (one_le_div hJ_pos).mpr (by linarith only [(div_le_iff₀ hV_pos).mp hJ_div_V_le, hV_pos])
    have hadd_le : 1 + (2 / c) * (V / (J : ℝ)) ≤ (1 + 2 / c) * (V / (J : ℝ)) := by nlinarith only [hVJ_ge1, show 0 ≤ 2 / c by positivity]
    have hlog_c : Real.log (1 + 2 / c) ≤ |Real.log (1 / c)| + 3 := by
      have hlog3 : Real.log 3 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      by_cases hc1 : 1 / c ≤ 1
      · calc Real.log (1 + 2 / c) ≤ Real.log 3 := Real.log_le_log (by positivity) (by linarith only [hc1, show 2 / c = 2 * (1 / c) by ring])
          _ ≤ |Real.log (1 / c)| + 3 := by linarith only [hlog3, abs_nonneg (Real.log (1 / c))]
      · push Not at hc1
        calc Real.log (1 + 2 / c) ≤ Real.log (3 * (1 / c)) := Real.log_le_log (by positivity) (by linarith only [hc1, show 2 / c = 2 * (1 / c) by ring])
          _ = Real.log 3 + Real.log (1 / c) := Real.log_mul (by norm_num) (by positivity)
          _ ≤ |Real.log (1 / c)| + 3 := by linarith only [hlog3, le_abs_self (Real.log (1 / c))]
    calc Z_lam (δ * Real.log x) ≤ Real.log (1 + (2 / c) * (V / (J : ℝ))) := h1
      _ ≤ Real.log ((1 + 2 / c) * (V / (J : ℝ))) := Real.log_le_log (by positivity) hadd_le
      _ = Real.log (1 + 2 / c) + Real.log V - Real.log (J : ℝ) := by
          rw [Real.log_mul (by positivity) (div_pos hV_pos hJ_pos).ne', Real.log_div hV_pos.ne' hJ_pos.ne']; ring
      _ ≤ (J : ℝ) + 1 - Real.log (J : ℝ) + |Real.log (1 / c)| + 3 := by linarith only [hlog_c, hlogV_lt_J1]
  have hlc_small : 4 * (|Real.log (1 / c)| + C_U + C_star * 100 + 200) ≤ L_4 T :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL4_L4min)
  have hZ_le_J : Z_lam (δ * Real.log x) ≤ (J : ℝ) := by
    linarith only [hZ_le, hlc_small, hlogJ_ge, hC_U, hCs, abs_nonneg (Real.log (1 / c))]
  have hZ_le_2J : Z_lam (δ * Real.log x) ≤ 2 * (J : ℝ) := by linarith only [hZ_le_J, hJ_pos]
  set w : ℝ := V * Real.log (J : ℝ) / (8 * (J : ℝ))
  have hw_pos : 0 < w := by dsimp only [w]; exact div_pos (mul_pos hV_pos (by linarith only [hlogJ_ge50])) (by positivity)
  have hw_lb_L2 : 100 * (C_star + C_U + 100) * L_2 T ≤ w := by
    have hVJ : V / Real.log V ≤ V / (J : ℝ) := div_le_div_of_nonneg_left hV_pos.le hJ_pos hJ_le_logV
    have hw_ge : (10 ^ 7 / 32 : ℝ) * L_2 T * (L_3 T / L_4 T) ≤ w := by
      have h1 : w = (V / (J : ℝ)) * (Real.log (J : ℝ) / 8) := by dsimp only [w]; ring
      rw [h1]
      have h2 := mul_le_mul (hV_div_logV_lb.trans hVJ) (show L_4 T / 16 ≤ Real.log (J : ℝ) / 8 by linarith only [hlogJ_ge])
        (by linarith only [hL4_100]) (by positivity)
      have hL4_ne : L_4 T ≠ 0 := by linarith only [hL4_100]
      have h3 : (10 ^ 7 / 2 : ℝ) * L_2 T * (L_3 T / (L_4 T) ^ 2) * (L_4 T / 16) =
          (10 ^ 7 / 32 : ℝ) * L_2 T * (L_3 T / L_4 T) := by field_simp [hL4_ne]; ring
      linarith only [h2, h3]
    have h4 : 100 * (C_star + C_U + 100) ≤ (10 ^ 7 / 32 : ℝ) * (L_3 T / L_4 T) := by
      linarith only [hL3_div_L4, hCs, hC_U, abs_nonneg (Real.log (1 / c))]
    nlinarith only [hw_ge, h4, hL2_pos]
  have hw_lb_J2 : 1000 * (J : ℝ) ^ 2 ≤ w := by
    have h1 : 1000 * (J : ℝ) ^ 3 ≤ V := by
      have hexpJ : Real.exp (J : ℝ) ≤ V := by rw [← Real.exp_log hV_pos]; exact Real.exp_le_exp.mpr hJ_le_logV
      have hsum6 := Real.sum_le_exp_of_nonneg hJ_pos.le 6
      simp [Finset.sum_range_succ, Nat.factorial] at hsum6
      have hJ500 : (500 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge500
      have hJ35 : 1000 * (J : ℝ) ^ 3 ≤ (J : ℝ) ^ 5 / 120 := by
        have hsq : 120000 ≤ (J : ℝ) ^ 2 := by nlinarith only [hJ500]
        nlinarith only [hsq, pow_nonneg hJ_pos.le 3, show (J : ℝ) ^ 5 = (J : ℝ) ^ 2 * (J : ℝ) ^ 3 by ring]
      nlinarith only [hsum6, hexpJ, hJ35, hJ_pos, pow_nonneg hJ_pos.le 2, pow_nonneg hJ_pos.le 3, pow_nonneg hJ_pos.le 4]
    dsimp only [w]; rw [le_div_iff₀ (by positivity)]
    nlinarith only [h1, hlogJ_ge50, hV_pos, pow_nonneg hJ_pos.le 3,
      show 1000 * (J : ℝ) ^ 2 * (8 * (J : ℝ)) = 8000 * (J : ℝ) ^ 3 by ring]
  -- Pointwise main-term gap on `t ∈ [T, 2T]`
  have hmain_gap : ∀ t ∈ Set.Icc T (2 * T),
      (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) + C_U ≤ V - w := fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht.1
    have hLt_le : Real.log (t / (2 * Real.pi)) ≤ L_T T := by
      unfold L_T; refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ (by positivity)]; nlinarith only [ht.2, hT_pos, Real.pi_gt_three]
    have hlogX_pos : 0 < Real.log X_max := by linarith only [hlogX_ge, hLT_pos]
    have hrat_X : L_T T / Real.log X_max ≤ 1 + 8 * L_2 T / L_T T := by
      rw [div_le_iff₀ hlogX_pos, hlogX_eq]
      have h1 : (1 + 8 * L_2 T / L_T T) * (L_T T - 4 * L_2 T) = L_T T + 4 * L_2 T * (1 - 8 * L_2 T / L_T T) := by
        field_simp [hLT_pos.ne']; ring
      rw [h1]; have h2 : 8 * L_2 T / L_T T ≤ 1 := by rw [div_le_one hLT_pos]; nlinarith only [hLT_gt_L2, hL2_ge6000]
      nlinarith only [h2, hL2_pos]
    have hLt_div_x : Real.log (t / (2 * Real.pi)) / Real.log x ≤ (V / (J : ℝ)) * (1 + 8 * L_2 T / L_T T) := by
      rw [hlogx_eq, show Real.log (t / (2 * Real.pi)) / (((J : ℝ) / V) * Real.log X_max) =
          (V / (J : ℝ)) * (Real.log (t / (2 * Real.pi)) / Real.log X_max) by
        field_simp [hJ_pos.ne', hV_pos.ne', hlogX_pos.ne']]
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hLt_le hlogX_pos.le).trans hrat_X) (by positivity)
    have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos (by linarith only [hlogx_ge10]))
    have hterm1 : (V / (J : ℝ)) * Z_lam (δ * Real.log x) ≤ V - 4 * w := by
      have h2 := mul_le_mul_of_nonneg_left
        (show Z_lam (δ * Real.log x) ≤ (J : ℝ) - (1 / 2 : ℝ) * Real.log (J : ℝ) by
          linarith only [hZ_le, hlc_small, hlogJ_ge, hC_U, hCs, abs_nonneg (Real.log (1 / c))])
        (show 0 ≤ V / (J : ℝ) by positivity)
      have h3 : (V / (J : ℝ)) * ((J : ℝ) - (1 / 2 : ℝ) * Real.log (J : ℝ)) = V - 4 * w := by
        dsimp only [w]; field_simp [hJ_pos.ne']; ring
      linarith only [h2, h3]
    have hterm2 : (V / (J : ℝ)) * (8 * L_2 T / L_T T) * Z_lam (δ * Real.log x) ≤ w := by
      have ha : (V / (J : ℝ)) * Z_lam (δ * Real.log x) ≤ 2 * V := by
        have h1 := mul_le_mul_of_nonneg_left hZ_le_2J (show 0 ≤ V / (J : ℝ) by positivity)
        rwa [show V / (J : ℝ) * (2 * (J : ℝ)) = 2 * V by field_simp [hJ_pos.ne']] at h1
      have hb : (2 * V) * (8 * L_2 T / L_T T) ≤ 16 * C_star * L_2 T := by
        have hVLT : V / L_T T ≤ C_star := (div_le_iff₀ hLT_pos).mpr hV_hi
        rw [show (2 * V) * (8 * L_2 T / L_T T) = 16 * (V / L_T T) * L_2 T by ring]
        nlinarith only [hVLT, hL2_pos]
      rw [show (V / (J : ℝ)) * (8 * L_2 T / L_T T) * Z_lam (δ * Real.log x) =
          ((V / (J : ℝ)) * Z_lam (δ * Real.log x)) * (8 * L_2 T / L_T T) by ring]
      have h1 := (mul_le_mul_of_nonneg_right ha (by positivity)).trans hb
      nlinarith only [h1, hw_lb_L2, hL2_pos, hC_U, hCs]
    have hterm3 : 6 * Z_lam (δ * Real.log x) + C_U ≤ w := by
      have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : 1 ≤ J)
      nlinarith only [hZ_le_2J, hw_lb_J2, hw_lb_L2, hL2_ge6000, hJ1, hC_U, hCs]
    have hmul := mul_le_mul_of_nonneg_right hLt_div_x hZ_nn
    linarith only [hmul, hterm1, hterm2, hterm3, hw_pos,
      show (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) =
        Real.log (t / (2 * Real.pi)) / Real.log x * Z_lam (δ * Real.log x) + 6 * Z_lam (δ * Real.log x) by ring,
      show (V / (J : ℝ)) * (1 + 8 * L_2 T / L_T T) * Z_lam (δ * Real.log x) =
        (V / (J : ℝ)) * Z_lam (δ * Real.log x) + (V / (J : ℝ)) * (8 * L_2 T / L_T T) * Z_lam (δ * Real.log x) by ring]
  -- Deterministic small prime-square bound `p ≤ V^2`
  have hQsq_small : ∀ t : ℝ,
      ‖∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ w / 8 := fun t => by
    have hsum_le : ‖∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)),
          c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        (11 + 2 * (J : ℝ)) * ∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)), (1 : ℝ) / (p : ℝ) := by
      calc _ ≤ ∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)),
              ‖c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)), (11 + 2 * (J : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpr := primeSet_prime _ p hp
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
            have hpm : (p : ℝ) ≤ min (Real.sqrt x) (V ^ 2) :=
              le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
            have hp2x : (p : ℝ) ^ 2 ≤ x := (Real.le_sqrt hp_pos.le (by linarith only [hx_ge2])).mp (hpm.trans (min_le_left _ _))
            rw [norm_mul]
            have hcpow : ‖((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = 1 / (p : ℝ) := by
              have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hpr.pos (n := 2)
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]
              simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
              rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hp_pos.le, one_div]
            have hc_le : ‖c_primeSq x δ p‖ ≤ 11 + 2 * (J : ℝ) := by
              unfold c_primeSq
              rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _)]
              have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith only [hδ_pos])
              have hb := abs_b_delta_prime_sq_le hpr hp2x hδ_pos
              have hu_le : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
                rw [div_le_one (by linarith only [hlogx_ge10]), show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
                exact Real.log_le_log (pow_pos hp_pos 2) hp2x
              have h2u : (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 := by
                nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
              have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos (by linarith only [hlogx_ge10]))
              calc |b_delta (p ^ 2) x δ| * ((p : ℝ) ^ 2) ^ (-δ) ≤ |b_delta (p ^ 2) x δ| * 1 := mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
                _ = |b_delta (p ^ 2) x δ| := mul_one _
                _ ≤ 11 + 2 * (J : ℝ) := by nlinarith only [hb, hu_le, h2u, hZ_nn, hZ_le_2J]
            rw [hcpow]; exact mul_le_mul_of_nonneg_right hc_le (by positivity)
        _ = (11 + 2 * (J : ℝ)) * ∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    have hharm : ∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)), (1 : ℝ) / (p : ℝ) ≤ 4 * (J : ℝ) := by
      have hN1 : 1 ≤ ⌊V ^ 2⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ V ^ 2 by push_cast; nlinarith only [hVb_le_V, hVb_ge_L2, hL2_ge6000])
      have hsub : primeSet (min (Real.sqrt x) (V ^ 2)) ⊆ Finset.Icc 1 ⌊V ^ 2⌋₊ := fun p hp => by
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Icc.mpr ⟨by omega, h1.2.trans (Nat.floor_mono (min_le_right _ _))⟩
      calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌊V ^ 2⌋₊, (1 : ℝ) / (n : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 1 + Real.log (⌊V ^ 2⌋₊ : ℝ) := sum_inv_Icc_le_one_add_log ⌊V ^ 2⌋₊ hN1
        _ ≤ 1 + Real.log (V ^ 2) := by linarith only [Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (sq_nonneg V))]
        _ = 1 + 2 * Real.log V := by rw [Real.log_pow]; push_cast; ring
        _ ≤ 4 * (J : ℝ) := by
            have hJ500 : (500 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge500
            linarith only [hlogV_lt_J1, hJ500]
    calc _ ≤ (11 + 2 * (J : ℝ)) * (4 * (J : ℝ)) := hsum_le.trans (mul_le_mul_of_nonneg_left hharm (by positivity))
      _ ≤ w / 8 := by
          have hJ500 : (500 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge500
          nlinarith only [hw_lb_J2, hJ500]
  -- Decompositions & event inclusion
  set y : ℕ → ℝ := fun j => X_max ^ ((j : ℝ) / V)
  have hy_mono : ∀ {a b : ℕ}, a ≤ b → y a ≤ y b := fun hab =>
    Real.rpow_le_rpow_of_exponent_le hXmax_gt1.le (div_le_div_of_nonneg_right (by exact_mod_cast hab) hV_pos.le)
  set Q0_sum : ℝ → ℂ := fun t => ∑ p ∈ primeSet (y 1), c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  set Qj_sum : ℕ → ℝ → ℂ := fun j t => ∑ p ∈ primeIoc (y j) (y (j + 1)), c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  set Qsq_tail : ℝ → ℂ := fun t => ∑ p ∈ primeIoc (V ^ 2) (Real.sqrt x), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  have hP_decomp : ∀ t : ℝ, P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = Q0_sum t + ∑ j ∈ Finset.Ico 1 J, Qj_sum j t := fun t => by
    unfold P_x Q0_sum Qj_sum
    have hpart : ∀ k : ℕ, 1 ≤ k →
        ∑ p ∈ primeSet (y k), c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          (∑ p ∈ primeSet (y 1), c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
          ∑ j ∈ Finset.Ico 1 k, ∑ p ∈ primeIoc (y j) (y (j + 1)),
            c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ← add_assoc, ← ih]
        have hunion : primeSet (y (m + 1)) = primeSet (y m) ∪ primeIoc (y m) (y (m + 1)) := by
          ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          have hfl : ⌊y m⌋₊ ≤ ⌊y (m + 1)⌋₊ := Nat.floor_mono (hy_mono (Nat.le_succ m))
          constructor
          · rintro ⟨⟨hp2, hpm1⟩, hpr⟩
            by_cases hle : p ≤ ⌊y m⌋₊
            · exact Or.inl ⟨⟨hp2, hle⟩, hpr⟩
            · exact Or.inr ⟨⟨by omega, hpm1⟩, hpr⟩
          · rintro (⟨⟨hp2, hpm⟩, hpr⟩ | ⟨⟨hgt, hpm1⟩, hpr⟩)
            · exact ⟨⟨hp2, hpm.trans hfl⟩, hpr⟩
            · exact ⟨⟨hpr.two_le, hpm1⟩, hpr⟩
        have hdisj : Disjoint (primeSet (y m)) (primeIoc (y m) (y (m + 1))) := Finset.disjoint_left.mpr fun p h1 h2 => by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
        rw [hunion, Finset.sum_union hdisj]
    simpa [y, x] using hpart J (by omega)
  have hQsq_decomp : ∀ t : ℝ, Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (∑ p ∈ primeSet (min (Real.sqrt x) (V ^ 2)), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
      Qsq_tail t := fun t => by
    unfold Q_sq_x Qsq_tail
    have hunion : primeSet (Real.sqrt x) = primeSet (min (Real.sqrt x) (V ^ 2)) ∪ primeIoc (V ^ 2) (Real.sqrt x) := by
      ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      have hfl_min : ⌊min (Real.sqrt x) (V ^ 2)⌋₊ = min ⌊Real.sqrt x⌋₊ ⌊V ^ 2⌋₊ := by
        rcases le_total (Real.sqrt x) (V ^ 2) with h | h
        · rw [min_eq_left h, min_eq_left (Nat.floor_mono h)]
        · rw [min_eq_right h, min_eq_right (Nat.floor_mono h)]
      rw [hfl_min]
      constructor
      · rintro ⟨⟨hp2, hpx⟩, hpr⟩
        by_cases hle : p ≤ ⌊V ^ 2⌋₊
        · exact Or.inl ⟨⟨hp2, le_min hpx hle⟩, hpr⟩
        · exact Or.inr ⟨⟨by omega, hpx⟩, hpr⟩
      · rintro (⟨⟨hp2, hpm⟩, hpr⟩ | ⟨⟨_, hpx⟩, hpr⟩)
        · exact ⟨⟨hp2, hpm.trans (min_le_left _ _)⟩, hpr⟩
        · exact ⟨⟨hpr.two_le, hpx⟩, hpr⟩
    have hdisj : Disjoint (primeSet (min (Real.sqrt x) (V ^ 2))) (primeIoc (V ^ 2) (Real.sqrt x)) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have hle := ((Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2).trans (Nat.floor_mono (min_le_right _ _))
        have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
    rw [hunion, Finset.sum_union hdisj]
  have hevent_sub : {t ∈ Set.Icc T (2 * T) | V < W_delta δ t} ⊆
      ({t ∈ Set.Icc T (2 * T) | w / 4 < ‖Q0_sum t‖} ∪ {t ∈ Set.Icc T (2 * T) | w / 8 < ‖Qsq_tail t‖}) ∪
      (⋃ j ∈ Finset.Ico 1 J, {t ∈ Set.Icc T (2 * T) | w / (8 * ((J - j : ℕ) : ℝ) ^ 2) < ‖Qj_sum j t‖}) := by
    intro t ⟨ht, hW⟩
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnot
    have hsum_Qj : ‖∑ j ∈ Finset.Ico 1 J, Qj_sum j t‖ ≤ w / 4 := by
      calc ‖∑ j ∈ Finset.Ico 1 J, Qj_sum j t‖
          ≤ ∑ j ∈ Finset.Ico 1 J, ‖Qj_sum j t‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico 1 J, w / (8 * ((J - j : ℕ) : ℝ) ^ 2) := Finset.sum_le_sum fun j hj => hnot.2 j hj ht
        _ = (w / 8) * ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (w / 8) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_two J) (by positivity)
        _ = w / 4 := by ring
    have hP_re : (P_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ w / 2 := by
      rw [hP_decomp t]; exact ((Complex.re_le_norm _).trans (norm_add_le _ _)).trans (by linarith only [hnot.1.1 ht, hsum_Qj])
    have hQsq_re : (Q_sq_x x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤ w / 4 := by
      rw [hQsq_decomp t]; exact ((Complex.re_le_norm _).trans (norm_add_le _ _)).trans (by linarith only [hnot.1.2 ht, hQsq_small t])
    have hδ_1t : 1 / t ≤ δ := by
      have h1 : (L_T T) ^ 2 / 2 ≤ T := by
        have hsum := Real.sum_le_exp_of_nonneg hLT_pos.le 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        rw [show Real.exp (L_T T) = T from Real.exp_log hT_pos] at hsum; linarith only [hsum, hLT_pos]
      have h2c : 2 / c ≤ L_T T := by nlinarith only [hL3_c, hL2_gt_L3, hLT_gt_L2, hL3_ge6000, hL2_ge6000]
      have h3 : 2 ≤ c * L_T T := by have := mul_le_mul_of_nonneg_left h2c hc.le; rwa [mul_div_cancel₀ _ hc.ne'] at this
      have h4 : 1 / T ≤ c / L_T T := by rw [div_le_div_iff₀ hT_pos hLT_pos]; nlinarith only [h1, h3, hLT_pos]
      exact (one_div_le_one_div_of_le hT_pos ht.1).trans (h4.trans hδ_lb)
    have hT_ge100 : (100 : ℝ) ≤ T := by
      have hLT_le_T : L_T T ≤ T := by
        linarith only [Real.add_one_le_exp (L_T T), show Real.exp (L_T T) = T from Real.exp_log hT_pos]
      nlinarith only [hLT_le_T, hLT_gt_L2, hL2_ge6000]
    have hW_le := hU hRH (by linarith only [ht.1, hT_ge100]) hx_ge2 (hx_le_T.trans ht.1) hδ_1t (by linarith only [hδ_ub])
    rw [Complex.add_re] at hW_le; linarith only [hW_le, hP_re, hQsq_re, hmain_gap t ht, hW, hw_pos]
  -- Apply the 3 block bounds from `BFHLemma71Blocks`
  have hP_Q0 : P {t ∈ Set.Icc T (2 * T) | w / 4 < ‖Q0_sum t‖} ≤ C_M * Real.exp 2 * Real.exp (-3 * V / 2) := by
    have h := bfh_lemma71_Q0_prob_le (by linarith only [hCM]) hδ_pos hδ_ub hLT_pos (by linarith only [hL2_ge6000]) hL3_pos hL4_100
      hXmax_gt1 hlogX_le hV_pos hVb_le_V hlogVb_le hVb_e hJ_ge500 hJ_le_logV hlogJ_ge hlogx_ge10 hZ_le_J
      hP_mono hP_empty hMarkov hMomP
    simpa only [Q0_sum, y, Nat.cast_one, x, w] using h
  have hlogJ_sq : 4096 * (225 * 3000 * (8 * C_star + 1)) * Real.exp 5 * (8 : ℝ) ^ 8 ≤ (Real.log (J : ℝ)) ^ 2 := by
    have hsr : Real.sqrt (4096 * K_sig * Real.exp 5 * (8 : ℝ) ^ 8) ≤ Real.log (J : ℝ) := by
      have h1 : 2 * Real.sqrt (4096 * K_sig * Real.exp 5 * (8 : ℝ) ^ 8) + 20 ≤ L_4 T :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL4_L4min)
      linarith only [h1, hlogJ_ge]
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsr 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hV_div_X : V / Real.log X_max ≤ 2 * C_star :=
    (div_le_iff₀ (by linarith only [hlogX_ge, hLT_pos])).mpr (by nlinarith only [hV_hi, hlogX_ge, hCs])
  have hP_Qj : ∀ j ∈ Finset.Ico 1 J,
      P {t ∈ Set.Icc T (2 * T) | w / (8 * ((J - j : ℕ) : ℝ) ^ 2) < ‖Qj_sum j t‖} ≤
        C_M * Real.exp (-V - 2 * V / (J : ℝ)) := fun j hj => by
    obtain ⟨hj1, hjJ⟩ := Finset.mem_Ico.mp hj
    exact bfh_lemma71_Qj_prob_le hCs (by linarith only [hCM]) hδ_pos hXmax_gt1 hV_pos hV_div_X hJ_ge500 hj1 hjJ
      hJ_le_logV hJ_div_V_le hlogx_ge10 hZ_le_J hlogJ_sq hlogJ_ge50 hP_mono hP_empty hMarkov hMomP
  have hP_Qsq : P {t ∈ Set.Icc T (2 * T) | w / 8 < ‖Qsq_tail t‖} ≤ C_M * Real.exp 2 * Real.exp (-3 * V / 2) :=
    bfh_lemma71_Qsq_prob_le (by linarith only [hCM]) hδ_pos hXmax_gt1 (by linarith only [hVb_le_V, hVb_ge_L2, hL2_ge6000]) hJ_ge500
      hJ_le_logV hJ_div_V_le hlogx_ge10 hZ_le_J hlogJ_ge50 hP_mono hP_empty hMarkov hMomSq
  -- Union bound & exponential absorption
  have hsum_j_le : ∑ j ∈ Finset.Ico 1 J,
      P {t ∈ Set.Icc T (2 * T) | w / (8 * ((J - j : ℕ) : ℝ) ^ 2) < ‖Qj_sum j t‖} ≤
      C_M * Real.exp (-V - V / Real.log V) := by
    have hJ_exp : (J : ℝ) ≤ Real.exp (V / (J : ℝ)) := by
      have h1 : (J : ℝ) ≤ V / (J : ℝ) := by
        rw [le_div_iff₀ hJ_pos]
        have hsum4 := Real.sum_le_exp_of_nonneg hJ_pos.le 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum4
        have hexpJ : Real.exp (J : ℝ) ≤ V := by rw [← Real.exp_log hV_pos]; exact Real.exp_le_exp.mpr hJ_le_logV
        have hJ500 : (500 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge500
        nlinarith only [hsum4, hexpJ, hJ500, hJ_pos, pow_nonneg hJ_pos.le 2]
      exact h1.trans (by linarith only [Real.add_one_le_exp (V / (J : ℝ))])
    have hVJ_ge : V / Real.log V ≤ V / (J : ℝ) := div_le_div_of_nonneg_left hV_pos.le hJ_pos hJ_le_logV
    calc _ ≤ ∑ _j ∈ Finset.Ico 1 J, (C_M * Real.exp (-V - 2 * V / (J : ℝ))) := Finset.sum_le_sum hP_Qj
      _ = ((Finset.Ico 1 J).card : ℝ) * (C_M * Real.exp (-V - 2 * V / (J : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (J : ℝ) * (C_M * Real.exp (-V - 2 * V / (J : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le J 1
      _ ≤ Real.exp (V / (J : ℝ)) * (C_M * Real.exp (-V - 2 * V / (J : ℝ))) := mul_le_mul_of_nonneg_right hJ_exp (by positivity)
      _ = C_M * Real.exp (-V - V / (J : ℝ)) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ C_M * Real.exp (-V - V / Real.log V) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hVJ_ge])) (by linarith only [hCM])
  have hQsq_cmp : Real.exp (-3 * V / 2) ≤ Real.exp (-V - V / Real.log V) := by
    have hV_log : V / Real.log V ≤ V / 2 :=
      div_le_div_of_nonneg_left hV_pos.le (by norm_num : (0 : ℝ) < 2) (by linarith only [hlogV_ge_L3, hL3_ge6000])
    exact Real.exp_le_exp.mpr (by linarith only [hV_log])
  have he2_le : Real.exp 2 ≤ 9 := by
    have h1 : (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 2
    rw [← Real.exp_nat_mul] at h1; norm_num at h1 ⊢; linarith only [h1]
  have hunion := (hP_mono hevent_sub).trans ((hP_union _ _).trans (add_le_add (hP_union _ _)
    (finset_union_bound hP_mono hP_union hP_empty (Finset.Ico 1 J) _)))
  have h2 : C_M * Real.exp 2 * Real.exp (-3 * V / 2) ≤ 9 * C_M * Real.exp (-V - V / Real.log V) := by
    have ha := mul_le_mul_of_nonneg_left hQsq_cmp (show 0 ≤ C_M * Real.exp 2 by positivity)
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he2_le (by linarith only [hCM] : 0 ≤ C_M))
      (Real.exp_pos (-V - V / Real.log V)).le
    linarith only [ha, hb]
  linarith only [hunion, hP_Q0, hP_Qsq, hsum_j_le, h2, show 0 ≤ C_M * Real.exp (-V - V / Real.log V) by positivity]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_lemma71_engine` yields an explicit finite threshold `T_eng` for `(c, C_*, C_M) = (1, 10, 4)`. -/
example : ∃ T_eng : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_eng := by
  obtain ⟨T_eng, hT, _⟩ := bfh_lemma71_engine (c := 1) (C_star := 10) (C_M := 4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨T_eng, hT⟩

end MicroWindow.SeamC
