/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Core
import MicroWindow.SeamC.BFHLemma71

/-!
# companion Seam (c) — Proposition 4.1 Case A (`|P₁| > V/2`) (`SeamCCaseA`)

100% pure-Mathlib proof of Case A in Proposition 4.1 (`companion` §4):
for `V ∈ [60 L₂, V₀(C0', T)]`, setting `q = ⌊V² / (4.04 e L₂)⌋₊` gives
`x₀^q ≤ T / L_T^4` and `P_*(|P₁| > V/2) ≤ C_M * e * exp (-5 V)` via
`bfh_lemma23_variance_P1`, `F141MicroWindow.seam_c_case_a_slope_and_taylor.1`,
and `bfh_lemma24_cont_moment` / `bfh_lemma24_disc_moment`, integrating against `e^V`
over `[60 L₂, V₀]` to `≤ ε` (hence `≤ ε * δ^{-1/4}`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter

namespace MicroWindow.SeamC

noncomputable section

/-- Unified Case A (`|P₁| > V/2`) probability engine for any `(P, E)` satisfying Markov + prime moments. -/
theorem seam_c_case_a_engine {c C0' C_M : ℝ} (hc : 0 < c) (hC0' : 1 ≤ C0') (hCM : 1 ≤ C_M) :
    ∃ T_A : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_A ∧
      ∀ {T δ V : ℝ} {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ},
        T_A ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        60 * L_2 T ≤ V → V ≤ V0 C0' T →
        (∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B) →
        P ∅ = 0 →
        (∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
          Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a) →
        (∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
          (∀ p ∈ S, p ≤ B) → ∀ coeff : ℕ → ℂ, 1 ≤ q → ((B ^ q : ℕ) : ℝ) ≤ T / (L_T T) ^ 4 →
          E (fun t => ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
            C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) →
        P {t ∈ Set.Icc T (2 * T) | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
          C_M * Real.exp 1 * Real.exp (-5 * V) := by
  obtain ⟨C_v, T_v, hCv, _, hv⟩ := bfh_lemma23_variance_P1 hc
  set L3_req : ℝ := max (Real.exp 3) (max (1000 * C_v + 1000 * C0' + 1000) 100)
  set T_A : ℝ := max T_v (Real.exp (Real.exp (Real.exp L3_req)))
  have hTe4 : Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_A :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _)))).trans (le_max_right _ _)
  refine ⟨T_A, hTe4, fun {T δ V P E} hT hδ_lb hδ_ub hV_lo hV_hi hP_mono hP_empty hMarkov hMomP => ?_⟩
  have hTv : T_v ≤ T := (le_max_left _ _).trans hT
  have hTe3 : Real.exp (Real.exp (Real.exp L3_req)) ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe3
  have hLT_ge : Real.exp (Real.exp L3_req) ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp (Real.exp L3_req))]; exact Real.log_le_log (Real.exp_pos _) hTe3
  have hL2_ge : Real.exp L3_req ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp (Real.exp L3_req)]; exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hL3_ge : L3_req ≤ L_3 T := by
    unfold L_3 L_2 at *; rw [← Real.log_exp L3_req]; exact Real.log_le_log (Real.exp_pos _) hL2_ge
  have hL3_pos : 0 < L_3 T := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))) hL3_ge
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos _) hL2_ge
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hL3_100 : 100 ≤ L_3 T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL3_ge
  have hL3_Cv : 1000 * C_v + 1000 * C0' + 1000 ≤ L_3 T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL3_ge
  have hL4_ge3 : 3 ≤ L_4 T := by
    unfold L_4 L_3 at *; rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hL3_ge)
  have hL2_gt_L3 : (L_3 T) ^ 4 ≤ L_2 T := by
    have hsum := Real.sum_le_exp_of_nonneg hL3_pos.le 6
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos] at hsum
    have h1 : (L_3 T) ^ 4 ≤ (L_3 T) ^ 5 / 120 := by
      have : (120 : ℝ) ≤ L_3 T := by linarith only [hL3_Cv, hCv, hC0']
      nlinarith only [this, pow_nonneg hL3_pos.le 4, show (L_3 T) ^ 5 = L_3 T * (L_3 T) ^ 4 by ring]
    nlinarith only [hsum, h1, hL3_pos, pow_nonneg hL3_pos.le 2, pow_nonneg hL3_pos.le 3, pow_nonneg hL3_pos.le 4]
  have hL2_1000 : 1000 ≤ L_2 T := by
    have h4 : (100 : ℝ) ^ 4 ≤ (L_3 T) ^ 4 := pow_le_pow_left₀ (by norm_num) hL3_100 4
    norm_num at h4; linarith only [h4, hL2_gt_L3]
  have hLT_gt_L2 : 100 * L_2 T ≤ L_T T := by
    have hsum := Real.sum_le_exp_of_nonneg hL2_pos.le 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos] at hsum
    nlinarith only [hsum, hL2_1000, hL2_pos]
  -- Variance bound `σ_P² ≤ 1.01 * L_2 T`
  have hsig_le : ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) ≤ (1.01 : ℝ) * L_2 T := by
    have h1 := hv hTv hδ_lb hδ_ub
    have h2 : min (L_delta δ) (L_2 T) ≤ L_2 T := min_le_right _ _
    have h3 : C_v * (1 + (L_3 T) ^ 2) ≤ (0.01 : ℝ) * L_2 T := by
      have h3a : C_v * (1 + (L_3 T) ^ 2) ≤ (L_3 T) ^ 3 := by
        have hCv_le : C_v ≤ L_3 T / 1000 := by linarith only [hL3_Cv, hC0']
        have h1sq : 1 + (L_3 T) ^ 2 ≤ 2 * (L_3 T) ^ 2 := by nlinarith only [hL3_100]
        nlinarith only [hCv_le, h1sq, hCv, hL3_pos, pow_nonneg hL3_pos.le 2,
          show (L_3 T) ^ 3 = L_3 T * (L_3 T) ^ 2 by ring]
      have h3b : 100 * (L_3 T) ^ 3 ≤ (L_3 T) ^ 4 := by
        nlinarith only [hL3_100, pow_nonneg hL3_pos.le 3, show (L_3 T) ^ 4 = L_3 T * (L_3 T) ^ 3 by ring]
      linarith only [h3a, h3b, hL2_gt_L3]
    linarith only [h1, h2, h3]
  -- Choose `q = ⌊V² / (4.04 * e * L_2 T)⌋₊`
  have hV_pos : 0 < V := by linarith only [hV_lo, hL2_pos]
  have hslope := seam_c_case_a_slope_and_taylor.1
  set q : ℕ := ⌊V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T)⌋₊
  have hq_lb_real : 5 * V < V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T) := by
    have h1 : (60 : ℝ) / ((4.04 : ℝ) * Real.exp 1) * V ≤ V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T) := by
      rw [show (60 : ℝ) / ((4.04 : ℝ) * Real.exp 1) * V = (60 * L_2 T * V) / ((4.04 : ℝ) * Real.exp 1 * L_2 T) by
        field_simp [hL2_pos.ne', (Real.exp_pos 1).ne']]
      exact div_le_div_of_nonneg_right (by nlinarith only [hV_lo, hV_pos]) (by positivity)
    have h2 : 5 * V < (60 : ℝ) / ((4.04 : ℝ) * Real.exp 1) * V := mul_lt_mul_of_pos_right hslope hV_pos
    linarith only [h1, h2]
  have hq_ge1 : 1 ≤ q := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ _ by push_cast; linarith only [hq_lb_real, hV_lo, hL2_1000])
  -- Check length `(x0 T) ^ q ≤ T / (L_T T) ^ 4`
  have hβ_q_le : beta0 T * (q : ℝ) ≤ 1 / 2 := by
    have hq_le : (q : ℝ) ≤ V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T) := Nat.floor_le (by positivity)
    have hV_bd : V ≤ C0' * L_2 T * (L_3 T) ^ 2 := by
      refine hV_hi.trans ?_
      unfold V0
      have h1 : (L_3 T / L_4 T) ^ 2 ≤ (L_3 T) ^ 2 := by
        rw [div_pow]; exact div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith only [hL4_ge3]))
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hq_le_L2 : (q : ℝ) ≤ (L_2 T) ^ 3 := by
      have hV2 : V ^ 2 ≤ (C0' * L_2 T * (L_3 T) ^ 2) ^ 2 := pow_le_pow_left₀ hV_pos.le hV_bd 2
      have hnum : (C0' * L_2 T * (L_3 T) ^ 2) ^ 2 ≤ (L_2 T) ^ 4 := by
        have hC0L3 : C0' * (L_3 T) ^ 2 ≤ L_2 T := by
          have h1 : C0' ≤ L_3 T := by linarith only [hL3_Cv, hCv, hC0']
          have h2 : C0' * (L_3 T) ^ 2 ≤ (L_3 T) ^ 3 := by
            nlinarith only [h1, pow_nonneg hL3_pos.le 2, show (L_3 T) ^ 3 = L_3 T * (L_3 T) ^ 2 by ring]
          have h3 : (L_3 T) ^ 3 ≤ (L_3 T) ^ 4 := by
            nlinarith only [hL3_100, pow_nonneg hL3_pos.le 3, show (L_3 T) ^ 4 = L_3 T * (L_3 T) ^ 3 by ring]
          linarith only [h2, h3, hL2_gt_L3]
        have hsq := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC0L3 hL2_pos.le) 2
        linarith only [hsq, show (C0' * L_2 T * (L_3 T) ^ 2) ^ 2 = (C0' * (L_3 T) ^ 2 * L_2 T) ^ 2 by ring,
          show (L_2 T * L_2 T) ^ 2 = (L_2 T) ^ 4 by ring]
      have hden : L_2 T ≤ (4.04 : ℝ) * Real.exp 1 * L_2 T := by nlinarith only [Real.exp_one_gt_d9, hL2_pos]
      calc (q : ℝ) ≤ V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T) := hq_le
        _ ≤ (L_2 T) ^ 4 / L_2 T := div_le_div₀ (by positivity) (hV2.trans hnum) hL2_pos hden
        _ = (L_2 T) ^ 3 := by field_simp [hL2_pos.ne']
    have hL2_ge2 : (2 : ℝ) ≤ L_2 T := by linarith only [hL2_1000]
    have hβ_eq : beta0 T * (L_2 T) ^ 3 = (L_2 T) ^ (-(27 : ℝ)) := by
      unfold beta0
      rw [← Real.rpow_natCast (L_2 T) 3, ← Real.rpow_add hL2_pos]; congr 1; norm_num
    have h27 : (L_2 T) ^ (-(27 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hL2_pos.le, one_div, inv_le_inv₀ (Real.rpow_pos_of_pos hL2_pos _) (by norm_num)]
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (L_2 T) ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hL2_ge2 zero_le_one
        _ ≤ (L_2 T) ^ (27 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_ge2]) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hq_le_L2 (by unfold beta0; positivity)).trans (hβ_eq ▸ h27)
  have hx0_q_le : ∀ {B : ℕ}, (∀ p ∈ primeSet (x0 T), p ≤ B) → (∃ p ∈ primeSet (x0 T), p = B) →
      ((B ^ q : ℕ) : ℝ) ≤ T / (L_T T) ^ 4 := fun {B} _ hB => by
    obtain ⟨p, hp, rfl⟩ := hB
    have hp_le : (p : ℝ) ≤ x0 T :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by unfold x0; positivity))
    have hT_gt1 : 1 < T := by linarith only [Real.add_one_le_exp (L_T T), show Real.exp (L_T T) = T from Real.exp_log hT_pos, hLT_pos]
    have hT_half : T ^ (1 / 2 : ℝ) ≤ T / (L_T T) ^ 4 := by
      rw [le_div_iff₀ (pow_pos hLT_pos 4)]
      have hrew : T ^ (1 / 2 : ℝ) * (L_T T) ^ 4 ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hT_pos.le _)
        have hlog_eq : Real.exp (L_T T / 2) = T ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_def_of_pos hT_pos]; unfold L_T; congr 1; ring
        rw [← hlog_eq]
        have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ L_T T / 2 by positivity) 6
        simp [Finset.sum_range_succ, Nat.factorial] at hs
        have hLT_big : 3840 ≤ L_T T := by linarith only [hLT_gt_L2, hL2_1000]
        have h1 : (L_T T) ^ 4 ≤ (L_T T / 2) ^ 5 / 120 := by
          have : (L_T T / 2) ^ 5 / 120 = L_T T / 3840 * (L_T T) ^ 4 := by ring
          rw [this]; nlinarith only [hLT_big, pow_nonneg hLT_pos.le 4]
        nlinarith only [hs, h1, hLT_pos, pow_nonneg hLT_pos.le 2, pow_nonneg hLT_pos.le 3, pow_nonneg hLT_pos.le 4]
      rwa [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hrew
    calc ((p ^ q : ℕ) : ℝ) = (p : ℝ) ^ q := by push_cast; rfl
      _ ≤ (x0 T) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le q
      _ = T ^ (beta0 T * (q : ℝ)) := by unfold x0; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
      _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le hβ_q_le
      _ ≤ T / (L_T T) ^ 4 := hT_half
  -- Apply `markov_prime_block_le` on `P_1`
  have hm := markov_prime_block_le (T := T) (C_M := C_M) (lam := V / 2) (coeff := c_prime (x0 T) δ)
    (X_max := T / (L_T T) ^ 4) (by linarith only [hCM]) (by positivity) hq_ge1 (primeSet_prime (x0 T))
    hP_mono hP_empty hMarkov hMomP hx0_q_le
  change P {t ∈ Set.Icc T (2 * T) | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤ _ at hm
  have hbase : (q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) / (V / 2) ^ 2 ≤ Real.exp (-1) := by
    have hq_le : (q : ℝ) ≤ V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T) := Nat.floor_le (by positivity)
    have hnum := mul_le_mul hq_le hsig_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hrew : (V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T)) * ((1.01 : ℝ) * L_2 T) / (V / 2) ^ 2 = Real.exp (-1) := by
      rw [Real.exp_neg]; field_simp [hV_pos.ne', hL2_pos.ne', (Real.exp_pos 1).ne']; ring
    rw [← hrew]; exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
  have hpow : ((q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) / (V / 2) ^ 2) ^ q ≤
      Real.exp 1 * Real.exp (-5 * V) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase q
    rw [← Real.exp_nat_mul] at h1
    have hq_gt : 5 * V - 1 < (q : ℝ) := by
      have hfl : V ^ 2 / ((4.04 : ℝ) * Real.exp 1 * L_2 T) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith only [hq_lb_real, hfl]
    exact h1.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hq_gt]))
  exact hm.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by linarith only [hCM]))

/-- Helper: integrate `e^V * C * e^{-5 V}` over `[60 L_2 T, V0 C0' T]` to `≤ ε`. -/
lemma case_a_integral_le_of_prob_bound {c C0' C_A T_A ε : ℝ}
    (hCA : 0 < C_A) (hC0' : 1 ≤ C0') (hε : 0 < ε)
    {P : ℝ → Set ℝ → ℝ}
    (hP_nn : ∀ T, 0 < T → ∀ E, 0 ≤ P T E)
    (hP_mono : ∀ T, 0 < T → ∀ {A B : Set ℝ}, A ⊆ B → P T A ≤ P T B)
    (hprob : RiemannHypothesis → ∀ {T δ V : ℝ}, T_A ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
      60 * L_2 T ≤ V → V ≤ V0 C0' T →
      P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤ C_A * Real.exp (-5 * V)) :
    ∃ T₀ : ℝ, max T_A (Real.exp (Real.exp (Real.exp (Real.exp 3)))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        ∫ V in (60 * L_2 T)..(V0 C0' T),
          Real.exp V * P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤ ε) := by
  set L2_req : ℝ := max (Real.exp (Real.exp 3)) (max (C_A * C0' / ε + 10) 100)
  set T₀ : ℝ := max T_A (Real.exp (Real.exp L2_req))
  refine ⟨T₀, max_le_max_left T_A (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))),
    fun hRH {T δ} hT hδ_lb hδ_ub => ?_⟩
  have hTA : T_A ≤ T := (le_max_left _ _).trans hT
  have hTe2 : Real.exp (Real.exp L2_req) ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe2
  have hLT_ge : Real.exp L2_req ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp L2_req)]; exact Real.log_le_log (Real.exp_pos _) hTe2
  have hL2_ge : L2_req ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp L2_req]; exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hL2_100 : 100 ≤ L_2 T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2_ge
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hL3_ge : Real.exp 3 ≤ L_3 T := by
    unfold L_3 L_2 at *; rw [← Real.log_exp (Real.exp 3)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hL2_ge)
  have hL4_ge3 : 3 ≤ L_4 T := by
    unfold L_4 L_3 at *; rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos _) hL3_ge
  have hf_anti : Antitone (fun V : ℝ => P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}) :=
    fun V₁ V₂ hV => hP_mono T hT_pos fun t ht =>
      lt_of_le_of_lt (show V₁ / 2 ≤ V₂ / 2 by linarith only [hV]) ht
  have hf_nn : ∀ V : ℝ, 0 ≤ P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} := fun _ => hP_nn T hT_pos _
  by_cases hord : 60 * L_2 T ≤ V0 C0' T
  · have hpt : ∀ V ∈ Set.Icc (60 * L_2 T) (V0 C0' T),
        Real.exp V * P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
          C_A * Real.exp (-240 * L_2 T) := fun V hV => by
      have hp := hprob hRH hTA hδ_lb hδ_ub hV.1 hV.2
      calc Real.exp V * P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}
          ≤ Real.exp V * (C_A * Real.exp (-5 * V)) := mul_le_mul_of_nonneg_left hp (Real.exp_pos V).le
        _ = C_A * Real.exp (-4 * V) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ C_A * Real.exp (-240 * L_2 T) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hV.1])) hCA.le
    have hint := intervalIntegral.integral_mono_on hord
      (intervalIntegrable_exp_mul_antitone hf_anti hf_nn _ _) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hV0_le : V0 C0' T - 60 * L_2 T ≤ C0' * (L_2 T) ^ 3 := by
      unfold V0
      have hL3_le : L_3 T ≤ L_2 T := by
        linarith only [Real.add_one_le_exp (L_3 T), show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos]
      have h1 : (L_3 T / L_4 T) ^ 2 ≤ (L_2 T) ^ 2 := by
        rw [div_pow]
        exact (div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith only [hL4_ge3]))).trans
          (pow_le_pow_left₀ (lt_of_lt_of_le (Real.exp_pos 3) hL3_ge).le hL3_le 2)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith only [hC0']) hL2_pos.le)
      linarith only [h2, hL2_pos, show C0' * L_2 T * (L_2 T) ^ 2 = C0' * (L_2 T) ^ 3 by ring]
    have hexp_bd : (L_2 T) ^ 3 * Real.exp (-240 * L_2 T) ≤ 1 / L_2 T := by
      rw [show (-240 * L_2 T : ℝ) = -(240 * L_2 T) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) hL2_pos]
      have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ 240 * L_2 T by positivity) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hs
      have h4 : (L_2 T) ^ 4 ≤ (240 * L_2 T) ^ 4 / 24 := by
        have : (240 * L_2 T) ^ 4 / 24 = 138240000 * (L_2 T) ^ 4 := by ring
        rw [this]; nlinarith only [pow_nonneg hL2_pos.le 4]
      nlinarith only [hs, h4, hL2_pos, pow_nonneg hL2_pos.le 2, pow_nonneg hL2_pos.le 3,
        show (L_2 T) ^ 3 * L_2 T = (L_2 T) ^ 4 by ring]
    have hL2_eps : C_A * C0' / ε ≤ L_2 T :=
      by linarith only [hL2_ge, le_trans (le_max_left (C_A * C0' / ε + 10) 100) (le_max_right (Real.exp (Real.exp 3)) _)]
    calc _ ≤ (C0' * (L_2 T) ^ 3) * (C_A * Real.exp (-240 * L_2 T)) :=
          hint.trans (mul_le_mul_of_nonneg_right hV0_le (by positivity))
      _ = (C_A * C0') * ((L_2 T) ^ 3 * Real.exp (-240 * L_2 T)) := by ring
      _ ≤ (C_A * C0') * (1 / L_2 T) := mul_le_mul_of_nonneg_left hexp_bd (by positivity)
      _ = (C_A * C0') / L_2 T := by ring
      _ ≤ ε := by rw [div_le_iff₀ hL2_pos]; have := (div_le_iff₀ hε).mp hL2_eps; nlinarith only [this]
  · push Not at hord
    rw [intervalIntegral.integral_symm]
    have hnn : 0 ≤ ∫ V in (V0 C0' T)..(60 * L_2 T),
        Real.exp V * P T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} :=
      intervalIntegral.integral_nonneg hord.le fun V _ => mul_nonneg (Real.exp_pos V).le (hf_nn V)
    linarith only [hnn, hε]

/-- **Seam (c) Proposition 4.1 Case A (Continuous Integral on `[60 L₂, V₀]`):** -/
theorem seam_c_case_a_integral_cont {c C0' ε : ℝ} (hc : 0 < c) (hC0' : 1 ≤ C0') (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        ∫ V in (60 * L_2 T)..(V0 C0' T),
          Real.exp V * P_cont T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤ ε) := by
  obtain ⟨C_mv, hCmv, hmv⟩ := bfh_lemma24_cont_moment
  set C_M : ℝ := 1 + C_mv
  obtain ⟨T_A, hTAe, heng⟩ := seam_c_case_a_engine hc hC0' (show 1 ≤ C_M by linarith only [hCmv])
  obtain ⟨T₀, hT₀, hint⟩ := case_a_integral_le_of_prob_bound (C_A := C_M * Real.exp 1) (T_A := T_A) (c := c) (C0' := C0')
    (by dsimp only [C_M]; positivity) hC0' hε (fun T hT E => P_cont_nonneg hT E) (fun T hT _ _ hsub => P_cont_mono hT hsub)
    (fun _ {T δ V} hT hδ_lb hδ_ub hV_lo hV_hi => by
      have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) (hTAe.trans hT)
      have hLT1 : 1 ≤ L_T T := by
        have h0 : (1 : ℝ) ≤ Real.exp (Real.exp (Real.exp 3)) := by
          linarith only [Real.add_one_le_exp (Real.exp (Real.exp 3)), Real.add_one_le_exp (Real.exp 3), Real.add_one_le_exp (3 : ℝ)]
        have h1 : Real.exp 1 ≤ T := (Real.exp_le_exp.mpr h0).trans (hTAe.trans hT)
        unfold L_T; rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h1
      have hred : P_cont T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} =
          P_cont T {t ∈ Set.Icc T (2 * T) | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} := by
        unfold P_cont; congr 3; ext t; simp
      rw [hred]
      refine heng (E := E_cont T) hT hδ_lb hδ_ub hV_lo hV_hi (fun hsub => P_cont_mono hT_pos hsub) (by unfold P_cont; simp)
        (fun f a ha hf_nn hf_cont => markov_cont hT_pos hf_nn hf_cont.continuousOn.integrableOn_Icc
          (measurableSet_Icc.inter (measurableSet_Icc.inter (measurableSet_lt measurable_const hf_cont.measurable)))
          ha (fun _ _ ht => ht.2.le)) ?_
      intro S hS B q hB hSB coeff hq hBq
      have h1 := hmv hS hB hSB coeff hT_pos (q := q)
      have hrat : ((B ^ q : ℕ) : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr (hBq.trans (div_le_self hT_pos.le (one_le_pow₀ hLT1)))
      have hfac : 1 + C_mv * ((B ^ q : ℕ) : ℝ) / T ≤ C_M := by
        rw [mul_div_assoc]; dsimp only [C_M]; nlinarith only [hrat, hCmv]
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _))
        (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q)))
  exact ⟨T₀, (le_max_right _ _).trans hT₀, hint⟩

/-- **Seam (c) Proposition 4.1 Case A (Discrete RH Integral on `[60 L₂, V₀]`):** -/
theorem seam_c_case_a_integral_disc {c C0' ε : ℝ} (hc : 0 < c) (hC0' : 1 ≤ C0') (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        ∫ V in (60 * L_2 T)..(V0 C0' T),
          Real.exp V * P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤ ε) := by
  obtain ⟨C_d, T_d, hCd, _, hdisc⟩ := bfh_lemma24_disc_moment
  set C_M : ℝ := max 1 C_d
  obtain ⟨T_A, hTAe, heng⟩ := seam_c_case_a_engine hc hC0' (le_max_left _ _)
  set T_A' : ℝ := max T_A T_d
  obtain ⟨T₀, hT₀, hint⟩ := case_a_integral_le_of_prob_bound (C_A := C_M * Real.exp 1) (T_A := T_A') (c := c) (C0' := C0')
    (by dsimp only [C_M]; positivity) hC0' hε (fun T _ E => P_disc_nonneg T E) (fun T _ _ _ hsub => P_disc_mono T hsub)
    (fun hRH {T δ V} hT hδ_lb hδ_ub hV_lo hV_hi => by
      have hTA : T_A ≤ T := (le_max_left _ _).trans hT
      have hTd : T_d ≤ T := (le_max_right _ _).trans hT
      have hTe4 : Real.exp 4 ≤ T := by
        have h1 : (4 : ℝ) ≤ Real.exp (Real.exp (Real.exp 3)) := by
          linarith only [Real.add_one_le_exp (Real.exp (Real.exp 3)), Real.add_one_le_exp (Real.exp 3), Real.add_one_le_exp (3 : ℝ)]
        exact (Real.exp_le_exp.mpr h1).trans (hTAe.trans hTA)
      have hred : P_disc T {t | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} =
          P_disc T {t ∈ Set.Icc T (2 * T) | V / 2 < ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} := by
        unfold P_disc; congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ρ; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc]
        exact ⟨fun ⟨hρ, hlt⟩ => ⟨hρ, ⟨⟨hρ.2.1.le, hρ.2.2⟩, hlt⟩⟩, fun ⟨hρ, ⟨_, hlt⟩⟩ => ⟨hρ, hlt⟩⟩
      rw [hred]
      refine heng (E := E_disc T) hTA hδ_lb hδ_ub hV_lo hV_hi (fun hsub => P_disc_mono T hsub) (by unfold P_disc; simp)
        (fun f a ha hf_nn _ => ?_) ?_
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
          have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 4) hTe4
          have hLT4 : 4 ≤ L_T T := by unfold L_T; rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hTe4
          have hX1 : 1 ≤ B ^ q := one_le_pow₀ hB
          have hX_pos : (0 : ℝ) < ((B ^ q : ℕ) : ℝ) := by exact_mod_cast hX1
          have hX_le_T : ((B ^ q : ℕ) : ℝ) ≤ T := hBq.trans (div_le_self hT_pos.le (one_le_pow₀ (by linarith only [hLT4])))
          have hlogXT : Real.log (((B ^ q : ℕ) : ℝ) * T) ≤ 2 * L_T T := by
            rw [Real.log_mul hX_pos.ne' hT_pos.ne']
            have h1 : Real.log ((B ^ q : ℕ) : ℝ) ≤ L_T T := Real.log_le_log hX_pos hX_le_T
            change Real.log ((B ^ q : ℕ) : ℝ) + L_T T ≤ 2 * L_T T; linarith only [h1]
          have hlogXT_nn : 0 ≤ Real.log (((B ^ q : ℕ) : ℝ) * T) :=
            Real.log_nonneg (by nlinarith only [show (1 : ℝ) ≤ ((B ^ q : ℕ) : ℝ) by exact_mod_cast hX1,
              show (1 : ℝ) ≤ T by linarith only [hTe4, Real.add_one_le_exp (4 : ℝ)]])
          have hlen : ((B ^ q : ℕ) : ℝ) * (Real.log (((B ^ q : ℕ) : ℝ) * T)) ^ 2 ≤ T := by
            have hsq : (Real.log (((B ^ q : ℕ) : ℝ) * T)) ^ 2 ≤ 4 * (L_T T) ^ 2 := by
              have := pow_le_pow_left₀ hlogXT_nn hlogXT 2; linarith only [this]
            calc _ ≤ (T / (L_T T) ^ 4) * (4 * (L_T T) ^ 2) := mul_le_mul hBq hsq (sq_nonneg _) (by positivity)
              _ = T * (4 / (L_T T) ^ 2) := by field_simp [(by linarith only [hLT4] : L_T T ≠ 0)]
              _ ≤ T * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith only [hLT4])) hT_pos.le
              _ = T := mul_one T
          have h1 := hdisc hRH hS hB hSB coeff hTd hX2 hlen
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 C_d) (Nat.cast_nonneg _))
            (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q))
        · have hemp : S = ∅ := by
            ext p; simp only [Finset.notMem_empty, iff_false]; intro hp
            have := (hS p hp).two_le; have := hSB p hp; omega
          subst hemp
          have hzero : E_disc T (fun t => ‖∑ p ∈ (∅ : Finset ℕ), coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) = 0 := by
            unfold E_disc; simp [zero_pow (by omega : 2 * q ≠ 0)]
          rw [hzero]; positivity)
  exact ⟨T₀, (le_max_right _ _).trans hT₀, hint⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: both continuous and discrete Case A integrals yield explicit finite thresholds. -/
example :
    (∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀) ∧
    (∃ T₁ : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₁) := by
  obtain ⟨T₀, h0, _⟩ := seam_c_case_a_integral_cont (c := 1) (C0' := 10 ^ 7) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T₁, h1, _⟩ := seam_c_case_a_integral_disc (c := 1) (C0' := 10 ^ 7) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨T₀, h0⟩, ⟨T₁, h1⟩⟩

end MicroWindow.SeamC
