/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.LargeLambdaThm1Aux
import Mathlib.Tactic

/-!
# companion Large-Λ — Pillar A1: Theorem 1 (`I_{-1/2}` & `M_{-1/2}^{hor}`) for `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 3. Headline Pillar A1 — Large-`Λ` Theorem 1 (`P_cont` & `P_disc`) -/

/-- **Pillar A1 (Continuous Large-`Λ` Theorem 1):**
Under `RiemannHypothesis`, `∃ C_1 T_1 > 0` such that for ALL `T ≥ T_1` and
`(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`: `I_neg_half δ T ≤ C_1 * δ ^ (-(1/4 : ℝ))`. -/
theorem large_lambda_thm1_cont :
    ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T →
        (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
        I_neg_half δ T ≤ C_1 * δ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_big, hCbig, hWbig⟩ := W_delta_le_x_big
  obtain ⟨C_BF, T_BF, hCBF, _, hBF⟩ := bf_lemma22_pointwise_littlewood (c := 1) one_pos
  obtain ⟨T_41, _, h41⟩ := seam_c_prop41_cont (c := 1) (C0' := 10 ^ 7) (ε := 1) one_pos (by norm_num) one_pos
  obtain ⟨T_71, _, h71⟩ := bfh_lemma71_tail_integral_cont (c := 1) (C_star := C_BF) (ε := 1) one_pos hCBF one_pos
  obtain ⟨C_mv1, hC1, hmv1⟩ := bfh_lemma24_cont_moment
  obtain ⟨C_mv2, hC2, hmv2⟩ := bfh_lemma24_sq_cont_moment
  obtain ⟨C_hc, hChc, hhc⟩ := large_lambda_hol_tilt_cont
  set T_1 : ℝ := max (max (Real.exp (Real.exp (Real.exp 200))) T_BF) (max T_41 T_71)
  set C_1 : ℝ := (1 + C_mv1) + (1 + C_mv2) + 16 * Real.exp (C_big + 600) * C_hc + 2
  refine ⟨C_1, T_1, by positivity, le_trans (le_max_left _ _) (le_max_left _ _),
    fun hRH {T δ} hT hδ_lb hδ_ub => ?_⟩
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTBF : T_BF ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT41 : T_41 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hT71 : T_71 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, _, _, _, hx2, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hδ_pos, _, _, _, hZ1, hLδ_le, _⟩ := large_lambda_Z_and_err_le hT200 hδ_lb hδ_ub ⟨le_rfl, by linarith⟩
  have hδ_1 : 1 / L_T T ≤ δ :=
    (div_le_div_of_nonneg_right (one_le_pow₀ (by linarith only [hL2_huge])) hLT_pos.le).trans hδ_lb
  have hδ_rpow_ge1 : 1 ≤ δ ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
    exact Real.rpow_le_one hδ_pos.le (by linarith) (by norm_num)
  have hMV : 60 * L_2 T ≤ C_BF * L_T T := by
    have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
    have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 31)
    nlinarith only [hCBF, hL2_huge, h2, hL2_31]
  have hlc := I_neg_half_le_min_add_tail hRH hT_pos hδ_pos hMV
    (fun t ht => hBF hRH hTBF hδ_1 hδ_ub ht)
  -- Split tail integral `[60 L_2, C_BF L_T] = [60 L_2, V_0] + [V_0, C_BF L_T]`
  have htail_split : ∫ V in (60 * L_2 T)..(C_BF * L_T T), Real.exp V * P_cont T {t | V < W_delta δ t} ≤
      2 * δ ^ (-(1 / 4 : ℝ)) := by
    have hf_anti : Antitone (fun V : ℝ => P_cont T {t | V < W_delta δ t}) := fun V₁ V₂ hV =>
      P_cont_mono hT_pos fun t ht => lt_of_le_of_lt hV ht
    have hf_nn : ∀ V : ℝ, 0 ≤ P_cont T {t | V < W_delta δ t} := fun V => P_cont_nonneg hT_pos _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_mul_antitone hf_anti hf_nn (60 * L_2 T) (V0 (10 ^ 7) T))
      (intervalIntegrable_exp_mul_antitone hf_anti hf_nn (V0 (10 ^ 7) T) (C_BF * L_T T))]
    have h1 := h41 hRH hT41 hδ_1 hδ_ub
    have h2 := h71 hRH hT71 hδ_1 hδ_ub le_rfl
    exact (add_le_add h1 (h2.trans hδ_rpow_ge1)).trans_eq (by ring)
  -- Bound `E_cont T (fun t => exp (min (W_delta δ t) (60 L_2 T)))`
  set q := ⌊100 * L_2 T⌋₊
  set N := ⌊240 * L_2 T⌋₊
  set P₁ := primeSet (x_big T)
  set P₂ := primeIoc 100 (Real.sqrt (x_big T))
  set B₁ := ⌊x_big T⌋₊
  have hB1 : 1 ≤ B₁ := Nat.le_floor (by push_cast; linarith only [hx2])
  set Q_gt : ℝ → ℂ := fun t => ∑ p ∈ P₂, c_primeSq (x_big T) δ p *
    ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  set F1 : ℝ → ℝ := fun t => ‖P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * q)
  set F2 : ℝ → ℝ := fun t => ‖Q_gt t‖ ^ (2 * q)
  set F3 : ℝ → ℝ := fun t => ‖truncExp N ((1 / 2 : ℂ) * P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
    truncExp N ((1 / 2 : ℂ) * Q_gt t)‖ ^ 2
  have hcF : ∀ (S : Finset ℕ) (g : ℕ → ℂ) (k : ℕ → ℕ), (∀ p ∈ S, 1 ≤ k p) →
      Continuous (fun t : ℝ => ∑ p ∈ S, g p * (k p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
    intro S g k hS
    induction S using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons p u _ ih =>
      simp_rw [Finset.sum_cons]
      have hne : (k p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hS p (Finset.mem_cons_self p u); omega)
      have heq : (fun t : ℝ => g p * (k p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
          fun t : ℝ => g p * Complex.exp (Complex.log (k p : ℂ) * (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
        ext t; rw [Complex.cpow_def_of_ne_zero hne]
      have hterm : Continuous (fun t : ℝ => g p * (k p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
        rw [heq]; fun_prop
      exact hterm.add (ih fun q hq => hS q (Finset.mem_cons_of_mem hq))
  have hcP : Continuous (fun t : ℝ => P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    hcF P₁ _ id fun p hp => (primeSet_prime _ p hp).pos
  have hcQ : Continuous Q_gt := hcF P₂ _ (fun p => p ^ 2) fun p hp => Nat.pow_pos (primeIoc_prime _ _ p hp).pos
  have hcTE : Continuous (truncExp N) := by
    unfold truncExp
    have hgen : ∀ s : Finset ℕ, Continuous (fun z : ℂ => ∑ d ∈ s, z ^ d / (Nat.factorial d : ℂ)) := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons d u _ ih => simp_rw [Finset.sum_cons]; exact ((continuous_pow d).div_const _).add ih
    exact hgen (Finset.range (N + 1))
  have hc1 : Continuous F1 := hcP.norm.pow (2 * q)
  have hc2 : Continuous F2 := hcQ.norm.pow (2 * q)
  have hc3 : Continuous F3 := ((hcTE.comp (continuous_const.mul hcP)).mul (hcTE.comp (continuous_const.mul hcQ))).norm.pow 2
  have hcont_W : ContinuousOn (W_delta δ) (Set.Icc T (2 * T)) := by
    have hζ_ne : ∀ t ∈ Set.Icc T (2 * T), riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro t _ h0
      by_cases hre1 : 1 / 2 + δ < 1
      · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
          ⟨h0, by simp; linarith, by simp; linarith⟩
        have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt; simp at hre; linarith
      · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    exact ((continuousOn_zeta_line hT_pos).norm.inv₀ fun t ht => norm_ne_zero_iff.mpr (hζ_ne t ht)).log
      fun t ht => (inv_pos.mpr (norm_pos_iff.mpr (hζ_ne t ht))).ne'
  have hcMin : ContinuousOn (fun t : ℝ => Real.exp (min (W_delta δ t) (60 * L_2 T))) (Set.Icc T (2 * T)) :=
    Real.continuous_exp.comp_continuousOn (hcont_W.inf continuousOn_const)
  have hE_split : E_cont T (fun t => Real.exp (min (W_delta δ t) (60 * L_2 T))) ≤
      (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_cont T F1 +
      (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_cont T F2 +
      (16 * Real.exp (C_big + 600)) * E_cont T F3 := by
    unfold E_cont
    have hi1 : IntegrableOn F1 (Set.Icc T (2 * T)) volume := hc1.continuousOn.integrableOn_Icc
    have hi2 : IntegrableOn F2 (Set.Icc T (2 * T)) volume := hc2.continuousOn.integrableOn_Icc
    have hi3 : IntegrableOn F3 (Set.Icc T (2 * T)) volume := hc3.continuousOn.integrableOn_Icc
    have hi1c : IntegrableOn (fun x => Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q) * F1 x) (Set.Icc T (2 * T)) volume :=
      hi1.const_mul _
    have hi2c : IntegrableOn (fun x => Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q) * F2 x) (Set.Icc T (2 * T)) volume :=
      hi2.const_mul _
    have hi3c : IntegrableOn (fun x => 16 * Real.exp (C_big + 600) * F3 x) (Set.Icc T (2 * T)) volume :=
      hi3.const_mul _
    have hi12 : IntegrableOn (fun x => Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q) * F1 x +
        Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q) * F2 x) (Set.Icc T (2 * T)) volume := hi1c.add hi2c
    have hmono := setIntegral_mono_on hcMin.integrableOn_Icc (hi12.add hi3c) measurableSet_Icc
      fun t ht => exp_min_W_delta_pointwise_le hRH hT200 hδ_lb hδ_ub ht (hWbig hRH hT200 hδ_lb hδ_ub ht) q
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hi12 hi3c, integral_add hi1c hi2c,
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / T)
    linarith
  have hB2q_le_T : ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ T := by
    have h1 := xbig_pow_2q_le_div_L4 hT200
    have hLT1 : 1 ≤ L_T T := by
      have h1' : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
      have h2' : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ h1' (by norm_num : 1 ≤ 31)
      linarith only [hL2_huge, h2', hL2_31]
    exact h1.trans (div_le_self hT_pos.le (one_le_pow₀ hLT1))
  have hBq_le_T : ((B₁ ^ q : ℕ) : ℝ) ≤ T :=
    (by exact_mod_cast Nat.pow_le_pow_right hB1 (by omega : q ≤ 2 * q) : ((B₁ ^ q : ℕ) : ℝ) ≤ ((B₁ ^ (2 * q) : ℕ) : ℝ)).trans hB2q_le_T
  have hP_bd : (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_cont T F1 ≤ 1 + C_mv1 := by
    have h1 := hmv1 (primeSet_prime _) hB1 (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      (c_prime (x_big T) δ) hT_pos (q := q)
    have hfac : 1 + C_mv1 * ((B₁ ^ q : ℕ) : ℝ) / T ≤ 1 + C_mv1 := by
      have hdiv : ((B₁ ^ q : ℕ) : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr hBq_le_T
      rw [mul_div_assoc]; nlinarith only [hC1, hdiv]
    have hvar : ∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) ≤ 2 * L_2 T := by
      have hv := variance_x_big_le hT200 hδ_lb hδ_ub; linarith only [hv, hLδ_le, hL2_huge]
    have hrat := large_lambda_tail_ratio_le_one hT200 (Finset.sum_nonneg fun _ _ => by positivity) hvar
    calc (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_cont T F1
        ≤ (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) *
            ((1 + C_mv1) * ((Nat.factorial q : ℝ) * (∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ^ q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hfac (by positivity))
      _ = (1 + C_mv1) * ((Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) *
            ((Nat.factorial q : ℝ) * (∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ^ q)) := by ring
      _ ≤ (1 + C_mv1) * 1 := mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = 1 + C_mv1 := mul_one _
  have hQ_bd : (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_cont T F2 ≤ 1 + C_mv2 := by
    have hP₂B : ∀ p ∈ P₂, p ≤ B₁ := fun p hp => by
      have hpsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
        le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
      have hpx : (p : ℝ) ≤ x_big T := hpsq.trans (by rw [Real.sqrt_le_left (by linarith)]; nlinarith)
      exact Nat.le_floor hpx
    have h1 := hmv2 (primeIoc_prime _ _) hB1 hP₂B (c_primeSq (x_big T) δ) hT_pos (q := q)
    have hfac : 1 + C_mv2 * ((B₁ ^ (2 * q) : ℕ) : ℝ) / T ≤ 1 + C_mv2 := by
      have hdiv : ((B₁ ^ (2 * q) : ℕ) : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr hB2q_le_T
      rw [mul_div_assoc]; nlinarith only [hC2, hdiv]
    have hvar : ∑ p ∈ P₂, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 2 * L_2 T := by
      have hv := variance_Q_sq_gt_le (M := 100) (by norm_num) hx2 hδ_pos hZ1
      norm_num at hv; linarith only [hv, hL2_huge]
    have hrat := large_lambda_tail_ratio_le_one hT200 (Finset.sum_nonneg fun _ _ => by positivity) hvar
    calc (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_cont T F2
        ≤ (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) *
            ((1 + C_mv2) * ((Nat.factorial q : ℝ) * (∑ p ∈ P₂, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hfac (by positivity))
      _ = (1 + C_mv2) * ((Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) *
            ((Nat.factorial q : ℝ) * (∑ p ∈ P₂, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)) := by ring
      _ ≤ (1 + C_mv2) * 1 := mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = 1 + C_mv2 := mul_one _
  have hH_bd : E_cont T F3 ≤ C_hc * δ ^ (-(1 / 4 : ℝ)) := hhc hT200 hδ_lb hδ_ub
  have hPQ_rpow : (1 + C_mv1) + (1 + C_mv2) ≤ ((1 + C_mv1) + (1 + C_mv2)) * δ ^ (-(1 / 4 : ℝ)) := by
    nlinarith only [hδ_rpow_ge1, hC1, hC2]
  have hH_mul : (16 * Real.exp (C_big + 600)) * E_cont T F3 ≤ (16 * Real.exp (C_big + 600) * C_hc) * δ ^ (-(1 / 4 : ℝ)) := by
    have hhm := mul_le_mul_of_nonneg_left hH_bd (by positivity : 0 ≤ 16 * Real.exp (C_big + 600))
    linarith only [hhm]
  dsimp only [C_1]
  linarith only [hlc, htail_split, hE_split, hP_bd, hQ_bd, hPQ_rpow, hH_mul]

/-- **Pillar A1 (Discrete RH Large-`Λ` Theorem 1 — Zero-Average Form):**
Under `RiemannHypothesis`, `∃ C_1' T_1 > 0` such that for ALL `T ≥ T_1` and
`(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`: `M_neg_half_hor T δ / Ncount T (2 * T) ≤ C_1' * δ ^ (-(1/4 : ℝ))`. -/
theorem large_lambda_thm1_disc_avg :
    ∃ C_1' T_1 : ℝ, 0 < C_1' ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T →
        (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
        M_neg_half_hor T δ / (Zeta23.Ncount T (2 * T) : ℝ) ≤ C_1' * δ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_big, hCbig, hWbig⟩ := W_delta_le_x_big
  obtain ⟨C_BF, T_BF, hCBF, _, hBF⟩ := bf_lemma22_pointwise_littlewood (c := 1) one_pos
  obtain ⟨T_41, _, h41⟩ := seam_c_prop41_disc (c := 1) (C0' := 10 ^ 7) (ε := 1) one_pos (by norm_num) one_pos
  obtain ⟨T_71, _, h71⟩ := bfh_lemma71_tail_integral_disc (c := 1) (C_star := C_BF) (ε := 1) one_pos hCBF one_pos
  obtain ⟨C_d1, T_d1, hCd1, _, hdisc1⟩ := bfh_lemma24_disc_moment
  obtain ⟨C_d2, T_d2, hCd2, _, hdisc2⟩ := bfh_lemma24_sq_disc_moment
  obtain ⟨C_hd, T_hd, hChd, hThd, hhd⟩ := large_lambda_hol_tilt_disc
  obtain ⟨T_N, _, hTN⟩ := Ncount_lower_bound_of_RvM
  set T_1 : ℝ := max (max (max T_hd T_BF) (max T_41 T_71)) (max (max T_d1 T_d2) T_N)
  set C_1' : ℝ := C_d1 + C_d2 + 16 * Real.exp (C_big + 600) * C_hd + 2
  refine ⟨C_1', T_1, by positivity, hThd.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun hRH {T δ} hT hδ_lb hδ_ub => ?_⟩
  have hThd_T : T_hd ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hThd.trans hThd_T
  have hTBF : T_BF ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hT41 : T_41 ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have hT71 : T_71 ≤ T := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
  have hTd1 : T_d1 ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hT
  have hTd2 : T_d2 ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hT
  have hTN_T : T_N ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, _, _, _, hx2, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hδ_pos, _, _, _, hZ1, hLδ_le, _⟩ := large_lambda_Z_and_err_le hT200 hδ_lb hδ_ub ⟨le_rfl, by linarith⟩
  have hδ_1 : 1 / L_T T ≤ δ :=
    (div_le_div_of_nonneg_right (one_le_pow₀ (by linarith only [hL2_huge])) hLT_pos.le).trans hδ_lb
  have hδ_rpow_ge1 : 1 ≤ δ ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
    exact Real.rpow_le_one hδ_pos.le (by linarith) (by norm_num)
  have hN_pos : 0 < Zeta23.Ncount T (2 * T) := by
    have hlb := hTN hTN_T
    have hlog_pos : 0 < Real.log T := hLT_pos
    have h0 : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) := lt_of_lt_of_le (by positivity) hlb
    exact_mod_cast h0
  have hMV : 60 * L_2 T ≤ C_BF * L_T T := by
    have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
    have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 31)
    nlinarith only [hCBF, hL2_huge, h2, hL2_31]
  have hlc := M_neg_half_hor_div_Ncount_le_min_add_tail hRH hδ_pos hMV hN_pos
    (fun ρ hρ => by
      have hρ' := (Set.Finite.mem_toFinset (Zeta23.zerosIn_finite T (2 * T))).mp hρ
      exact hBF hRH hTBF hδ_1 hδ_ub ⟨hρ'.2.1.le, hρ'.2.2⟩)
  have htail_split : ∫ V in (60 * L_2 T)..(C_BF * L_T T), Real.exp V * P_disc T {t | V < W_delta δ t} ≤
      2 * δ ^ (-(1 / 4 : ℝ)) := by
    have hf_anti : Antitone (fun V : ℝ => P_disc T {t | V < W_delta δ t}) := fun V₁ V₂ hV =>
      P_disc_mono T fun t ht => lt_of_le_of_lt hV ht
    have hf_nn : ∀ V : ℝ, 0 ≤ P_disc T {t | V < W_delta δ t} := fun V => P_disc_nonneg T _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exp_mul_antitone hf_anti hf_nn (60 * L_2 T) (V0 (10 ^ 7) T))
      (intervalIntegrable_exp_mul_antitone hf_anti hf_nn (V0 (10 ^ 7) T) (C_BF * L_T T))]
    have h1 := h41 hRH hT41 hδ_1 hδ_ub
    have h2 := h71 hRH hT71 hδ_1 hδ_ub le_rfl
    exact (add_le_add h1 (h2.trans hδ_rpow_ge1)).trans_eq (by ring)
  set q := ⌊100 * L_2 T⌋₊
  set N := ⌊240 * L_2 T⌋₊
  set P₁ := primeSet (x_big T)
  set P₂ := primeIoc 100 (Real.sqrt (x_big T))
  set B₁ := ⌊x_big T⌋₊
  have hB1 : 1 ≤ B₁ := Nat.le_floor (by push_cast; linarith only [hx2])
  have hB1_2 : 2 ≤ B₁ := Nat.le_floor (by push_cast; exact hx2)
  have hq_pos : 1 ≤ q := Nat.le_floor (by push_cast; linarith only [hL2_huge])
  set Q_gt : ℝ → ℂ := fun t => ∑ p ∈ P₂, c_primeSq (x_big T) δ p *
    ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  set F1 : ℝ → ℝ := fun t => ‖P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * q)
  set F2 : ℝ → ℝ := fun t => ‖Q_gt t‖ ^ (2 * q)
  set F3 : ℝ → ℝ := fun t => ‖truncExp N ((1 / 2 : ℂ) * P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
    truncExp N ((1 / 2 : ℂ) * Q_gt t)‖ ^ 2
  have hE_split : E_disc T (fun t => Real.exp (min (W_delta δ t) (60 * L_2 T))) ≤
      (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_disc T F1 +
      (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_disc T F2 +
      (16 * Real.exp (C_big + 600)) * E_disc T F3 := by
    unfold E_disc
    rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div, ← add_div,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ρ hρ => ?_) (Nat.cast_nonneg _)
    have hρ' := (Set.Finite.mem_toFinset (Zeta23.zerosIn_finite T (2 * T))).mp hρ
    have hht : ρ.im ∈ Set.Icc T (2 * T) := ⟨hρ'.2.1.le, hρ'.2.2⟩
    have hpt := exp_min_W_delta_pointwise_le hRH hT200 hδ_lb hδ_ub hht (hWbig hRH hT200 hδ_lb hδ_ub hht) q
    have hmul := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg (Zeta23.zeroMult ρ))
    linarith
  have hB2q_len : ((B₁ ^ (2 * q) : ℕ) : ℝ) * (Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ T := by
    have hdiv := xbig_pow_2q_le_div_L4 hT200
    have hLT4 : 4 ≤ L_T T := by
      have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
      have h2 : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 31)
      linarith only [hL2_huge, h2, hL2_31]
    have hX1 : 1 ≤ B₁ ^ (2 * q) := one_le_pow₀ hB1
    have hX_pos : (0 : ℝ) < ((B₁ ^ (2 * q) : ℕ) : ℝ) := by exact_mod_cast hX1
    have hX_le_T : ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ T := hdiv.trans (div_le_self hT_pos.le (one_le_pow₀ (by linarith)))
    have hlogXT : Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T) ≤ 2 * L_T T := by
      rw [Real.log_mul hX_pos.ne' hT_pos.ne']
      have := Real.log_le_log hX_pos hX_le_T; unfold L_T at *; linarith
    have hX1R : (1 : ℝ) ≤ ((B₁ ^ (2 * q) : ℕ) : ℝ) := by exact_mod_cast hX1
    have hT1 : (1 : ℝ) ≤ T := by
      have hexp := Real.add_one_le_exp (Real.exp (Real.exp 200))
      have hpos := Real.exp_pos (Real.exp 200)
      linarith only [hT200, hexp, hpos]
    have hlogXT_nn : 0 ≤ Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T) :=
      Real.log_nonneg (by nlinarith only [hX1R, hT1])
    have hsq : (Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ 4 * (L_T T) ^ 2 := by
      have hp2 := pow_le_pow_left₀ hlogXT_nn hlogXT 2
      linarith only [hp2]
    calc ((B₁ ^ (2 * q) : ℕ) : ℝ) * (Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2
        ≤ (T / (L_T T) ^ 4) * (4 * (L_T T) ^ 2) := mul_le_mul hdiv hsq (sq_nonneg _) (by positivity)
      _ = T * (4 / (L_T T) ^ 2) := by field_simp [hLT_pos.ne']
      _ ≤ T * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith only [hLT4])) hT_pos.le
      _ = T := mul_one T
  have hBq_len : ((B₁ ^ q : ℕ) : ℝ) * (Real.log (((B₁ ^ q : ℕ) : ℝ) * T)) ^ 2 ≤ T := by
    have hle : B₁ ^ q ≤ B₁ ^ (2 * q) := Nat.pow_le_pow_right hB1 (by omega)
    have hleR : ((B₁ ^ q : ℕ) : ℝ) ≤ ((B₁ ^ (2 * q) : ℕ) : ℝ) := by exact_mod_cast hle
    have hX1 : (1 : ℝ) ≤ ((B₁ ^ q : ℕ) : ℝ) := by exact_mod_cast one_le_pow₀ hB1
    have hT1 : (1 : ℝ) ≤ T := by
      have hexp := Real.add_one_le_exp (Real.exp (Real.exp 200))
      have hpos := Real.exp_pos (Real.exp 200)
      linarith only [hT200, hexp, hpos]
    have hlog_le : Real.log (((B₁ ^ q : ℕ) : ℝ) * T) ≤ Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hleR hT_pos.le)
    have hlog_nn : 0 ≤ Real.log (((B₁ ^ q : ℕ) : ℝ) * T) := Real.log_nonneg (by nlinarith only [hX1, hT1])
    exact (mul_le_mul hleR (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _) (Nat.cast_nonneg _)).trans hB2q_len
  have hP_bd : (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_disc T F1 ≤ C_d1 := by
    have h1 := hdisc1 hRH (primeSet_prime _) hB1 (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      (c_prime (x_big T) δ) hTd1 (hB1_2.trans (Nat.le_self_pow (by omega) B₁)) hBq_len
    have hvar : ∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) ≤ 2 * L_2 T := by
      have hv := variance_x_big_le hT200 hδ_lb hδ_ub; linarith only [hv, hLδ_le, hL2_huge]
    have hrat := large_lambda_tail_ratio_le_one hT200 (Finset.sum_nonneg fun _ _ => by positivity) hvar
    calc (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_disc T F1
        ≤ (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) *
            (C_d1 * ((Nat.factorial q : ℝ) * (∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ^ q)) :=
          mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact h1) (by positivity)
      _ = C_d1 * ((Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) *
            ((Nat.factorial q : ℝ) * (∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ^ q)) := by ring
      _ ≤ C_d1 * 1 := mul_le_mul_of_nonneg_left hrat hCd1.le
      _ = C_d1 := mul_one _
  have hQ_bd : (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_disc T F2 ≤ C_d2 := by
    have hP₂B : ∀ p ∈ P₂, p ≤ B₁ := fun p hp => by
      have hpsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
        le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
      exact Nat.le_floor (hpsq.trans (by rw [Real.sqrt_le_left (by linarith)]; nlinarith))
    have h1 := hdisc2 hRH (primeIoc_prime _ _) hB1 hP₂B (c_primeSq (x_big T) δ)
      hTd2 (hB1_2.trans (Nat.le_self_pow (by omega) B₁)) hB2q_len
    have hvar : ∑ p ∈ P₂, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 2 * L_2 T := by
      have hv := variance_Q_sq_gt_le (M := 100) (by norm_num) hx2 hδ_pos hZ1
      norm_num at hv; linarith only [hv, hL2_huge]
    have hrat := large_lambda_tail_ratio_le_one hT200 (Finset.sum_nonneg fun _ _ => by positivity) hvar
    calc (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * E_disc T F2
        ≤ (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) *
            (C_d2 * ((Nat.factorial q : ℝ) * (∑ p ∈ P₂, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)) :=
          mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact h1) (by positivity)
      _ = C_d2 * ((Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) *
            ((Nat.factorial q : ℝ) * (∑ p ∈ P₂, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)) := by ring
      _ ≤ C_d2 * 1 := mul_le_mul_of_nonneg_left hrat hCd2.le
      _ = C_d2 := mul_one _
  have hH_bd : E_disc T F3 ≤ C_hd * δ ^ (-(1 / 4 : ℝ)) := hhd hRH hThd_T hδ_lb hδ_ub
  have hPQ_rpow : C_d1 + C_d2 ≤ (C_d1 + C_d2) * δ ^ (-(1 / 4 : ℝ)) := by nlinarith only [hδ_rpow_ge1, hCd1, hCd2]
  have hH_mul : (16 * Real.exp (C_big + 600)) * E_disc T F3 ≤ (16 * Real.exp (C_big + 600) * C_hd) * δ ^ (-(1 / 4 : ℝ)) := by
    have hhm := mul_le_mul_of_nonneg_left hH_bd (by positivity : 0 ≤ 16 * Real.exp (C_big + 600))
    linarith only [hhm]
  dsimp only [C_1']
  linarith only [hlc, htail_split, hE_split, hP_bd, hQ_bd, hPQ_rpow, hH_mul]

/-- **Pillar A1 (Discrete RH Large-`Λ` Theorem 1 — Sum Form):**
Under `RiemannHypothesis`, `∃ C_1 T_1 > 0` such that for ALL `T ≥ T_1` and
`(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`: `M_neg_half_hor T δ ≤ C_1 * T * L_T T * δ ^ (-(1/4 : ℝ))`. -/
theorem large_lambda_thm1_disc :
    ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T →
        (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
        M_neg_half_hor T δ ≤ C_1 * T * L_T T * δ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_1', T_avg, hC1', hTavg, havg⟩ := large_lambda_thm1_disc_avg
  obtain ⟨T_Nlo, _, hNlo⟩ := Ncount_lower_bound_of_RvM
  obtain ⟨T_Nhi, _, hNhi⟩ := Ncount_upper_bound_of_RvM
  set T_1 : ℝ := max T_avg (max T_Nlo T_Nhi)
  refine ⟨C_1', T_1, hC1', hTavg.trans (le_max_left _ _), fun hRH {T δ} hT hδ_lb hδ_ub => ?_⟩
  have hTa : T_avg ≤ T := (le_max_left _ _).trans hT
  have hTlo : T_Nlo ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hThi : T_Nhi ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  obtain ⟨hT_pos, hLT_pos, _, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 (hTavg.trans hTa)
  have hlog_pos : 0 < Real.log T := hLT_pos
  have hN_pos : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) := lt_of_lt_of_le (by positivity) (hNlo hTlo)
  have hN_ub : (Zeta23.Ncount T (2 * T) : ℝ) ≤ T * L_T T := hNhi hThi
  have h1 := (div_le_iff₀ hN_pos).mp (havg hRH hTa hδ_lb hδ_ub)
  have hδ_pos : 0 < δ := (large_lambda_Z_and_err_le (hTavg.trans hTa) hδ_lb hδ_ub ⟨le_rfl, by linarith⟩).1
  calc M_neg_half_hor T δ
      ≤ C_1' * δ ^ (-(1 / 4 : ℝ)) * (Zeta23.Ncount T (2 * T) : ℝ) := h1
    _ ≤ C_1' * δ ^ (-(1 / 4 : ℝ)) * (T * L_T T) := mul_le_mul_of_nonneg_left hN_ub (by positivity)
    _ = C_1' * T * L_T T * δ ^ (-(1 / 4 : ℝ)) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Pillar A1 `large_lambda_thm1_cont` yields a positive constant `C_1 > 0`. -/
example : ∃ C_1 : ℝ, 0 < C_1 := by
  obtain ⟨C_1, _, hC, _⟩ := large_lambda_thm1_cont
  exact ⟨C_1, hC⟩

end MicroWindow.LargeLambda
