/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.Main
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart4
import Mathlib.Tactic

/-!
# companion Large-Λ — Single-Scale Cutoff `x_big`, RvM Upper Bound & Variance Estimates
100% pure-Mathlib (`Bucket B = 0`) foundation for Pillar A (`(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`):
`x_big`, `Z_lam_le_two_exp_neg`, `Ncount_upper_bound_of_RvM`, `W_delta_le_x_big`,
`variance_x_big_le`, `variance_x_big_tail_ge`, prime-square tail & `∑ p^{-3/2} ≤ 10`.
-/
set_option autoImplicit false
open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC HardGapBarrier1
open HardGapBarrier1.HadamardBFH HardGapBarrier1.ShellLowerBound
namespace MicroWindow.LargeLambda
noncomputable section

/-! ## 1. Single-Scale Cutoff `x_big` & Elementary `Z_lam` / RvM Bounds -/

/-- Single large-`Λ` prime cutoff `x_big(T) = T^{(L_2 T)^{-12}}`. -/
def x_big (T : ℝ) : ℝ :=
  T ^ ((L_2 T) ^ (-(12 : ℝ)))

/-- Exponential decay of `Z_lam`: for `lam ≥ 1`, `Z_lam lam ≤ 2 * exp (-lam)`. -/
lemma Z_lam_le_two_exp_neg {lam : ℝ} (hlam : 1 ≤ lam) :
    Z_lam lam ≤ 2 * Real.exp (-lam) := by
  set q : ℝ := Real.exp (-lam)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_le : q ≤ 1 / 2 := by
    dsimp only [q]
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      _ ≤ Real.exp lam := Real.exp_le_exp.mpr hlam
  have h1mq : 1 / 2 ≤ 1 - q := by linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  unfold Z_lam
  have hlog : Real.log (1 / (1 - q)) ≤ 1 / (1 - q) - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr h1mq_pos)
  have hsub : 1 / (1 - q) - 1 = q / (1 - q) := by
    field_simp [h1mq_pos.ne']; ring
  have hdiv : q / (1 - q) ≤ 2 * q := by
    rw [div_le_iff₀ h1mq_pos]; nlinarith
  linarith

/-- Effective Riemann–von Mangoldt upper bound: `Ncount T (2 * T) ≤ T * L_T T` for `T ≥ T_N`. -/
theorem Ncount_upper_bound_of_RvM :
    ∃ T_N : ℝ, 100 ≤ T_N ∧
      ∀ {T : ℝ}, T_N ≤ T → (Zeta23.Ncount T (2 * T) : ℝ) ≤ T * L_T T := by
  obtain ⟨C2, T2, hRvM⟩ := (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts).main
  set T_N : ℝ := max (max 100 T2) (Real.exp (100 * (|C2| + 1)))
  refine ⟨T_N, le_trans (le_max_left _ _) (le_max_left _ _), fun {T} hT => ?_⟩
  have hT100 : 100 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T2 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTexp : Real.exp (100 * (|C2| + 1)) ≤ T := le_trans (le_max_right _ _) hT
  have hlogT_big : 100 * (|C2| + 1) ≤ Real.log T := by
    rw [← Real.log_exp (100 * (|C2| + 1))]; exact Real.log_le_log (Real.exp_pos _) hTexp
  have hlogT_pos : 0 < Real.log T := by linarith [abs_nonneg C2]
  have hrvm := (abs_le.mp (hRvM T hT2)).2
  rw [Zeta23.zetaZeroConfig_N] at hrvm
  have hell_le : Zeta23.ell1 T ≤ Real.log T := by
    unfold Zeta23.ell1 Zeta23.l
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h2pi : 2 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hlog2pi : Real.log 2 ≤ Real.log (2 * Real.pi) := Real.log_le_log (by norm_num) h2pi
    rw [Real.log_div (by linarith) (by positivity)]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hmain : T / (2 * Real.pi) * Zeta23.ell1 T ≤ T * Real.log T / 2 := by
    have hpi : 2 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hdiv : 1 / (2 * Real.pi) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpi
    have h1 : T / (2 * Real.pi) * Zeta23.ell1 T ≤ T / (2 * Real.pi) * Real.log T :=
      mul_le_mul_of_nonneg_left hell_le (by positivity)
    have h2 : T / (2 * Real.pi) * Real.log T = (1 / (2 * Real.pi)) * (T * Real.log T) := by ring
    have h3 : T * Real.log T / 2 = (1 / 2) * (T * Real.log T) := by ring
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T) hlogT_pos.le]
  have herr : C2 * Real.log T ≤ T * Real.log T / 2 := by
    have hC2_le : C2 ≤ |C2| := le_abs_self C2
    have hT_big : 2 * |C2| ≤ T := by
      have h1 : 2 * |C2| ≤ Real.log T := by linarith [abs_nonneg C2]
      have h2 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      linarith
    nlinarith
  unfold L_T; linarith

/-! ## 2. Tower Inequalities & Pointwise `W_delta` Bound at `x_big T` -/

/-- Helper: iterated-log bounds for `T ≥ exp (exp (exp 200))`. -/
lemma large_lambda_tower_L3 {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    0 < T ∧ 0 < L_T T ∧ 0 < L_2 T ∧ 200 ≤ L_3 T ∧
      (10 ^ 26 : ℝ) ≤ L_2 T ∧ (L_3 T) ^ 6 ≤ L_2 T ∧ (L_2 T) ^ 31 ≤ L_T T ∧
      Real.log (x_big T) = L_T T / (L_2 T) ^ 12 ∧
      (L_2 T) ^ 19 ≤ Real.log (x_big T) ∧ Real.exp 6 ≤ x_big T ∧ 2 ≤ x_big T ∧ x_big T ≤ T := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hLT_ge : Real.exp (Real.exp 200) ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp (Real.exp 200))]
    exact Real.log_le_log (Real.exp_pos _) hT
  have hL2_ge : Real.exp 200 ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp (Real.exp 200)]
    exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hL3_ge : 200 ≤ L_3 T := by
    unfold L_3 L_2 at *; rw [← Real.log_exp 200]
    exact Real.log_le_log (Real.exp_pos _) hL2_ge
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos _) hL2_ge
  obtain ⟨hL2_huge, hL3_6, hL2_31, _⟩ := tower_bounds_of_L3 hT_pos hLT_pos hL2_pos hL3_ge
  have hlogx : Real.log (x_big T) = L_T T / (L_2 T) ^ 12 := by
    unfold x_big L_T
    rw [Real.log_rpow hT_pos, show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hL2_pos.le, Real.rpow_natCast, ← div_eq_inv_mul]
  have hlogx_lb : (L_2 T) ^ 19 ≤ Real.log (x_big T) := by
    rw [hlogx, le_div_iff₀ (pow_pos hL2_pos 12)]
    linarith only [hL2_31, show (L_2 T) ^ 19 * (L_2 T) ^ 12 = (L_2 T) ^ 31 by ring]
  have hlogx_ge6 : 6 ≤ Real.log (x_big T) := by
    have h1 : (6 : ℝ) ≤ (L_2 T) ^ 19 := by
      have h2 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
      have h3 : L_2 T ≤ (L_2 T) ^ 19 := by simpa using pow_le_pow_right₀ h2 (by norm_num : 1 ≤ 19)
      linarith only [hL2_huge, h3]
    linarith only [h1, hlogx_lb]
  have hx_pos : 0 < x_big T := Real.rpow_pos_of_pos hT_pos _
  have hxe6 : Real.exp 6 ≤ x_big T := by
    rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hlogx_ge6
  have hx2 : 2 ≤ x_big T := by
    have h2e6 : (2 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
    linarith only [h2e6, hxe6]
  have hxT : x_big T ≤ T := by
    have h1 : Real.log (x_big T) ≤ Real.log T := by
      rw [hlogx]
      have h12 : (1 : ℝ) ≤ (L_2 T) ^ 12 := one_le_pow₀ (by linarith only [hL2_huge])
      exact div_le_self hLT_pos.le h12
    have h2 : Real.exp (Real.log (x_big T)) ≤ Real.exp (Real.log T) := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log hx_pos, Real.exp_log hT_pos] at h2
  exact ⟨hT_pos, hLT_pos, hL2_pos, hL3_ge, hL2_huge, hL3_6, hL2_31, hlogx, hlogx_lb, hxe6, hx2, hxT⟩

/-- In the large-`Λ` regime `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`, `δ * log (x_big T) ≥ L_2 T`,
`Z_lam (δ * log (x_big T)) ≤ 2 / L_T T ≤ 1`, `L_delta δ ≤ L_2 T`, and the Carneiro–Chandee
zero-error is `≤ 1` on `[T, 2T]`. -/
lemma large_lambda_Z_and_err_le {T δ t : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2) (ht : t ∈ Set.Icc T (2 * T)) :
    0 < δ ∧ 1 / t ≤ δ ∧ L_2 T ≤ δ * Real.log (x_big T) ∧
      Z_lam (δ * Real.log (x_big T)) ≤ 2 / L_T T ∧
      Z_lam (δ * Real.log (x_big T)) ≤ 1 ∧
      L_delta δ ≤ L_2 T ∧
      (Real.log (t / (2 * Real.pi)) / Real.log (x_big T) + 6) * Z_lam (δ * Real.log (x_big T)) ≤ 1 := by
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, hlogx, hlogx_lb, _, hx2, _⟩ :=
    large_lambda_tower_L3 hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos (pow_pos hL2_pos 13) hLT_pos) hδ_lb
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht.1
  have hδ_1t : 1 / t ≤ δ := by
    have hLT_le_T : L_T T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
    have h1 : 1 / T ≤ 1 / L_T T := one_div_le_one_div_of_le hLT_pos hLT_le_T
    have h2 : 1 / L_T T ≤ (L_2 T) ^ 13 / L_T T :=
      div_le_div_of_nonneg_right (one_le_pow₀ (by linarith only [hL2_huge])) hLT_pos.le
    exact (one_div_le_one_div_of_le hT_pos ht.1).trans (h1.trans (h2.trans hδ_lb))
  have hlam_ge : L_2 T ≤ δ * Real.log (x_big T) := by
    rw [hlogx]
    have h1 := mul_le_mul_of_nonneg_right hδ_lb (div_nonneg hLT_pos.le (pow_nonneg hL2_pos.le 12))
    have h2 : (L_2 T) ^ 13 / L_T T * (L_T T / (L_2 T) ^ 12) = L_2 T := by
      field_simp [hLT_pos.ne', (pow_pos hL2_pos 12).ne']
    linarith only [h1, h2]
  have hZ_exp : Z_lam (δ * Real.log (x_big T)) ≤ 2 / L_T T := by
    have h1 := Z_lam_le_two_exp_neg (by linarith only [hL2_huge, hlam_ge] : 1 ≤ δ * Real.log (x_big T))
    have h2 : Real.exp (-(δ * Real.log (x_big T))) ≤ Real.exp (-L_2 T) :=
      Real.exp_le_exp.mpr (by linarith only [hlam_ge])
    have h3 : Real.exp (-L_2 T) = 1 / L_T T := by
      rw [Real.exp_neg, one_div]; unfold L_2 L_T
      rw [Real.exp_log (show 0 < Real.log T from hLT_pos)]
    have h4 : 2 * Real.exp (-L_2 T) = 2 / L_T T := by rw [h3]; ring
    linarith only [h1, h2, h4]
  have hZ_le1 : Z_lam (δ * Real.log (x_big T)) ≤ 1 := by
    have hLT_ge2 : 2 ≤ L_T T := by
      have : (2 : ℝ) ≤ (L_2 T) ^ 31 := by
        have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
        have h2 : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 31)
        linarith only [hL2_huge, h2]
      linarith only [this, hL2_31]
    have : 2 / L_T T ≤ 1 := (div_le_one hLT_pos).mpr hLT_ge2
    linarith only [hZ_exp, this]
  have hLδ_le : L_delta δ ≤ L_2 T := by
    unfold L_delta L_2
    have h1δ_le : 1 / δ ≤ L_T T := by
      rw [div_le_iff₀ hδ_pos]
      have h1 : (1 : ℝ) ≤ (L_2 T) ^ 13 := one_le_pow₀ (by linarith only [hL2_huge])
      have h2 := mul_le_mul_of_nonneg_right hδ_lb hLT_pos.le
      rw [div_mul_cancel₀ _ hLT_pos.ne'] at h2
      linarith only [h1, h2]
    exact Real.log_le_log (one_div_pos.mpr hδ_pos) h1δ_le
  have herr_le : (Real.log (t / (2 * Real.pi)) / Real.log (x_big T) + 6) * Z_lam (δ * Real.log (x_big T)) ≤ 1 := by
    have hlogx_pos : 0 < Real.log (x_big T) := Real.log_pos (by linarith only [hx2])
    have hlogt_le : Real.log (t / (2 * Real.pi)) ≤ L_T T := by
      unfold L_T
      refine Real.log_le_log (div_pos ht_pos (by positivity)) ?_
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith [ht.2, hT_pos]
    have hratio : Real.log (t / (2 * Real.pi)) / Real.log (x_big T) ≤ (L_2 T) ^ 12 := by
      rw [hlogx, div_div_eq_mul_div, div_le_iff₀ hLT_pos]
      nlinarith [hlogt_le, pow_pos hL2_pos 12]
    have hZ_nn : 0 ≤ Z_lam (δ * Real.log (x_big T)) := Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)
    have hfac : Real.log (t / (2 * Real.pi)) / Real.log (x_big T) + 6 ≤ 2 * (L_2 T) ^ 12 := by
      have : (6 : ℝ) ≤ (L_2 T) ^ 12 := by
        have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
        have h2 : L_2 T ≤ (L_2 T) ^ 12 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 12)
        linarith only [hL2_huge, h2]
      linarith only [hratio, this]
    have hprod : 2 * (L_2 T) ^ 12 * (2 / L_T T) ≤ 1 := by
      rw [show 2 * (L_2 T) ^ 12 * (2 / L_T T) = 4 * (L_2 T) ^ 12 / L_T T by ring, div_le_one hLT_pos]
      have h19 : (4 : ℝ) ≤ (L_2 T) ^ 19 := by
        have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
        have h2 : L_2 T ≤ (L_2 T) ^ 19 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 19)
        linarith only [hL2_huge, h2]
      have hmul : 4 * (L_2 T) ^ 12 ≤ (L_2 T) ^ 19 * (L_2 T) ^ 12 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hL2_pos.le 12)
      linarith only [hmul, hL2_31, show (L_2 T) ^ 19 * (L_2 T) ^ 12 = (L_2 T) ^ 31 by ring]
    calc (Real.log (t / (2 * Real.pi)) / Real.log (x_big T) + 6) * Z_lam (δ * Real.log (x_big T))
        ≤ (2 * (L_2 T) ^ 12) * (2 / L_T T) := mul_le_mul hfac hZ_exp hZ_nn (by positivity)
      _ ≤ 1 := hprod
  exact ⟨hδ_pos, hδ_1t, hlam_ge, hZ_exp, hZ_le1, hLδ_le, herr_le⟩

/-- **Pointwise RH Bound at `x_big T`:**
Uniformly for `T ≥ exp(exp(exp 200))`, `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`, and `t ∈ [T, 2T]`:
`W_delta δ t ≤ (P_x (x_big T) δ (1/2 + it) + Q_sq_x (x_big T) δ (1/2 + it)).re + C_big`. -/
theorem W_delta_le_x_big :
    ∃ C_big : ℝ, 1 ≤ C_big ∧
      (RiemannHypothesis → ∀ {T δ t : ℝ},
        Real.exp (Real.exp (Real.exp 200)) ≤ T →
        (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 → t ∈ Set.Icc T (2 * T) →
        W_delta δ t ≤
          (P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
            Q_sq_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re + C_big) := by
  obtain ⟨C_U, hCU, hU⟩ := W_delta_le_prime_sq_uniform
  refine ⟨C_U + 1, by linarith, fun hRH {T δ t} hT hδ_lb hδ_ub ht => ?_⟩
  obtain ⟨hT_pos, _, _, _, _, _, _, _, _, _, hx2, hxT⟩ := large_lambda_tower_L3 hT
  obtain ⟨_, hδ_1t, _, _, _, _, herr_le⟩ := large_lambda_Z_and_err_le hT hδ_lb hδ_ub ht
  have ht12 : 12 ≤ t := by
    have h1 : (12 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
    have h2 : Real.exp 200 ≤ Real.exp (Real.exp (Real.exp 200)) := by
      linarith [Real.add_one_le_exp (Real.exp 200), Real.add_one_le_exp (Real.exp (Real.exp 200))]
    linarith [ht.1]
  have hbase := hU hRH ht12 hx2 (hxT.trans ht.1) hδ_1t (by linarith)
  linarith

/-! ## 3. Coefficient, Prime-Square Tail, and Upper/Lower Variance Bounds -/

/-- Uniform prime coefficient bound `‖c_prime x δ p‖ ≤ 12` whenever `Z_lam (δ * log x) ≤ 1`. -/
lemma norm_c_prime_le_twelve {x δ : ℝ} {p : ℕ} (hp : Nat.Prime p) (hpx : (p : ℝ) ≤ x)
    (hδ : 0 < δ) (hZ1 : Z_lam (δ * Real.log x) ≤ 1) :
    ‖c_prime x δ p‖ ≤ 12 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hx_gt1 : 1 < x := lt_of_lt_of_le (by exact_mod_cast hp.one_lt) hpx
  have hLx : 0 < Real.log x := Real.log_pos hx_gt1
  have hu1 : Real.log (p : ℝ) / Real.log x ≤ 1 := (div_le_one hLx).mpr (Real.log_le_log hp_pos hpx)
  have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x := div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) hLx.le
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ hLx)
  have hb := (abs_b_delta_prime_add_one_le hp hpx hδ).2
  have hprod : (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Real.log (p : ℝ) / Real.log x - 1 / 2)]
  have hb12 : |b_delta p x δ| ≤ 12 := by nlinarith
  have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_le) (by linarith)
  unfold c_prime
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
  calc |b_delta p x δ| * (p : ℝ) ^ (-δ) ≤ |b_delta p x δ| * 1 := mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
    _ = |b_delta p x δ| := mul_one _
    _ ≤ 12 := hb12

/-- Uniform prime-square coefficient bound `‖c_primeSq x δ p‖ ≤ 6` whenever `Z_lam (δ * log x) ≤ 1`. -/
lemma norm_c_primeSq_le_six {x δ : ℝ} {p : ℕ} (hp : Nat.Prime p) (hpx : (p : ℝ) ≤ Real.sqrt x)
    (hx : 2 ≤ x) (hδ : 0 < δ) (hZ1 : Z_lam (δ * Real.log x) ≤ 1) :
    ‖c_primeSq x δ p‖ ≤ 6 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2_le : (p : ℝ) ^ 2 ≤ x := by
    have h := (Real.le_sqrt hp_pos.le (by linarith)).mp hpx
    exact h
  have hLx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hu0 : 0 < 2 * Real.log (p : ℝ) / Real.log x := by positivity
  have hu1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
    rw [div_le_one hLx]
    have h1 := Real.log_le_log (pow_pos hp_pos 2) hp2_le
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  have hw := w_lambda_le_uniform (mul_pos hδ hLx) hu0 hu1
  have hw_nn : 0 ≤ w_lambda (δ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) := by
    rw [← g_lambda_mul_exp_neg]
    exact mul_nonneg (g_lambda_bounds (mul_pos hδ hLx) hu0 hu1).1 (Real.exp_pos _).le
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ hLx)
  have hprod : (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
  have hw12 : w_lambda (δ * Real.log x) (2 * Real.log (p : ℝ) / Real.log x) ≤ 12 := by nlinarith
  unfold c_primeSq
  rw [b_delta_prime_sq_mul_rpow hp hp2_le, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hw_nn]
  linarith

/-- Sharp upper variance bound at `x_big T`: `∑_{p ≤ x_big T} ‖c_prime (x_big T) δ p‖^2 / p ≤ L_delta δ + 5850`. -/
theorem variance_x_big_le {T δ : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2) :
    ∑ p ∈ primeSet (x_big T), ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) ≤ L_delta δ + 5850 := by
  obtain ⟨hT_pos, _, _, _, _, _, _, _, _, hxe6, _, _⟩ := large_lambda_tower_L3 hT
  have ht_self : T ∈ Set.Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  obtain ⟨hδ_pos, _, hlam_ge, _, hZ1, _, _⟩ := large_lambda_Z_and_err_le hT hδ_lb hδ_ub ht_self
  have hbase := bfh_lemma23_general_variance hxe6 le_rfl hδ_pos hδ_ub
  have hmin : Real.log (min (Real.log (x_big T)) (1 / δ)) ≤ L_delta δ := by
    unfold L_delta
    have hlogx_pos : 0 < Real.log (x_big T) := by
      have : (6 : ℝ) ≤ Real.log (x_big T) := by
        rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hxe6
      linarith
    exact Real.log_le_log (lt_min hlogx_pos (one_div_pos.mpr hδ_pos)) (min_le_right _ _)
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (x_big T)) := by
    have : 0 < Real.log (x_big T) := by
      have h6 : (6 : ℝ) ≤ Real.log (x_big T) := by rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hxe6
      linarith
    exact Z_lam_nonneg (mul_pos hδ_pos this)
  have hsq : (10 + 2 * Z_lam (δ * Real.log (x_big T))) ^ 2 ≤ 12 ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith [hbase, hmin, hsq]

/-- Prime-square tail variance bound: for `1 ≤ M`, `2 ≤ x`, `δ > 0`, `Z_lam (δ * log x) ≤ 1`:
`∑_{M < p ≤ √x} ‖c_primeSq x δ p‖² / p² ≤ 36 / M`. -/
lemma variance_Q_sq_gt_le {M : ℕ} (hM : 1 ≤ M) {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ)
    (hZ1 : Z_lam (δ * Real.log x) ≤ 1) :
    ∑ p ∈ primeIoc (M : ℝ) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 36 / (M : ℝ) := by
  have hterm : ∀ p ∈ primeIoc (M : ℝ) (Real.sqrt x),
      ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 36 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := fun p hp => by
    have hpr := primeIoc_prime _ _ p hp
    have hpx : (p : ℝ) ≤ Real.sqrt x :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (Real.sqrt_nonneg _))
    have hc6 := norm_c_primeSq_le_six hpr hpx hx hδ hZ1
    have hsq : ‖c_primeSq x δ p‖ ^ 2 ≤ 36 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hc6 2; linarith
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
  have hsub : primeIoc (M : ℝ) (Real.sqrt x) ⊆ Finset.Ioc M ⌊Real.sqrt x⌋₊ := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    rwa [Nat.floor_natCast] at h1
  calc ∑ p ∈ primeIoc (M : ℝ) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / ((p : ℝ) ^ 2)
      ≤ ∑ p ∈ primeIoc (M : ℝ) (Real.sqrt x), 36 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hterm
    _ = 36 * ∑ p ∈ primeIoc (M : ℝ) (Real.sqrt x), (1 : ℝ) / ((p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ 36 * ∑ n ∈ Finset.Ioc M ⌊Real.sqrt x⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 36 * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le M ⌊Real.sqrt x⌋₊ hM) (by norm_num)
    _ = 36 / (M : ℝ) := by ring

/-- Deterministic bound for small prime-square sum `p ≤ M`: `‖∑_{p ≤ M} c_primeSq * (p²)^{-(1/2+it)}‖ ≤ 6 * M`. -/
lemma norm_Q_sq_small_le {M : ℕ} {x δ : ℝ} (hx : 2 ≤ x) (hδ : 0 < δ)
    (hZ1 : Z_lam (δ * Real.log x) ≤ 1) (t : ℝ) :
    ‖∑ p ∈ primeSet (min (M : ℝ) (Real.sqrt x)),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 6 * (M : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ primeSet (min (M : ℝ) (Real.sqrt x)),
      ‖c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 6 := fun p hp => by
    have hpr := primeSet_prime _ p hp
    have hp_le : (p : ℝ) ≤ min (M : ℝ) (Real.sqrt x) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (le_min (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
    have hc6 := norm_c_primeSq_le_six hpr (hp_le.trans (min_le_right _ _)) hx hδ hZ1
    have hpow_norm : ‖((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = 1 / (p : ℝ) := by
      have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hpr.pos
      rw [show ((p ^ 2 : ℕ) : ℂ) = (((p ^ 2 : ℕ) : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [Nat.cast_pow, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg _), one_div]
    rw [norm_mul, hpow_norm]
    have h1p : 1 / (p : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hpr.pos)).mpr (by exact_mod_cast hpr.one_le)
    calc ‖c_primeSq x δ p‖ * (1 / (p : ℝ)) ≤ 6 * 1 := mul_le_mul hc6 h1p (by positivity) (by norm_num)
      _ = 6 := mul_one _
  have hcard : (primeSet (min (M : ℝ) (Real.sqrt x))).card ≤ M := by
    have hsub : primeSet (min (M : ℝ) (Real.sqrt x)) ⊆ Finset.Icc 1 M := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_le : (p : ℝ) ≤ M :=
        (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le (le_min (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))).trans (min_le_left _ _)
      exact Finset.mem_Icc.mpr ⟨hpr.one_le, by exact_mod_cast hp_le⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  calc ∑ p ∈ primeSet (min (M : ℝ) (Real.sqrt x)),
          ‖c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ ∑ _p ∈ primeSet (min (M : ℝ) (Real.sqrt x)), (6 : ℝ) := Finset.sum_le_sum hterm
    _ = ((primeSet (min (M : ℝ) (Real.sqrt x))).card : ℝ) * 6 := by simp
    _ ≤ (M : ℝ) * 6 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    _ = 6 * (M : ℝ) := mul_comm _ _

/-- Deterministic bound for small prime sum `p ≤ M`: `‖∑_{p ≤ M} c_prime * p^{-(1/2+it)}‖ ≤ 12 * M`. -/
lemma norm_P_small_le {M : ℕ} {x δ : ℝ} (hδ : 0 < δ) (hZ1 : Z_lam (δ * Real.log x) ≤ 1)
    (t : ℝ) :
    ‖∑ p ∈ primeSet (min (M : ℝ) x),
        c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 12 * (M : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ primeSet (min (M : ℝ) x),
      ‖c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 12 := fun p hp => by
    have hpr := primeSet_prime _ p hp
    have hpx : (p : ℝ) ≤ x := by
      have h1 : (p : ℝ) ≤ (⌊min (M : ℝ) x⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hpos : 0 ≤ min (M : ℝ) x := by
        by_contra hlt; push Not at hlt
        have hf : ⌊min (M : ℝ) x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        omega
      exact (h1.trans (Nat.floor_le hpos)).trans (min_le_right _ _)
    have hc12 := norm_c_prime_le_twelve hpr hpx hδ hZ1
    have hpow_norm : ‖(p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = 1 / Real.sqrt (p : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, one_div]
    rw [norm_mul, hpow_norm]
    have h1p : 1 / Real.sqrt (p : ℝ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast hpr.pos)), Real.one_le_sqrt]
      exact_mod_cast hpr.one_le
    calc ‖c_prime x δ p‖ * (1 / Real.sqrt (p : ℝ)) ≤ 12 * 1 := mul_le_mul hc12 h1p (by positivity) (by norm_num)
      _ = 12 := mul_one _
  have hcard : (primeSet (min (M : ℝ) x)).card ≤ M := by
    have hsub : primeSet (min (M : ℝ) x) ⊆ Finset.Icc 1 M := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hpos : 0 ≤ min (M : ℝ) x := by
        by_contra hlt; push Not at hlt
        have hf : ⌊min (M : ℝ) x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        omega
      have hp_le : (p : ℝ) ≤ M :=
        ((by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 : (p : ℝ) ≤ ⌊min (M : ℝ) x⌋₊).trans
          (Nat.floor_le hpos)).trans (min_le_left _ _)
      exact Finset.mem_Icc.mpr ⟨hpr.one_le, by exact_mod_cast hp_le⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  calc ∑ p ∈ primeSet (min (M : ℝ) x),
          ‖c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ ∑ _p ∈ primeSet (min (M : ℝ) x), (12 : ℝ) := Finset.sum_le_sum hterm
    _ = ((primeSet (min (M : ℝ) x)).card : ℝ) * 12 := by simp
    _ ≤ (M : ℝ) * 12 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    _ = 12 * (M : ℝ) := mul_comm _ _

/-- Elementary `∑_{p ∈ S} p^{-3/2} ≤ 10` for any finite set of primes (for third-moment `M₃`). -/
lemma sum_inv_prime_rpow_three_halves_le {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ) ≤ 10 := by
  by_cases hemp : S = ∅
  · subst hemp; simp
  · set N := S.sup id
    have hsub : S ⊆ Finset.Icc 2 (N + 2) := fun p hp =>
      Finset.mem_Icc.mpr ⟨(hS p hp).two_le, (Finset.le_sup (f := id) hp).trans (Nat.le_add_right _ 2)⟩
    have hstep : ∀ n ∈ Finset.Icc 2 (N + 2), (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) ≤
        2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ) := fun n hn => by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hs1 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hnm1
      have hs2 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hdiff : 2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ) =
          2 / (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1))) := by
        have hsq : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) = 1 := by
          nlinarith [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hnm1.le]
        have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) := by positivity
        field_simp [hs1.ne', hs2.ne', hsum_pos.ne']
        nlinarith [hsq]
      rw [hdiff]
      have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hrpow]
      have hs_le : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hden : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) ≤
          2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have h1 : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          calc Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                mul_le_mul_of_nonneg_right hs_le hs2.le
            _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have h2 : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
        nlinarith [mul_nonneg hs1.le hs2.le, hs2]
      have hden_pos : 0 < Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) := by
        positivity
      rw [div_le_div_iff₀ (by positivity) hden_pos]; linarith
    have htel : ∀ k : ℕ, ∑ n ∈ Finset.Icc 2 (k + 2),
        (2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ)) = 2 - 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) := fun k => by
      induction k with
      | zero => simp; norm_num
      | succ k ih =>
        have hsplit : Finset.Icc 2 (k + 1 + 2) = insert (k + 3) (Finset.Icc 2 (k + 2)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]; push_cast
        rw [show (k : ℝ) + 3 - 1 = (k : ℝ) + 2 by ring, show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring]; ring
    calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ (3 / 2 : ℝ)
        ≤ ∑ n ∈ Finset.Icc 2 (N + 2), (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ n ∈ Finset.Icc 2 (N + 2), (2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ)) := Finset.sum_le_sum hstep
      _ = 2 - 2 / Real.sqrt ((N + 2 : ℕ) : ℝ) := htel N
      _ ≤ 10 := by linarith [show (0 : ℝ) ≤ 2 / Real.sqrt ((N + 2 : ℕ) : ℝ) by positivity]

/-- Lower variance bound on `primeIoc (10^8) (x_big T)` for large `L_delta δ ≥ 10^6`:
`(1 / 8) * L_delta δ ≤ ∑_{10^8 < p ≤ x_big T} ‖c_prime (x_big T) δ p‖² / p`. -/
theorem variance_x_big_tail_ge {T δ : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2)
    (hLδ_big : (10 ^ 6 : ℝ) ≤ L_delta δ) :
    (1 / 8 : ℝ) * L_delta δ ≤
      ∑ p ∈ primeIoc (10 ^ 8 : ℝ) (x_big T), ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) := by
  obtain ⟨hT_pos, _, hL2_pos, _, hL2_huge, _, _, hlogx, _, hxe6, _, _⟩ := large_lambda_tower_L3 hT
  have ht_self : T ∈ Set.Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  obtain ⟨hδ_pos, _, hlam_ge, _, hZ1, _, _⟩ := large_lambda_Z_and_err_le hT hδ_lb hδ_ub ht_self
  set X : ℝ := Real.exp (1 / (4 * δ))
  have h1δ_ge : Real.exp (10 ^ 6) ≤ 1 / δ := by
    unfold L_delta at hLδ_big
    rw [← Real.exp_log (one_div_pos.mpr hδ_pos)]
    exact Real.exp_le_exp.mpr hLδ_big
  have h14δ_ge : 100 ≤ 1 / (4 * δ) := by
    have h2 : (10 ^ 6 : ℝ) ≤ Real.exp (10 ^ 6) := by linarith [Real.add_one_le_exp (10 ^ 6 : ℝ)]
    have h3 : (10 ^ 6 : ℝ) ≤ 1 / δ := h2.trans h1δ_ge
    rw [show 1 / (4 * δ) = (1 / δ) / 4 by ring]; linarith
  have hX_ge4 : 4 ≤ X := by
    dsimp only [X]
    have h1 : (4 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr h14δ_ge)
  have hlogX : Real.log X = 1 / (4 * δ) := Real.log_exp _
  have hX_le_xbig : X ≤ x_big T := by
    have hlog_le : Real.log X ≤ Real.log (x_big T) := by
      rw [hlogX, div_le_iff₀ (by positivity : 0 < 4 * δ)]
      linarith only [hL2_huge, hlam_ge]
    have h2 : Real.exp (Real.log X) ≤ Real.exp (Real.log (x_big T)) := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (Real.exp_pos _), show Real.exp (Real.log (x_big T)) = x_big T from
      Real.exp_log (Real.rpow_pos_of_pos hT_pos _)] at h2
    exact h2
  have hsub : primeIoc (10 ^ 8 : ℝ) X ⊆ primeIoc (10 ^ 8 : ℝ) (x_big T) := fun p hp => by
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hIoc).1,
      (Finset.mem_Ioc.mp hIoc).2.trans (Nat.floor_mono hX_le_xbig)⟩, hpr⟩
  have hterm : ∀ p ∈ primeIoc (10 ^ 8 : ℝ) X,
      (1 / 4 : ℝ) * (1 / (p : ℝ)) ≤ ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) := fun p hp => by
    have hpr := primeIoc_prime _ _ p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hpX : (p : ℝ) ≤ X :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith))
    have hpx : (p : ℝ) ≤ x_big T := hpX.trans hX_le_xbig
    have hlp_le : Real.log (p : ℝ) ≤ 1 / (4 * δ) := by
      rw [← hlogX]; exact Real.log_le_log hp_pos hpX
    have hlogx_pos : 0 < Real.log (x_big T) := by
      have h6 : (6 : ℝ) ≤ Real.log (x_big T) := by rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hxe6
      linarith
    have hu_small : Real.log (p : ℝ) / Real.log (x_big T) ≤ 1 / (4 * L_2 T) := by
      rw [div_le_div_iff₀ hlogx_pos (by positivity)]
      have h1 : Real.log (p : ℝ) * (4 * L_2 T) ≤ (1 / (4 * δ)) * (4 * L_2 T) :=
        mul_le_mul_of_nonneg_right hlp_le (by positivity)
      have h2 : (1 / (4 * δ)) * (4 * L_2 T) = L_2 T / δ := by field_simp [hδ_pos.ne']
      have h3 : L_2 T / δ ≤ Real.log (x_big T) := (div_le_iff₀ hδ_pos).mpr (by linarith only [hlam_ge])
      linarith only [h1, h2, h3]
    have hb1 := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).1
    have hb_err : |b_delta p (x_big T) δ + 1| ≤ 1 / 4 := by
      have h1 : (Real.log (p : ℝ) / Real.log (x_big T)) * (10 + 2 * Z_lam (δ * Real.log (x_big T))) ≤
          (1 / (4 * L_2 T)) * 12 :=
        mul_le_mul hu_small (by linarith only [hZ1]) (by linarith [Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)]) (by positivity)
      have h2 : (1 / (4 * L_2 T)) * 12 ≤ 1 / 4 := by
        rw [show (1 / (4 * L_2 T)) * 12 = 3 / L_2 T by ring, div_le_iff₀ hL2_pos]; linarith only [hL2_huge]
      linarith only [hb1, h1, h2]
    have hb_sq : (1 / 2 : ℝ) ≤ b_delta p (x_big T) δ ^ 2 := by
      have h2 : b_delta p (x_big T) δ ≤ -(3 / 4) := by linarith [(abs_le.mp hb_err).2]
      nlinarith
    have hrp_sq : (1 / 2 : ℝ) ≤ ((p : ℝ) ^ (-δ)) ^ 2 := by
      have heq : ((p : ℝ) ^ (-δ)) ^ 2 = Real.exp (-2 * δ * Real.log (p : ℝ)) := by
        rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [heq]
      have hexp_ge : -(1 / 2 : ℝ) ≤ -2 * δ * Real.log (p : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hlp_le (show 0 ≤ 2 * δ by positivity)
        have h2 : 2 * δ * (1 / (4 * δ)) = 1 / 2 := by field_simp [hδ_pos.ne']; norm_num
        linarith
      have h12 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
        have hlt : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact h12.trans (Real.exp_le_exp.mpr hexp_ge)
    unfold c_prime
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), mul_pow, sq_abs]
    rw [show (1 / 4 : ℝ) * (1 / (p : ℝ)) = (1 / 4 : ℝ) / (p : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hp_pos.le
  have hmert : -22 ≤ (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X) := by
    have h := (abs_le.mp (mertens_second_approx hX_ge4)).1
    convert h using 2
  have hmert_head : (∑ p ∈ (Finset.Icc 1 ⌊(10 ^ 8 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      Real.log (Real.log (10 ^ 8 : ℝ)) ≤ 22 := by
    have h := (abs_le.mp (mertens_second_approx (X := (10 ^ 8 : ℝ)) (by norm_num))).2
    convert h using 2
  have hpart : (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime =
      (Finset.Icc 1 ⌊(10 ^ 8 : ℝ)⌋₊).filter Nat.Prime ∪ primeIoc (10 ^ 8 : ℝ) X := by
    have h108_le_X : (10 ^ 8 : ℝ) ≤ X := by
      have h20 : (1000 : ℝ) ≤ Real.exp 20 := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20) 5
        simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith
      have h100 := pow_le_pow_left₀ (by norm_num) h20 5
      rw [← Real.exp_nat_mul] at h100; norm_num at h100
      exact (show (10 ^ 8 : ℝ) ≤ Real.exp 100 by linarith).trans (Real.exp_le_exp.mpr h14δ_ge)
    have hfl : ⌊(10 ^ 8 : ℝ)⌋₊ ≤ ⌊X⌋₊ := Nat.floor_mono h108_le_X
    ext p; simp only [primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr⟩
      by_cases hle : p ≤ ⌊(10 ^ 8 : ℝ)⌋₊
      · exact Or.inl ⟨⟨h1, hle⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
    · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩)
      · exact ⟨⟨h1, h2.trans hfl⟩, hpr⟩
      · exact ⟨⟨hpr.one_le, h2⟩, hpr⟩
  have hdisj : Disjoint ((Finset.Icc 1 ⌊(10 ^ 8 : ℝ)⌋₊).filter Nat.Prime) (primeIoc (10 ^ 8 : ℝ) X) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hsum_split : ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ (Finset.Icc 1 ⌊(10 ^ 8 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
      ∑ p ∈ primeIoc (10 ^ 8 : ℝ) X, (1 : ℝ) / (p : ℝ) := by rw [hpart, Finset.sum_union hdisj]
  have hloglogX : Real.log (Real.log X) = L_delta δ - Real.log 4 := by
    rw [hlogX, show (1 : ℝ) / (4 * δ) = (1 / δ) / 4 by ring, Real.log_div (one_div_pos.mpr hδ_pos).ne' (by norm_num)]; rfl
  have hlog4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_lt_d9]
  have hloglog108' : Real.log (Real.log (10 ^ 8 : ℝ)) ≤ 100 := by
    have h10 : (10 : ℝ) ≤ Real.exp 3 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith
    have h8 := pow_le_pow_left₀ (by norm_num) h10 8
    rw [← Real.exp_nat_mul] at h8; norm_num at h8
    have h1 : Real.log (10 ^ 8 : ℝ) ≤ 100 := by
      have h2 := Real.log_le_log (by positivity) ((show (10 ^ 8 : ℝ) ≤ Real.exp 24 by linarith).trans
        (Real.exp_le_exp.mpr (by norm_num : (24 : ℝ) ≤ 100)))
      rwa [Real.log_exp] at h2
    exact (Real.log_le_log (Real.log_pos (by norm_num)) h1).trans ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
  have hsum_ge : (1 / 2 : ℝ) * L_delta δ ≤ ∑ p ∈ primeIoc (10 ^ 8 : ℝ) X, (1 : ℝ) / (p : ℝ) := by
    have hLδ' : (1000000 : ℝ) ≤ L_delta δ := by norm_num at hLδ_big; exact hLδ_big
    set S_head := ∑ p ∈ (Finset.Icc 1 ⌊(10 ^ 8 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
    set S_tail := ∑ p ∈ primeIoc (10 ^ 8 : ℝ) X, (1 : ℝ) / (p : ℝ)
    have h1 : -22 ≤ S_head + S_tail - (L_delta δ - Real.log 4) := by
      rw [hsum_split, hloglogX] at hmert; exact hmert
    have h2 : S_head - Real.log (Real.log (10 ^ 8 : ℝ)) ≤ 22 := hmert_head
    linarith only [h1, h2, hlog4, hloglog108', hLδ']
  calc (1 / 8 : ℝ) * L_delta δ
      = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * L_delta δ) := by ring
    _ ≤ (1 / 4 : ℝ) * ∑ p ∈ primeIoc (10 ^ 8 : ℝ) X, (1 : ℝ) / (p : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_ge (by norm_num)
    _ = ∑ p ∈ primeIoc (10 ^ 8 : ℝ) X, (1 / 4 : ℝ) * (1 / (p : ℝ)) := Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ primeIoc (10 ^ 8 : ℝ) X, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ primeIoc (10 ^ 8 : ℝ) (x_big T), ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `Z_lam_le_two_exp_neg` at `lam = 1` and `Ncount_upper_bound_of_RvM`. -/
example : Z_lam 1 ≤ 2 * Real.exp (-1) ∧ ∃ T_N : ℝ, 100 ≤ T_N :=
  ⟨Z_lam_le_two_exp_neg le_rfl, let ⟨T_N, hT, _⟩ := Ncount_upper_bound_of_RvM; ⟨T_N, hT⟩⟩

end MicroWindow.LargeLambda
