/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.Prop32MultiscaleSetup
import MicroWindow.Core
import Mathlib.Tactic

/-!
# companion Seam (a) — Difference Coefficient Bounds, Joint Cumulant `(2.8)` & Exponent Slack

100% pure-Mathlib cumulant and exponent engine for **Proposition 3.3 / Seam (a)** (`S01` §2,
`(2.8)`–`(2.9)`, `this-series`, Wave 2A-2):
1. `L2_pow40_le_LT`: `(L_2 T) ^ 40 ≤ L_T T` for `10 ^ 26 ≤ L_2 T` (giving `β_1 L_T ≥ L_2^{10}`).
2. `seam_a_vF_wF_pointwise_le` & `seam_a_F_sums_le`: uniform pointwise & `L^2` / cross-sum
   bounds for `v_F = v_x x δ - v_x (T_j j T) δ` and `w_F = w_x x δ - w_x (T_j j T) δ` on
   `primeSet (T_j ℓ T)`, handling BOTH `x ≤ T_j` and `T_j ≤ x` and `√T_j < p ≤ T_ℓ`.
3. `seam_a_joint_cumulant_le`: per-prime tilted cumulant bound `(2.8)`:
   `E_r[exp(λ Ŝ + μ_s F̂)] ≤ exp((λ²/2) σ² + |λ|³ ∑ a_p³ + |μ_s| |λ| e^{4|λ|} ∑ a_p b_p + μ_s² ∑ b_p²)`.
4. `seam_a_moment_prefactor_le` & `seam_a_exponent_slack_le`: exact `(2q / (e μ w₀))^{2q} ≤ e^{-μ w₀ + 2}`
   and `10 W` decay slack consuming `F141MicroWindow.moment_to_exp_and_split_identity`.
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

/-! ## 1. Tower Power Bound & Difference-Coefficient Bounds -/

/-- Stronger tower bound `(L_2 T) ^ 40 ≤ L_T T` for `10 ^ 26 ≤ L_2 T` and `0 < L_T T`. -/
lemma L2_pow40_le_LT {T : ℝ} (hLT_pos : 0 < L_T T) (hL2 : (10 ^ 26 : ℝ) ≤ L_2 T) :
    (L_2 T) ^ 40 ≤ L_T T := by
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (by positivity) hL2
  have h44 := pow_le_pow_left₀ (by positivity)
    (by linarith only [Real.add_one_le_exp (L_2 T / 44)] : L_2 T / 44 ≤ Real.exp (L_2 T / 44)) 44
  have h44_pos : (0 : ℝ) < (44 : ℝ) ^ 44 := pow_pos (by norm_num : (0 : ℝ) < 44) 44
  rw [← Real.exp_nat_mul, show ((44 : ℕ) : ℝ) * (L_2 T / 44) = L_2 T by norm_num; ring,
    show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos, div_pow, div_le_iff₀ h44_pos] at h44
  have h44_le : (44 : ℝ) ^ 44 ≤ (L_2 T) ^ 4 := by
    calc (44 : ℝ) ^ 44 ≤ ((10 : ℝ) ^ 2) ^ 44 := pow_le_pow_left₀ (by norm_num) (by norm_num : (44 : ℝ) ≤ (10 : ℝ) ^ 2) 44
      _ = (10 : ℝ) ^ 88 := by rw [← pow_mul]
      _ ≤ (10 : ℝ) ^ 104 := pow_le_pow_right₀ (by norm_num) (by decide)
      _ = ((10 : ℝ) ^ 26) ^ 4 := by rw [← pow_mul]
      _ ≤ (L_2 T) ^ 4 := pow_le_pow_left₀ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) 26) hL2 4
  have hmul : (L_2 T) ^ 40 * (44 : ℝ) ^ 44 ≤ (L_2 T) ^ 44 := by
    rw [show (L_2 T) ^ 44 = (L_2 T) ^ 40 * (L_2 T) ^ 4 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_left h44_le (pow_nonneg hL2_pos.le 40)
  have hle : (L_2 T) ^ 40 * (44 : ℝ) ^ 44 ≤ L_T T * (44 : ℝ) ^ 44 := hmul.trans h44
  exact le_of_mul_le_mul_right hle h44_pos

/-- Pointwise prime-square weight deviation `|b_delta (p²) y δ + 1/2| ≤ (2 log p / log y) * (5 + Z_y)`. -/
private lemma abs_b_delta_prime_sq_add_half_le {p : ℕ} {y δ : ℝ} (hp : Nat.Prime p)
    (hpy : (p : ℝ) ^ 2 ≤ y) (hδ : 0 < δ) :
    |b_delta (p ^ 2) y δ + 1 / 2| ≤
      (2 * Real.log (p : ℝ) / Real.log y) * (5 + Z_lam (δ * Real.log y)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
  have hy_gt1 : 1 < y := by nlinarith only [hp2, hpy]
  have hL : 0 < Real.log y := Real.log_pos hy_gt1
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith only [hp2])
  have h2lp : 2 * Real.log (p : ℝ) ≤ Real.log y := by
    rw [show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (pow_pos hp_pos 2) hpy
  set u := 2 * Real.log (p : ℝ) / Real.log y
  have hu0 : 0 < u := div_pos (by linarith only [hlp]) hL
  have hu1 : u ≤ 1 := (div_le_one hL).mpr h2lp
  have hb_eq : b_delta (p ^ 2) y δ = -(1 / 2 : ℝ) * g_lambda (δ * Real.log y) u := by
    unfold b_delta a_delta
    have hp2_2 : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
    have hp2_y : ((p ^ 2 : ℕ) : ℝ) ≤ y := by simpa [Nat.cast_pow] using hpy
    rw [ite_eq_left ⟨hp2_2, hp2_y⟩, ArithmeticFunction.vonMangoldt_apply_pow (by omega : 2 ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
    push_cast; dsimp only [u]; field_simp [hlp.ne']
  have hadd : b_delta (p ^ 2) y δ + 1 / 2 = -(1 / 2 : ℝ) * (g_lambda (δ * Real.log y) u - 1) := by
    rw [hb_eq]; ring
  rw [hadd, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have happrox := g_lambda_approx_uniform (mul_pos hδ hL) hu0 hu1
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log y) := Z_lam_nonneg (mul_pos hδ hL)
  have htri : |g_lambda (δ * Real.log y) u - 1| ≤
      |g_lambda (δ * Real.log y) u - 1 - 2 * u * (1 - u) * Z_lam (δ * Real.log y)| +
      |2 * u * (1 - u) * Z_lam (δ * Real.log y)| := by
    have heq : g_lambda (δ * Real.log y) u - 1 =
        (g_lambda (δ * Real.log y) u - 1 - 2 * u * (1 - u) * Z_lam (δ * Real.log y)) +
        2 * u * (1 - u) * Z_lam (δ * Real.log y) := by ring
    conv_lhs => rw [heq]
    exact abs_add_le (g_lambda (δ * Real.log y) u - 1 - 2 * u * (1 - u) * Z_lam (δ * Real.log y))
      (2 * u * (1 - u) * Z_lam (δ * Real.log y))
  have habs2 : |2 * u * (1 - u) * Z_lam (δ * Real.log y)| ≤ 2 * u * Z_lam (δ * Real.log y) := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0.le) (by linarith only [hu1])) hZ_nn)]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hu0, hu1]) hZ_nn
  linarith only [htri, happrox, habs2]

/-- Pointwise bound on `‖v_F p‖ + ‖w_F p‖` for ALL `p ∈ primeSet (T_j ℓ T)`, valid symmetrically
for BOTH `x ≤ T_j` and `T_j ≤ x` and covering `√T_j < p ≤ T_ℓ`. -/
theorem seam_a_vF_wF_pointwise_le {c T δ x : ℝ} {ℓ j p : ℕ}
    (hc : 0 < c) (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hT : 1 < T) (hL2 : 0 < L_2 T)
    (hT1 : 2 ≤ T_j 1 T) (hβℓ_le1 : β_j ℓ T ≤ 1) (hδ_lb : c / L_T T ≤ δ)
    (hTℓ_le_sqrtx : T_j ℓ T ≤ Real.sqrt x) (hp : p ∈ primeSet (T_j ℓ T)) :
    ‖v_x x δ p - v_x (T_j j T) δ p‖ + ‖w_x x δ p - w_x (T_j j T) δ p‖ ≤
      60 * (1 + |Real.log (1 / c)| + z_bfh ℓ T) *
        (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) := by
  have hT_pos : 0 < T := by linarith only [hT]
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hTℓ_ge2 : 2 ≤ T_j ℓ T := hT1.trans (T_j_mono hℓ hT.le hL2)
  have hTℓ_le_Tj : T_j ℓ T ≤ T_j j T := T_j_mono hℓj hT.le hL2
  have hTℓ_le_x : T_j ℓ T ≤ x := by
    have h1 : (T_j ℓ T) ^ 2 ≤ x := by
      have hsq := pow_le_pow_left₀ (by linarith only [hTℓ_ge2]) hTℓ_le_sqrtx 2
      rwa [Real.sq_sqrt (by by_contra hlt; push Not at hlt; rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hTℓ_le_sqrtx; linarith only [hTℓ_ge2, hTℓ_le_sqrtx])] at hsq
    nlinarith only [hTℓ_ge2, h1]
  have hx_ge4 : 4 ≤ x := by
    have hsq := pow_le_pow_left₀ (by linarith only [hTℓ_ge2]) hTℓ_le_sqrtx 2
    rw [Real.sq_sqrt (by linarith only [hTℓ_ge2, hTℓ_le_x])] at hsq
    nlinarith only [hTℓ_ge2, hsq]
  have hlogTℓ_pos : 0 < Real.log (T_j ℓ T) := Real.log_pos (by linarith only [hTℓ_ge2])
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx_ge4])
  have hlogTj_pos : 0 < Real.log (T_j j T) := Real.log_pos (by linarith only [hTℓ_ge2, hTℓ_le_Tj])
  have hpr := primeSet_prime _ p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
  have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith only [hp2])
  have hpTℓ : (p : ℝ) ≤ T_j ℓ T :=
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      (Nat.floor_le (T_j_pos ℓ hT_pos).le)
  have hp_sq_x : (p : ℝ) ^ 2 ≤ x := by
    have h1 := pow_le_pow_left₀ hp_pos.le (hpTℓ.trans hTℓ_le_sqrtx) 2
    rwa [Real.sq_sqrt (by linarith only [hx_ge4])] at h1
  set K_z : ℝ := 1 + |Real.log (1 / c)| + z_bfh ℓ T
  have hz_nn : 0 ≤ z_bfh ℓ T := by
    unfold z_bfh; rw [one_div, Real.log_inv]
    linarith only [Real.log_nonpos (β_j_pos ℓ hL2).le hβℓ_le1]
  have hKz_ge1 : 1 ≤ K_z := by dsimp only [K_z]; linarith only [abs_nonneg (Real.log (1 / c)), hz_nn]
  have hZℓ : Z_lam (δ * Real.log (T_j ℓ T)) ≤ 2 * K_z := by
    have h1 := Z_lam_T_j_le hc hℓ le_rfl hT hL2 hβℓ_le1 hδ_lb
    dsimp only [K_z]; linarith only [h1, hz_nn, abs_nonneg (Real.log (1 / c))]
  have hZx : Z_lam (δ * Real.log x) ≤ 2 * K_z :=
    (Z_lam_anti (mul_pos hδ_pos hlogTℓ_pos)
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hTℓ_ge2]) hTℓ_le_x) hδ_pos.le)).trans hZℓ
  have hZj : Z_lam (δ * Real.log (T_j j T)) ≤ 2 * K_z :=
    (Z_lam_anti (mul_pos hδ_pos hlogTℓ_pos)
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hTℓ_ge2]) hTℓ_le_Tj) hδ_pos.le)).trans hZℓ
  have hpδ_le1 : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hp2]) (by linarith only [hδ_pos])
  -- 1. Prime difference `‖v_F p‖`
  have hv_le : ‖v_x x δ p - v_x (T_j j T) δ p‖ ≤
      28 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) := by
    have hdiff_eq : v_x x δ p - v_x (T_j j T) δ p =
        (((b_delta p x δ - b_delta p (T_j j T) δ) * (p : ℝ) ^ (-δ) * (Real.sqrt (p : ℝ))⁻¹ : ℝ) : ℂ) := by
      unfold v_x c_prime; push_cast; ring
    rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hp_pos _), abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp_pos))]
    set y_min := min x (T_j j T); set y_max := max x (T_j j T)
    have hTℓ_ymin : T_j ℓ T ≤ y_min := le_min hTℓ_le_x hTℓ_le_Tj
    have hsub_b : |b_delta p x δ - b_delta p (T_j j T) δ| ≤
        (Real.log (p : ℝ) / Real.log (T_j ℓ T)) * (28 * K_z) := by
      have hsym : |b_delta p x δ - b_delta p (T_j j T) δ| = |b_delta p y_max δ - b_delta p y_min δ| := by
        rcases le_total x (T_j j T) with h | h
        · simp only [y_min, y_max, min_eq_left h, max_eq_right h, abs_sub_comm]
        · simp only [y_min, y_max, min_eq_right h, max_eq_left h]
      rw [hsym]
      have h1 := abs_b_delta_prime_sub_le hpr (hpTℓ.trans hTℓ_ymin) (min_le_max) hδ_pos
      have hlog_div : Real.log (p : ℝ) / Real.log y_min ≤ Real.log (p : ℝ) / Real.log (T_j ℓ T) :=
        div_le_div_of_nonneg_left hlp_pos.le hlogTℓ_pos (Real.log_le_log (by linarith only [hTℓ_ge2]) hTℓ_ymin)
      have hZsum : 20 + 2 * Z_lam (δ * Real.log y_min) + 2 * Z_lam (δ * Real.log y_max) ≤ 28 * K_z := by
        have hZy1 : Z_lam (δ * Real.log y_min) ≤ 2 * K_z :=
          (Z_lam_anti (mul_pos hδ_pos hlogTℓ_pos)
            (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hTℓ_ge2]) hTℓ_ymin) hδ_pos.le)).trans hZℓ
        have hZy2 : Z_lam (δ * Real.log y_max) ≤ 2 * K_z :=
          (Z_lam_anti (mul_pos hδ_pos hlogTℓ_pos)
            (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hTℓ_ge2]) (hTℓ_ymin.trans min_le_max)) hδ_pos.le)).trans hZℓ
        linarith only [hZy1, hZy2, hKz_ge1]
      have hZ_nn1 : 0 ≤ Z_lam (δ * Real.log y_min) :=
        Z_lam_nonneg (mul_pos hδ_pos (Real.log_pos (by linarith only [hTℓ_ge2, hTℓ_ymin])))
      have hZ_nn2 : 0 ≤ Z_lam (δ * Real.log y_max) :=
        Z_lam_nonneg (mul_pos hδ_pos (Real.log_pos (by have hmm : y_min ≤ y_max := min_le_max; linarith only [hTℓ_ge2, hTℓ_ymin, hmm])))
      exact h1.trans (mul_le_mul hlog_div hZsum (by linarith only [hZ_nn1, hZ_nn2]) (div_nonneg hlp_pos.le hlogTℓ_pos.le))
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hsub_b hpδ_le1 (Real.rpow_pos_of_pos hp_pos _).le (by positivity))
      (inv_nonneg.mpr (Real.sqrt_nonneg (p : ℝ)))
    refine hmul.trans_eq ?_; ring
  -- 2. Prime-square difference `‖w_F p‖`
  have hw_le : ‖w_x x δ p - w_x (T_j j T) δ p‖ ≤
      32 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) := by
    have hpsqx_cond : (p : ℝ) ≤ Real.sqrt x := hpTℓ.trans hTℓ_le_sqrtx
    have hp2δ_le1 : (p : ℝ) ^ (-(2 * δ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hp2]) (by linarith only [hδ_pos])
    have hinv_p_le : (p : ℝ)⁻¹ ≤ (Real.sqrt (p : ℝ))⁻¹ := by
      rw [inv_le_inv₀ hp_pos (Real.sqrt_pos.mpr hp_pos), Real.sqrt_le_left hp_pos.le]
      nlinarith only [hp2]
    by_cases hpsqj : (p : ℝ) ≤ Real.sqrt (T_j j T)
    · have hp_sq_j : (p : ℝ) ^ 2 ≤ T_j j T := by
        have h1 := pow_le_pow_left₀ hp_pos.le hpsqj 2
        rwa [Real.sq_sqrt (by linarith only [hTℓ_ge2, hTℓ_le_Tj])] at h1
      have hdiff_eq : w_x x δ p - w_x (T_j j T) δ p =
          (((b_delta (p ^ 2) x δ - b_delta (p ^ 2) (T_j j T) δ) * (p : ℝ) ^ (-(2 * δ)) * (p : ℝ)⁻¹ : ℝ) : ℂ) := by
        unfold w_x c_primeSq; simp only [hpsqx_cond, hpsqj, ↓reduceIte]
        have hrp : ((p : ℝ) ^ 2) ^ (-δ) = (p : ℝ) ^ (-(2 * δ)) := by
          rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]; congr 1; ring
        rw [hrp]; push_cast; ring
      rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hp_pos _), abs_of_pos (inv_pos.mpr hp_pos)]
      have hb1 := abs_b_delta_prime_sq_add_half_le hpr hp_sq_x hδ_pos
      have hb2 := abs_b_delta_prime_sq_add_half_le hpr hp_sq_j hδ_pos
      have htri : |b_delta (p ^ 2) x δ - b_delta (p ^ 2) (T_j j T) δ| ≤
          |b_delta (p ^ 2) x δ + 1 / 2| + |b_delta (p ^ 2) (T_j j T) δ + 1 / 2| := by
        have heq : b_delta (p ^ 2) x δ - b_delta (p ^ 2) (T_j j T) δ =
            (b_delta (p ^ 2) x δ + 1 / 2) - (b_delta (p ^ 2) (T_j j T) δ + 1 / 2) := by ring
        rw [heq]; exact abs_sub _ _
      have hdiv_x : 2 * Real.log (p : ℝ) / Real.log x ≤ 2 * Real.log (p : ℝ) / Real.log (T_j ℓ T) :=
        div_le_div_of_nonneg_left (by linarith only [hlp_pos]) hlogTℓ_pos (Real.log_le_log (by linarith only [hTℓ_ge2]) hTℓ_le_x)
      have hdiv_j : 2 * Real.log (p : ℝ) / Real.log (T_j j T) ≤ 2 * Real.log (p : ℝ) / Real.log (T_j ℓ T) :=
        div_le_div_of_nonneg_left (by linarith only [hlp_pos]) hlogTℓ_pos (Real.log_le_log (by linarith only [hTℓ_ge2]) hTℓ_le_Tj)
      have hZ_nn_x := Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)
      have hZ_nn_j := Z_lam_nonneg (mul_pos hδ_pos hlogTj_pos)
      have hb1' : |b_delta (p ^ 2) x δ + 1 / 2| ≤ (2 * Real.log (p : ℝ) / Real.log (T_j ℓ T)) * (7 * K_z) :=
        hb1.trans (mul_le_mul hdiv_x (by linarith only [hZx, hKz_ge1]) (by linarith only [hZ_nn_x]) (by positivity))
      have hb2' : |b_delta (p ^ 2) (T_j j T) δ + 1 / 2| ≤ (2 * Real.log (p : ℝ) / Real.log (T_j ℓ T)) * (7 * K_z) :=
        hb2.trans (mul_le_mul hdiv_j (by linarith only [hZj, hKz_ge1]) (by linarith only [hZ_nn_j]) (by positivity))
      have hsub_le : |b_delta (p ^ 2) x δ - b_delta (p ^ 2) (T_j j T) δ| ≤
          28 * K_z * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) := by
        have hadd := add_le_add hb1' hb2'
        linarith only [htri, hadd, show (2 * Real.log (p : ℝ) / Real.log (T_j ℓ T)) * (7 * K_z) +
          (2 * Real.log (p : ℝ) / Real.log (T_j ℓ T)) * (7 * K_z) = 28 * K_z * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) by ring]
      have hmul := mul_le_mul (mul_le_mul hsub_le hp2δ_le1 (Real.rpow_pos_of_pos hp_pos _).le (by positivity))
        hinv_p_le (inv_nonneg.mpr hp_pos.le) (by positivity)
      have h32 : 28 * K_z * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) * 1 * (Real.sqrt (p : ℝ))⁻¹ ≤
          32 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) := by
        have heq : 28 * K_z * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) * 1 * (Real.sqrt (p : ℝ))⁻¹ =
            28 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_right (by linarith only [hKz_ge1]) (by positivity)
      exact hmul.trans h32
    · push Not at hpsqj
      have hdiff_eq : w_x x δ p - w_x (T_j j T) δ p =
          ((b_delta (p ^ 2) x δ * (p : ℝ) ^ (-(2 * δ)) * (p : ℝ)⁻¹ : ℝ) : ℂ) := by
        unfold w_x c_primeSq; simp only [hpsqx_cond, show ¬((p : ℝ) ≤ Real.sqrt (T_j j T)) by linarith only [hpsqj], ↓reduceIte, sub_zero]
        have hrp : ((p : ℝ) ^ 2) ^ (-δ) = (p : ℝ) ^ (-(2 * δ)) := by
          rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]; congr 1; ring
        rw [hrp]; push_cast; ring
      rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hp_pos _), abs_of_pos (inv_pos.mpr hp_pos)]
      have hb := abs_b_delta_prime_sq_le hpr hp_sq_x hδ_pos
      have hu1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
        rw [div_le_one hlogx_pos, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
        exact Real.log_le_log (pow_pos hp_pos 2) hp_sq_x
      have hu0 : 0 ≤ 2 * Real.log (p : ℝ) / Real.log x := by positivity
      have hZ_nn_x := Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)
      have hb_le : |b_delta (p ^ 2) x δ| ≤ 16 * K_z := by
        have h1 : (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) ≤
            1 * Z_lam (δ * Real.log x) := mul_le_mul_of_nonneg_right (by nlinarith only [hu0, hu1]) hZ_nn_x
        linarith only [hb, hu1, h1, hZx, hKz_ge1]
      have hlog_ge_half : 1 ≤ 2 * Real.log (p : ℝ) / Real.log (T_j ℓ T) := by
        rw [one_le_div hlogTℓ_pos]
        have h1 : Real.sqrt (T_j ℓ T) < (p : ℝ) := (Real.sqrt_le_sqrt hTℓ_le_Tj).trans_lt hpsqj
        have h2 : T_j ℓ T ≤ (p : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1.le 2
          rwa [Real.sq_sqrt (by linarith only [hTℓ_ge2])] at this
        have h3 := Real.log_le_log (by linarith only [hTℓ_ge2]) h2
        rw [Real.log_pow] at h3; push_cast at h3; linarith only [h3]
      have hmul := mul_le_mul (mul_le_mul hb_le hp2δ_le1 (Real.rpow_pos_of_pos hp_pos _).le (by positivity))
        hinv_p_le (inv_nonneg.mpr hp_pos.le) (by positivity)
      have h16 : 16 * K_z * 1 * (Real.sqrt (p : ℝ))⁻¹ ≤
          32 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) := by
        have h1 := mul_le_mul_of_nonneg_left hlog_ge_half (show 0 ≤ 16 * K_z * (Real.sqrt (p : ℝ))⁻¹ by positivity)
        refine h1.trans_eq' (by ring) |>.trans_eq (by ring)
      exact hmul.trans h16
  linarith only [hv_le, hw_le]

/-- `L^2` and cross-sum bounds for `v_F, w_F` on `primeSet (T_j ℓ T)` (`S01` §2 step 1). -/
theorem seam_a_F_sums_le {c T δ x : ℝ} {ℓ j : ℕ}
    (hc : 0 < c) (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hT : 1 < T) (hL2 : 0 < L_2 T)
    (hT1 : Real.exp 6 ≤ T_j 1 T) (hβℓ_le1 : β_j ℓ T ≤ 1) (hδ_lb : c / L_T T ≤ δ)
    (hTℓ_le_sqrtx : T_j ℓ T ≤ Real.sqrt x) :
    let v_F : ℕ → ℂ := fun p => v_x x δ p - v_x (T_j j T) δ p
    let w_F : ℕ → ℂ := fun p => w_x x δ p - w_x (T_j j T) δ p
    let K_z : ℝ := 1 + |Real.log (1 / c)| + z_bfh ℓ T
    (∑ p ∈ primeSet (T_j ℓ T), (‖v_F p‖ + ‖w_F p‖) ^ 2 ≤ 7200 * K_z ^ 2) ∧
    (∑ p ∈ primeSet (T_j ℓ T), (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) ≤
      3400 * K_z ^ 2) := by
  intro v_F w_F K_z
  have hT_pos : 0 < T := by linarith only [hT]
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1
  have hTℓ_e6 : Real.exp 6 ≤ T_j ℓ T := hT1.trans (T_j_mono hℓ hT.le hL2)
  have hTℓ_ge2 : 2 ≤ T_j ℓ T := hT1_ge2.trans (T_j_mono hℓ hT.le hL2)
  have hlogTℓ_ge6 : 6 ≤ Real.log (T_j ℓ T) := by
    rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hTℓ_e6
  have hlogTℓ_pos : 0 < Real.log (T_j ℓ T) := by linarith only [hlogTℓ_ge6]
  have hz_nn : 0 ≤ z_bfh ℓ T := by
    unfold z_bfh; rw [one_div, Real.log_inv]
    linarith only [Real.log_nonpos (β_j_pos ℓ hL2).le hβℓ_le1]
  have hKz_ge1 : 1 ≤ K_z := by dsimp only [K_z]; linarith only [abs_nonneg (Real.log (1 / c)), hz_nn]
  have hsum_log : ∑ p ∈ primeSet (T_j ℓ T), Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (T_j ℓ T) := by
    have h1 := sum_log_div_prime_le hTℓ_ge2
    linarith only [h1, hlogTℓ_ge6]
  have hpt : ∀ p ∈ primeSet (T_j ℓ T),
      ‖v_F p‖ + ‖w_F p‖ ≤ 60 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ))) :=
    fun p hp => seam_a_vF_wF_pointwise_le hc hℓ hℓj hT hL2 hT1_ge2 hβℓ_le1 hδ_lb hTℓ_le_sqrtx hp
  refine ⟨?_, ?_⟩
  · have hterm : ∀ p ∈ primeSet (T_j ℓ T),
        (‖v_F p‖ + ‖w_F p‖) ^ 2 ≤ (3600 * K_z ^ 2 / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hpTℓ : (p : ℝ) ≤ T_j ℓ T :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le (T_j_pos ℓ hT_pos).le)
      have hlp_le : Real.log (p : ℝ) ≤ Real.log (T_j ℓ T) := Real.log_le_log hp_pos hpTℓ
      have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hsq := pow_le_pow_left₀ (by positivity) (hpt p hp) 2
      have hrew : (60 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ)))) ^ 2 =
          (3600 * K_z ^ 2 / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / (p : ℝ)) := by
        rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]; field_simp [hlogTℓ_pos.ne', hp_pos.ne']; ring
      rw [hrew] at hsq
      have hdiv1 : Real.log (p : ℝ) / Real.log (T_j ℓ T) ≤ 1 := (div_le_one hlogTℓ_pos).mpr hlp_le
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv1
        (show 0 ≤ 3600 * K_z ^ 2 / Real.log (T_j ℓ T) by positivity)) (div_nonneg hlp_nn hp_pos.le)
      rw [mul_one] at h1; exact hsq.trans h1
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hsum_log (show 0 ≤ 3600 * K_z ^ 2 / Real.log (T_j ℓ T) by positivity)
    refine h1.trans_eq ?_; field_simp [hlogTℓ_pos.ne']; ring
  · have hZj : Z_lam (δ * Real.log (T_j j T)) ≤ 2 * K_z := by
      have h1 := Z_lam_T_j_le hc hℓ hℓj hT hL2 hβℓ_le1 hδ_lb
      dsimp only [K_z]; linarith only [h1, hz_nn, abs_nonneg (Real.log (1 / c))]
    have hlogTj_pos : 0 < Real.log (T_j j T) :=
      Real.log_pos (by linarith only [hTℓ_ge2, T_j_mono hℓj hT.le hL2])
    have hterm : ∀ p ∈ primeSet (T_j ℓ T),
        (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) ≤
          (1700 * K_z ^ 2 / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hpTj : (p : ℝ) ≤ T_j j T :=
        (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le (T_j_pos ℓ hT_pos).le)).trans (T_j_mono hℓj hT.le hL2)
      have hv := norm_v_x_le hpr hδ_pos hpTj hlogTj_pos
      have hw := norm_w_x_le hpr hδ_pos hpTj hlogTj_pos
      have hvw : ‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖ ≤ (28 * K_z) / Real.sqrt (p : ℝ) := by
        have h1 : 11 + 2 * Z_lam (δ * Real.log (T_j j T)) + (11 + Z_lam (δ * Real.log (T_j j T))) ≤ 28 * K_z := by
          linarith only [hZj, hKz_ge1]
        have h2 := add_le_add hv hw; rw [← add_div] at h2
        exact h2.trans (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _))
      have hm := mul_le_mul hvw (hpt p hp) (by positivity) (by positivity)
      refine hm.trans ?_
      have heq : (28 * K_z) / Real.sqrt (p : ℝ) * (60 * K_z * (Real.log (p : ℝ) / (Real.log (T_j ℓ T) * Real.sqrt (p : ℝ)))) =
          (1680 * K_z ^ 2 / Real.log (T_j ℓ T)) * (Real.log (p : ℝ) / (p : ℝ)) := by
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        field_simp [hlogTℓ_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne', hp_pos.ne']
        nlinarith only [hsq, Real.log_nonneg (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ (p : ℝ))]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith only [hKz_ge1]) hlogTℓ_pos.le)
        (div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hp_pos.le)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hsum_log (show 0 ≤ 1700 * K_z ^ 2 / Real.log (T_j ℓ T) by positivity)
    refine h1.trans_eq ?_; field_simp [hlogTℓ_pos.ne']; ring

/-! ## 2. Per-Prime Joint Cumulant Bound (`S01` `(2.8)`) -/

private lemma exp_le_one_add_add_sq_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h1 := Real.exp_bound (x := x) (n := 3) (by linarith only [hx]) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h1
  have h2 := (abs_le.mp h1).2
  have h3 : |x| ^ 3 * (4 / 18 : ℝ) ≤ x ^ 2 / 2 := by
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    have hcub : |x| ^ 3 = |x| * x ^ 2 := by rw [pow_succ', hsq]
    rw [hcub]; nlinarith only [hx, abs_nonneg x, sq_nonneg x]
  linarith only [h2, h3]

private lemma abs_exp_sub_one_le {y : ℝ} : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  have h1 : Real.exp y - 1 ≤ |y| * Real.exp |y| := by
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      have hneg := Real.add_one_le_exp (-y)
      rw [Real.exp_neg] at hneg
      have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos y).le
      rw [inv_mul_cancel₀ (Real.exp_pos y).ne'] at hmul
      nlinarith only [hmul]
    · have hle : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy.le
      nlinarith only [hle, abs_nonneg y, Real.exp_pos |y|]
  have h2 : -(Real.exp y - 1) ≤ |y| * Real.exp |y| := by
    have hlin := Real.add_one_le_exp y
    have h1le : (1 : ℝ) ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
    have hny : -y ≤ |y| := neg_le_abs y
    nlinarith only [hlin, h1le, hny, abs_nonneg y]
  exact abs_le.mpr ⟨by linarith only [h2], h1⟩

private lemma haar_single_prime_joint_mgf_le (v w v_F w_F : ℂ) (lam μ_s : ℝ)
    (h4 : ‖v‖ + ‖w‖ ≤ 4) (hsmall : |μ_s| * (‖v_F‖ + ‖w_F‖) ≤ 1 / 2) :
    let μ := @AddCircle.haarAddCircle (1 : ℝ) _
    let f : AddCircle (1 : ℝ) → ℝ := fun θ => (v * fourier (1 : ℤ) θ + w * fourier (2 : ℤ) θ).re
    let g : AddCircle (1 : ℝ) → ℝ := fun θ => (v_F * fourier (1 : ℤ) θ + w_F * fourier (2 : ℤ) θ).re
    ∫ θ : AddCircle (1 : ℝ), Real.exp (lam * f θ + μ_s * g θ) ∂μ ≤
      (∫ θ : AddCircle (1 : ℝ), Real.exp (lam * f θ) ∂μ) *
        Real.exp (|μ_s| * |lam| * Real.exp (4 * |lam|) * ((‖v‖ + ‖w‖) * (‖v_F‖ + ‖w_F‖)) +
          μ_s ^ 2 * (‖v_F‖ + ‖w_F‖) ^ 2) := by
  intro μ f g
  have hf_cont : Continuous f := Complex.continuous_re.comp
    ((continuous_const.mul (fourier (1 : ℤ)).continuous).add (continuous_const.mul (fourier (2 : ℤ)).continuous))
  have hg_cont : Continuous g := Complex.continuous_re.comp
    ((continuous_const.mul (fourier (1 : ℤ)).continuous).add (continuous_const.mul (fourier (2 : ℤ)).continuous))
  have hf_bdd : ∀ θ, |f θ| ≤ ‖v‖ + ‖w‖ := fun θ => by
    calc |f θ| ≤ ‖v * fourier (1 : ℤ) θ + w * fourier (2 : ℤ) θ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v * fourier (1 : ℤ) θ‖ + ‖w * fourier (2 : ℤ) θ‖ := norm_add_le _ _
      _ = ‖v‖ + ‖w‖ := by rw [norm_mul, norm_mul]; simp [Circle.norm_coe]
  have hg_bdd : ∀ θ, |g θ| ≤ ‖v_F‖ + ‖w_F‖ := fun θ => by
    calc |g θ| ≤ ‖v_F * fourier (1 : ℤ) θ + w_F * fourier (2 : ℤ) θ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v_F * fourier (1 : ℤ) θ‖ + ‖w_F * fourier (2 : ℤ) θ‖ := norm_add_le _ _
      _ = ‖v_F‖ + ‖w_F‖ := by rw [norm_mul, norm_mul]; simp [Circle.norm_coe]
  have hpt : ∀ θ, Real.exp (lam * f θ + μ_s * g θ) ≤
      Real.exp (lam * f θ) + μ_s * (Real.exp (lam * f θ) * g θ) +
        (μ_s ^ 2 * (‖v_F‖ + ‖w_F‖) ^ 2) * Real.exp (lam * f θ) := fun θ => by
    rw [Real.exp_add]
    have hsm : |μ_s * g θ| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hg_bdd θ) (abs_nonneg μ_s)).trans hsmall
    have hex := exp_le_one_add_add_sq_of_abs_le_half hsm
    have hsq : (μ_s * g θ) ^ 2 ≤ μ_s ^ 2 * (‖v_F‖ + ‖w_F‖) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by rw [← sq_abs (g θ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd θ) 2) (sq_nonneg μ_s)
    have hmul := mul_le_mul_of_nonneg_left (show Real.exp (μ_s * g θ) ≤ 1 + μ_s * g θ + μ_s ^ 2 * (‖v_F‖ + ‖w_F‖) ^ 2 by linarith only [hex, hsq])
      (Real.exp_pos (lam * f θ)).le
    linarith only [hmul]
  have hint_l : Integrable (fun θ => Real.exp (lam * f θ + μ_s * g θ)) μ :=
    (Real.continuous_exp.comp ((continuous_const.mul hf_cont).add (continuous_const.mul hg_cont))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_e : Integrable (fun θ => Real.exp (lam * f θ)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul hf_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_eg : Integrable (fun θ => Real.exp (lam * f θ) * g θ) μ :=
    ((Real.continuous_exp.comp (continuous_const.mul hf_cont)).mul hg_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable g μ := hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_ge1 : 1 ≤ ∫ θ, Real.exp (lam * f θ) ∂μ := by
    have hmean : ∫ θ, f θ ∂μ = 0 := (haar_primeBlock_mean_and_var v w).1
    have hpt1 : ∀ θ, 1 + lam * f θ ≤ Real.exp (lam * f θ) := fun θ => by linarith only [Real.add_one_le_exp (lam * f θ)]
    have hint_lf : Integrable (fun θ => lam * f θ) μ :=
      (continuous_const.mul hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : ∫ θ, (1 + lam * f θ) ∂μ ≤ ∫ θ, Real.exp (lam * f θ) ∂μ :=
      MeasureTheory.integral_mono ((integrable_const (1 : ℝ)).add hint_lf) hint_e hpt1
    rw [MeasureTheory.integral_add (integrable_const (1 : ℝ)) hint_lf,
      MeasureTheory.integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul, hmean, mul_zero, add_zero] at h1
    exact h1
  have hEg_mean : ∫ θ, g θ ∂μ = 0 := (haar_primeBlock_mean_and_var v_F w_F).1
  have hcross_le : |∫ θ, Real.exp (lam * f θ) * g θ ∂μ| ≤
      |lam| * Real.exp (4 * |lam|) * ((‖v‖ + ‖w‖) * (‖v_F‖ + ‖w_F‖)) := by
    have heq : ∫ θ, Real.exp (lam * f θ) * g θ ∂μ = ∫ θ, (Real.exp (lam * f θ) - 1) * g θ ∂μ := by
      have hsub : (fun θ => (Real.exp (lam * f θ) - 1) * g θ) = fun θ => Real.exp (lam * f θ) * g θ - g θ := by
        ext θ; ring
      rw [hsub, MeasureTheory.integral_sub hint_eg hint_g, hEg_mean, sub_zero]
    rw [heq]
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    have hpt_c : ∀ θ, |(Real.exp (lam * f θ) - 1) * g θ| ≤
        |lam| * Real.exp (4 * |lam|) * ((‖v‖ + ‖w‖) * (‖v_F‖ + ‖w_F‖)) := fun θ => by
      rw [abs_mul]
      have h1 : |Real.exp (lam * f θ) - 1| ≤ |lam| * (‖v‖ + ‖w‖) * Real.exp (4 * |lam|) := by
        refine abs_exp_sub_one_le.trans ?_
        rw [abs_mul]
        have hlamf : |lam| * |f θ| ≤ |lam| * (‖v‖ + ‖w‖) := mul_le_mul_of_nonneg_left (hf_bdd θ) (abs_nonneg lam)
        have hlam4 : |lam| * |f θ| ≤ 4 * |lam| := hlamf.trans (by nlinarith only [h4, abs_nonneg lam])
        exact mul_le_mul hlamf (Real.exp_le_exp.mpr hlam4) (Real.exp_pos _).le (by positivity)
      exact (mul_le_mul h1 (hg_bdd θ) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 := MeasureTheory.integral_mono ((hint_eg.sub hint_g).abs.congr (Filter.Eventually.of_forall fun θ => by
        dsimp only [Pi.sub_apply]; ring_nf))
      (integrable_const _) hpt_c
    simpa only [MeasureTheory.integral_const, probReal_univ, one_smul] using h2
  set Z := ∫ θ, Real.exp (lam * f θ) ∂μ
  have hint_rhs : Integrable (fun θ => Real.exp (lam * f θ) + μ_s * (Real.exp (lam * f θ) * g θ) +
      (μ_s ^ 2 * (‖v_F‖ + ‖w_F‖) ^ 2) * Real.exp (lam * f θ)) μ :=
    (hint_e.add (hint_eg.const_mul μ_s)).add (hint_e.const_mul _)
  have hint_le : ∫ θ, Real.exp (lam * f θ + μ_s * g θ) ∂μ ≤
      ∫ θ, (Real.exp (lam * f θ) + μ_s * (Real.exp (lam * f θ) * g θ) +
        (μ_s ^ 2 * (‖v_F‖ + ‖w_F‖) ^ 2) * Real.exp (lam * f θ)) ∂μ :=
    MeasureTheory.integral_mono hint_l hint_rhs hpt
  have hint_eg_m : Integrable (fun θ => μ_s * (Real.exp (lam * f θ) * g θ)) μ := hint_eg.const_mul μ_s
  have hint_e_m : Integrable (fun θ => (μ_s ^ 2 * (‖v_F‖ + ‖w_F‖) ^ 2) * Real.exp (lam * f θ)) μ := hint_e.const_mul _
  have hint_12 : Integrable (fun θ => Real.exp (lam * f θ) + μ_s * (Real.exp (lam * f θ) * g θ)) μ := hint_e.add hint_eg_m
  rw [MeasureTheory.integral_add hint_12 hint_e_m,
    MeasureTheory.integral_add hint_e hint_eg_m,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hint_le
  have hlin : μ_s * (∫ θ, Real.exp (lam * f θ) * g θ ∂μ) ≤
      (|μ_s| * |lam| * Real.exp (4 * |lam|) * ((‖v‖ + ‖w‖) * (‖v_F‖ + ‖w_F‖))) * Z := by
    have h1 : μ_s * (∫ θ, Real.exp (lam * f θ) * g θ ∂μ) ≤
        |μ_s| * |∫ θ, Real.exp (lam * f θ) * g θ ∂μ| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_left hcross_le (abs_nonneg μ_s)
    have h3 : |μ_s| * (|lam| * Real.exp (4 * |lam|) * ((‖v‖ + ‖w‖) * (‖v_F‖ + ‖w_F‖))) ≤
        (|μ_s| * |lam| * Real.exp (4 * |lam|) * ((‖v‖ + ‖w‖) * (‖v_F‖ + ‖w_F‖))) * Z :=
      (le_mul_of_one_le_right (by positivity) hZ_ge1).trans_eq' (by ring)
    exact (h1.trans h2).trans h3
  set E_p : ℝ := |μ_s| * |lam| * Real.exp (4 * |lam|) * ((‖v‖ + ‖w‖) * (‖v_F‖ + ‖w_F‖)) +
    μ_s ^ 2 * (‖v_F‖ + ‖w_F‖) ^ 2
  have h1E : 1 + E_p ≤ Real.exp E_p := by linarith only [Real.add_one_le_exp E_p]
  have hcomb : ∫ θ, Real.exp (lam * f θ + μ_s * g θ) ∂μ ≤ Z * (1 + E_p) := by
    dsimp only [E_p, Z] at hlin ⊢; linarith only [hint_le, hlin]
  exact hcomb.trans (mul_le_mul_of_nonneg_left h1E (by linarith only [hZ_ge1]))

/-- **Joint Cumulant Bound `(2.8)` on Any Prime Block `S ⊆ primesUpTo M`:**
For any `lam, μ_s` with `‖v p‖ + ‖w p‖ ≤ 4` and `|μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ 1/2` on `S`:
`E_r[exp(lam * Ŷ + μ_s * F̂)] ≤ exp((lam²/2) blockVar S v w + |lam|³ ∑ (‖v‖+‖w‖)³ +
  |μ_s| |lam| e^{4|lam|} ∑ (‖v‖+‖w‖)(‖v_F‖+‖w_F‖) + μ_s² ∑ (‖v_F‖+‖w_F‖)²)`. -/
theorem seam_a_joint_cumulant_le {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w v_F w_F : ℕ → ℂ) (lam μ_s : ℝ)
    (h4 : ∀ p ∈ S, ‖v p‖ + ‖w p‖ ≤ 4)
    (hsmall : ∀ p ∈ S, |μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ 1 / 2) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let F_hat := steinhausPrimeBlockSum M S hS v_F w_F
    ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ ω + μ_s * F_hat ω) ∂(steinhausMeasure M) ≤
      Real.exp ((lam ^ 2 / 2) * blockVar S v w +
        |lam| ^ 3 * ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 3 +
        |μ_s| * |lam| * Real.exp (4 * |lam|) * ∑ p ∈ S, (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖) +
        μ_s ^ 2 * ∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) := by
  intro Ŷ F_hat
  let μ := @AddCircle.haarAddCircle (1 : ℝ) _
  -- Product over independent coordinates via `steinhaus_integral_prod_primes` (or induction on `S`)
  let P := {q : ℕ // q ∈ primesUpTo M}
  let g_coord : P → AddCircle (1 : ℝ) → ℝ := fun q θ =>
    if q.1 ∈ S then
      Real.exp (lam * (v q.1 * fourier (1 : ℤ) θ + w q.1 * fourier (2 : ℤ) θ).re +
        μ_s * (v_F q.1 * fourier (1 : ℤ) θ + w_F q.1 * fourier (2 : ℤ) θ).re)
    else 1
  have hrew : ∀ ω : SteinhausSpace M, Real.exp (lam * Ŷ ω + μ_s * F_hat ω) = ∏ q : P, g_coord q (ω q) := fun ω => by
    unfold Ŷ F_hat steinhausPrimeBlockSum
    rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
    have hsub_prod : ∏ q : P, g_coord q (ω q) = ∏ q ∈ Finset.univ.filter (fun q : P => q.1 ∈ S), g_coord q (ω q) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : P => q.1 ∈ S)]
      have h1 : ∏ q ∈ Finset.univ.filter (fun q : P => ¬q.1 ∈ S), g_coord q (ω q) = 1 :=
        Finset.prod_eq_one fun q hq => by simp [g_coord, (Finset.mem_filter.mp hq).2]
      rw [h1, mul_one]
    rw [hsub_prod]
    refine Finset.prod_bij (fun p _ => ⟨p.1, hS p.2⟩) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
    · intro p₁ _ p₂ _ h; exact Subtype.ext (congrArg (fun x : P => x.1) h)
    · intro q hq; exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro p _; simp only [g_coord, p.2, ↓reduceIte]
  simp_rw [hrew]
  unfold RationalMVT.steinhausMeasure
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  have hprod_S : ∏ q : P, (∫ θ : AddCircle (1 : ℝ), g_coord q θ ∂μ) =
      ∏ p ∈ S.attach, ∫ θ : AddCircle (1 : ℝ),
        Real.exp (lam * (v p.1 * fourier (1 : ℤ) θ + w p.1 * fourier (2 : ℤ) θ).re +
          μ_s * (v_F p.1 * fourier (1 : ℤ) θ + w_F p.1 * fourier (2 : ℤ) θ).re) ∂μ := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : P => q.1 ∈ S)]
    have h1 : ∏ q ∈ Finset.univ.filter (fun q : P => ¬q.1 ∈ S), ∫ θ, g_coord q θ ∂μ = 1 :=
      Finset.prod_eq_one fun q hq => by
        simp [g_coord, (Finset.mem_filter.mp hq).2, MeasureTheory.integral_const, probReal_univ]
    rw [h1, mul_one]
    refine Finset.prod_bij (fun q hq => ⟨q.1, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro q₁ _ q₂ _ h; exact Subtype.ext (congrArg (fun x : {p : ℕ // p ∈ S} => x.1) h)
    · intro p _; exact ⟨⟨p.1, hS p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, Subtype.ext rfl⟩
    · intro q hq; simp only [g_coord, (Finset.mem_filter.mp hq).2, ↓reduceIte]
  rw [hprod_S]
  have hpt : ∀ p ∈ S.attach,
      ∫ θ : AddCircle (1 : ℝ),
        Real.exp (lam * (v p.1 * fourier (1 : ℤ) θ + w p.1 * fourier (2 : ℤ) θ).re +
          μ_s * (v_F p.1 * fourier (1 : ℤ) θ + w_F p.1 * fourier (2 : ℤ) θ).re) ∂μ ≤
      (∫ θ : AddCircle (1 : ℝ), Real.exp (lam * (v p.1 * fourier (1 : ℤ) θ + w p.1 * fourier (2 : ℤ) θ).re) ∂μ) *
        Real.exp (|μ_s| * |lam| * Real.exp (4 * |lam|) * ((‖v p.1‖ + ‖w p.1‖) * (‖v_F p.1‖ + ‖w_F p.1‖)) +
          μ_s ^ 2 * (‖v_F p.1‖ + ‖w_F p.1‖) ^ 2) := fun p _ =>
    haar_single_prime_joint_mgf_le (v p.1) (w p.1) (v_F p.1) (w_F p.1) lam μ_s (h4 p.1 p.2) (hsmall p.1 p.2)
  refine (Finset.prod_le_prod₀ (fun _ _ => MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le) hpt).trans ?_
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hZ_eq : ∏ p ∈ S.attach, ∫ θ : AddCircle (1 : ℝ),
        Real.exp (lam * (v p.1 * fourier (1 : ℤ) θ + w p.1 * fourier (2 : ℤ) θ).re) ∂μ =
      ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ ω) ∂(steinhausMeasure M) := by
    let g0 : P → AddCircle (1 : ℝ) → ℝ := fun q θ =>
      if q.1 ∈ S then Real.exp (lam * (v q.1 * fourier (1 : ℤ) θ + w q.1 * fourier (2 : ℤ) θ).re) else 1
    have hrew0 : ∀ ω : SteinhausSpace M, Real.exp (lam * Ŷ ω) = ∏ q : P, g0 q (ω q) := fun ω => by
      unfold Ŷ steinhausPrimeBlockSum
      rw [Complex.re_sum, Finset.mul_sum, Real.exp_sum]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : P => q.1 ∈ S)]
      have h1 : ∏ q ∈ Finset.univ.filter (fun q : P => ¬q.1 ∈ S), g0 q (ω q) = 1 :=
        Finset.prod_eq_one fun q hq => by simp [g0, (Finset.mem_filter.mp hq).2]
      rw [h1, mul_one]
      refine Finset.prod_bij (fun p _ => ⟨p.1, hS p.2⟩) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
      · intro p₁ _ p₂ _ h; exact Subtype.ext (congrArg (fun x : P => x.1) h)
      · intro q hq; exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intro p _; simp only [g0, p.2, ↓reduceIte]
    symm; simp_rw [hrew0]; unfold RationalMVT.steinhausMeasure; rw [MeasureTheory.integral_fintype_prod_eq_prod]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : P => q.1 ∈ S)]
    have h1 : ∏ q ∈ Finset.univ.filter (fun q : P => ¬q.1 ∈ S), ∫ θ, g0 q θ ∂μ = 1 :=
      Finset.prod_eq_one fun q hq => by
        simp [g0, (Finset.mem_filter.mp hq).2, MeasureTheory.integral_const, probReal_univ]
    rw [h1, mul_one]
    refine Finset.prod_bij (fun q hq => ⟨q.1, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro q₁ _ q₂ _ h; exact Subtype.ext (congrArg (fun x : {p : ℕ // p ∈ S} => x.1) h)
    · intro p _; exact ⟨⟨p.1, hS p.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, Subtype.ext rfl⟩
    · intro q hq
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      simp only [g0, (Finset.mem_filter.mp hq).2, ↓reduceIte]
  rw [hZ_eq]
  have hcubic := steinhaus_cubic_mgf_primeBlock S hS v w lam
  have hs1 : ∑ p ∈ S.attach, (‖v p.1‖ + ‖w p.1‖) * (‖v_F p.1‖ + ‖w_F p.1‖) =
      ∑ p ∈ S, (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖) :=
    Finset.sum_attach S (fun p => (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖))
  have hs2 : ∑ p ∈ S.attach, (‖v_F p.1‖ + ‖w_F p.1‖) ^ 2 =
      ∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2 :=
    Finset.sum_attach S (fun p => (‖v_F p‖ + ‖w_F p‖) ^ 2)
  rw [hs1, hs2]
  exact (mul_le_mul_of_nonneg_right hcubic (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)

/-! ## 3. Moment-to-Exponential Prefactor & `10 W` Exponent Slack (`S01` Prop. 2.3) -/

/-- Exact prefactor bound for `q = ⌊μ * w₀ / 2⌋₊`: `((2 q) / (e μ w₀))^{2q} ≤ exp(-μ w₀ + 2)`. -/
lemma seam_a_moment_prefactor_le {μ w₀ : ℝ} {q : ℕ} (hμ : 0 < μ) (hw₀ : 0 < w₀)
    (hq_eq : q = ⌊μ * w₀ / 2⌋₊) :
    ((2 * (q : ℝ)) / (Real.exp 1 * μ * w₀)) ^ (2 * q) ≤ Real.exp (-μ * w₀ + 2) := by
  have h2q_le : 2 * (q : ℝ) ≤ μ * w₀ := by
    have hfl : (q : ℝ) ≤ μ * w₀ / 2 := by rw [hq_eq]; exact Nat.floor_le (by positivity)
    linarith only [hfl]
  have h2q_ge : μ * w₀ - 2 ≤ 2 * (q : ℝ) := by
    have hfl : μ * w₀ / 2 - 1 < (q : ℝ) := by rw [hq_eq]; exact Nat.sub_one_lt_floor _
    linarith only [hfl]
  have hbase : (2 * (q : ℝ)) / (Real.exp 1 * μ * w₀) ≤ (Real.exp 1)⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div,
      show Real.exp 1 * μ * w₀ / Real.exp 1 = μ * w₀ by field_simp [(Real.exp_pos 1).ne']]
    exact h2q_le
  calc ((2 * (q : ℝ)) / (Real.exp 1 * μ * w₀)) ^ (2 * q)
      ≤ ((Real.exp 1)⁻¹) ^ (2 * q) := pow_le_pow_left₀ (by positivity) hbase (2 * q)
    _ = Real.exp (-(2 * (q : ℝ))) := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; push_cast; congr 1; ring
    _ ≤ Real.exp (-μ * w₀ + 2) := Real.exp_le_exp.mpr (by linarith only [h2q_ge])

/-- **Seam (a) `10 W` Exponent Slack:**
Consuming `F141MicroWindow.moment_to_exp_and_split_identity.2.2.2`, proves that if `C₁ > 0`,
`z_ℓ ≥ 1`, `W ≥ 1`, `w₀ > 0`, and `80 * C₁ * W * z_ℓ ^ 2 + 4 * C₁ ^ 2 * z_ℓ ^ 4 ≤ w₀ ^ 2`, then
at `μ = w₀ / (2 C₁ z_ℓ²)`: `-μ w₀ + C₁ z_ℓ² (μ + μ²) ≤ -10 W`. -/
lemma seam_a_exponent_slack_le {w₀ W C₁ z_l : ℝ} (hC₁ : 0 < C₁) (hz : 0 < z_l)
    (hslack : 80 * C₁ * W * z_l ^ 2 + 4 * C₁ ^ 2 * z_l ^ 4 ≤ w₀ ^ 2) :
    let μ := w₀ / (2 * C₁ * z_l ^ 2)
    (-μ) * w₀ + C₁ * z_l ^ 2 * (μ + μ ^ 2) ≤ -10 * W := by
  intro μ
  have h1 := moment_to_exp_and_split_identity.2.2.2 w₀ C₁ z_l hC₁ hz
  dsimp only at h1
  have hden : 0 < 8 * C₁ * z_l ^ 2 := by positivity
  have h2 : -w₀ ^ 2 / (8 * C₁ * z_l ^ 2) + (C₁ / 2) * z_l ^ 2 ≤ -10 * W := by
    rw [show -w₀ ^ 2 / (8 * C₁ * z_l ^ 2) + (C₁ / 2) * z_l ^ 2 =
      (-w₀ ^ 2 + 4 * C₁ ^ 2 * z_l ^ 4) / (8 * C₁ * z_l ^ 2) by field_simp [hC₁.ne', hz.ne']; ring]
    rw [div_le_iff₀ hden]; linarith only [hslack]
  exact h1.trans h2

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `seam_a_exponent_slack_le` at `w₀ = 100, W = 1, C₁ = 1, z_l = 1`. -/
example :
    let μ := (100 : ℝ) / (2 * 1 * 1 ^ 2)
    (-μ) * 100 + 1 * 1 ^ 2 * (μ + μ ^ 2) ≤ -10 * 1 :=
  seam_a_exponent_slack_le one_pos one_pos (by norm_num)

end MicroWindow.SeamAB
