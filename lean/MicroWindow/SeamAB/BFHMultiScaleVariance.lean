/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.PrimeBlockHaarAndMertens
import MicroWindow.SeamC.BFHVarianceAndMoments
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Multi-Scale Variance Bounds & `(0.1)` Comparison

100% pure-Mathlib variance asymptotics and `(0.1)` comparison on the FULL micro-to-intermediate
range `c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T) ^ 13` (`this-series`, Wave 2A-2):
1. `L_delta_bounds` & `Z_lam_T_j_le`: full-range `L_δ ∈ [(1/2) L₂, L₂ + |log c|]` and
   `Z_lam (δ log T_j) ≤ z_ℓ + |log(1/c)| + 2`.
2. `sum_w_x_norm_sq_le`: prime-square variance bound `≤ 2 (11 + Z_lam(δ log z))²`.
3. `two_sigma_sq_upper` & `sigma_sq_block1_lower`: upper bound
   `2 σ_{ℓ,j}² ≤ min(L_δ, L₂ - z_ℓ) + C_v z_ℓ²` and lower bound `(1/16) L₂ ≤ σ₁² ≤ σ_{ℓ,j}²`.
4. `neg_u_sq_div_two_sigma_sq_le` (`S01` `(0.1)`):
   `-(u² / (2 σ_{ℓ,j}²)) ≤ -(u² / L_δ) + 4 A² E` for all `|u| ≤ A L₂`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open MicroWindow.SeamC
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-- Full-range `L_δ` bounds for `c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T) ^ 13`. -/
lemma L_delta_bounds {c T δ : ℝ} (hc : 0 < c) (hLT : 0 < L_T T) (hL2 : 0 < L_2 T)
    (hL3 : 200 ≤ L_3 T) (hlogc : |Real.log c| + 13 * L_3 T ≤ (1 / 2 : ℝ) * L_2 T)
    (hδ_lb : c / L_T T ≤ δ) (hδ_ub : δ * L_T T ≤ (L_2 T) ^ (13 : ℕ)) :
    (1 / 2 : ℝ) * L_2 T ≤ L_delta δ ∧ L_delta δ ≤ L_2 T + |Real.log c| ∧
    0 < δ ∧ δ ≤ 1 / 2 := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT) hδ_lb
  have hLδ_eq : L_delta δ = L_2 T - Real.log (δ * L_T T) := by
    have hmul := Real.log_mul hδ_pos.ne' hLT.ne'
    unfold L_delta L_2
    rw [one_div, Real.log_inv]; unfold L_T at hmul ⊢; linarith
  have hlog_lb : -|Real.log c| ≤ Real.log (δ * L_T T) := by
    have h1 : c ≤ δ * L_T T := (div_le_iff₀ hLT).mp hδ_lb
    have h2 : Real.log c ≤ Real.log (δ * L_T T) := Real.log_le_log hc h1
    linarith [neg_abs_le (Real.log c)]
  have hlog_ub : Real.log (δ * L_T T) ≤ 13 * L_3 T := by
    have h1 := Real.log_le_log (mul_pos hδ_pos hLT) hδ_ub
    rw [Real.log_pow] at h1; unfold L_3; push_cast at h1; exact h1
  have hδ_half : δ ≤ 1 / 2 := by
    have h2_14 : 2 * (L_2 T) ^ (13 : ℕ) ≤ L_T T := by
      have h14 := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (L_2 T / 14)] : L_2 T / 14 ≤ Real.exp (L_2 T / 14)) 14
      rw [← Real.exp_nat_mul, show ((14 : ℕ) : ℝ) * (L_2 T / 14) = L_2 T by norm_num; ring,
        show Real.exp (L_2 T) = L_T T from Real.exp_log hLT, div_pow, div_le_iff₀ (by positivity)] at h14
      have hL2_big : 2 * (14 : ℝ) ^ 14 ≤ L_2 T := by
        have he20 : (1000 : ℝ) ≤ Real.exp 20 := by
          have hs4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20) 5
          simp [Finset.sum_range_succ, Nat.factorial] at hs4; norm_num at hs4; linarith
        have he200 : (10 ^ 26 : ℝ) ≤ Real.exp 200 := by
          have h1 := pow_le_pow_left₀ (by norm_num) he20 10
          rw [← Real.exp_nat_mul] at h1; norm_num at h1; linarith
        have hnum : 2 * (14 : ℝ) ^ 14 ≤ 10 ^ 26 := by norm_num
        exact hnum.trans (he200.trans ((Real.exp_le_exp.mpr hL3).trans (Real.exp_log hL2).le))
      have hmul : 2 * (L_2 T) ^ 13 * (14 : ℝ) ^ 14 ≤ (L_2 T) ^ 14 := by
        rw [show (L_2 T) ^ 14 = (L_2 T) ^ 13 * L_2 T by ring]
        nlinarith [pow_nonneg hL2.le 13]
      nlinarith [show (0 : ℝ) < (14 : ℝ) ^ 14 by positivity]
    have h1 := (le_div_iff₀ hLT).mpr hδ_ub
    have h2 : (L_2 T) ^ 13 / L_T T ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hLT (by norm_num)]; linarith
    exact h1.trans h2
  exact ⟨by linarith [abs_nonneg (Real.log c)], by linarith, hδ_pos, hδ_half⟩

/-- Uniform `Z_lam` upper bound at `T_j`: for `1 ≤ ℓ ≤ j`, `c / L_T T ≤ δ`:
`Z_lam (δ * log (T_j j T)) ≤ z_bfh ℓ T + |log (1 / c)| + 2`. -/
lemma Z_lam_T_j_le {c T δ : ℝ} {ℓ j : ℕ} (hc : 0 < c) (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j)
    (hT : 1 < T) (hL2 : 0 < L_2 T) (hβ_le1 : β_j ℓ T ≤ 1) (hδ_lb : c / L_T T ≤ δ) :
    Z_lam (δ * Real.log (T_j j T)) ≤ z_bfh ℓ T + |Real.log (1 / c)| + 2 := by
  have hT_pos : 0 < T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hβℓ_pos : 0 < β_j ℓ T := β_j_pos ℓ hL2
  have hδ_nn : 0 ≤ δ := (div_pos hc hLT_pos).le.trans hδ_lb
  have hlam_ge : c * β_j ℓ T ≤ δ * Real.log (T_j j T) := by
    rw [log_T_j (by omega) hT_pos]
    have h1 : c / L_T T * (β_j ℓ T * L_T T) = c * β_j ℓ T := by field_simp [hLT_pos.ne']
    have h2 := mul_le_mul hδ_lb (mul_le_mul_of_nonneg_right (β_j_mono hℓj hL2) hLT_pos.le)
      (mul_nonneg hβℓ_pos.le hLT_pos.le) hδ_nn
    linarith
  have h1 := (Z_lam_anti (mul_pos hc hβℓ_pos) hlam_ge).trans (Z_lam_le_log_one_add_inv (mul_pos hc hβℓ_pos))
  have hinv : 1 / (c * β_j ℓ T) = (1 / c) * (1 / β_j ℓ T) := by field_simp [hc.ne', hβℓ_pos.ne']
  rw [hinv] at h1
  have h1β : 1 ≤ 1 / β_j ℓ T := (one_le_div hβℓ_pos).mpr hβ_le1
  have hadd : 1 + (1 / c) * (1 / β_j ℓ T) ≤ (1 + 1 / c) * (1 / β_j ℓ T) := by nlinarith
  have hlog_c : Real.log (1 + 1 / c) ≤ |Real.log (1 / c)| + 2 := by
    by_cases hc1 : 1 / c ≤ 1
    · exact (Real.log_le_log (by positivity) (by linarith : 1 + 1 / c ≤ 2)).trans
        (by linarith [Real.log_two_lt_d9, abs_nonneg (Real.log (1 / c))])
    · push Not at hc1
      calc Real.log (1 + 1 / c) ≤ Real.log (2 * (1 / c)) := Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (1 / c) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ |Real.log (1 / c)| + 2 := by linarith [Real.log_two_lt_d9, le_abs_self (Real.log (1 / c))]
  calc Z_lam (δ * Real.log (T_j j T))
      ≤ Real.log (1 + (1 / c) * (1 / β_j ℓ T)) := h1
    _ ≤ Real.log ((1 + 1 / c) * (1 / β_j ℓ T)) := Real.log_le_log (by positivity) hadd
    _ = Real.log (1 + 1 / c) + z_bfh ℓ T := by
        unfold z_bfh; exact Real.log_mul (by positivity) (one_div_pos.mpr hβℓ_pos).ne'
    _ ≤ z_bfh ℓ T + |Real.log (1 / c)| + 2 := by linarith

/-- Prime-square variance contribution bound:
`∑_{p ∈ primeSet y} ‖w_x z δ p‖² ≤ 2 * (11 + Z_lam (δ * log z))²` for `2 ≤ y ≤ z`, `0 < δ`. -/
lemma sum_w_x_norm_sq_le {y z δ : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z) (hδ : 0 < δ) :
    ∑ p ∈ primeSet y, ‖w_x z δ p‖ ^ 2 ≤ 2 * (11 + Z_lam (δ * Real.log z)) ^ 2 := by
  have hz_gt1 : 1 < z := by linarith
  have hLz_pos : 0 < Real.log z := Real.log_pos hz_gt1
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log z) := Z_lam_nonneg (mul_pos hδ hLz_pos)
  have hterm : ∀ p ∈ primeSet y, ‖w_x z δ p‖ ^ 2 ≤
      (11 + Z_lam (δ * Real.log z)) ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := fun p hp => by
    have hpr := primeSet_prime y p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    unfold w_x
    split_ifs with hpsq
    · have hp2z : (p : ℝ) ^ 2 ≤ z := by
        calc (p : ℝ) ^ 2 ≤ (Real.sqrt z) ^ 2 := pow_le_pow_left₀ hp_pos.le hpsq 2
          _ = z := Real.sq_sqrt (by linarith)
      have hb := abs_b_delta_prime_sq_le hpr hp2z hδ
      have hu_le1 : 2 * Real.log (p : ℝ) / Real.log z ≤ 1 := by
        rw [div_le_one hLz_pos, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by
          rw [Real.log_pow]; push_cast; ring]
        exact Real.log_le_log (pow_pos hp_pos 2) hp2z
      have hu_nn : 0 ≤ 2 * Real.log (p : ℝ) / Real.log z :=
        div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hpr.one_le))) hLz_pos.le
      have hb_le : |b_delta (p ^ 2) z δ| ≤ 11 + Z_lam (δ * Real.log z) := by
        have hprod : (2 * Real.log (p : ℝ) / Real.log z) * (1 - 2 * Real.log (p : ℝ) / Real.log z) ≤ 1 := by
          nlinarith [sq_nonneg (2 * Real.log (p : ℝ) / Real.log z - 1 / 2)]
        nlinarith
      have hcsq : ‖c_primeSq z δ p‖ ≤ 11 + Z_lam (δ * Real.log z) := by
        unfold c_primeSq
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _)]
        have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith)
        exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans hb_le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, mul_pow, inv_pow]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcsq 2
      have := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (sq_nonneg (p : ℝ)))
      linarith [show (11 + Z_lam (δ * Real.log z)) ^ 2 * ((p : ℝ) ^ 2)⁻¹ =
        (11 + Z_lam (δ * Real.log z)) ^ 2 * (1 / (p : ℝ) ^ 2) by ring]
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  have hsum_inv2 : ∑ p ∈ primeSet y, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 := by
    have hsub : primeSet y ⊆ Finset.Icc 2 (⌊y⌋₊ + 2) := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans (Nat.le_add_right _ 2)⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    exact (sum_inv_sq_Icc_le_one (⌊y⌋₊ + 1)).trans (by norm_num)
  calc ∑ p ∈ primeSet y, ‖w_x z δ p‖ ^ 2
      ≤ ∑ p ∈ primeSet y, (11 + Z_lam (δ * Real.log z)) ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = (11 + Z_lam (δ * Real.log z)) ^ 2 * ∑ p ∈ primeSet y, (1 : ℝ) / ((p : ℝ) ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (11 + Z_lam (δ * Real.log z)) ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum_inv2 (sq_nonneg _)
    _ = 2 * (11 + Z_lam (δ * Real.log z)) ^ 2 := by ring

/-- **Multi-Scale Variance Upper Bound (`S01` §0):**
`2 * σ_{ℓ,j}² ≤ min(L_δ, L₂ - z_ℓ) + C_v(c) * z_ℓ²` whenever `1 ≤ ℓ ≤ j`, `e⁶ ≤ T_1`, `1 ≤ z_ℓ`,
`c / L_T T ≤ δ ≤ 1/2`. -/
theorem two_sigma_sq_upper {c T δ : ℝ} {ℓ j : ℕ} (hc : 0 < c) (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j)
    (hT : 1 < T) (hL2 : 0 < L_2 T) (hT1 : Real.exp 6 ≤ T_j 1 T)
    (hβ_le1 : β_j ℓ T ≤ 1) (hz1 : 1 ≤ z_bfh ℓ T)
    (hδ_lb : c / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2) :
    2 * sigma_sq_ell_j ℓ j T δ ≤
      min (L_delta δ) (L_2 T - z_bfh ℓ T) +
        (15000 * (1 + |Real.log (1 / c)|) ^ 2) * (z_bfh ℓ T) ^ 2 := by
  have hT_pos : 0 < T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hTℓ_e6 : Real.exp 6 ≤ T_j ℓ T := hT1.trans (T_j_mono hℓ hT.le hL2)
  have hTℓ_j : T_j ℓ T ≤ T_j j T := T_j_mono hℓj hT.le hL2
  have hTℓ_ge2 : 2 ≤ T_j ℓ T :=
    (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]).trans
      ((Real.exp_le_exp.mpr (by norm_num)).trans hTℓ_e6)
  have h2sig : 2 * sigma_sq_ell_j ℓ j T δ =
      (∑ p ∈ primeSet (T_j ℓ T), ‖c_prime (T_j j T) δ p‖ ^ 2 / (p : ℝ)) +
      (∑ p ∈ primeSet (T_j ℓ T), ‖w_x (T_j j T) δ p‖ ^ 2) := by
    unfold sigma_sq_ell_j blockVar
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := primeSet_prime _ p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    unfold v_x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp_pos),
      mul_pow, inv_pow, Real.sq_sqrt hp_pos.le, div_eq_mul_inv]
  rw [h2sig]
  have hv := bfh_lemma23_general_variance hTℓ_e6 hTℓ_j hδ_pos hδ_ub
  have hw := sum_w_x_norm_sq_le hTℓ_ge2 hTℓ_j hδ_pos
  have hZ := Z_lam_T_j_le hc hℓ hℓj hT hL2 hβ_le1 hδ_lb
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) :=
    Z_lam_nonneg (mul_pos hδ_pos (Real.log_pos (by linarith [hTℓ_ge2, hTℓ_j])))
  have hmin_eq : Real.log (min (Real.log (T_j ℓ T)) (1 / δ)) = min (L_delta δ) (L_2 T - z_bfh ℓ T) := by
    have hlogTℓ : Real.log (T_j ℓ T) = β_j ℓ T * L_T T := log_T_j hℓ hT_pos
    have hlog2 : Real.log (Real.log (T_j ℓ T)) = L_2 T - z_bfh ℓ T := by
      rw [hlogTℓ, Real.log_mul (β_j_pos ℓ hL2).ne' hLT_pos.ne']
      unfold L_2 L_T z_bfh
      rw [one_div, Real.log_inv]; ring
    rcases le_total (Real.log (T_j ℓ T)) (1 / δ) with h | h
    · rw [min_eq_left h, hlog2, min_eq_right]
      unfold L_delta; rw [← hlog2]
      exact Real.log_le_log (by rw [hlogTℓ]; exact mul_pos (β_j_pos ℓ hL2) hLT_pos) h
    · rw [min_eq_right h, min_eq_left]
      · rfl
      · unfold L_delta; rw [← hlog2]
        exact Real.log_le_log (one_div_pos.mpr hδ_pos) h
  rw [hmin_eq] at hv
  set A : ℝ := 1 + |Real.log (1 / c)|
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith [abs_nonneg (Real.log (1 / c))]
  have hAz : 1 ≤ A * z_bfh ℓ T := one_le_mul_of_one_le_of_one_le hA1 hz1
  have hz_le_Az : z_bfh ℓ T ≤ A * z_bfh ℓ T := le_mul_of_one_le_left (by linarith) hA1
  have habs_le_Az : |Real.log (1 / c)| ≤ A * z_bfh ℓ T := by
    calc |Real.log (1 / c)| ≤ A := by dsimp only [A]; linarith
      _ ≤ A * z_bfh ℓ T := le_mul_of_one_le_right (by linarith) hz1
  have hK1 : 10 + 2 * Z_lam (δ * Real.log (T_j j T)) ≤ 18 * (A * z_bfh ℓ T) := by linarith
  have hK2 : 11 + Z_lam (δ * Real.log (T_j j T)) ≤ 18 * (A * z_bfh ℓ T) := by linarith
  have hsq1 : (10 + 2 * Z_lam (δ * Real.log (T_j j T))) ^ 2 ≤ (18 * (A * z_bfh ℓ T)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hK1 2
  have hsq2 : (11 + Z_lam (δ * Real.log (T_j j T))) ^ 2 ≤ (18 * (A * z_bfh ℓ T)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hK2 2
  have hA_sq : 1 ≤ (A * z_bfh ℓ T) ^ 2 := by nlinarith
  have herr : 90 + 40 * (10 + 2 * Z_lam (δ * Real.log (T_j j T))) ^ 2 +
      2 * (11 + Z_lam (δ * Real.log (T_j j T))) ^ 2 ≤
      15000 * (A * z_bfh ℓ T) ^ 2 := by
    nlinarith [show (18 * (A * z_bfh ℓ T)) ^ 2 = 324 * (A * z_bfh ℓ T) ^ 2 by ring]
  have htot : 15000 * (A * z_bfh ℓ T) ^ 2 =
      (15000 * (1 + |Real.log (1 / c)|) ^ 2) * (z_bfh ℓ T) ^ 2 := by
    dsimp only [A]; ring
  linarith

/-- **Block-1 Variance Lower Bound (`(1/16) L₂ ≤ σ₁² ≤ σ_{ℓ,j}²`):**
Valid on the full range `c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T) ^ 13` once `T` is large enough
that `100 + 30 L₃ + log (1000 (1 + |log(1/c)|) L₃) ≤ (1/2) L₂`, `L₂ ≥ 1000`, `L_T ≥ (L_2)^31`. -/
theorem sigma_sq_block1_lower {c T δ : ℝ} {ℓ j : ℕ} (hc : 0 < c) (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j)
    (hT : 1 < T) (hL2 : 1000 ≤ L_2 T) (hLT_big : (L_2 T) ^ (31 : ℕ) ≤ L_T T)
    (hL3_small : 100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T)
    (hδ_lb : c / L_T T ≤ δ) (hδ_ub : δ * L_T T ≤ (L_2 T) ^ (13 : ℕ)) :
    (1 / 16 : ℝ) * L_2 T ≤ blockVar (S_block 1 T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) ∧
    (1 / 16 : ℝ) * L_2 T ≤ sigma_sq_ell_j ℓ j T δ := by
  have hT_pos : 0 < T := by linarith
  have hL2_pos : 0 < L_2 T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hL3_pos : 1 ≤ L_3 T := by
    unfold L_3
    have : Real.exp 1 ≤ L_2 T := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hβ1_le1 : β_j 1 T ≤ 1 := by
    rw [β_j_one]; unfold beta0
    rw [Real.rpow_neg hL2_pos.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hZ1 := Z_lam_T_j_le hc le_rfl (by omega : 1 ≤ j) hT hL2_pos hβ1_le1 hδ_lb
  rw [z_bfh_one hL2_pos] at hZ1
  set K : ℝ := 1000 * (1 + |Real.log (1 / c)|) * L_3 T
  have hK_ge4 : 4 * (10 + 2 * Z_lam (δ * Real.log (T_j j T))) ≤ K := by
    dsimp only [K]; nlinarith [abs_nonneg (Real.log (1 / c))]
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; nlinarith [abs_nonneg (Real.log (1 / c))]
  have hlogT1 : Real.log (T_j 1 T) = L_T T / (L_2 T) ^ (30 : ℕ) := by
    rw [log_T_j le_rfl hT_pos, β_j_one]; unfold beta0
    rw [Real.rpow_neg hL2_pos.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hlogT1_ge : L_2 T ≤ Real.log (T_j 1 T) := by
    rw [hlogT1, le_div_iff₀ (pow_pos hL2_pos 30)]
    linarith [hLT_big, show L_2 T * (L_2 T) ^ 30 = (L_2 T) ^ 31 by ring]
  set y1 : ℝ := (T_j 1 T) ^ (1 / K)
  have hT1_gt1 : 1 < T_j 1 T := by
    have : 0 < Real.log (T_j 1 T) := by linarith
    exact (Real.log_pos_iff (T_j_pos 1 hT_pos).le).mp this
  have hlogy1 : Real.log y1 = Real.log (T_j 1 T) / K := by
    dsimp only [y1]; rw [Real.log_rpow (T_j_pos 1 hT_pos)]; ring
  have hlogy1_pos : 0 < Real.log y1 := by rw [hlogy1]; exact div_pos (by linarith) (by linarith)
  have hy1_pos : 0 < y1 := Real.rpow_pos_of_pos (T_j_pos 1 hT_pos) _
  have hloglogy1 : (1 / 2 : ℝ) * L_2 T + 100 ≤ Real.log (Real.log y1) := by
    have hloglogT1 : Real.log (Real.log (T_j 1 T)) = L_2 T - 30 * L_3 T := by
      rw [hlogT1, Real.log_div hLT_pos.ne' (pow_pos hL2_pos 30).ne', Real.log_pow]
      unfold L_2 L_3 L_T; push_cast; ring
    rw [hlogy1, Real.log_div (by linarith) (by linarith), hloglogT1]
    linarith
  have hy1_e4 : Real.exp 4 ≤ y1 := by
    have h4 : 4 ≤ Real.log y1 := by
      have h1 : Real.exp 4 ≤ Real.log y1 := by
        rw [← Real.exp_log hlogy1_pos]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith [Real.add_one_le_exp (4 : ℝ)]
    rw [← Real.exp_log hy1_pos]
    exact Real.exp_le_exp.mpr h4
  have hy1_le_T1 : y1 ≤ T_j 1 T := by
    dsimp only [y1]
    calc (T_j 1 T) ^ (1 / K) ≤ (T_j 1 T) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT1_gt1.le ((div_le_one (by linarith)).mpr hK_ge1)
      _ = T_j 1 T := Real.rpow_one _
  have hT1_le_Tj : T_j 1 T ≤ T_j j T := T_j_mono (by omega) hT.le hL2_pos
  have hδlogT1 : 2 * δ * Real.log (T_j 1 T) ≤ 1 / 2 := by
    rw [hlogT1]
    have h1 : 2 * δ * (L_T T / (L_2 T) ^ 30) = 2 * (δ * L_T T) / (L_2 T) ^ 30 := by ring
    rw [h1, div_le_iff₀ (pow_pos hL2_pos 30)]
    have hpow : 4 * (L_2 T) ^ (13 : ℕ) ≤ (L_2 T) ^ (30 : ℕ) := by
      have h17 : (4 : ℝ) ≤ (L_2 T) ^ (17 : ℕ) :=
        (by linarith : (4 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith) (by omega))
      rw [show (L_2 T) ^ (30 : ℕ) = (L_2 T) ^ (17 : ℕ) * (L_2 T) ^ (13 : ℕ) by ring]
      exact mul_le_mul_of_nonneg_right h17 (pow_nonneg hL2_pos.le 13)
    linarith
  have hterm : ∀ p ∈ primeSet y1, (1 / 4 : ℝ) * ((1 : ℝ) / (p : ℝ)) ≤ ‖v_x (T_j j T) δ p‖ ^ 2 := fun p hp => by
    have hpr := primeSet_prime y1 p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hpy1 : (p : ℝ) ≤ y1 := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      (Nat.floor_le (by linarith [Real.exp_pos 4]))
    have hpT1 : (p : ℝ) ≤ T_j 1 T := hpy1.trans hy1_le_T1
    have hpTj : (p : ℝ) ≤ T_j j T := hpT1.trans hT1_le_Tj
    have hlogp_le : Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 / K := by
      have hlogT1_j : Real.log (T_j 1 T) ≤ Real.log (T_j j T) :=
        Real.log_le_log (T_j_pos 1 hT_pos) hT1_le_Tj
      have hlp_y1 : Real.log (p : ℝ) ≤ Real.log y1 := Real.log_le_log hp_pos hpy1
      rw [hlogy1] at hlp_y1
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hmul := mul_le_mul_of_nonneg_right hlp_y1 (by linarith : 0 ≤ K)
      rw [div_mul_cancel₀ _ (by linarith)] at hmul
      linarith
    have hb1 := (abs_b_delta_prime_add_one_le hpr hpTj hδ_pos).1
    have hb_ge : (3 / 4 : ℝ) ≤ |b_delta p (T_j j T) δ| := by
      have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) :=
        Z_lam_nonneg (mul_pos hδ_pos (lt_of_lt_of_le (by linarith) (Real.log_le_log (T_j_pos 1 hT_pos) hT1_le_Tj)))
      have hprod : (Real.log (p : ℝ) / Real.log (T_j j T)) * (10 + 2 * Z_lam (δ * Real.log (T_j j T))) ≤ 1 / 4 := by
        calc _ ≤ (1 / K) * (10 + 2 * Z_lam (δ * Real.log (T_j j T))) :=
              mul_le_mul_of_nonneg_right hlogp_le (by linarith)
          _ ≤ 1 / 4 := by rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
      have hlo := (abs_le.mp (hb1.trans hprod)).1
      have hhi := (abs_le.mp (hb1.trans hprod)).2
      rw [abs_of_neg (by linarith)]; linarith
    have hp2δ : (1 / 2 : ℝ) ≤ ((p : ℝ) ^ (-δ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Real.rpow_def_of_pos hp_pos]
      push_cast
      have harg : -(1 / 2 : ℝ) ≤ Real.log (p : ℝ) * (-δ * 2) := by
        have hlp_le : Real.log (p : ℝ) ≤ Real.log (T_j 1 T) := Real.log_le_log hp_pos hpT1
        nlinarith
      have h1 := Real.add_one_le_exp (Real.log (p : ℝ) * (-δ * 2))
      linarith only [harg, h1]
    unfold v_x c_prime
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), abs_inv,
      abs_of_pos (Real.sqrt_pos.mpr hp_pos), mul_pow, mul_pow, inv_pow, Real.sq_sqrt hp_pos.le]
    have hb_sq : (9 / 16 : ℝ) ≤ |b_delta p (T_j j T) δ| ^ 2 := by nlinarith
    have hprod : (1 / 4 : ℝ) ≤ |b_delta p (T_j j T) δ| ^ 2 * ((p : ℝ) ^ (-δ)) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hp_pos.le)
    linarith [show (1 / 4 : ℝ) * (1 / (p : ℝ)) = (1 / 4 : ℝ) * (p : ℝ)⁻¹ by ring]
  have hsub : primeSet y1 ⊆ S_block 1 T := fun p hp => by
    unfold S_block; simp only [↓reduceIte]
    have hf := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hf.1).1,
      (Finset.mem_Icc.mp hf.1).2.trans (Nat.floor_mono hy1_le_T1)⟩, hf.2⟩
  have hblk1 : (1 / 16 : ℝ) * L_2 T ≤ blockVar (S_block 1 T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) := by
    unfold blockVar
    have h1 : (1 / 4 : ℝ) * ∑ p ∈ primeSet y1, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ primeSet y1, ‖v_x (T_j j T) δ p‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have h2 : ∑ p ∈ primeSet y1, ‖v_x (T_j j T) δ p‖ ^ 2 ≤
        ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ ^ 2 + ‖w_x (T_j j T) δ p‖ ^ 2) :=
      (Finset.sum_le_sum fun p _ => le_add_of_nonneg_right (sq_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    have hmert := sum_inv_prime_ge hy1_e4
    linarith
  refine ⟨hblk1, hblk1.trans ?_⟩
  unfold sigma_sq_ell_j blockVar
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) (by norm_num)
  intro p hp
  unfold S_block at hp; simp only [↓reduceIte] at hp
  have hf := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hf.1).1,
    (Finset.mem_Icc.mp hf.1).2.trans (Nat.floor_mono (T_j_mono hℓ hT.le hL2_pos))⟩, hf.2⟩

/-- **`S01` `(0.1)` Variance Exponent Comparison:**
If `0 < L_δ`, `0 < σ²`, `(1/2) L_2 ≤ L_δ`, `2 σ² ≤ L_δ + E` (`E ≥ 0`), and `|u| ≤ A * L_2` (`A ≥ 0`),
then `-(u² / (2 σ²)) ≤ -(u² / L_δ) + 4 * A² * E`. -/
theorem neg_u_sq_div_two_sigma_sq_le {u L_δ σ_sq E L₂ A : ℝ}
    (hLδ : 0 < L_δ) (hσ : 0 < σ_sq) (hL2 : (1 / 2 : ℝ) * L₂ ≤ L_δ)
    (hE : 0 ≤ E) (h2σ : 2 * σ_sq ≤ L_δ + E) (hA : 0 ≤ A) (hu : |u| ≤ A * L₂) :
    -(u ^ 2 / (2 * σ_sq)) ≤ -(u ^ 2 / L_δ) + 4 * A ^ 2 * E := by
  have h1 : u ^ 2 / (L_δ + E) ≤ u ^ 2 / (2 * σ_sq) :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) h2σ
  have hdiff : u ^ 2 / L_δ - u ^ 2 / (L_δ + E) = u ^ 2 * E / (L_δ * (L_δ + E)) := by
    field_simp [hLδ.ne', (by linarith : L_δ + E ≠ 0)]; ring
  have hu_sq : u ^ 2 ≤ 4 * A ^ 2 * L_δ ^ 2 := by
    have h1' : |u| ≤ 2 * A * L_δ := hu.trans (by nlinarith)
    have h2' := pow_le_pow_left₀ (abs_nonneg u) h1' 2
    rw [sq_abs] at h2'; linarith [show (2 * A * L_δ) ^ 2 = 4 * A ^ 2 * L_δ ^ 2 by ring]
  have hfrac : u ^ 2 * E / (L_δ * (L_δ + E)) ≤ 4 * A ^ 2 * E := by
    rw [div_le_iff₀ (by positivity)]
    have hLsq : L_δ ^ 2 ≤ L_δ * (L_δ + E) := by nlinarith
    have h1' := mul_le_mul_of_nonneg_right hu_sq hE
    have h2' := mul_le_mul_of_nonneg_left hLsq (show 0 ≤ 4 * A ^ 2 * E by positivity)
    linarith [show 4 * A ^ 2 * E * L_δ ^ 2 = 4 * A ^ 2 * L_δ ^ 2 * E by ring]
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `(0.1)` variance comparison at `u = 10, L_δ = 20, σ² = 12, E = 4, L₂ = 20, A = 1`. -/
example :
    -((10 : ℝ) ^ 2 / (2 * 12)) ≤ -((10 : ℝ) ^ 2 / 20) + 4 * 1 ^ 2 * 4 :=
  neg_u_sq_div_two_sigma_sq_le (L₂ := 20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MicroWindow.SeamAB
