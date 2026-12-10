/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Localization.BFHBumpAux

/-!
# companion Localization — BFH §5 Polynomial Indicator Bump `D_{Δ, 2X}` & `P_m(z) = |D_m(z)|²`

100% pure-Mathlib proof of all BFH (5.4) indicator, upper-bound, and off-support exponential
decay properties for `bfhBumpPoly Δ X` and `bfhBumpSq Δ X` (`this-series`, Wave 2A-1):
1. `bfhBumpPoly_approx_gaussConv`: uniform approximation
   `|D_{Δ, 2X}(z) - c₀ · g_Δ(z)| ≤ ¼ exp(-Δ²)` on `[-2X, 2X]`.
2. `bfhBumpSq_ge_one_on_support`: `1 ≤ P_{Δ, 2X}(z)` on `[0, Δ⁻¹]`.
3. `bfhBumpSq_le_one_add_exp` & `bfhBumpSq_le_two`:
   `P_{Δ, 2X}(z) ≤ 1 + 5 exp(-Δ² / 2) ≤ 2` on `[-2X, 2X]`.
4. `bfhBumpSq_off_support_le`: `0 ≤ P_{Δ, 2X}(z) ≤ exp(-Δ²)` on
   `[-2X, 2X] \ [-Δ⁻⁴, Δ⁻¹ + Δ⁻⁴]`.
-/

set_option autoImplicit false

open scoped BigOperators Nat
open Complex Real Finset MeasureTheory Set Polynomial

namespace MicroWindow.Localization

noncomputable section

/-! ## 1. Taylor & Frequency Truncation Error Bounds on `[-2X, 2X]` -/

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b ∧
      ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨intervalIntegrable_const, by simp⟩
  | cons c t _ ih =>
    obtain ⟨hct, heq⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hc := hf c (Finset.mem_cons_self c t)
    simp_rw [Finset.sum_cons]
    exact ⟨hc.add hct, by rw [intervalIntegral.integral_add hc hct, heq]⟩

private lemma bfhBumpPoly_taylor_err_le {Δ X z : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X)
    (hz : |z| ≤ 2 * X) :
    |(bfhBumpPoly Δ X).eval z -
      (bfhNorm Δ / (2 * Real.pi)) * (∫ ξ in (-bfhFreqCut Δ)..(bfhFreqCut Δ),
        bfhFullIntegrand Δ z ξ).re| ≤
      (1 / 8 : ℝ) * Real.exp (-Δ ^ 2) := by
  have hΔpos : 0 < Δ := by linarith
  set R := bfhFreqCut Δ
  set σ := bfhSigma Δ
  set d := bfhDeg Δ X
  have hR_pos : 0 < R := by dsimp only [R, bfhFreqCut]; positivity
  have hc0_pos : 0 < bfhNorm Δ := by unfold bfhNorm; positivity
  have hc0_le2 : bfhNorm Δ ≤ 2 := by
    unfold bfhNorm; linarith [Real.exp_le_one_iff.mpr (show -Δ ^ 2 / 2 ≤ 0 by nlinarith)]
  have hpi_gt3 : (3 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
  have hpoly_int : (bfhBumpPoly Δ X).eval z =
      (bfhNorm Δ / (2 * Real.pi)) *
        (∫ ξ in (-R)..R,
          ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
            (∑ n ∈ Finset.range (d + 1), (Complex.I * (ξ : ℂ) * (z : ℂ)) ^ n / (n ! : ℂ)) *
            bfhWindowFourier Δ ξ).re := by
    rw [bfhBumpPoly_eval_eq_sum]
    have hterm_int : ∀ n : ℕ,
        IntervalIntegrable (fun ξ : ℝ =>
          ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
            ((Complex.I * (ξ : ℂ) * (z : ℂ)) ^ n / (n ! : ℂ)) * bfhWindowFourier Δ ξ) volume (-R) R :=
      fun n => Continuous.intervalIntegrable
        (((Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (((continuous_const.mul (continuous_id.pow 2)).div_const 2)))).mul
          ((((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).pow n).div_const _)).mul
          (continuous_bfhWindowFourier Δ)) (-R) R
    have hsum_int :
        ∫ ξ in (-R)..R,
          ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
            (∑ n ∈ Finset.range (d + 1), (Complex.I * (ξ : ℂ) * (z : ℂ)) ^ n / (n ! : ℂ)) *
            bfhWindowFourier Δ ξ =
        ∑ n ∈ Finset.range (d + 1),
          ((z ^ n : ℝ) : ℂ) * ∫ ξ in (-R)..R,
            ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
              ((Complex.I * (ξ : ℂ)) ^ n / (n ! : ℂ)) * bfhWindowFourier Δ ξ := by
      have hrew : (fun ξ : ℝ => ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
            (∑ n ∈ Finset.range (d + 1), (Complex.I * (ξ : ℂ) * (z : ℂ)) ^ n / (n ! : ℂ)) *
            bfhWindowFourier Δ ξ) =
          fun ξ : ℝ => ∑ n ∈ Finset.range (d + 1),
            ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
              ((Complex.I * (ξ : ℂ) * (z : ℂ)) ^ n / (n ! : ℂ)) * bfhWindowFourier Δ ξ := by
        ext ξ; rw [Finset.mul_sum, Finset.sum_mul]
      rw [hrew, (intervalIntegral_finset_sum_complex _ _ (-R) R fun n _ => hterm_int n).2]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      rw [mul_pow, Complex.ofReal_pow]; ring
    rw [hsum_int, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.re_ofReal_mul]
    unfold bfhBumpCoeff bfhWindowFourier
    change ((bfhNorm Δ / (2 * Real.pi)) * _) * z ^ n = _
    ring
  set A := 2 * X * R
  have hA_eq : A = 16 * X * Δ ^ 6 := by dsimp only [A, R, bfhFreqCut]; ring
  have hd1_gt : 200 * X * Δ ^ 8 < ((d + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (200 * X * Δ ^ 8)
  have h2A_le : 2 * A ≤ (d + 1 : ℝ) := by
    have hΔ2 : (100 : ℝ) ≤ Δ ^ 2 := by nlinarith
    have h8 : Δ ^ 8 = Δ ^ 6 * Δ ^ 2 := by ring
    have h1 : 2 * A ≤ 200 * X * Δ ^ 8 := by
      rw [hA_eq, h8]
      have hpos : 0 < X * Δ ^ 6 := mul_pos (by linarith) (pow_pos hΔpos 6)
      have h32 : (32 : ℝ) ≤ 200 * Δ ^ 2 := by linarith
      nlinarith
    have h2 : 200 * X * Δ ^ 8 < (d : ℝ) + 1 := by
      rwa [Nat.cast_add, Nat.cast_one] at hd1_gt
    linarith
  have htail_taylor : 2 * A ^ (d + 1) / ((d + 1)! : ℝ) ≤
      (1 / 100 : ℝ) * Real.exp (-2 * Δ ^ 2) / (1 + R) := by
    have hfac_lb := pow_div_exp_le_factorial (d + 1)
    have hratio : A / (((d + 1 : ℕ) : ℝ) / Real.exp 1) ≤ Real.exp (-5) := by
      have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he5_lt : Real.exp 5 < 200 := by
        have h1 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h1]
        have h2 : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by omega)
        norm_num at h2; linarith
      rw [Real.exp_neg, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      have hΔ2 : (100 : ℝ) ≤ Δ ^ 2 := by nlinarith
      have h8 : Δ ^ 8 = Δ ^ 6 * Δ ^ 2 := by ring
      have hpos6 : 0 < Δ ^ 6 := pow_pos hΔpos 6
      have h1 : A * Real.exp 1 * Real.exp 5 ≤ (16 * X * Δ ^ 6) * 3 * 200 := by
        rw [hA_eq]
        have hprod : Real.exp 1 * Real.exp 5 ≤ 3 * 200 :=
          mul_le_mul he_lt.le he5_lt.le (Real.exp_pos 5).le (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 16 * X * Δ ^ 6)
        linarith [hmul, show (16 * X * Δ ^ 6) * (Real.exp 1 * Real.exp 5) =
          16 * X * Δ ^ 6 * Real.exp 1 * Real.exp 5 by ring,
          show (16 * X * Δ ^ 6) * (3 * 200) = 16 * X * Δ ^ 6 * 3 * 200 by ring]
      have h2 : (16 * X * Δ ^ 6) * 3 * 200 ≤ 200 * X * Δ ^ 8 := by
        rw [h8]
        have hpos : 0 < X * Δ ^ 6 := mul_pos (by linarith) (pow_pos hΔpos 6)
        have h9600 : (9600 : ℝ) ≤ 200 * Δ ^ 2 := by linarith
        nlinarith
      have h4 : A * Real.exp 1 ≤ ((d + 1 : ℕ) : ℝ) * (Real.exp 5)⁻¹ := by
        rw [le_mul_inv_iff₀ (Real.exp_pos 5)]; linarith
      simpa [mul_comm, mul_left_comm, mul_assoc] using h4
    have hpow_le : A ^ (d + 1) / ((d + 1)! : ℝ) ≤ Real.exp (-5 * ((d + 1 : ℕ) : ℝ)) := by
      have hden_pos : 0 < (((d + 1 : ℕ) : ℝ) / Real.exp 1) ^ (d + 1) := by positivity
      calc A ^ (d + 1) / ((d + 1)! : ℝ)
          ≤ A ^ (d + 1) / (((d + 1 : ℕ) : ℝ) / Real.exp 1) ^ (d + 1) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hfac_lb
        _ = (A / (((d + 1 : ℕ) : ℝ) / Real.exp 1)) ^ (d + 1) := (div_pow _ _ _).symm
        _ ≤ (Real.exp (-5)) ^ (d + 1) := pow_le_pow_left₀ (by positivity) hratio _
        _ = Real.exp (-5 * ((d + 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hexp_dom : 200 * (1 + R) * Real.exp (2 * Δ ^ 2) ≤ Real.exp (5 * ((d + 1 : ℕ) : ℝ)) := by
      have h1 : 200 * (1 + R) ≤ Real.exp (2000 * Δ ^ 6) := by
        have h2 := Real.add_one_le_exp (2000 * Δ ^ 6)
        have h3 : (1 : ℝ) ≤ Δ ^ 6 := one_le_pow₀ (by linarith)
        dsimp only [R, bfhFreqCut]; linarith
      have hΔ2 : (100 : ℝ) ≤ Δ ^ 2 := by nlinarith
      have h8 : Δ ^ 8 = Δ ^ 6 * Δ ^ 2 := by ring
      have hΔ6 : Δ ^ 2 ≤ Δ ^ 6 := pow_le_pow_right₀ (by linarith) (by omega)
      have h5d : 2000 * Δ ^ 6 + 2 * Δ ^ 2 ≤ 5 * ((d + 1 : ℕ) : ℝ) := by
        have hpos6 : 0 < Δ ^ 6 := pow_pos hΔpos 6
        have h1000 : 2002 * Δ ^ 6 ≤ 1000 * (Δ ^ 6 * Δ ^ 2) := by nlinarith
        have hXmul : 1000 * (Δ ^ 6 * Δ ^ 2) ≤ 1000 * X * (Δ ^ 6 * Δ ^ 2) := by
          have : 0 ≤ 1000 * (Δ ^ 6 * Δ ^ 2) := by positivity
          nlinarith
        have hlt : 2000 * Δ ^ 6 + 2 * Δ ^ 2 ≤ 1000 * X * Δ ^ 8 := by rw [h8]; linarith
        linarith
      calc 200 * (1 + R) * Real.exp (2 * Δ ^ 2)
          ≤ Real.exp (2000 * Δ ^ 6) * Real.exp (2 * Δ ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (2000 * Δ ^ 6 + 2 * Δ ^ 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (5 * ((d + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr h5d
    have hstep : 2 * Real.exp (-5 * ((d + 1 : ℕ) : ℝ)) ≤
        (1 / 100 : ℝ) * Real.exp (-2 * Δ ^ 2) / (1 + R) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : 200 * (1 + R) * Real.exp (2 * Δ ^ 2) * Real.exp (-5 * ((d + 1 : ℕ) : ℝ)) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_right hexp_dom (Real.exp_pos (-5 * ((d + 1 : ℕ) : ℝ))).le
        rw [← Real.exp_add, show 5 * ((d + 1 : ℕ) : ℝ) + -5 * ((d + 1 : ℕ) : ℝ) = 0 by ring,
          Real.exp_zero] at h1
        exact h1
      have h2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-2 * Δ ^ 2)).le
      have hcancel : Real.exp (2 * Δ ^ 2) * Real.exp (-2 * Δ ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      have hre : 200 * (1 + R) * Real.exp (2 * Δ ^ 2) * Real.exp (-5 * ((d + 1 : ℕ) : ℝ)) *
          Real.exp (-2 * Δ ^ 2) =
          200 * (1 + R) * Real.exp (-5 * ((d + 1 : ℕ) : ℝ)) *
            (Real.exp (2 * Δ ^ 2) * Real.exp (-2 * Δ ^ 2)) := by ring
      rw [hre, hcancel, mul_one] at h2
      linarith [h2, show 2 * Real.exp (-5 * ((d + 1 : ℕ) : ℝ)) * (1 + R) * 100 =
        200 * (1 + R) * Real.exp (-5 * ((d + 1 : ℕ) : ℝ)) by ring]
    linarith [show 2 * A ^ (d + 1) / ((d + 1)! : ℝ) = 2 * (A ^ (d + 1) / ((d + 1)! : ℝ)) by ring]
  rw [hpoly_int, ← mul_sub, abs_mul, abs_of_pos (div_pos hc0_pos (by positivity)), ← Complex.sub_re]
  set D_int : ℂ := ∫ ξ in (-R)..R,
      ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
        ((∑ n ∈ Finset.range (d + 1), (Complex.I * (ξ : ℂ) * (z : ℂ)) ^ n / (n ! : ℂ)) -
          Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ))) * bfhWindowFourier Δ ξ
  have hdiff_eq :
      (∫ ξ in (-R)..R,
        ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
          (∑ n ∈ Finset.range (d + 1), (Complex.I * (ξ : ℂ) * (z : ℂ)) ^ n / (n ! : ℂ)) *
          bfhWindowFourier Δ ξ) -
      (∫ ξ in (-R)..R, bfhFullIntegrand Δ z ξ) = D_int := by
    have hsum_cont : Continuous (fun ξ : ℝ =>
        ∑ n ∈ Finset.range (d + 1), (Complex.I * (ξ : ℂ) * (z : ℂ)) ^ n / (n ! : ℂ)) := by
      have hgen : ∀ N : ℕ, Continuous (fun ξ : ℝ =>
          ∑ n ∈ Finset.range N, (Complex.I * (ξ : ℂ) * (z : ℂ)) ^ n / (n ! : ℂ)) := fun N => by
        induction N with
        | zero => simpa using continuous_const
        | succ k ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add ((((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).pow k).div_const _)
      exact hgen (d + 1)
    have h1 : IntervalIntegrable (fun ξ : ℝ => ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
        (∑ n ∈ Finset.range (d + 1), (Complex.I * (ξ : ℂ) * (z : ℂ)) ^ n / (n ! : ℂ)) *
        bfhWindowFourier Δ ξ) volume (-R) R := Continuous.intervalIntegrable
      (((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (((continuous_const.mul (continuous_id.pow 2)).div_const 2)))).mul hsum_cont).mul
        (continuous_bfhWindowFourier Δ)) (-R) R
    rw [← intervalIntegral.integral_sub h1 (integrable_bfhFullIntegrand hΔ z).intervalIntegrable]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    unfold bfhFullIntegrand; ring
  rw [hdiff_eq]
  have hnorm_bd : ‖D_int‖ ≤ (2 * (2 * A ^ (d + 1) / ((d + 1)! : ℝ))) * (2 * R) := by
    dsimp only [D_int]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * (2 * A ^ (d + 1) / ((d + 1)! : ℝ))) (a := -R) (b := R)
      (f := fun ξ : ℝ => ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
        ((∑ n ∈ Finset.range (d + 1), (Complex.I * (ξ : ℂ) * (z : ℂ)) ^ n / (n ! : ℂ)) -
          Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ))) * bfhWindowFourier Δ ξ)
      fun ξ hξ => by
        rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hξ
        have hξ_abs : |ξ| ≤ R := abs_le.mpr ⟨le_of_lt hξ.1, hξ.2⟩
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          norm_sub_rev]
        have hexp1 : Real.exp (-σ ^ 2 * ξ ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have hnn : 0 ≤ σ ^ 2 * ξ ^ 2 / 2 := div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
            linarith)
        have hw_le : ‖Complex.I * (ξ : ℂ) * (z : ℂ)‖ ≤ A := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          dsimp only [A]
          calc |ξ| * |z| ≤ R * (2 * X) := mul_le_mul hξ_abs hz (abs_nonneg z) hR_pos.le
            _ = 2 * X * R := by ring
        have ht := norm_cexp_sub_taylor_le (by positivity) hw_le h2A_le
        have h1 := mul_le_mul hexp1 ht (norm_nonneg _) zero_le_one
        have h2 := mul_le_mul h1 (bfhWindowFourier_norm_le hΔ ξ) (norm_nonneg _) (by positivity)
        linarith [h2, show 1 * (2 * A ^ (d + 1) / ((d + 1)! : ℝ)) * 2 =
          2 * (2 * A ^ (d + 1) / ((d + 1)! : ℝ)) by ring]
    have habs : |R - -R| = 2 * R := by rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
    rw [habs] at hbd; exact hbd
  have hre_bd : |D_int.re| ≤ (2 * (2 * A ^ (d + 1) / ((d + 1)! : ℝ))) * (2 * R) :=
    (Complex.abs_re_le_norm D_int).trans hnorm_bd
  have hexp_mono : Real.exp (-2 * Δ ^ 2) ≤ Real.exp (-Δ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hR_div : R / (1 + R) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hc_pi : bfhNorm Δ / (2 * Real.pi) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  calc bfhNorm Δ / (2 * Real.pi) * |D_int.re|
      ≤ (1 / 3 : ℝ) * ((2 * (2 * A ^ (d + 1) / ((d + 1)! : ℝ))) * (2 * R)) :=
        mul_le_mul hc_pi hre_bd (abs_nonneg _) (by norm_num)
    _ ≤ (1 / 3 : ℝ) * ((2 * ((1 / 100 : ℝ) * Real.exp (-2 * Δ ^ 2) / (1 + R))) * (2 * R)) := by gcongr
    _ = (4 / 300 : ℝ) * (R / (1 + R)) * Real.exp (-2 * Δ ^ 2) := by ring
    _ ≤ (4 / 300 : ℝ) * 1 * Real.exp (-Δ ^ 2) := by gcongr
    _ ≤ (1 / 8 : ℝ) * Real.exp (-Δ ^ 2) := by nlinarith [Real.exp_pos (-Δ ^ 2)]

private lemma bfhBumpPoly_freq_err_le {Δ : ℝ} (hΔ : 10 ≤ Δ) (z : ℝ) :
    |(bfhNorm Δ / (2 * Real.pi)) * (∫ ξ in (-bfhFreqCut Δ)..(bfhFreqCut Δ),
        bfhFullIntegrand Δ z ξ).re - bfhNorm Δ * bfhGaussConv Δ z| ≤
      (1 / 8 : ℝ) * Real.exp (-Δ ^ 2) := by
  have hΔpos : 0 < Δ := by linarith
  set R := bfhFreqCut Δ
  set σ := bfhSigma Δ
  have hR_pos : 0 < R := by dsimp only [R, bfhFreqCut]; positivity
  have hσ_pos : 0 < σ := by dsimp only [σ, bfhSigma]; positivity
  have hc0_pos : 0 < bfhNorm Δ := by unfold bfhNorm; positivity
  have hc0_le2 : bfhNorm Δ ≤ 2 := by
    unfold bfhNorm; linarith [Real.exp_le_one_iff.mpr (show -Δ ^ 2 / 2 ≤ 0 by nlinarith)]
  have hpi_gt3 : (3 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
  rw [bfhGaussConv_eq_fourier hΔ z]
  have hpull : bfhNorm Δ * ((1 / (2 * Real.pi)) * (∫ ξ : ℝ, bfhFullIntegrand Δ z ξ).re) =
      (bfhNorm Δ / (2 * Real.pi)) * (∫ ξ : ℝ, bfhFullIntegrand Δ z ξ).re := by ring
  rw [hpull, ← mul_sub, abs_mul, abs_of_pos (div_pos hc0_pos (by positivity)), ← Complex.sub_re]
  set C_int : ℂ := ∫ ξ in (Icc (-R) R)ᶜ, bfhFullIntegrand Δ z ξ
  have hsplit : (∫ ξ in (-R)..R, bfhFullIntegrand Δ z ξ) -
      (∫ ξ : ℝ, bfhFullIntegrand Δ z ξ) = -C_int := by
    have h1 : (∫ ξ in (-R)..R, bfhFullIntegrand Δ z ξ) =
        ∫ ξ in Icc (-R) R, bfhFullIntegrand Δ z ξ := by
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [h1, ← integral_add_compl measurableSet_Icc (integrable_bfhFullIntegrand hΔ z)]; ring
  rw [hsplit, Complex.neg_re, abs_neg]
  have hnorm_compl :
      ‖C_int‖ ≤ 2 * ((1 / ((σ ^ 2 / 2) * R)) * Real.exp (-(σ ^ 2 / 2) * R ^ 2)) := by
    dsimp only [C_int]
    have h1 : ‖∫ ξ in (Icc (-R) R)ᶜ, bfhFullIntegrand Δ z ξ‖ ≤
        ∫ ξ in (Icc (-R) R)ᶜ, ‖bfhFullIntegrand Δ z ξ‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have h2 : ∫ ξ in (Icc (-R) R)ᶜ, ‖bfhFullIntegrand Δ z ξ‖ ≤
        ∫ ξ in (Icc (-R) R)ᶜ, 2 * Real.exp (-(σ ^ 2 / 2) * ξ ^ 2) := by
      refine setIntegral_mono_on (integrable_bfhFullIntegrand hΔ z).norm.integrableOn
        ((integrable_exp_neg_mul_sq (by positivity)).const_mul 2).integrableOn
        measurableSet_Icc.compl fun ξ _ => ?_
      unfold bfhFullIntegrand
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        show Complex.I * (ξ : ℂ) * (z : ℂ) = (((ξ * z : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have h2' := mul_le_mul_of_nonneg_left (bfhWindowFourier_norm_le hΔ ξ)
        (Real.exp_pos (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2)).le
      have heq : -(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2 = -(σ ^ 2 / 2) * ξ ^ 2 := by ring
      rw [heq] at h2' ⊢; linarith
    rw [MeasureTheory.integral_const_mul] at h2
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left
      (integral_exp_neg_mul_sq_compl_Icc_le (by positivity) hR_pos) (by norm_num))
  have hre_bd : |C_int.re| ≤ 2 * ((1 / ((σ ^ 2 / 2) * R)) * Real.exp (-(σ ^ 2 / 2) * R ^ 2)) :=
    (Complex.abs_re_le_norm C_int).trans hnorm_compl
  have hsigR : -(σ ^ 2 / 2) * R ^ 2 = -2 * Δ ^ 2 := by
    dsimp only [σ, R, bfhSigma, bfhFreqCut]; field_simp [hΔpos.ne']; ring
  have hpref : 2 * (1 / ((σ ^ 2 / 2) * R)) = 8 * Δ ^ 4 := by
    dsimp only [σ, R, bfhSigma, bfhFreqCut]; field_simp [hΔpos.ne']; ring
  have hre_bd' : |C_int.re| ≤ 8 * Δ ^ 4 * Real.exp (-2 * Δ ^ 2) := by
    rw [hsigR] at hre_bd
    have halg : 2 * (1 / ((σ ^ 2 / 2) * R) * Real.exp (-2 * Δ ^ 2)) =
        (2 * (1 / ((σ ^ 2 / 2) * R))) * Real.exp (-2 * Δ ^ 2) := by ring
    rw [halg, hpref] at hre_bd; exact hre_bd
  have hΔ4_exp : 8 * Δ ^ 4 * Real.exp (-Δ ^ 2) ≤ 1 / 4 := by
    have hpow := Real.pow_div_factorial_le_exp (Δ ^ 2) (sq_nonneg Δ) 4
    have hΔ8 : 32 * Δ ^ 4 ≤ (Δ ^ 2) ^ 4 / 24 := by
      have hΔ4 : (10000 : ℝ) ≤ Δ ^ 4 := by
        calc (10000 : ℝ) = (10 : ℝ) ^ 4 := by norm_num
          _ ≤ Δ ^ 4 := pow_le_pow_left₀ (by norm_num) hΔ 4
      have hpow_eq : (Δ ^ 2) ^ 4 = Δ ^ 4 * Δ ^ 4 := by ring
      rw [hpow_eq]; nlinarith [pow_pos hΔpos 4]
    have h32 : 32 * Δ ^ 4 ≤ Real.exp (Δ ^ 2) := by
      have h4fac : ((4 ! : ℕ) : ℝ) = 24 := by norm_num
      rw [h4fac] at hpow; linarith
    have hmul := mul_le_mul_of_nonneg_right h32 (Real.exp_pos (-Δ ^ 2)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
  have hc_pi : bfhNorm Δ / (2 * Real.pi) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hsplit_exp : Real.exp (-2 * Δ ^ 2) = Real.exp (-Δ ^ 2) * Real.exp (-Δ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc bfhNorm Δ / (2 * Real.pi) * |C_int.re|
      ≤ (1 / 3 : ℝ) * (8 * Δ ^ 4 * Real.exp (-2 * Δ ^ 2)) :=
        mul_le_mul hc_pi hre_bd' (abs_nonneg _) (by norm_num)
    _ = (1 / 3 : ℝ) * ((8 * Δ ^ 4 * Real.exp (-Δ ^ 2)) * Real.exp (-Δ ^ 2)) := by
        rw [hsplit_exp]; ring
    _ ≤ (1 / 3 : ℝ) * ((1 / 4 : ℝ) * Real.exp (-Δ ^ 2)) := by gcongr
    _ ≤ (1 / 8 : ℝ) * Real.exp (-Δ ^ 2) := by nlinarith [Real.exp_pos (-Δ ^ 2)]

/-- Uniform approximation of `bfhNorm Δ * bfhGaussConv Δ z` by `(bfhBumpPoly Δ X).eval z` on `[-2X, 2X]`. -/
theorem bfhBumpPoly_approx_gaussConv {Δ X z : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X)
    (hz : |z| ≤ 2 * X) :
    |(bfhBumpPoly Δ X).eval z - bfhNorm Δ * bfhGaussConv Δ z| ≤ (1 / 4 : ℝ) * Real.exp (-Δ ^ 2) := by
  have h1 := bfhBumpPoly_taylor_err_le hΔ hX hz
  have h2 := bfhBumpPoly_freq_err_le hΔ z
  have htri := abs_add_le
    ((bfhBumpPoly Δ X).eval z -
      (bfhNorm Δ / (2 * Real.pi)) * (∫ ξ in (-bfhFreqCut Δ)..(bfhFreqCut Δ), bfhFullIntegrand Δ z ξ).re)
    ((bfhNorm Δ / (2 * Real.pi)) * (∫ ξ in (-bfhFreqCut Δ)..(bfhFreqCut Δ), bfhFullIntegrand Δ z ξ).re -
      bfhNorm Δ * bfhGaussConv Δ z)
  have heq : ((bfhBumpPoly Δ X).eval z -
        (bfhNorm Δ / (2 * Real.pi)) * (∫ ξ in (-bfhFreqCut Δ)..(bfhFreqCut Δ), bfhFullIntegrand Δ z ξ).re) +
      ((bfhNorm Δ / (2 * Real.pi)) * (∫ ξ in (-bfhFreqCut Δ)..(bfhFreqCut Δ), bfhFullIntegrand Δ z ξ).re -
        bfhNorm Δ * bfhGaussConv Δ z) =
      (bfhBumpPoly Δ X).eval z - bfhNorm Δ * bfhGaussConv Δ z := by ring
  rw [heq] at htri; linarith

/-! ## 2. Pointwise Properties of `bfhGaussConv` & Main BFH (5.4) Theorems for `bfhBumpSq` -/

private lemma gaussKernel_full_integral {σ : ℝ} (hσ : 0 < σ) :
    ∫ u : ℝ, (1 / (Real.sqrt (2 * Real.pi) * σ)) *
      Real.exp (-(1 / (2 * σ ^ 2)) * u ^ 2) = 1 := by
  rw [MeasureTheory.integral_const_mul, integral_gaussian]
  have hsq : Real.sqrt (Real.pi / (1 / (2 * σ ^ 2))) = Real.sqrt (2 * Real.pi) * σ := by
    rw [div_eq_mul_inv, inv_div, div_one,
      show Real.pi * (2 * σ ^ 2) = (2 * Real.pi) * σ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hsq]
  have hne : Real.sqrt (2 * Real.pi) * σ ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hσ.ne'
  field_simp [hne]

private lemma gaussKernel_tail_bound {Δ : ℝ} (hΔ : 10 ≤ Δ) :
    ∫ u in (Icc (-bfhHalfMargin Δ) (bfhHalfMargin Δ))ᶜ,
      (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
        Real.exp (-(1 / (2 * (bfhSigma Δ) ^ 2)) * u ^ 2) ≤ Real.exp (-2 * Δ ^ 2) := by
  have hΔpos : 0 < Δ := by linarith
  have hσ : 0 < bfhSigma Δ := by unfold bfhSigma; positivity
  have hh : 0 < bfhHalfMargin Δ := by unfold bfhHalfMargin; positivity
  rw [MeasureTheory.integral_const_mul]
  have htail := integral_exp_neg_mul_sq_compl_Icc_le
    (a := 1 / (2 * (bfhSigma Δ) ^ 2)) (R := bfhHalfMargin Δ) (by positivity) hh
  have hexp_eq : -(1 / (2 * (bfhSigma Δ) ^ 2)) * (bfhHalfMargin Δ) ^ 2 = -2 * Δ ^ 2 := by
    unfold bfhHalfMargin bfhSigma; field_simp [hΔpos.ne']; ring
  have hpref : (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
      (1 / (1 / (2 * (bfhSigma Δ) ^ 2) * bfhHalfMargin Δ)) ≤ 1 := by
    have hsimp : (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
          (1 / (1 / (2 * (bfhSigma Δ) ^ 2) * bfhHalfMargin Δ)) =
        1 / (Real.sqrt (2 * Real.pi) * Δ) := by
      unfold bfhHalfMargin bfhSigma; field_simp [hΔpos.ne']; ring
    rw [hsimp, div_le_one (by positivity)]
    have hpi_gt3 : (3 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
    have hsq1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    nlinarith
  rw [hexp_eq] at htail
  calc (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) * _
      ≤ (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
          (1 / (1 / (2 * (bfhSigma Δ) ^ 2) * bfhHalfMargin Δ) * Real.exp (-2 * Δ ^ 2)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = ((1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
          (1 / (1 / (2 * (bfhSigma Δ) ^ 2) * bfhHalfMargin Δ))) * Real.exp (-2 * Δ ^ 2) := by ring
    _ ≤ 1 * Real.exp (-2 * Δ ^ 2) := mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
    _ = Real.exp (-2 * Δ ^ 2) := one_mul _

lemma bfhGaussConv_nonneg {Δ : ℝ} (hΔ : 10 ≤ Δ) (z : ℝ) : 0 ≤ bfhGaussConv Δ z := by
  have hΔpos : 0 < Δ := by linarith
  have hh : 0 < bfhHalfMargin Δ := by unfold bfhHalfMargin; positivity
  have hσ : 0 < bfhSigma Δ := by unfold bfhSigma; positivity
  unfold bfhGaussConv
  exact intervalIntegral.integral_nonneg (by linarith [inv_pos.mpr hΔpos]) fun _ _ => by positivity

lemma bfhGaussConv_le_one {Δ : ℝ} (hΔ : 10 ≤ Δ) (z : ℝ) : bfhGaussConv Δ z ≤ 1 := by
  have hΔpos : 0 < Δ := by linarith
  have hh : 0 < bfhHalfMargin Δ := by unfold bfhHalfMargin; positivity
  have hσ : 0 < bfhSigma Δ := by unfold bfhSigma; positivity
  unfold bfhGaussConv
  rw [intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hΔpos])]
  let K : ℝ → ℝ := fun u =>
    (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
      Real.exp (-(1 / (2 * (bfhSigma Δ) ^ 2)) * u ^ 2)
  have hK_int : Integrable K volume := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have heq : (fun y : ℝ => (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
        Real.exp (-(z - y) ^ 2 / (2 * (bfhSigma Δ) ^ 2))) = fun y => K (z - y) := by
    ext y; dsimp only [K]; congr 2; ring
  rw [heq]
  have hmono := MeasureTheory.setIntegral_le_integral
    (s := Ioc (-bfhHalfMargin Δ) (Δ⁻¹ + bfhHalfMargin Δ)) (hK_int.comp_sub_left z)
    (Filter.Eventually.of_forall fun _ => by dsimp only [K]; positivity)
  have hfull : ∫ y : ℝ, K (z - y) = 1 := by
    rw [MeasureTheory.integral_sub_left_eq_self K volume z]; exact gaussKernel_full_integral hσ
  linarith

lemma bfhGaussConv_ge_on_support {Δ z : ℝ} (hΔ : 10 ≤ Δ) (hz : z ∈ Set.Icc 0 Δ⁻¹) :
    1 - Real.exp (-2 * Δ ^ 2) ≤ bfhGaussConv Δ z := by
  have hΔpos : 0 < Δ := by linarith
  have hσ : 0 < bfhSigma Δ := by unfold bfhSigma; positivity
  set h := bfhHalfMargin Δ
  have hh : 0 < h := by dsimp only [h, bfhHalfMargin]; positivity
  unfold bfhGaussConv
  rw [intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hΔpos])]
  let K : ℝ → ℝ := fun u =>
    (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
      Real.exp (-(1 / (2 * (bfhSigma Δ) ^ 2)) * u ^ 2)
  have hK_int : Integrable K volume := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hsub_set : Icc (z - h) (z + h) ⊆ Icc (-h) (Δ⁻¹ + h) := fun y hy =>
    ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩
  have hshift : ∫ y in Icc (z - h) (z + h), K (z - y) = ∫ u in Icc (-h) h, K u := by
    have h1 := MeasureTheory.integral_sub_left_eq_self (fun u => (Icc (-h) h).indicator K u) volume z
    have hind : (fun y : ℝ => (Icc (-h) h).indicator K (z - y)) =
        (Icc (z - h) (z + h)).indicator (fun y => K (z - y)) := by
      ext y; by_cases hy : z - y ∈ Icc (-h) h
      · have hy' : y ∈ Icc (z - h) (z + h) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        simp [hy, hy']
      · have hy' : y ∉ Icc (z - h) (z + h) := fun h' => hy ⟨by linarith [h'.2], by linarith [h'.1]⟩
        simp [hy, hy']
    rw [hind, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_indicator measurableSet_Icc] at h1
    exact h1
  have heq : (fun y : ℝ => (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
        Real.exp (-(z - y) ^ 2 / (2 * (bfhSigma Δ) ^ 2))) = fun y => K (z - y) := by
    ext y; dsimp only [K]; congr 2; ring
  rw [heq, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hge1 : ∫ u in Icc (-h) h, K u ≤ ∫ y in Icc (-h) (Δ⁻¹ + h), K (z - y) := by
    rw [← hshift]
    exact MeasureTheory.setIntegral_mono_set (hK_int.comp_sub_left z).integrableOn
      (Filter.Eventually.of_forall fun _ => by dsimp only [K]; positivity)
      (Filter.Eventually.of_forall hsub_set)
  have hsum := MeasureTheory.integral_add_compl (s := Icc (-h) h) measurableSet_Icc hK_int
  have hfull : ∫ u : ℝ, K u = 1 := gaussKernel_full_integral hσ
  have hcompl : ∫ u in (Icc (-h) h)ᶜ, K u ≤ Real.exp (-2 * Δ ^ 2) := gaussKernel_tail_bound hΔ
  linarith

lemma bfhGaussConv_le_off_support {Δ z : ℝ} (hΔ : 10 ≤ Δ)
    (hz : z ∉ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))) :
    bfhGaussConv Δ z ≤ Real.exp (-2 * Δ ^ 2) := by
  have hΔpos : 0 < Δ := by linarith
  have hσ : 0 < bfhSigma Δ := by unfold bfhSigma; positivity
  set h := bfhHalfMargin Δ
  have hh : 0 < h := by dsimp only [h, bfhHalfMargin]; positivity
  have hh_eq : 2 * h = Δ ^ (-4 : ℤ) := by
    dsimp only [h, bfhHalfMargin]; rw [zpow_neg]; norm_cast; field_simp [hΔpos.ne']
  unfold bfhGaussConv
  rw [intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hΔpos]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  let K : ℝ → ℝ := fun u =>
    (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
      Real.exp (-(1 / (2 * (bfhSigma Δ) ^ 2)) * u ^ 2)
  have hK_int : Integrable K volume := (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hdisj : ∀ y ∈ Icc (-h) (Δ⁻¹ + h), z - y ∈ (Icc (-h) h)ᶜ := fun y hy hmem =>
    hz (by rw [← hh_eq]; exact ⟨by linarith [hy.1, hmem.1], by linarith [hy.2, hmem.2]⟩)
  have hshift : ∫ y in Icc (-h) (Δ⁻¹ + h), K (z - y) ≤ ∫ u in (Icc (-h) h)ᶜ, K u := by
    have h1 := MeasureTheory.integral_sub_left_eq_self (fun u => ((Icc (-h) h)ᶜ).indicator K u) volume z
    rw [MeasureTheory.integral_indicator measurableSet_Icc.compl] at h1
    rw [← h1, ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_mono
      ((hK_int.comp_sub_left z).indicator measurableSet_Icc)
      ((hK_int.indicator measurableSet_Icc.compl).comp_sub_left z) fun y => ?_
    by_cases hy : y ∈ Icc (-h) (Δ⁻¹ + h)
    · simp [hy, hdisj y hy]
    · simp only [Set.indicator_of_notMem hy]
      by_cases hzy : z - y ∈ (Icc (-h) h)ᶜ
      · simp only [Set.indicator_of_mem hzy]; dsimp only [K]; positivity
      · simp [hzy]
  have heq : (fun y : ℝ => (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
        Real.exp (-(z - y) ^ 2 / (2 * (bfhSigma Δ) ^ 2))) = fun y => K (z - y) := by
    ext y; dsimp only [K]; congr 2; ring
  rw [heq]
  exact hshift.trans (gaussKernel_tail_bound hΔ)

lemma bfhBumpSq_eval (Δ X z : ℝ) :
    (bfhBumpSq Δ X).eval z = ((bfhBumpPoly Δ X).eval z) ^ 2 := by
  unfold bfhBumpSq; simp

lemma bfhBumpSq_nonneg (Δ X z : ℝ) : 0 ≤ (bfhBumpSq Δ X).eval z := by
  rw [bfhBumpSq_eval]; exact sq_nonneg _

private lemma exp_neg_half_sq_le_inv_50 {Δ : ℝ} (hΔ : 10 ≤ Δ) :
    Real.exp (-Δ ^ 2 / 2) ≤ 1 / 50 := by
  have h1 : (50 : ℝ) ≤ Real.exp (Δ ^ 2 / 2) := by
    have h2 := Real.add_one_le_exp (Δ ^ 2 / 2)
    have h3 : (100 : ℝ) ≤ Δ ^ 2 := by nlinarith
    linarith
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-Δ ^ 2 / 2)).le
  rw [← Real.exp_add, show Δ ^ 2 / 2 + -Δ ^ 2 / 2 = 0 by ring, Real.exp_zero] at hmul
  linarith

/-- **BFH (5.4) Support Lower Bound:** for `z ∈ [0, Δ⁻¹]`, `1 ≤ P_{Δ, 2X}(z)`. -/
theorem bfhBumpSq_ge_one_on_support {Δ X z : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X)
    (hz : z ∈ Set.Icc 0 Δ⁻¹) :
    1 ≤ (bfhBumpSq Δ X).eval z := by
  have hΔpos : 0 < Δ := by linarith
  have hz_abs : |z| ≤ 2 * X := by
    rw [abs_of_nonneg hz.1]
    have : Δ⁻¹ ≤ 1 := by rw [inv_le_one₀ hΔpos]; linarith
    linarith [hz.2]
  have happ := bfhBumpPoly_approx_gaussConv hΔ hX hz_abs
  have hg := bfhGaussConv_ge_on_support hΔ hz
  have hc0_pos : 0 < bfhNorm Δ := by unfold bfhNorm; positivity
  have hsmall := exp_neg_half_sq_le_inv_50 hΔ
  have he1 : Real.exp (-Δ ^ 2) ≤ (1 / 4 : ℝ) * Real.exp (-Δ ^ 2 / 2) := by
    have hsplit : Real.exp (-Δ ^ 2) = Real.exp (-Δ ^ 2 / 2) * Real.exp (-Δ ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]; nlinarith [Real.exp_pos (-Δ ^ 2 / 2)]
  have he2 : Real.exp (-2 * Δ ^ 2) ≤ (1 / 4 : ℝ) * Real.exp (-Δ ^ 2 / 2) :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans he1
  have hD_ge1 : 1 ≤ (bfhBumpPoly Δ X).eval z := by
    have h1 := (abs_le.mp happ).1
    have hprod : bfhNorm Δ * (1 - Real.exp (-2 * Δ ^ 2)) ≤ bfhNorm Δ * bfhGaussConv Δ z :=
      mul_le_mul_of_nonneg_left hg hc0_pos.le
    have h2 : 1 + (1 / 2 : ℝ) * Real.exp (-Δ ^ 2 / 2) ≤
        bfhNorm Δ * (1 - Real.exp (-2 * Δ ^ 2)) := by
      unfold bfhNorm
      nlinarith [he2, hsmall, Real.exp_pos (-2 * Δ ^ 2), Real.exp_pos (-Δ ^ 2 / 2)]
    linarith [h1, hprod, h2, he1, Real.exp_pos (-Δ ^ 2 / 2)]
  rw [bfhBumpSq_eval]
  nlinarith

/-- **BFH (5.4) Sharp Upper Bound on `[-2X, 2X]`:**
`P_{Δ, 2X}(z) ≤ 1 + 5 exp(-Δ² / 2)` (eliminating `2^ℓ` blowup in multi-block products!). -/
theorem bfhBumpSq_le_one_add_exp {Δ X z : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X)
    (hz : |z| ≤ 2 * X) :
    (bfhBumpSq Δ X).eval z ≤ 1 + 5 * Real.exp (-Δ ^ 2 / 2) := by
  have happ := bfhBumpPoly_approx_gaussConv hΔ hX hz
  have hg_nn := bfhGaussConv_nonneg hΔ z
  have hg_le := bfhGaussConv_le_one hΔ z
  have hc0_pos : 0 < bfhNorm Δ := by unfold bfhNorm; positivity
  have he1 : Real.exp (-Δ ^ 2) ≤ Real.exp (-Δ ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hsmall := exp_neg_half_sq_le_inv_50 hΔ
  have hD_abs : |(bfhBumpPoly Δ X).eval z| ≤ 1 + 2 * Real.exp (-Δ ^ 2 / 2) := by
    have hlo := (abs_le.mp happ).1
    have hhi := (abs_le.mp happ).2
    have hprod_nn : 0 ≤ bfhNorm Δ * bfhGaussConv Δ z := mul_nonneg hc0_pos.le hg_nn
    have hprod_le : bfhNorm Δ * bfhGaussConv Δ z ≤ 1 + Real.exp (-Δ ^ 2 / 2) := by
      have hmul : bfhNorm Δ * bfhGaussConv Δ z ≤ bfhNorm Δ * 1 :=
        mul_le_mul_of_nonneg_left hg_le hc0_pos.le
      have hmul' : bfhNorm Δ * bfhGaussConv Δ z ≤ bfhNorm Δ := by linarith
      simpa only [bfhNorm] using hmul'
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (-Δ ^ 2 / 2)]
  rw [bfhBumpSq_eval, ← sq_abs]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hD_abs 2
  nlinarith [Real.exp_pos (-Δ ^ 2 / 2), hsmall]

/-- **BFH (5.4) Global Upper Bound on `[-2X, 2X]`:** `P_{Δ, 2X}(z) ≤ 2`. -/
theorem bfhBumpSq_le_two {Δ X z : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) (hz : |z| ≤ 2 * X) :
    (bfhBumpSq Δ X).eval z ≤ 2 := by
  linarith [bfhBumpSq_le_one_add_exp hΔ hX hz, exp_neg_half_sq_le_inv_50 hΔ]

/-- **BFH (5.4) Off-Support Exponential Decay on `[-2X, 2X]`:**
for `z ∈ [-2X, 2X] \ [-Δ⁻⁴, Δ⁻¹ + Δ⁻⁴]`, `0 ≤ P_{Δ, 2X}(z) ≤ exp(-Δ²)`. -/
theorem bfhBumpSq_off_support_le {Δ X z : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X)
    (hz : |z| ≤ 2 * X) (hoff : z ∉ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))) :
    0 ≤ (bfhBumpSq Δ X).eval z ∧ (bfhBumpSq Δ X).eval z ≤ Real.exp (-Δ ^ 2) := by
  refine ⟨bfhBumpSq_nonneg Δ X z, ?_⟩
  have happ := bfhBumpPoly_approx_gaussConv hΔ hX hz
  have hg_nn := bfhGaussConv_nonneg hΔ z
  have hg_off := bfhGaussConv_le_off_support hΔ hoff
  have hc0_pos : 0 < bfhNorm Δ := by unfold bfhNorm; positivity
  have hc0_le2 : bfhNorm Δ ≤ 2 := by
    unfold bfhNorm; linarith [Real.exp_le_one_iff.mpr (show -Δ ^ 2 / 2 ≤ 0 by nlinarith)]
  have hsmall := exp_neg_half_sq_le_inv_50 hΔ
  have he2 : Real.exp (-2 * Δ ^ 2) ≤ (1 / 4 : ℝ) * Real.exp (-Δ ^ 2 / 2) := by
    have h1 : Real.exp (-2 * Δ ^ 2) ≤ Real.exp (-Δ ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hsplit : Real.exp (-Δ ^ 2) = Real.exp (-Δ ^ 2 / 2) * Real.exp (-Δ ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at h1; nlinarith [Real.exp_pos (-Δ ^ 2 / 2)]
  have he1 : Real.exp (-Δ ^ 2) ≤ Real.exp (-Δ ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hD_abs : |(bfhBumpPoly Δ X).eval z| ≤ Real.exp (-Δ ^ 2 / 2) := by
    have hlo := (abs_le.mp happ).1
    have hhi := (abs_le.mp happ).2
    have hprod_le : bfhNorm Δ * bfhGaussConv Δ z ≤ 2 * Real.exp (-2 * Δ ^ 2) :=
      mul_le_mul hc0_le2 hg_off hg_nn (by norm_num)
    have hprod_nn : 0 ≤ bfhNorm Δ * bfhGaussConv Δ z := mul_nonneg hc0_pos.le hg_nn
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (-Δ ^ 2 / 2)]
  rw [bfhBumpSq_eval, ← sq_abs]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hD_abs 2
  have hexp_sq : (Real.exp (-Δ ^ 2 / 2)) ^ 2 = Real.exp (-Δ ^ 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: at `Δ = 10, X = 1`, `P_{10, 2}(0) ≥ 1`, `P_{10, 2}(0) ≤ 2`,
and `P_{10, 2}(1) ≤ exp(-100)`. -/
example :
    1 ≤ (bfhBumpSq 10 1).eval 0 ∧
    (bfhBumpSq 10 1).eval 0 ≤ 2 ∧
    (bfhBumpSq 10 1).eval 1 ≤ Real.exp (-(10 : ℝ) ^ 2) := by
  refine ⟨bfhBumpSq_ge_one_on_support (by norm_num) (by norm_num) ⟨le_rfl, by norm_num⟩,
    bfhBumpSq_le_two (by norm_num) (by norm_num) (by norm_num), ?_⟩
  refine (bfhBumpSq_off_support_le (by norm_num) (by norm_num) (by norm_num) ?_).2
  intro hmem
  have hhi := hmem.2
  norm_num at hhi

end MicroWindow.Localization
