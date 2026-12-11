/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.PerfBoxEnergy
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Paper B2-2A (`this-series`) — Complex Fejér Kernel, `boxFourierCoeff`, & 6-Wall Spec

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions):
1. `fejer_complex_exp_integral` & `norm_fejer_complex_exp_integral_le` (`≤ 40 / (1 + (w.im / (2 log 2))²)`);
2. `norm_omega_avg_cexp_le` (`≤ 8 M_ω / (1 + ω_m |z.im|)` on `[ω_m / 2, ω_m]`);
3. `boxFourierCoeff`, `continuous_boxFourierCoeff`, and exact Fubini identity `boxContourIntegral_eq_fourier`;
4. `fejerBoxCross`, `fejerBoxCrossOmegaAvg`, and the shared 6-wall decomposition (`boxWallPiece`,
   `boxWallAmp`, `boxWallSpec_bounds`) consumed by both `PerfBoxFourierFixed` and `PerfBoxFourierOmega`.
-/

set_option autoImplicit false

open scoped BigOperators Topology ComplexConjugate
open Real Complex MeasureTheory Set Filter Finset Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1 ZeroHardGapAH.PureAHBase MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

/-! ## 1. Exact Complex Fejér Kernel & `ω`-Averaged Exponential Decay -/

private lemma fejer_half_left (w : ℂ) (hw : w ≠ 0) :
    ∫ y in (0 : ℝ)..(1 / 2 : ℝ), ((4 * y : ℝ) : ℂ) * Complex.exp (w * (y : ℂ)) =
      4 * ((w / 2 - 1) * Complex.exp (w / 2) + 1) / w ^ 2 := by
  let F : ℝ → ℂ := fun y => 4 * (w * (y : ℂ) - 1) * Complex.exp (w * (y : ℂ)) / w ^ 2
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ),
      HasDerivAt F (((4 * y : ℝ) : ℂ) * Complex.exp (w * (y : ℂ))) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => w * (t : ℂ) - 1) w y := by
      simpa using (h1.const_mul w).sub_const (1 : ℂ)
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (w * (t : ℂ)))
        (Complex.exp (w * (y : ℂ)) * w) y := by
      simpa using (h1.const_mul w).cexp
    have h4 : HasDerivAt (fun t : ℝ => 4 * (w * (t : ℂ) - 1) * Complex.exp (w * (t : ℂ)))
        ((4 * w) * Complex.exp (w * (y : ℂ)) +
          4 * (w * (y : ℂ) - 1) * (Complex.exp (w * (y : ℂ)) * w)) y :=
      (h2.const_mul (4 : ℂ)).mul h3
    convert h4.div_const (w ^ 2) using 1
    push_cast; field_simp [hw]; ring
  have hcont : Continuous (fun y : ℝ => ((4 * y : ℝ) : ℂ) * Complex.exp (w * (y : ℂ))) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [F]; push_cast; rw [mul_zero, Complex.exp_zero]; field_simp [hw]; ring

private lemma fejer_half_right (w : ℂ) (hw : w ≠ 0) :
    ∫ y in (1 / 2 : ℝ)..(1 : ℝ), ((4 - 4 * y : ℝ) : ℂ) * Complex.exp (w * (y : ℂ)) =
      4 * (Complex.exp w - (w / 2 + 1) * Complex.exp (w / 2)) / w ^ 2 := by
  let F : ℝ → ℂ := fun y => 4 * (w * (1 - (y : ℂ)) + 1) * Complex.exp (w * (y : ℂ)) / w ^ 2
  have hderiv : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) (1 : ℝ),
      HasDerivAt F (((4 - 4 * y : ℝ) : ℂ) * Complex.exp (w * (y : ℂ))) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => w * (1 - (t : ℂ)) + 1) (-w) y := by
      have hsub : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ)) (-1) y := by
        simpa using (hasDerivAt_const y (1 : ℂ)).fun_sub h1
      simpa using (hsub.const_mul w).add_const (1 : ℂ)
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (w * (t : ℂ)))
        (Complex.exp (w * (y : ℂ)) * w) y := by
      simpa using (h1.const_mul w).cexp
    have h4 : HasDerivAt (fun t : ℝ => 4 * (w * (1 - (t : ℂ)) + 1) * Complex.exp (w * (t : ℂ)))
        ((4 * (-w)) * Complex.exp (w * (y : ℂ)) +
          4 * (w * (1 - (y : ℂ)) + 1) * (Complex.exp (w * (y : ℂ)) * w)) y :=
      (h2.const_mul (4 : ℂ)).mul h3
    convert h4.div_const (w ^ 2) using 1
    push_cast; field_simp [hw]; ring
  have hcont : Continuous (fun y : ℝ => ((4 - 4 * y : ℝ) : ℂ) * Complex.exp (w * (y : ℂ))) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_id))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp only [F]; push_cast; field_simp [hw]; ring

/-- **Closed-Form Complex Fejér Exponential Integral:**
For every `w ∈ ℂ \ {0}`,
`∫ y in 0..1, (fejerWindow y : ℂ) * exp (w * y) = 4 * (exp (w / 2) - 1)² / w²`. -/
theorem fejer_complex_exp_integral {w : ℂ} (hw : w ≠ 0) :
    ∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * Complex.exp (w * (y : ℂ)) =
      4 * (Complex.exp (w / 2) - 1) ^ 2 / w ^ 2 := by
  have hcont : Continuous (fun y : ℝ => (fejerWindow y : ℂ) * Complex.exp (w * (y : ℂ))) :=
    (Complex.continuous_ofReal.comp continuous_fejerWindow).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have hL : ∫ y in (0 : ℝ)..(1 / 2 : ℝ), (fejerWindow y : ℂ) * Complex.exp (w * (y : ℂ)) =
      ∫ y in (0 : ℝ)..(1 / 2 : ℝ), ((4 * y : ℝ) : ℂ) * Complex.exp (w * (y : ℂ)) :=
    intervalIntegral.integral_congr fun y hy => by
      rw [Set.uIcc_of_le (by norm_num)] at hy; rw [fejerWindow_eq_four_mul hy.1 hy.2]
  have hR : ∫ y in (1 / 2 : ℝ)..(1 : ℝ), (fejerWindow y : ℂ) * Complex.exp (w * (y : ℂ)) =
      ∫ y in (1 / 2 : ℝ)..(1 : ℝ), ((4 - 4 * y : ℝ) : ℂ) * Complex.exp (w * (y : ℂ)) :=
    intervalIntegral.integral_congr fun y hy => by
      rw [Set.uIcc_of_le (by norm_num)] at hy; rw [fejerWindow_eq_four_sub hy.1 hy.2]
  rw [hL, hR, fejer_half_left w hw, fejer_half_right w hw]
  have hexp : Complex.exp w = Complex.exp (w / 2) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  rw [hexp]; field_simp [hw]; ring

/-- **Uniform Quadratic Decay of the Complex Fejér Integral:**
For every `w ∈ ℂ` with `|w.re| ≤ 1`,
`‖∫ y in 0..1, (fejerWindow y : ℂ) * exp (w * y)‖ ≤ 40 / (1 + (w.im / (2 log 2))²)`. -/
theorem norm_fejer_complex_exp_integral_le {w : ℂ} (hre : |w.re| ≤ 1) :
    ‖∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * Complex.exp (w * (y : ℂ))‖ ≤
      40 / (1 + (w.im / (2 * Real.log 2)) ^ 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  by_cases him : |w.im| ≤ 2 * Real.log 2
  · have hq : (w.im / (2 * Real.log 2)) ^ 2 ≤ 1 := by
      have h1 : |w.im / (2 * Real.log 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos (mul_pos two_pos hlog2_pos)]; exact (div_le_one (mul_pos two_pos hlog2_pos)).mpr him
      nlinarith [sq_abs (w.im / (2 * Real.log 2)), abs_nonneg (w.im / (2 * Real.log 2))]
    have hint_le : ‖∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * Complex.exp (w * (y : ℂ))‖ ≤ 2 * Real.exp 1 := by
      calc _ ≤ ∫ y in (0 : ℝ)..1, ‖(fejerWindow y : ℂ) * Complex.exp (w * (y : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ _y in (0 : ℝ)..1, (2 * Real.exp 1 : ℝ) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (((Complex.continuous_ofReal.comp continuous_fejerWindow).mul
                (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm.intervalIntegrable _ _)
              intervalIntegrable_const fun y hy => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerWindow_nonneg y),
              Complex.norm_exp, show (w * (y : ℂ)).re = w.re * y by simp]
            exact mul_le_mul (fejerWindow_le_two y)
              (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hre).2, hy.1, hy.2])) (Real.exp_pos _).le (by norm_num)
        _ = 2 * Real.exp 1 := by simp
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact hint_le.trans ((le_div_iff₀ (by positivity)).mpr (by nlinarith [he1, hq]))
  · push Not at him
    have him_pos : 0 < |w.im| := lt_trans (by positivity) him
    have hw : w ≠ 0 := fun h0 => by subst h0; simp at him_pos
    rw [fejer_complex_exp_integral hw, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, norm_pow]
    have hexp_half : ‖Complex.exp (w / 2)‖ ≤ 2 := by
      rw [Complex.norm_exp, show (w / 2).re = w.re / 2 by simp]
      have h2 : Real.exp (w.re / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hre).2])
      have h3 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    have hnum : 4 * ‖Complex.exp (w / 2) - 1‖ ^ 2 ≤ 36 := by
      have h1 : ‖Complex.exp (w / 2) - 1‖ ≤ 3 := by
        calc _ ≤ ‖Complex.exp (w / 2)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 + 1 := by rw [norm_one]; linarith
          _ = 3 := by norm_num
      nlinarith [norm_nonneg (Complex.exp (w / 2) - 1)]
    have hden : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
      nlinarith [Complex.abs_im_le_norm w, sq_abs w.im, abs_nonneg w.im, norm_nonneg w]
    have h1q : 1 + (w.im / (2 * Real.log 2)) ^ 2 ≤ 2 * (w.im / (2 * Real.log 2)) ^ 2 := by
      have hge1 : 1 ≤ |w.im / (2 * Real.log 2)| := by
        rw [abs_div, abs_of_pos (mul_pos two_pos hlog2_pos)]; exact (one_le_div (mul_pos two_pos hlog2_pos)).mpr him.le
      nlinarith [sq_abs (w.im / (2 * Real.log 2))]
    have h36 : 36 / w.im ^ 2 ≤ 40 / (1 + (w.im / (2 * Real.log 2)) ^ 2) := by
      rw [div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp him_pos)) (by positivity)]
      have hrew : 2 * (w.im / (2 * Real.log 2)) ^ 2 = w.im ^ 2 / (2 * (Real.log 2) ^ 2) := by
        field_simp [hlog2_pos.ne']
      have hc : (36 : ℝ) / (2 * (Real.log 2) ^ 2) ≤ 40 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [hlog2_gt]
      calc 36 * (1 + (w.im / (2 * Real.log 2)) ^ 2)
          ≤ 36 * (w.im ^ 2 / (2 * (Real.log 2) ^ 2)) := by
            rw [← hrew]; exact mul_le_mul_of_nonneg_left h1q (by norm_num)
        _ = (36 / (2 * (Real.log 2) ^ 2)) * w.im ^ 2 := by ring
        _ ≤ 40 * w.im ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    exact (div_le_div₀ (by norm_num) hnum (sq_pos_of_ne_zero (abs_pos.mp him_pos)) hden).trans h36

/-- **Exact `ω`-Averaged Complex Exponential Decay:**
For ANY `ω_m > 0` and ANY `z ∈ ℂ`,
`‖(2 / ω_m) * ∫ ω in (ω_m / 2)..ω_m, exp (z * ω)‖ ≤ 8 * max (exp (z.re * (ω_m / 2))) (exp (z.re * ω_m)) / (1 + ω_m * |z.im|)`. -/
theorem norm_omega_avg_cexp_le {ω_m : ℝ} (hω : 0 < ω_m) (z : ℂ) :
    ‖((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m, Complex.exp (z * (ω : ℂ))‖ ≤
      8 * max (Real.exp (z.re * (ω_m / 2))) (Real.exp (z.re * ω_m)) / (1 + ω_m * |z.im|) := by
  set M : ℝ := max (Real.exp (z.re * (ω_m / 2))) (Real.exp (z.re * ω_m))
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hnorm_le : ∀ ω ∈ Set.Icc (ω_m / 2) ω_m, ‖Complex.exp (z * (ω : ℂ))‖ ≤ M := fun ω hωm => by
    rw [Complex.norm_exp, show (z * (ω : ℂ)).re = z.re * ω by simp]
    by_cases hzr : 0 ≤ z.re
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hωm.2 hzr)).trans (le_max_right _ _)
    · push Not at hzr
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hωm.1 hzr.le)).trans (le_max_left _ _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  by_cases hsmall : ω_m * |z.im| ≤ 1
  · have hint : ‖∫ ω in (ω_m / 2)..ω_m, Complex.exp (z * (ω : ℂ))‖ ≤ (ω_m / 2) * M := by
      calc _ ≤ ∫ ω in (ω_m / 2)..ω_m, ‖Complex.exp (z * (ω : ℂ))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ _ω in (ω_m / 2)..ω_m, M :=
            intervalIntegral.integral_mono_on (by linarith)
              ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).norm.intervalIntegrable _ _)
              intervalIntegrable_const hnorm_le
        _ = (ω_m / 2) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc (2 / ω_m) * ‖∫ ω in (ω_m / 2)..ω_m, Complex.exp (z * (ω : ℂ))‖
        ≤ (2 / ω_m) * ((ω_m / 2) * M) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = M := by field_simp [hω.ne']
      _ ≤ 8 * M / (1 + ω_m * |z.im|) := (le_div_iff₀ (by positivity)).mpr (by nlinarith [hM_pos, hsmall])
  · push Not at hsmall
    have him_pos : 0 < |z.im| := by nlinarith [hω]
    have hz : z ≠ 0 := fun h0 => by subst h0; simp at him_pos
    have hderiv : ∀ ω ∈ Set.uIcc (ω_m / 2) ω_m,
        HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ)) / z) (Complex.exp (z * (ω : ℂ))) ω := by
      intro ω _
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ω := Complex.ofRealCLM.hasDerivAt
      convert ((h1.const_mul z).cexp).div_const z using 1; field_simp [hz]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _),
      ← sub_div, norm_div]
    have hnum : ‖Complex.exp (z * (ω_m : ℂ)) - Complex.exp (z * ((ω_m / 2 : ℝ) : ℂ))‖ ≤ 2 * M := by
      calc _ ≤ ‖Complex.exp (z * (ω_m : ℂ))‖ + ‖Complex.exp (z * ((ω_m / 2 : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hnorm_le ω_m ⟨by linarith, le_rfl⟩) (hnorm_le (ω_m / 2) ⟨le_rfl, by linarith⟩)
        _ = 2 * M := by ring
    calc (2 / ω_m) * (‖Complex.exp (z * (ω_m : ℂ)) - Complex.exp (z * ((ω_m / 2 : ℝ) : ℂ))‖ / ‖z‖)
        ≤ (2 / ω_m) * (2 * M / |z.im|) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum him_pos (Complex.abs_im_le_norm z)) (by positivity)
      _ = 4 * M / (ω_m * |z.im|) := by field_simp [hω.ne', him_pos.ne']; ring
      _ ≤ 8 * M / (1 + ω_m * |z.im|) :=
          (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [hM_pos, hsmall])

/-! ## 2. Exact Fourier Representation of `boxContourIntegral` & 6-Wall Decomposition -/

/-- Exact Fourier coefficient `boxFourierCoeff θ B x` of `boxContourIntegral θ X₁ (2 X₁) t B`. -/
def boxFourierCoeff (θ : ℝ → ℝ) (B : ExcisedBox) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ((∫ u in B.u_lo..B.u_hi, cpPref θ (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
        Complex.exp (((B.α : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ))) -
     (∫ u in B.u_lo..B.u_hi, cpPref θ (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
        Complex.exp ((((-B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ))) +
     Complex.I * (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I) *
        Complex.exp (((β : ℂ) + (B.u_hi : ℂ) * Complex.I) * (x : ℂ))) +
     Complex.I * (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I) *
        Complex.exp ((((-β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I) * (x : ℂ))) -
     Complex.I * (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I) *
        Complex.exp (((β : ℂ) + (B.u_lo : ℂ) * Complex.I) * (x : ℂ))) -
     Complex.I * (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I) *
        Complex.exp ((((-β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I) * (x : ℂ))))

/-- Exact Fejér-smoothed Fourier cross-Gram entry for two excised boxes at shell parameter `c₀`. -/
def fejerBoxCross (θ : ℝ → ℝ) (c₀ T₀ : ℝ) (B₁ B₂ : ExcisedBox) : ℂ :=
  let x₀ := Real.log (c₀ * T₀ / (2 * Real.pi)) - Real.log 2 / 2
  ∫ y in (0 : ℝ)..1,
    (fejerWindow y : ℂ) *
      boxFourierCoeff θ B₁ (x₀ + 2 * Real.log 2 * y) *
      starRingEnd ℂ (boxFourierCoeff θ B₂ (x₀ + 2 * Real.log 2 * y))

/-- Exact `ω`-averaged Fejér-smoothed Fourier cross-Gram entry over `ω ∈ [ω_m / 2, ω_m]`. -/
def fejerBoxCrossOmegaAvg (θ : ℝ → ℝ) (ω_m T₀ : ℝ) (B₁ B₂ : ExcisedBox) : ℂ :=
  ((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m, fejerBoxCross θ (Real.exp ω) T₀ B₁ B₂

/-- One of the 6 oriented half-wall Fourier pieces of `boxFourierCoeff θ B x`. -/
def boxWallPiece (θ : ℝ → ℝ) (B : ExcisedBox) (i : Fin 6) (x : ℝ) : ℂ :=
  match i with
  | ⟨0, _⟩ => ∫ u in B.u_lo..B.u_hi, cpPref θ (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
      Complex.exp (((B.α : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ))
  | ⟨1, _⟩ => ∫ u in B.u_lo..B.u_hi, (-cpPref θ (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
      Complex.exp ((((-B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ))
  | ⟨2, _⟩ => ∫ β in (0 : ℝ)..B.α, (Complex.I * cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)) *
      Complex.exp (((β : ℂ) + (B.u_hi : ℂ) * Complex.I) * (x : ℂ))
  | ⟨3, _⟩ => ∫ β in (0 : ℝ)..B.α, (Complex.I * cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)) *
      Complex.exp ((((-β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I) * (x : ℂ))
  | ⟨4, _⟩ => ∫ β in (0 : ℝ)..B.α, (-Complex.I * cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)) *
      Complex.exp (((β : ℂ) + (B.u_lo : ℂ) * Complex.I) * (x : ℂ))
  | ⟨5, _⟩ => ∫ β in (0 : ℝ)..B.α, (-Complex.I * cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)) *
      Complex.exp ((((-β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I) * (x : ℂ))

/-- Amplitude budget of the `i`-th oriented half-wall piece at reference scale `X_ref`. -/
def boxWallAmp (X_ref : ℝ) (B : ExcisedBox) (i : Fin 6) : ℝ :=
  match i with
  | ⟨0, _⟩ => 8 * Real.exp 8 * X_ref ^ B.α * vertWallAmp B
  | ⟨1, _⟩ => 8 * Real.exp 8 * vertWallAmp B
  | ⟨2, _⟩ => 8 * Real.exp 8 * X_ref ^ B.α * ∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹
  | ⟨3, _⟩ => 8 * Real.exp 8 * ∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹
  | ⟨4, _⟩ => 8 * Real.exp 8 * X_ref ^ B.α * ∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹
  | ⟨5, _⟩ => 8 * Real.exp 8 * ∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹

lemma boxWallAmp_sum (X_ref : ℝ) (B : ExcisedBox) :
    ∑ i : Fin 6, boxWallAmp X_ref B i = 8 * Real.exp 8 * (X_ref ^ B.α + 1) * boxAmp B := by
  simp only [Fin.sum_univ_six, boxWallAmp, boxAmp, horWallAmp]; ring

lemma boxFourierCoeff_eq_sum_pieces (θ : ℝ → ℝ) (B : ExcisedBox) (x : ℝ) :
    boxFourierCoeff θ B x = (1 / (2 * Real.pi : ℂ)) * ∑ i : Fin 6, boxWallPiece θ B i x := by
  simp only [Fin.sum_univ_six, boxWallPiece, boxFourierCoeff]
  have h1 : ∫ u in B.u_lo..B.u_hi, (-cpPref θ (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
      Complex.exp ((((-B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ)) =
      -(∫ u in B.u_lo..B.u_hi, cpPref θ (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
        Complex.exp ((((-B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ))) := by
    simp_rw [neg_mul]; exact intervalIntegral.integral_neg
  have h2 : ∀ (c : ℂ) (f g : ℝ → ℂ),
      ∫ β in (0 : ℝ)..B.α, (c * f β) * g β = c * ∫ β in (0 : ℝ)..B.α, f β * g β := fun _ _ _ => by
    simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
  rw [h1, h2, h2, h2, h2]; ring

lemma continuous_wall_fourier {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → ℂ} {β u : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hβ : Continuous β) (hu : Continuous u) :
    Continuous (fun x : ℝ => ∫ s in a..b, g s * Complex.exp (((β s : ℂ) + (u s : ℂ) * Complex.I) * (x : ℂ))) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hMg_nn : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg a ⟨le_rfl, hab⟩)
  obtain ⟨Mβ, hMβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ.continuousOn (s := Set.Icc a b)
  have hMβ_nn : 0 ≤ Mβ := le_trans (norm_nonneg _) (hMβ a ⟨le_rfl, hab⟩)
  let R : ℝ := |x₀| + 1
  have hmeas : ∀ x : ℝ, AEStronglyMeasurable
      (fun s : ℝ => g s * Complex.exp (((β s : ℂ) + (u s : ℂ) * Complex.I) * (x : ℂ)))
      (volume.restrict (Set.uIoc a b)) := fun x => by
    have he : Continuous (fun s : ℝ => Complex.exp (((β s : ℂ) + (u s : ℂ) * Complex.I) * (x : ℂ))) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp hβ).add ((Complex.continuous_ofReal.comp hu).mul continuous_const)).mul
          continuous_const)
    exact ((hg.mul he.continuousOn).mono (by rw [Set.uIoc_of_le hab]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => Mg * Real.exp (Mβ * R))
    (Eventually.of_forall hmeas) ?_ intervalIntegrable_const ?_
  · filter_upwards [Icc_mem_nhds (show x₀ - 1 < x₀ by linarith) (show x₀ < x₀ + 1 by linarith)] with x hx
    refine ae_of_all _ fun s hs => ?_
    rw [Set.uIoc_of_le hab] at hs
    have hss := Set.Ioc_subset_Icc_self hs
    rw [norm_mul, Complex.norm_exp,
      show (((β s : ℂ) + (u s : ℂ) * Complex.I) * (x : ℂ)).re = β s * x by simp]
    have hbx : β s * x ≤ Mβ * R := by
      have hxR : |x| ≤ R := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le x₀, le_abs_self x₀]
      calc β s * x ≤ |β s * x| := le_abs_self _
        _ = |β s| * |x| := abs_mul _ _
        _ ≤ Mβ * R := mul_le_mul (by simpa [Real.norm_eq_abs] using hMβ s hss) hxR (abs_nonneg _) hMβ_nn
    exact mul_le_mul (hMg s hss) (Real.exp_le_exp.mpr hbx) (Real.exp_pos _).le hMg_nn
  · filter_upwards with s _
    exact (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).continuousAt

set_option maxHeartbeats 400000 in
lemma continuous_boxWallPiece (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {B : ExcisedBox}
    (hB : B.Valid) (h12 : 12 ≤ B.u_lo) (hθ : ContinuousOn θ (Set.Icc B.u_lo B.u_hi)) (i : Fin 6) :
    Continuous (fun x : ℝ => boxWallPiece θ B i x) := by
  obtain ⟨hα0, hα8, hu_lt, hζ_lo, hζ_hi⟩ := hB
  have hadd : Continuous (fun β : ℝ => 1 / 2 + β) := continuous_const.add continuous_id
  have hsub : Continuous (fun β : ℝ => 1 / 2 - β) := continuous_const.sub continuous_id
  fin_cases i
  · exact continuous_wall_fourier hu_lt.le (β := fun _ => B.α) (u := fun u => u)
      (continuousOn_cpPref_vert (σ := 1 / 2 + B.α) hRH (by linarith) (by linarith) h12 hθ) continuous_const continuous_id
  · exact continuous_wall_fourier hu_lt.le (β := fun _ => -B.α) (u := fun u => u)
      (continuousOn_cpPref_vert (σ := 1 / 2 - B.α) hRH (by linarith) (by linarith) h12 hθ).neg continuous_const continuous_id
  · exact continuous_wall_fourier hα0.le (β := fun β => β) (u := fun _ => B.u_hi)
      (continuousOn_const.mul ((continuousOn_cpPref_hor hRH hα8 (h12.trans hu_lt.le) hζ_hi (θ := θ)).comp
        hadd.continuousOn fun β hβ => ⟨by linarith [hβ.1, hα0], by linarith [hβ.2]⟩)) continuous_id continuous_const
  · exact continuous_wall_fourier hα0.le (β := fun β => -β) (u := fun _ => B.u_hi)
      (continuousOn_const.mul ((continuousOn_cpPref_hor hRH hα8 (h12.trans hu_lt.le) hζ_hi (θ := θ)).comp
        hsub.continuousOn fun β hβ => ⟨by linarith [hβ.2], by linarith [hβ.1, hα0]⟩)) continuous_neg continuous_const
  · exact continuous_wall_fourier hα0.le (β := fun β => β) (u := fun _ => B.u_lo)
      (continuousOn_const.mul ((continuousOn_cpPref_hor hRH hα8 h12 hζ_lo (θ := θ)).comp
        hadd.continuousOn fun β hβ => ⟨by linarith [hβ.1, hα0], by linarith [hβ.2]⟩)) continuous_id continuous_const
  · exact continuous_wall_fourier hα0.le (β := fun β => -β) (u := fun _ => B.u_lo)
      (continuousOn_const.mul ((continuousOn_cpPref_hor hRH hα8 h12 hζ_lo (θ := θ)).comp
        hsub.continuousOn fun β hβ => ⟨by linarith [hβ.2], by linarith [hβ.1, hα0]⟩)) continuous_neg continuous_const

/-- Continuity of `x ↦ boxFourierCoeff θ B x` for any valid box `B` with `12 ≤ B.u_lo`. -/
theorem continuous_boxFourierCoeff (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {B : ExcisedBox}
    (hB : B.Valid) (h12 : 12 ≤ B.u_lo) (hθ : ContinuousOn θ (Set.Icc B.u_lo B.u_hi)) :
    Continuous (fun x : ℝ => boxFourierCoeff θ B x) := by
  have hfn : (fun x => boxFourierCoeff θ B x) = fun x => (1 / (2 * Real.pi : ℂ)) * ∑ i : Fin 6, boxWallPiece θ B i x :=
    funext fun x => boxFourierCoeff_eq_sum_pieces θ B x
  rw [hfn]
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_boxWallPiece hRH hB h12 hθ i)

private lemma fubini_wall_psiSharp {a b X₁ X₂ t : ℝ} (hab : a ≤ b) (hX₁ : 0 < X₁) (hX₁₂ : X₁ ≤ X₂)
    {g : ℝ → ℂ} {β u : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hβ : Continuous β) (hu : Continuous u) :
    ∫ s in a..b, g s * psiSharp X₁ X₂ t (((1 / 2 + β s : ℝ) : ℂ) + (u s : ℂ) * Complex.I) =
      ∫ x in Real.log X₁..Real.log X₂,
        (∫ s in a..b, g s * Complex.exp (((β s : ℂ) + (u s : ℂ) * Complex.I) * (x : ℂ))) *
          Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) := by
  have hlog_le : Real.log X₁ ≤ Real.log X₂ := Real.log_le_log hX₁ hX₁₂
  let K : ℝ → ℝ → ℂ := fun s x =>
    g s * Complex.exp (((β s : ℂ) + (u s : ℂ) * Complex.I) * (x : ℂ)) *
      Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))
  have hLHS : ∀ s, g s * psiSharp X₁ X₂ t (((1 / 2 + β s : ℝ) : ℂ) + (u s : ℂ) * Complex.I) =
      ∫ x in Real.log X₁..Real.log X₂, K s x := fun s => by
    unfold psiSharp; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp only [K]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hRHS : ∀ x : ℝ, (∫ s in a..b, g s * Complex.exp (((β s : ℂ) + (u s : ℂ) * Complex.I) * (x : ℂ))) *
      Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) = ∫ s in a..b, K s x := fun x =>
    (intervalIntegral.integral_mul_const _ _).symm
  simp_rw [hLHS, hRHS]
  have hK_cont : ContinuousOn (Function.uncurry K) (Set.Icc a b ×ˢ Set.Icc (Real.log X₁) (Real.log X₂)) := by
    have hg' : ContinuousOn (fun p : ℝ × ℝ => g p.1) (Set.Icc a b ×ˢ Set.Icc (Real.log X₁) (Real.log X₂)) :=
      hg.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have he1 : Continuous (fun p : ℝ × ℝ => Complex.exp (((β p.1 : ℂ) + (u p.1 : ℂ) * Complex.I) * (p.2 : ℂ))) :=
      Complex.continuous_exp.comp
        ((((Complex.continuous_ofReal.comp (hβ.comp continuous_fst)).add
          ((Complex.continuous_ofReal.comp (hu.comp continuous_fst)).mul continuous_const)).mul
          (Complex.continuous_ofReal.comp continuous_snd)))
    have he2 : Continuous (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * (t : ℂ) * (p.2 : ℂ)))) :=
      Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg)
    exact (hg'.mul he1.continuousOn).mul he2.continuousOn
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc (Real.log X₁) (Real.log X₂)))) := by
    rw [Measure.prod_restrict]
    exact (hK_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hlog_le, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_integral_swap hK_int

/-- **Exact Fourier Identity for `boxContourIntegral`:**
`boxContourIntegral θ X₁ X₂ t B = ∫ x in log X₁..log X₂, boxFourierCoeff θ B x * exp (-i t x)`. -/
theorem boxContourIntegral_eq_fourier (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {X₁ X₂ t : ℝ}
    (hX₁ : 0 < X₁) (hX₁₂ : X₁ ≤ X₂) {B : ExcisedBox} (hB : B.Valid) (h12 : 12 ≤ B.u_lo)
    (hθ : ContinuousOn θ (Set.Icc B.u_lo B.u_hi)) :
    boxContourIntegral θ X₁ X₂ t B =
      ∫ x in Real.log X₁..Real.log X₂,
        boxFourierCoeff θ B x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) := by
  obtain ⟨hα0, hα8, hu_lt, hζ_lo, hζ_hi⟩ := hB
  have hVR := fubini_wall_psiSharp hu_lt.le hX₁ hX₁₂ (t := t) (β := fun _ => B.α) (u := fun u => u)
    (continuousOn_cpPref_vert (σ := 1 / 2 + B.α) hRH (by linarith) (by linarith) h12 hθ) continuous_const continuous_id
  have hVL := fubini_wall_psiSharp hu_lt.le hX₁ hX₁₂ (t := t) (β := fun _ => -B.α) (u := fun u => u)
    (continuousOn_cpPref_vert (σ := 1 / 2 - B.α) hRH (by linarith) (by linarith) h12 hθ) continuous_const continuous_id
  have hhor_split : ∀ u : ℝ, 12 ≤ u → riemannZeta (sline u) ≠ 0 →
      ∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I) =
        (∫ x in Real.log X₁..Real.log X₂,
          (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
            Complex.exp (((β : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ))) *
          Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))) +
        (∫ x in Real.log X₁..Real.log X₂,
          (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
            Complex.exp ((((-β : ℝ) : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ))) *
          Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))) := by
    intro u hu12 hζu
    have hcp := continuousOn_cpPref_hor hRH hα8 hu12 hζu (θ := θ)
    have hcont_h : ContinuousOn (fun σ : ℝ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I))
        (Set.Icc (1 / 2 - B.α) (1 / 2 + B.α)) :=
      hcp.mul ((differentiable_psiSharp X₁ X₂ t).continuous.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (Set.mapsTo_univ _ _))
    have hiL : IntervalIntegrable (fun σ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) volume (1 / 2 - B.α) (1 / 2) :=
      (hcont_h.mono (show Set.Icc (1 / 2 - B.α) (1 / 2) ⊆ Set.Icc (1 / 2 - B.α) (1 / 2 + B.α) from
        fun σ hσ => ⟨hσ.1, by linarith [hσ.2, hα0]⟩)).intervalIntegrable_of_Icc (by linarith)
    have hiR : IntervalIntegrable (fun σ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) volume (1 / 2) (1 / 2 + B.α) :=
      (hcont_h.mono (show Set.Icc (1 / 2) (1 / 2 + B.α) ⊆ Set.Icc (1 / 2 - B.α) (1 / 2 + B.α) from
        fun σ hσ => ⟨by linarith [hσ.1, hα0], hσ.2⟩)).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    have hsubR := intervalIntegral.integral_comp_add_left
      (fun σ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (1 / 2) (a := 0) (b := B.α)
    have hsubL := intervalIntegral.integral_comp_sub_left
      (fun σ => cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) (1 / 2) (a := 0) (b := B.α)
    simp only [add_zero, sub_zero] at hsubR hsubL
    rw [← hsubR, ← hsubL, add_comm]
    have hcR : ContinuousOn (fun β => cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc 0 B.α) :=
      hcp.comp (continuous_const.add continuous_id).continuousOn fun β hβ => ⟨by linarith [hβ.1, hα0], by linarith [hβ.2]⟩
    have hcL : ContinuousOn (fun β => cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc 0 B.α) :=
      hcp.comp (continuous_const.sub continuous_id).continuousOn fun β hβ => ⟨by linarith [hβ.2], by linarith [hβ.1, hα0]⟩
    have hfR := fubini_wall_psiSharp hα0.le hX₁ hX₁₂ (t := t) (β := fun β => β) (u := fun _ => u) hcR continuous_id continuous_const
    have hfL := fubini_wall_psiSharp hα0.le hX₁ hX₁₂ (t := t) (β := fun β => -β) (u := fun _ => u) hcL continuous_neg continuous_const
    simp_rw [cpIntegrand_eq_cpPref_mul]
    rw [hfR, show (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
        psiSharp X₁ X₂ t (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)) =
      ∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
        psiSharp X₁ X₂ t (((1 / 2 + -β : ℝ) : ℂ) + (u : ℂ) * Complex.I) from
      intervalIntegral.integral_congr fun β _ => by simp [sub_eq_add_neg], hfL]
  have hHT := hhor_split B.u_hi (h12.trans hu_lt.le) hζ_hi
  have hHB := hhor_split B.u_lo h12 hζ_lo
  have hcont_w : ∀ (F : ℝ → ℂ), Continuous F →
      IntervalIntegrable (fun x => F x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))) volume (Real.log X₁) (Real.log X₂) :=
    fun F hF => (hF.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg))).intervalIntegrable _ _
  have hadd : Continuous (fun β : ℝ => 1 / 2 + β) := continuous_const.add continuous_id
  have hsub : Continuous (fun β : ℝ => 1 / 2 - β) := continuous_const.sub continuous_id
  have hc1 := hcont_w _ (continuous_wall_fourier hu_lt.le (β := fun _ => B.α) (u := fun u => u) (continuousOn_cpPref_vert (σ := 1 / 2 + B.α) hRH (by linarith) (by linarith) h12 hθ) continuous_const continuous_id)
  have hc2 := hcont_w _ (continuous_wall_fourier hu_lt.le (β := fun _ => -B.α) (u := fun u => u) (continuousOn_cpPref_vert (σ := 1 / 2 - B.α) hRH (by linarith) (by linarith) h12 hθ) continuous_const continuous_id)
  have hcpT := continuousOn_cpPref_hor hRH hα8 (h12.trans hu_lt.le) hζ_hi (θ := θ)
  have hcpB := continuousOn_cpPref_hor hRH hα8 h12 hζ_lo (θ := θ)
  have hc3 := hcont_w _ (continuous_wall_fourier hα0.le (β := fun β => β) (u := fun _ => B.u_hi) (hcpT.comp hadd.continuousOn fun β hβ => ⟨by linarith [hβ.1, hα0], by linarith [hβ.2]⟩) continuous_id continuous_const)
  have hc4 := hcont_w _ (continuous_wall_fourier hα0.le (β := fun β => -β) (u := fun _ => B.u_hi) (hcpT.comp hsub.continuousOn fun β hβ => ⟨by linarith [hβ.2], by linarith [hβ.1, hα0]⟩) continuous_neg continuous_const)
  have hc5 := hcont_w _ (continuous_wall_fourier hα0.le (β := fun β => β) (u := fun _ => B.u_lo) (hcpB.comp hadd.continuousOn fun β hβ => ⟨by linarith [hβ.1, hα0], by linarith [hβ.2]⟩) continuous_id continuous_const)
  have hc6 := hcont_w _ (continuous_wall_fourier hα0.le (β := fun β => -β) (u := fun _ => B.u_lo) (hcpB.comp hsub.continuousOn fun β hβ => ⟨by linarith [hβ.2], by linarith [hβ.1, hα0]⟩) continuous_neg continuous_const)
  let f₁ : ℝ → ℂ := fun x => (∫ s in B.u_lo..B.u_hi, cpPref θ (((1 / 2 + B.α : ℝ) : ℂ) + (s : ℂ) * Complex.I) *
      Complex.exp (((B.α : ℂ) + (s : ℂ) * Complex.I) * (x : ℂ))) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))
  let f₂ : ℝ → ℂ := fun x => (∫ s in B.u_lo..B.u_hi, cpPref θ (((1 / 2 - B.α : ℝ) : ℂ) + (s : ℂ) * Complex.I) *
      Complex.exp ((((-B.α : ℝ) : ℂ) + (s : ℂ) * Complex.I) * (x : ℂ))) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))
  let f₃ : ℝ → ℂ := fun x => (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I) *
      Complex.exp (((β : ℂ) + (B.u_hi : ℂ) * Complex.I) * (x : ℂ))) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))
  let f₄ : ℝ → ℂ := fun x => (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I) *
      Complex.exp ((((-β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I) * (x : ℂ))) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))
  let f₅ : ℝ → ℂ := fun x => (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I) *
      Complex.exp (((β : ℂ) + (B.u_lo : ℂ) * Complex.I) * (x : ℂ))) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))
  let f₆ : ℝ → ℂ := fun x => (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I) *
      Complex.exp ((((-β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I) * (x : ℂ))) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))
  have hi₁ : IntervalIntegrable f₁ volume (Real.log X₁) (Real.log X₂) := hc1
  have hi₂ : IntervalIntegrable f₂ volume (Real.log X₁) (Real.log X₂) := hc2
  have hi₃ : IntervalIntegrable f₃ volume (Real.log X₁) (Real.log X₂) := hc3
  have hi₄ : IntervalIntegrable f₄ volume (Real.log X₁) (Real.log X₂) := hc4
  have hi₅ : IntervalIntegrable f₅ volume (Real.log X₁) (Real.log X₂) := hc5
  have hi₆ : IntervalIntegrable f₆ volume (Real.log X₁) (Real.log X₂) := hc6
  have hRHS_eq : ∫ x in Real.log X₁..Real.log X₂,
        boxFourierCoeff θ B x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) =
      (1 / (2 * Real.pi : ℂ)) *
        (((∫ x in Real.log X₁..Real.log X₂, f₁ x) - (∫ x in Real.log X₁..Real.log X₂, f₂ x)) +
         Complex.I * (∫ x in Real.log X₁..Real.log X₂, f₃ x) +
         Complex.I * (∫ x in Real.log X₁..Real.log X₂, f₄ x) -
         Complex.I * (∫ x in Real.log X₁..Real.log X₂, f₅ x) -
         Complex.I * (∫ x in Real.log X₁..Real.log X₂, f₆ x)) := by
    have hsplit : ∫ x in Real.log X₁..Real.log X₂, boxFourierCoeff θ B x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) =
        (1 / (2 * Real.pi : ℂ)) * ∫ x in Real.log X₁..Real.log X₂,
          (((f₁ x - f₂ x) + Complex.I * f₃ x + Complex.I * f₄ x) - Complex.I * f₅ x) - Complex.I * f₆ x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by unfold boxFourierCoeff; dsimp only [f₁, f₂, f₃, f₄, f₅, f₆]; ring
    rw [hsplit,
      intervalIntegral.integral_sub ((((hi₁.sub hi₂).add (hi₃.const_mul Complex.I)).add (hi₄.const_mul Complex.I)).sub (hi₅.const_mul Complex.I)) (hi₆.const_mul Complex.I),
      intervalIntegral.integral_sub (((hi₁.sub hi₂).add (hi₃.const_mul Complex.I)).add (hi₄.const_mul Complex.I)) (hi₅.const_mul Complex.I),
      intervalIntegral.integral_add ((hi₁.sub hi₂).add (hi₃.const_mul Complex.I)) (hi₄.const_mul Complex.I),
      intervalIntegral.integral_add (hi₁.sub hi₂) (hi₃.const_mul Complex.I), intervalIntegral.integral_sub hi₁ hi₂]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hRHS_eq]; unfold boxContourIntegral; rw [hHT, hHB]; simp_rw [cpIntegrand_eq_cpPref_mul] at hVR hVL ⊢
  rw [hVR, show (∫ u in B.u_lo..B.u_hi, cpPref θ (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
      psiSharp X₁ X₂ t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) =
    ∫ u in B.u_lo..B.u_hi, cpPref θ (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
      psiSharp X₁ X₂ t (((1 / 2 + -B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) from
    intervalIntegral.integral_congr fun u _ => by simp [sub_eq_add_neg], hVL]
  dsimp only [f₁, f₂, f₃, f₄, f₅, f₆]; ring

set_option maxHeartbeats 600000 in
/-- Shared 6-wall specification for a shell-admissible box `B`, parameterized by a set `S_c` of shell
parameters `c₀ ≥ 2` bounded above by `c₀ * T₀ / (2π) ≤ X_ref` (`1 ≤ X_ref`). -/
lemma boxWallSpec_bounds (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {T₀ X_ref : ℝ}
    (hT₀ : 32 ≤ T₀) (hXref : 1 ≤ X_ref) {S_c : Set ℝ}
    (hSc : ∀ c₀ ∈ S_c, 2 ≤ c₀ ∧ c₀ * T₀ / (2 * Real.pi) ≤ X_ref)
    {B : ExcisedBox} (hB : ValidShellBox T₀ B) (hθ : ContinuousOn θ (Set.Icc B.u_lo B.u_hi))
    (i : Fin 6) :
    ∃ (a b : ℝ) (g : ℝ → ℂ) (β u M : ℝ → ℝ),
      a ≤ b ∧ ContinuousOn g (Set.Icc a b) ∧ Continuous β ∧ Continuous u ∧ ContinuousOn M (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, |β t| < 1 / 8 ∧ u t ∈ Set.Icc B.u_lo B.u_hi) ∧
      (∀ c₀ ∈ S_c, ∀ t ∈ Set.Icc a b,
        ‖g t‖ * Real.exp (β t * (Real.log (c₀ * T₀ / (2 * Real.pi)) - Real.log 2 / 2)) ≤ M t) ∧
      (∫ t in a..b, M t) = boxWallAmp X_ref B i ∧
      (∀ x, boxWallPiece θ B i x = ∫ t in a..b, g t * Complex.exp (((β t : ℂ) + (u t : ℂ) * Complex.I) * (x : ℂ))) := by
  rcases hB with ⟨⟨hα0, hα8, hu_lt, hζ_lo, hζ_hi⟩, hlo, hhi, _⟩
  have h12 : 12 ≤ B.u_lo := by linarith
  have he48 : Real.exp 4 ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hpos_exp : ∀ c₀ ∈ S_c, ∀ β : ℝ, 0 ≤ β → β ≤ B.α →
      Real.exp (β * (Real.log (c₀ * T₀ / (2 * Real.pi)) - Real.log 2 / 2)) ≤ X_ref ^ B.α := fun c₀ hc₀ β hβ0 hβa => by
    have hXc : 0 < c₀ * T₀ / (2 * Real.pi) := by have := (hSc c₀ hc₀).1; positivity
    have hle : Real.log (c₀ * T₀ / (2 * Real.pi)) - Real.log 2 / 2 ≤ Real.log X_ref := by
      linarith [Real.log_le_log hXc (hSc c₀ hc₀).2]
    calc _ ≤ Real.exp (β * Real.log X_ref) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hβ0)
      _ = X_ref ^ β := by rw [mul_comm, Real.rpow_def_of_pos (by linarith)]
      _ ≤ X_ref ^ B.α := Real.rpow_le_rpow_of_exponent_le hXref hβa
  have hneg_exp : ∀ c₀ ∈ S_c, ∀ β : ℝ, 0 ≤ β → β < 1 / 8 →
      Real.exp (-β * (Real.log (c₀ * T₀ / (2 * Real.pi)) - Real.log 2 / 2)) ≤
        2 * (c₀ * T₀ / (2 * Real.pi)) ^ (-β) := fun c₀ hc₀ β hβ0 hβ8 => by
    set Xc := c₀ * T₀ / (2 * Real.pi)
    have hXc : 0 < Xc := by have := (hSc c₀ hc₀).1; dsimp only [Xc]; positivity
    rw [show -β * (Real.log Xc - Real.log 2 / 2) = Real.log Xc * (-β) + β * (Real.log 2 / 2) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos hXc]
    have h2 : Real.exp (β * (Real.log 2 / 2)) ≤ 2 :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_log (by norm_num))
    calc Xc ^ (-β) * Real.exp (β * (Real.log 2 / 2))
        ≤ Xc ^ (-β) * 2 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hXc.le _)
      _ = 2 * Xc ^ (-β) := by ring
  fin_cases i
  · refine ⟨B.u_lo, B.u_hi, fun u => cpPref θ (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I),
      fun _ => B.α, fun u => u, fun u => 8 * Real.exp 8 * X_ref ^ B.α * ‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹,
      hu_lt.le, continuousOn_cpPref_vert (σ := 1 / 2 + B.α) hRH (by linarith) (by linarith) h12 hθ, continuous_const, continuous_id,
      continuousOn_const.mul (continuousOn_inv_norm_zeta_vert hRH hα0 h12),
      fun u hu => ⟨by rw [abs_of_pos hα0]; exact hα8, hu⟩, fun c₀ hc₀ u hu => ?_, ?_, fun _ => rfl⟩
    · have h1 := norm_cpPref_right_le (θ := θ) (u := u) hα0.le (by linarith) (h12.trans hu.1)
      have h2 := hpos_exp c₀ hc₀ B.α hα0.le le_rfl
      have hnn : 0 ≤ Real.exp 8 * X_ref ^ B.α * ‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by positivity
      calc ‖cpPref θ _‖ * Real.exp _ ≤ (2 * Real.exp 8 * ‖riemannZeta _‖⁻¹) * X_ref ^ B.α :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ ≤ _ := by linarith
    · dsimp only [boxWallAmp, vertWallAmp]; rw [intervalIntegral.integral_const_mul]
  · refine ⟨B.u_lo, B.u_hi, fun u => -cpPref θ (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I),
      fun _ => -B.α, fun u => u, fun u => 8 * Real.exp 8 * ‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹,
      hu_lt.le, (continuousOn_cpPref_vert (σ := 1 / 2 - B.α) hRH (by linarith) (by linarith) h12 hθ).neg, continuous_const, continuous_id,
      continuousOn_const.mul (continuousOn_inv_norm_zeta_vert hRH hα0 h12),
      fun u hu => ⟨by rw [abs_neg, abs_of_pos hα0]; exact hα8, hu⟩, fun c₀ hc₀ u hu => ?_, ?_, fun _ => rfl⟩
    · rw [norm_neg]
      have h1 := norm_cpPref_left_mul_rpow_le (θ := θ) (u := u) (hSc c₀ hc₀).1 hT₀ hα0.le (by linarith) (h12.trans hu.1) (by linarith [hu.2])
      have h2 := hneg_exp c₀ hc₀ B.α hα0.le hα8
      have hnn : 0 ≤ ‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by positivity
      calc ‖cpPref θ _‖ * Real.exp _ ≤ 2 * (‖cpPref θ _‖ * (c₀ * T₀ / (2 * Real.pi)) ^ (-B.α)) := by
            linarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (cpPref θ (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)))]
        _ ≤ 2 * (4 * Real.exp 4 * ‖riemannZeta _‖⁻¹) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ _ := by nlinarith [he48]
    · dsimp only [boxWallAmp, vertWallAmp]; rw [intervalIntegral.integral_const_mul]
  · have hcp := continuousOn_cpPref_hor hRH hα8 (h12.trans hu_lt.le) hζ_hi (θ := θ)
    refine ⟨0, B.α, fun β => Complex.I * cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I),
      fun β => β, fun _ => B.u_hi, fun β => 8 * Real.exp 8 * X_ref ^ B.α * ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹,
      hα0.le, continuousOn_const.mul (hcp.comp (continuous_const.add continuous_id).continuousOn fun β hβ => ⟨by linarith [hβ.1, hα0], by linarith [hβ.2]⟩),
      continuous_id, continuous_const, continuousOn_const.mul (continuousOn_inv_norm_zeta_hor hRH (h12.trans hu_lt.le) hζ_hi),
      fun β hβ => ⟨by rw [abs_of_nonneg hβ.1]; linarith [hβ.2], ⟨hu_lt.le, le_rfl⟩⟩, fun c₀ hc₀ β hβ => ?_, ?_, fun _ => rfl⟩
    · rw [norm_mul, Complex.norm_I, one_mul]
      have h1 := norm_cpPref_right_le (θ := θ) (u := B.u_hi) hβ.1 (by linarith [hβ.2]) (h12.trans hu_lt.le)
      have h2 := hpos_exp c₀ hc₀ β hβ.1 hβ.2
      have hnn : 0 ≤ Real.exp 8 * X_ref ^ B.α * ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ := by positivity
      calc ‖cpPref θ _‖ * Real.exp _ ≤ (2 * Real.exp 8 * ‖riemannZeta _‖⁻¹) * X_ref ^ B.α :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ ≤ _ := by linarith
    · dsimp only [boxWallAmp]; rw [intervalIntegral.integral_const_mul]
  · have hcp := continuousOn_cpPref_hor hRH hα8 (h12.trans hu_lt.le) hζ_hi (θ := θ)
    refine ⟨0, B.α, fun β => Complex.I * cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I),
      fun β => -β, fun _ => B.u_hi, fun β => 8 * Real.exp 8 * ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹,
      hα0.le, continuousOn_const.mul (hcp.comp (continuous_const.sub continuous_id).continuousOn fun β hβ => ⟨by linarith [hβ.2], by linarith [hβ.1, hα0]⟩),
      continuous_neg, continuous_const, continuousOn_const.mul (continuousOn_inv_norm_zeta_hor hRH (h12.trans hu_lt.le) hζ_hi),
      fun β hβ => ⟨by rw [abs_neg, abs_of_nonneg hβ.1]; linarith [hβ.2], ⟨hu_lt.le, le_rfl⟩⟩, fun c₀ hc₀ β hβ => ?_, ?_, fun _ => rfl⟩
    · rw [norm_mul, Complex.norm_I, one_mul]
      have h1 := norm_cpPref_left_mul_rpow_le (θ := θ) (u := B.u_hi) (hSc c₀ hc₀).1 hT₀ hβ.1 (by linarith [hβ.2]) (h12.trans hu_lt.le) (by linarith)
      have h2 := hneg_exp c₀ hc₀ β hβ.1 (lt_of_le_of_lt hβ.2 hα8)
      have hnn : 0 ≤ ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ := by positivity
      calc ‖cpPref θ _‖ * Real.exp _ ≤ 2 * (‖cpPref θ _‖ * (c₀ * T₀ / (2 * Real.pi)) ^ (-β)) := by
            linarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)))]
        _ ≤ 2 * (4 * Real.exp 4 * ‖riemannZeta _‖⁻¹) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ _ := by nlinarith [he48]
    · dsimp only [boxWallAmp]; rw [intervalIntegral.integral_const_mul]
  · have hcp := continuousOn_cpPref_hor hRH hα8 h12 hζ_lo (θ := θ)
    refine ⟨0, B.α, fun β => -Complex.I * cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I),
      fun β => β, fun _ => B.u_lo, fun β => 8 * Real.exp 8 * X_ref ^ B.α * ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹,
      hα0.le, continuousOn_const.mul (hcp.comp (continuous_const.add continuous_id).continuousOn fun β hβ => ⟨by linarith [hβ.1, hα0], by linarith [hβ.2]⟩),
      continuous_id, continuous_const, continuousOn_const.mul (continuousOn_inv_norm_zeta_hor hRH h12 hζ_lo),
      fun β hβ => ⟨by rw [abs_of_nonneg hβ.1]; linarith [hβ.2], ⟨le_rfl, hu_lt.le⟩⟩, fun c₀ hc₀ β hβ => ?_, ?_, fun _ => rfl⟩
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      have h1 := norm_cpPref_right_le (θ := θ) (u := B.u_lo) hβ.1 (by linarith [hβ.2]) h12
      have h2 := hpos_exp c₀ hc₀ β hβ.1 hβ.2
      have hnn : 0 ≤ Real.exp 8 * X_ref ^ B.α * ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹ := by positivity
      calc ‖cpPref θ _‖ * Real.exp _ ≤ (2 * Real.exp 8 * ‖riemannZeta _‖⁻¹) * X_ref ^ B.α :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ ≤ _ := by linarith
    · dsimp only [boxWallAmp]; rw [intervalIntegral.integral_const_mul]
  · have hcp := continuousOn_cpPref_hor hRH hα8 h12 hζ_lo (θ := θ)
    refine ⟨0, B.α, fun β => -Complex.I * cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I),
      fun β => -β, fun _ => B.u_lo, fun β => 8 * Real.exp 8 * ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹,
      hα0.le, continuousOn_const.mul (hcp.comp (continuous_const.sub continuous_id).continuousOn fun β hβ => ⟨by linarith [hβ.2], by linarith [hβ.1, hα0]⟩),
      continuous_neg, continuous_const, continuousOn_const.mul (continuousOn_inv_norm_zeta_hor hRH h12 hζ_lo),
      fun β hβ => ⟨by rw [abs_neg, abs_of_nonneg hβ.1]; linarith [hβ.2], ⟨le_rfl, hu_lt.le⟩⟩, fun c₀ hc₀ β hβ => ?_, ?_, fun _ => rfl⟩
    · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      have h1 := norm_cpPref_left_mul_rpow_le (θ := θ) (u := B.u_lo) (hSc c₀ hc₀).1 hT₀ hβ.1 (by linarith [hβ.2]) h12 (by linarith)
      have h2 := hneg_exp c₀ hc₀ β hβ.1 (lt_of_le_of_lt hβ.2 hα8)
      have hnn : 0 ≤ ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹ := by positivity
      calc ‖cpPref θ _‖ * Real.exp _ ≤ 2 * (‖cpPref θ _‖ * (c₀ * T₀ / (2 * Real.pi)) ^ (-β)) := by
            linarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)))]
        _ ≤ 2 * (4 * Real.exp 4 * ‖riemannZeta _‖⁻¹) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ _ := by nlinarith [he48]
    · dsimp only [boxWallAmp]; rw [intervalIntegral.integral_const_mul]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: complex Fejér decay at `w = 1/2 + 2 i` and `ω`-average decay at `ω_m = 4, z = i`. -/
example :
    ‖∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * Complex.exp ((((1 / 2 : ℝ) : ℂ) + (2 : ℂ) * Complex.I) * (y : ℂ))‖ ≤
      40 / (1 + (2 / (2 * Real.log 2)) ^ 2) ∧
    ‖((2 / (4 : ℝ) : ℝ) : ℂ) * ∫ ω in ((4 : ℝ) / 2)..(4 : ℝ), Complex.exp (Complex.I * (ω : ℂ))‖ ≤
      8 / (1 + 4) := by
  refine ⟨?_, ?_⟩
  · simpa using norm_fejer_complex_exp_integral_le (w := ((1 / 2 : ℝ) : ℂ) + (2 : ℂ) * Complex.I) (by norm_num)
  · simpa using norm_omega_avg_cexp_le (ω_m := 4) (by norm_num) Complex.I

end ZeroHardGapAH.PerfBoxBridges
