/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.SmoothBumps
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — 3-Fold IBP Decay & Entire Short-Interval Mellin Kernel

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. **Exact 3-Fold IBP Decay for `macroBump` & `microBump`** (`macroBump_ibp3_le`, `microBump_ibp3_le`):
   Boundary terms cancel identically at every knot, yielding `O(1 / (r² ‖z‖³))` and `O(1 / (δ² ‖z‖³))`.
2. **Entire Short-Interval Mellin Kernel `shortIntervalMellinKernel Δ a b φ t s`:**
   - Proved entire in `s : ℂ` (`differentiable_shortIntervalMellinKernel`).
   - Exact factor identity `∫_0^Δ e^{s w} dw = (e^{Δ s} - 1) / s` for `s ≠ 0`.
   - Direct specialization `norm_bumpMellinTransform_macroBump_ibp3_le` for `s - i t`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex MeasureTheory Real Set Filter

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Three-Fold Integration by Parts for `macroBump` & `microBump` -/

/-- Exact 3-fold IBP identity on a single smooth piece `[c, d]` whose 1st and 2nd derivatives
vanish at both endpoints `c, d`. -/
private lemma ibp3_smooth_piece {c d : ℝ} {f f₁ f₂ f₃ : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hf1 : f₁ c = 0 ∧ f₁ d = 0) (hf2 : f₂ c = 0 ∧ f₂ d = 0)
    (hd1 : ∀ y ∈ Set.uIcc c d, HasDerivAt f (f₁ y) y)
    (hd2 : ∀ y ∈ Set.uIcc c d, HasDerivAt f₁ (f₂ y) y)
    (hd3 : ∀ y ∈ Set.uIcc c d, HasDerivAt f₂ (f₃ y) y)
    (hi1 : IntervalIntegrable f₁ volume c d)
    (hi2 : IntervalIntegrable f₂ volume c d)
    (hi3 : IntervalIntegrable f₃ volume c d) :
    ∫ y in c..d, (f y : ℂ) * Complex.exp (z * (y : ℂ)) =
      ((f d : ℂ) * Complex.exp (z * (d : ℂ)) - (f c : ℂ) * Complex.exp (z * (c : ℂ))) / z -
        (1 / z ^ 3) * ∫ y in c..d, (f₃ y : ℂ) * Complex.exp (z * (y : ℂ)) := by
  have hstep : ∀ (g g' : ℝ → ℝ),
      (∀ y ∈ Set.uIcc c d, HasDerivAt g (g' y) y) → IntervalIntegrable g' volume c d →
      ∫ y in c..d, (g y : ℂ) * Complex.exp (z * (y : ℂ)) =
        ((g d : ℂ) * Complex.exp (z * (d : ℂ)) - (g c : ℂ) * Complex.exp (z * (c : ℂ))) / z -
          (1 / z) * ∫ y in c..d, (g' y : ℂ) * Complex.exp (z * (y : ℂ)) := by
    intro g g' hgd hg'i
    have hE : ∀ y ∈ Set.uIcc c d,
        HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ)) / z) (Complex.exp (z * (y : ℂ))) y := fun y _ => by
      have h1 : HasDerivAt (fun x : ℝ => z * (x : ℂ)) z y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul z
      convert h1.cexp.div_const z using 1; field_simp [hz]
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun y => (g y : ℂ)) (u' := fun y => (g' y : ℂ))
      (v := fun y => Complex.exp (z * (y : ℂ)) / z) (v' := fun y => Complex.exp (z * (y : ℂ)))
      (fun y hy => (hgd y hy).ofReal_comp) hE
      ⟨Complex.ofRealCLM.integrable_comp hg'i.1, Complex.ofRealCLM.integrable_comp hg'i.2⟩
      ((by fun_prop : Continuous fun y : ℝ => Complex.exp (z * (y : ℂ))).intervalIntegrable c d)
    rw [h]
    have hrew : ∫ y in c..d, (g' y : ℂ) * (Complex.exp (z * (y : ℂ)) / z) =
        (1 / z) * ∫ y in c..d, (g' y : ℂ) * Complex.exp (z * (y : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun y _ => by ring
    rw [hrew]; ring
  have h1 := hstep f f₁ hd1 hi1
  have h2 := hstep f₁ f₂ hd2 hi2
  have h3 := hstep f₂ f₃ hd3 hi3
  rw [hf1.1, hf1.2, Complex.ofReal_zero] at h2
  rw [hf2.1, hf2.2, Complex.ofReal_zero] at h3
  rw [h1, h2, h3]; ring

private lemma norm_exp_integral_le {c d M : ℝ} (hcd : c ≤ d) (hM : 0 ≤ M)
    {g : ℝ → ℝ} (hg : ∀ y ∈ Set.uIoc c d, |g y| ≤ M) (z : ℂ) :
    ‖∫ y in c..d, (g y : ℂ) * Complex.exp (z * (y : ℂ))‖ ≤
      M * max (Real.exp (z.re * c)) (Real.exp (z.re * d)) * (d - c) := by
  calc ‖∫ y in c..d, (g y : ℂ) * Complex.exp (z * (y : ℂ))‖
      ≤ M * max (Real.exp (z.re * c)) (Real.exp (z.re * d)) * |d - c| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
            show (z * (y : ℂ)).re = z.re * y by simp]
        rw [Set.uIoc_of_le hcd] at hy
        have hexp : Real.exp (z.re * y) ≤ max (Real.exp (z.re * c)) (Real.exp (z.re * d)) := by
          by_cases hre : 0 ≤ z.re
          · exact (Real.exp_le_exp.mpr (by nlinarith [hy.2])).trans (le_max_right _ _)
          · exact (Real.exp_le_exp.mpr (by nlinarith [hy.1])).trans (le_max_left _ _)
        exact mul_le_mul (hg y (by rw [Set.uIoc_of_le hcd]; exact hy)) hexp (Real.exp_pos _).le hM
    _ = M * max (Real.exp (z.re * c)) (Real.exp (z.re * d)) * (d - c) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hcd)]

/-- **Three-Fold IBP Decay Bound for `macroBump a b r`:**
For any `0 < r` with `2 r ≤ b - a` and any `z : ℂ` (`z ≠ 0`),
`‖∫ y in a..b, (macroBump a b r y : ℂ) * exp (z * y)‖ ≤ (120 / r²) * max (e^{z.re * a}) (e^{z.re * b}) / ‖z‖³`. -/
theorem macroBump_ibp3_le {a b r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ b - a) {z : ℂ} (hz : z ≠ 0) :
    ‖∫ y in a..b, (macroBump a b r y : ℂ) * Complex.exp (z * (y : ℂ))‖ ≤
      (120 / r ^ 2) * max (Real.exp (z.re * a)) (Real.exp (z.re * b)) / ‖z‖ ^ 3 := by
  have hint_all : ∀ u v : ℝ, IntervalIntegrable (fun y : ℝ => (macroBump a b r y : ℂ) * Complex.exp (z * (y : ℂ))) volume u v :=
    fun u v => ((Complex.continuous_ofReal.comp (continuous_macroBump hr h2r)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable u v
  have hsplit : ∫ y in a..b, (macroBump a b r y : ℂ) * Complex.exp (z * (y : ℂ)) =
      (∫ y in a..(a + r), (macroBump a b r y : ℂ) * Complex.exp (z * (y : ℂ))) +
      (∫ y in (a + r)..(b - r), (macroBump a b r y : ℂ) * Complex.exp (z * (y : ℂ))) +
      (∫ y in (b - r)..b, (macroBump a b r y : ℂ) * Complex.exp (z * (y : ℂ))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint_all a (a + r)) (hint_all (a + r) (b - r)),
        intervalIntegral.integral_add_adjacent_intervals (hint_all a (b - r)) (hint_all (b - r) b)]
  -- Piece 1: `[a, a + r]`, agrees with `p((y - a)/r)`
  let L0 : ℝ → ℝ := fun y => smoothStep5 ((y - a) / r)
  let L1 : ℝ → ℝ := fun y => smoothStep5Deriv1 ((y - a) / r) / r
  let L2 : ℝ → ℝ := fun y => smoothStep5Deriv2 ((y - a) / r) / r ^ 2
  let L3 : ℝ → ℝ := fun y => smoothStep5Deriv3 ((y - a) / r) / r ^ 3
  have hL_eq : ∫ y in a..(a + r), (macroBump a b r y : ℂ) * Complex.exp (z * (y : ℂ)) =
      ∫ y in a..(a + r), (L0 y : ℂ) * Complex.exp (z * (y : ℂ)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    congr 2; unfold macroBump L0
    by_cases hya : y ≤ a
    · have hy_eq : y = a := le_antisymm hya hy.1
      rw [ite_eq_left hya, hy_eq, sub_self, zero_div, smoothStep5_endpoints.1]
    · rw [ite_eq_right hya, ite_eq_left hy.2]
  have hL_ibp := ibp3_smooth_piece (c := a) (d := a + r) (f := L0) (f₁ := L1) (f₂ := L2) (f₃ := L3) hz
    ⟨by simp [L1, smoothStep5_endpoints.2.2.1],
     by simp [L1, show a + r - a = r by ring, div_self hr.ne', smoothStep5_endpoints.2.2.2.1]⟩
    ⟨by simp [L2, smoothStep5_endpoints.2.2.2.2.1],
     by simp [L2, show a + r - a = r by ring, div_self hr.ne', smoothStep5_endpoints.2.2.2.2.2]⟩
    (fun y _ => by
      have ha : HasDerivAt (fun x => (x - a) / r) (1 / r) y := by simpa using ((hasDerivAt_id' y).sub_const a).div_const r
      exact ((hasDerivAt_smoothStep5 _).comp y ha).congr_deriv (by dsimp [L1]; ring))
    (fun y _ => by
      have ha : HasDerivAt (fun x => (x - a) / r) (1 / r) y := by simpa using ((hasDerivAt_id' y).sub_const a).div_const r
      exact (((hasDerivAt_smoothStep5Deriv1 _).comp y ha).div_const r).congr_deriv (by dsimp [L2]; ring))
    (fun y _ => by
      have ha : HasDerivAt (fun x => (x - a) / r) (1 / r) y := by simpa using ((hasDerivAt_id' y).sub_const a).div_const r
      exact (((hasDerivAt_smoothStep5Deriv2 _).comp y ha).div_const (r ^ 2)).congr_deriv (by dsimp [L3]; ring))
    ((by dsimp [L1, smoothStep5Deriv1]; fun_prop : Continuous L1).intervalIntegrable a (a + r))
    ((by dsimp [L2, smoothStep5Deriv2]; fun_prop : Continuous L2).intervalIntegrable a (a + r))
    ((by dsimp [L3, smoothStep5Deriv3]; fun_prop : Continuous L3).intervalIntegrable a (a + r))
  -- Piece 2: `[a + r, b - r]`, `macroBump = 1`
  have hM_eq : ∫ y in (a + r)..(b - r), (macroBump a b r y : ℂ) * Complex.exp (z * (y : ℂ)) =
      (Complex.exp (z * ((b - r : ℝ) : ℂ)) - Complex.exp (z * ((a + r : ℝ) : ℂ))) / z := by
    have hcongr : ∫ y in (a + r)..(b - r), (macroBump a b r y : ℂ) * Complex.exp (z * (y : ℂ)) =
        ∫ y in (a + r)..(b - r), Complex.exp (z * (y : ℂ)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [macroBump_eq_one hr hy.1 hy.2, Complex.ofReal_one, one_mul]
    rw [hcongr, integral_exp_mul_complex hz]
  -- Piece 3: `[b - r, b]`, agrees with `p((b - y)/r)`
  let R0 : ℝ → ℝ := fun y => smoothStep5 ((b - y) / r)
  let R1 : ℝ → ℝ := fun y => -(smoothStep5Deriv1 ((b - y) / r) / r)
  let R2 : ℝ → ℝ := fun y => smoothStep5Deriv2 ((b - y) / r) / r ^ 2
  let R3 : ℝ → ℝ := fun y => -(smoothStep5Deriv3 ((b - y) / r) / r ^ 3)
  have hR_eq : ∫ y in (b - r)..b, (macroBump a b r y : ℂ) * Complex.exp (z * (y : ℂ)) =
      ∫ y in (b - r)..b, (R0 y : ℂ) * Complex.exp (z * (y : ℂ)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    congr 2; unfold macroBump R0
    have hnot1 : ¬(y ≤ a) := by linarith [hy.1, hr, h2r]
    rw [ite_eq_right hnot1]
    by_cases hy2 : y ≤ a + r
    · have hy_eq1 : y = a + r := by linarith [hy.1, h2r]
      have hy_eq2 : y = b - r := by linarith [hy.1, h2r]
      rw [ite_eq_left hy2, hy_eq1, show a + r - a = r by ring, div_self hr.ne',
          show b - (a + r) = r by linarith [hy_eq1, hy_eq2], div_self hr.ne']
    · rw [ite_eq_right hy2]
      by_cases hybr : y ≤ b - r
      · have hy_eq : y = b - r := le_antisymm hybr hy.1
        rw [ite_eq_left hybr, hy_eq, show b - (b - r) = r by ring, div_self hr.ne', smoothStep5_endpoints.2.1]
      · rw [ite_eq_right hybr, ite_eq_left hy.2]
  have hR_ibp := ibp3_smooth_piece (c := b - r) (d := b) (f := R0) (f₁ := R1) (f₂ := R2) (f₃ := R3) hz
    ⟨by simp [R1, show b - (b - r) = r by ring, div_self hr.ne', smoothStep5_endpoints.2.2.2.1],
     by simp [R1, smoothStep5_endpoints.2.2.1]⟩
    ⟨by simp [R2, show b - (b - r) = r by ring, div_self hr.ne', smoothStep5_endpoints.2.2.2.2.2],
     by simp [R2, smoothStep5_endpoints.2.2.2.2.1]⟩
    (fun y _ => by
      have ha : HasDerivAt (fun x => (b - x) / r) (-(1 / r)) y := by
        exact (((hasDerivAt_const y b).sub (hasDerivAt_id' y)).div_const r).congr_deriv (by ring)
      exact ((hasDerivAt_smoothStep5 _).comp y ha).congr_deriv (by dsimp [R1]; ring))
    (fun y _ => by
      have ha : HasDerivAt (fun x => (b - x) / r) (-(1 / r)) y := by
        exact (((hasDerivAt_const y b).sub (hasDerivAt_id' y)).div_const r).congr_deriv (by ring)
      exact ((((hasDerivAt_smoothStep5Deriv1 _).comp y ha).div_const r).neg).congr_deriv (by dsimp [R2]; ring))
    (fun y _ => by
      have ha : HasDerivAt (fun x => (b - x) / r) (-(1 / r)) y := by
        exact (((hasDerivAt_const y b).sub (hasDerivAt_id' y)).div_const r).congr_deriv (by ring)
      exact (((hasDerivAt_smoothStep5Deriv2 _).comp y ha).div_const (r ^ 2)).congr_deriv (by dsimp [R3]; ring))
    ((by dsimp [R1, smoothStep5Deriv1]; fun_prop : Continuous R1).intervalIntegrable (b - r) b)
    ((by dsimp [R2, smoothStep5Deriv2]; fun_prop : Continuous R2).intervalIntegrable (b - r) b)
    ((by dsimp [R3, smoothStep5Deriv3]; fun_prop : Continuous R3).intervalIntegrable (b - r) b)
  -- Cancel all boundary terms identically!
  have hL0_end : L0 a = 0 ∧ L0 (a + r) = 1 :=
    ⟨by simp [L0, smoothStep5_endpoints.1],
     by simp [L0, show a + r - a = r by ring, div_self hr.ne', smoothStep5_endpoints.2.1]⟩
  have hR0_end : R0 (b - r) = 1 ∧ R0 b = 0 :=
    ⟨by simp [R0, show b - (b - r) = r by ring, div_self hr.ne', smoothStep5_endpoints.2.1],
     by simp [R0, smoothStep5_endpoints.1]⟩
  rw [hL0_end.1, hL0_end.2] at hL_ibp
  rw [hR0_end.1, hR0_end.2] at hR_ibp
  have hcomb : ∫ y in a..b, (macroBump a b r y : ℂ) * Complex.exp (z * (y : ℂ)) =
      -(1 / z ^ 3) * ((∫ y in a..(a + r), (L3 y : ℂ) * Complex.exp (z * (y : ℂ))) +
        (∫ y in (b - r)..b, (R3 y : ℂ) * Complex.exp (z * (y : ℂ)))) := by
    rw [hsplit, hL_eq, hL_ibp, hM_eq, hR_eq, hR_ibp]; simp; ring
  rw [hcomb, norm_mul, norm_neg, norm_div, norm_one, norm_pow, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hL3_bd : ∀ y ∈ Set.uIoc a (a + r), |L3 y| ≤ 60 / r ^ 3 := fun y hy => by
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hp := (smoothStep5_bounds (v := (y - a) / r) (by rw [le_div_iff₀ hr]; linarith [hy.1])
      (by rw [div_le_one hr]; linarith [hy.2])).2.2.2.2
    dsimp only [L3]; rw [abs_div, abs_of_pos (pow_pos hr 3)]
    exact div_le_div_of_nonneg_right hp (by positivity)
  have hR3_bd : ∀ y ∈ Set.uIoc (b - r) b, |R3 y| ≤ 60 / r ^ 3 := fun y hy => by
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hp := (smoothStep5_bounds (v := (b - y) / r) (by rw [le_div_iff₀ hr]; linarith [hy.2])
      (by rw [div_le_one hr]; linarith [hy.1])).2.2.2.2
    dsimp only [R3]; rw [abs_neg, abs_div, abs_of_pos (pow_pos hr 3)]
    exact div_le_div_of_nonneg_right hp (by positivity)
  have hmax1 : max (Real.exp (z.re * a)) (Real.exp (z.re * (a + r))) ≤
      max (Real.exp (z.re * a)) (Real.exp (z.re * b)) := by
    refine max_le (le_max_left _ _) ?_
    by_cases hre : 0 ≤ z.re
    · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_left _ _)
  have hmax2 : max (Real.exp (z.re * (b - r))) (Real.exp (z.re * b)) ≤
      max (Real.exp (z.re * a)) (Real.exp (z.re * b)) := by
    refine max_le ?_ (le_max_right _ _)
    by_cases hre : 0 ≤ z.re
    · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_left _ _)
  have h1 := norm_exp_integral_le (by linarith : a ≤ a + r) (by positivity) hL3_bd z
  have h2 := norm_exp_integral_le (by linarith : b - r ≤ b) (by positivity) hR3_bd z
  have hcalc : (60 / r ^ 3) * max (Real.exp (z.re * a)) (Real.exp (z.re * b)) * r +
      (60 / r ^ 3) * max (Real.exp (z.re * a)) (Real.exp (z.re * b)) * r =
      (120 / r ^ 2) * max (Real.exp (z.re * a)) (Real.exp (z.re * b)) := by
    field_simp [hr.ne']; ring
  calc ‖(∫ y in a..(a + r), (L3 y : ℂ) * Complex.exp (z * (y : ℂ))) +
          (∫ y in (b - r)..b, (R3 y : ℂ) * Complex.exp (z * (y : ℂ)))‖
      ≤ ‖∫ y in a..(a + r), (L3 y : ℂ) * Complex.exp (z * (y : ℂ))‖ +
        ‖∫ y in (b - r)..b, (R3 y : ℂ) * Complex.exp (z * (y : ℂ))‖ := norm_add_le _ _
    _ ≤ (60 / r ^ 3) * max (Real.exp (z.re * a)) (Real.exp (z.re * (a + r))) * ((a + r) - a) +
        (60 / r ^ 3) * max (Real.exp (z.re * (b - r))) (Real.exp (z.re * b)) * (b - (b - r)) := add_le_add h1 h2
    _ ≤ (60 / r ^ 3) * max (Real.exp (z.re * a)) (Real.exp (z.re * b)) * r +
        (60 / r ^ 3) * max (Real.exp (z.re * a)) (Real.exp (z.re * b)) * r := by
          have hr1 : a + r - a = r := by ring
          have hr2 : b - (b - r) = r := by ring
          rw [hr1, hr2]; gcongr
    _ = (120 / r ^ 2) * max (Real.exp (z.re * a)) (Real.exp (z.re * b)) := hcalc

/-- **Three-Fold IBP Decay Bound for `microBump y0 δ j`:**
For any `δ > 0`, `j : ℕ`, `z ≠ 0` (`a := y0 + j δ`),
`‖∫ y in a..(a + 2 δ), (microBump y0 δ j y : ℂ) * exp (z * y)‖ ≤ (1200 / δ²) * max (e^{z.re * a}) (e^{z.re * (a + 2 δ)}) / ‖z‖³`. -/
theorem microBump_ibp3_le {y0 δ : ℝ} (hδ : 0 < δ) (j : ℕ) {z : ℂ} (hz : z ≠ 0) :
    let a := y0 + (j : ℝ) * δ
    ‖∫ y in a..(a + 2 * δ), (microBump y0 δ j y : ℂ) * Complex.exp (z * (y : ℂ))‖ ≤
      (1200 / δ ^ 2) * max (Real.exp (z.re * a)) (Real.exp (z.re * (a + 2 * δ))) / ‖z‖ ^ 3 := by
  intro a
  set c : ℝ := Real.pi / 2
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 2 := by dsimp [c]; linarith [Real.pi_lt_four]
  have hint_all : ∀ u v : ℝ, IntervalIntegrable (fun y : ℝ => (microBump y0 δ j y : ℂ) * Complex.exp (z * (y : ℂ))) volume u v :=
    fun u v => ((Complex.continuous_ofReal.comp (continuous_microBump hδ j)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable u v
  have hsplit : ∫ y in a..(a + 2 * δ), (microBump y0 δ j y : ℂ) * Complex.exp (z * (y : ℂ)) =
      (∫ y in a..(a + δ), (microBump y0 δ j y : ℂ) * Complex.exp (z * (y : ℂ))) +
      (∫ y in (a + δ)..(a + 2 * δ), (microBump y0 δ j y : ℂ) * Complex.exp (z * (y : ℂ))) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_all a (a + δ)) (hint_all (a + δ) (a + 2 * δ))).symm
  -- Left half `[a, a + δ]`: `S0 y = sin (c * p((y - a)/δ))`
  let vL : ℝ → ℝ := fun y => (y - a) / δ
  let S0 : ℝ → ℝ := fun y => Real.sin (c * smoothStep5 (vL y))
  let S1 : ℝ → ℝ := fun y => c * smoothStep5Deriv1 (vL y) * Real.cos (c * smoothStep5 (vL y)) / δ
  let S2 : ℝ → ℝ := fun y => (c * smoothStep5Deriv2 (vL y) * Real.cos (c * smoothStep5 (vL y)) -
    c ^ 2 * (smoothStep5Deriv1 (vL y)) ^ 2 * Real.sin (c * smoothStep5 (vL y))) / δ ^ 2
  let S3 : ℝ → ℝ := fun y => (c * smoothStep5Deriv3 (vL y) * Real.cos (c * smoothStep5 (vL y)) -
    3 * c ^ 2 * smoothStep5Deriv1 (vL y) * smoothStep5Deriv2 (vL y) * Real.sin (c * smoothStep5 (vL y)) -
    c ^ 3 * (smoothStep5Deriv1 (vL y)) ^ 3 * Real.cos (c * smoothStep5 (vL y))) / δ ^ 3
  -- Right half `[a + δ, a + 2 δ]`: `C0 y = cos (c * p((y - (a + δ))/δ))`
  let vR : ℝ → ℝ := fun y => (y - (a + δ)) / δ
  let C0 : ℝ → ℝ := fun y => Real.cos (c * smoothStep5 (vR y))
  let C1 : ℝ → ℝ := fun y => -(c * smoothStep5Deriv1 (vR y) * Real.sin (c * smoothStep5 (vR y))) / δ
  let C2 : ℝ → ℝ := fun y => (-(c * smoothStep5Deriv2 (vR y) * Real.sin (c * smoothStep5 (vR y))) -
    c ^ 2 * (smoothStep5Deriv1 (vR y)) ^ 2 * Real.cos (c * smoothStep5 (vR y))) / δ ^ 2
  let C3 : ℝ → ℝ := fun y => (-(c * smoothStep5Deriv3 (vR y) * Real.sin (c * smoothStep5 (vR y))) -
    3 * c ^ 2 * smoothStep5Deriv1 (vR y) * smoothStep5Deriv2 (vR y) * Real.cos (c * smoothStep5 (vR y)) +
    c ^ 3 * (smoothStep5Deriv1 (vR y)) ^ 3 * Real.sin (c * smoothStep5 (vR y))) / δ ^ 3
  have hvL_end : vL a = 0 ∧ vL (a + δ) = 1 :=
    ⟨by simp [vL], by simp [vL, show a + δ - a = δ by ring, div_self hδ.ne']⟩
  have hvR_end : vR (a + δ) = 0 ∧ vR (a + 2 * δ) = 1 :=
    ⟨by simp [vR], by simp [vR, show a + 2 * δ - (a + δ) = δ by ring, div_self hδ.ne']⟩
  have hS_eq : ∫ y in a..(a + δ), (microBump y0 δ j y : ℂ) * Complex.exp (z * (y : ℂ)) =
      ∫ y in a..(a + δ), (S0 y : ℂ) * Complex.exp (z * (y : ℂ)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    congr 2; unfold microBump S0 vL; dsimp only
    by_cases hya : y ≤ a
    · have hy_eq : y = a := le_antisymm hya hy.1
      rw [ite_eq_left hya, hy_eq, sub_self, zero_div, smoothStep5_endpoints.1, mul_zero, Real.sin_zero]
    · rw [ite_eq_right hya, ite_eq_left hy.2]
  have hC_eq : ∫ y in (a + δ)..(a + 2 * δ), (microBump y0 δ j y : ℂ) * Complex.exp (z * (y : ℂ)) =
      ∫ y in (a + δ)..(a + 2 * δ), (C0 y : ℂ) * Complex.exp (z * (y : ℂ)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (by linarith)] at hy
    congr 2; unfold microBump C0 vR; dsimp only
    have hnot1 : ¬(y ≤ y0 + (j : ℝ) * δ) := by dsimp only [a] at hy; linarith [hy.1, hδ]
    rw [ite_eq_right hnot1]
    by_cases hy1 : y ≤ y0 + (j : ℝ) * δ + δ
    · have hy_eq : y = a + δ := le_antisymm hy1 hy.1
      rw [ite_eq_left hy1, hy_eq, show a + δ - (y0 + (j : ℝ) * δ) = δ by dsimp [a]; ring,
          sub_self, div_self hδ.ne', zero_div,
          smoothStep5_endpoints.2.1, smoothStep5_endpoints.1, mul_one, mul_zero,
          Real.sin_pi_div_two, Real.cos_zero]
    · rw [ite_eq_right hy1, ite_eq_left hy.2]
  have hS_ibp := ibp3_smooth_piece (c := a) (d := a + δ) (f := S0) (f₁ := S1) (f₂ := S2) (f₃ := S3) hz
    ⟨by simp [S1, hvL_end.1, smoothStep5_endpoints.2.2.1], by simp [S1, hvL_end.2, smoothStep5_endpoints.2.2.2.1]⟩
    ⟨by simp [S2, hvL_end.1, smoothStep5_endpoints.2.2.1, smoothStep5_endpoints.2.2.2.2.1],
     by simp [S2, hvL_end.2, smoothStep5_endpoints.2.2.2.1, smoothStep5_endpoints.2.2.2.2.2]⟩
    (fun y _ => by
      have hv : HasDerivAt vL (1 / δ) y := by simpa [vL] using ((hasDerivAt_id' y).sub_const a).div_const δ
      have hp := ((hasDerivAt_smoothStep5 _).comp y hv).const_mul c
      exact ((Real.hasDerivAt_sin _).comp y hp).congr_deriv (by dsimp [S1]; ring))
    (fun y _ => by
      have hv : HasDerivAt vL (1 / δ) y := by simpa [vL] using ((hasDerivAt_id' y).sub_const a).div_const δ
      have hp := ((hasDerivAt_smoothStep5 _).comp y hv).const_mul c
      have hp1 := ((hasDerivAt_smoothStep5Deriv1 _).comp y hv).const_mul c
      have hcos := (Real.hasDerivAt_cos _).comp y hp
      exact ((hp1.mul hcos).div_const δ).congr_deriv (by dsimp [S2]; ring))
    (fun y _ => by
      have hv : HasDerivAt vL (1 / δ) y := by simpa [vL] using ((hasDerivAt_id' y).sub_const a).div_const δ
      have hp := ((hasDerivAt_smoothStep5 _).comp y hv).const_mul c
      have hp1 := (hasDerivAt_smoothStep5Deriv1 _).comp y hv
      have hp2 := ((hasDerivAt_smoothStep5Deriv2 _).comp y hv).const_mul c
      have hcos := (Real.hasDerivAt_cos _).comp y hp
      have hsin := (Real.hasDerivAt_sin _).comp y hp
      have hsq := ((hp1.pow 2).const_mul (c ^ 2)).mul hsin
      exact (((hp2.mul hcos).sub hsq).div_const (δ ^ 2)).congr_deriv (by dsimp [S3]; ring))
    ((by dsimp [S1, vL, smoothStep5, smoothStep5Deriv1]; fun_prop : Continuous S1).intervalIntegrable a (a + δ))
    ((by dsimp [S2, vL, smoothStep5, smoothStep5Deriv1, smoothStep5Deriv2]; fun_prop : Continuous S2).intervalIntegrable a (a + δ))
    ((by dsimp [S3, vL, smoothStep5, smoothStep5Deriv1, smoothStep5Deriv2, smoothStep5Deriv3]; fun_prop : Continuous S3).intervalIntegrable a (a + δ))
  have hC_ibp := ibp3_smooth_piece (c := a + δ) (d := a + 2 * δ) (f := C0) (f₁ := C1) (f₂ := C2) (f₃ := C3) hz
    ⟨by simp [C1, hvR_end.1, smoothStep5_endpoints.2.2.1], by simp [C1, hvR_end.2, smoothStep5_endpoints.2.2.2.1]⟩
    ⟨by simp [C2, hvR_end.1, smoothStep5_endpoints.2.2.1, smoothStep5_endpoints.2.2.2.2.1],
     by simp [C2, hvR_end.2, smoothStep5_endpoints.2.2.2.1, smoothStep5_endpoints.2.2.2.2.2]⟩
    (fun y _ => by
      have hv : HasDerivAt vR (1 / δ) y := by simpa [vR] using ((hasDerivAt_id' y).sub_const (a + δ)).div_const δ
      have hp := ((hasDerivAt_smoothStep5 _).comp y hv).const_mul c
      exact ((Real.hasDerivAt_cos _).comp y hp).congr_deriv (by dsimp [C1]; ring))
    (fun y _ => by
      have hv : HasDerivAt vR (1 / δ) y := by simpa [vR] using ((hasDerivAt_id' y).sub_const (a + δ)).div_const δ
      have hp := ((hasDerivAt_smoothStep5 _).comp y hv).const_mul c
      have hp1 := ((hasDerivAt_smoothStep5Deriv1 _).comp y hv).const_mul c
      have hsin := (Real.hasDerivAt_sin _).comp y hp
      exact (((hp1.mul hsin).neg).div_const δ).congr_deriv (by dsimp [C2]; ring))
    (fun y _ => by
      have hv : HasDerivAt vR (1 / δ) y := by simpa [vR] using ((hasDerivAt_id' y).sub_const (a + δ)).div_const δ
      have hp := ((hasDerivAt_smoothStep5 _).comp y hv).const_mul c
      have hp1 := (hasDerivAt_smoothStep5Deriv1 _).comp y hv
      have hp2 := ((hasDerivAt_smoothStep5Deriv2 _).comp y hv).const_mul c
      have hcos := (Real.hasDerivAt_cos _).comp y hp
      have hsin := (Real.hasDerivAt_sin _).comp y hp
      have hsq := ((hp1.pow 2).const_mul (c ^ 2)).mul hcos
      exact ((((hp2.mul hsin).neg).sub hsq).div_const (δ ^ 2)).congr_deriv (by dsimp [C3]; ring))
    ((by dsimp [C1, vR, smoothStep5, smoothStep5Deriv1]; fun_prop : Continuous C1).intervalIntegrable (a + δ) (a + 2 * δ))
    ((by dsimp [C2, vR, smoothStep5, smoothStep5Deriv1, smoothStep5Deriv2]; fun_prop : Continuous C2).intervalIntegrable (a + δ) (a + 2 * δ))
    ((by dsimp [C3, vR, smoothStep5, smoothStep5Deriv1, smoothStep5Deriv2, smoothStep5Deriv3]; fun_prop : Continuous C3).intervalIntegrable (a + δ) (a + 2 * δ))
  have hS0_end : S0 a = 0 ∧ S0 (a + δ) = 1 :=
    ⟨by simp [S0, hvL_end.1, smoothStep5_endpoints.1],
     by simp [S0, hvL_end.2, smoothStep5_endpoints.2.1, c]⟩
  have hC0_end : C0 (a + δ) = 1 ∧ C0 (a + 2 * δ) = 0 :=
    ⟨by simp [C0, hvR_end.1, smoothStep5_endpoints.1],
     by simp [C0, hvR_end.2, smoothStep5_endpoints.2.1, c]⟩
  rw [hS0_end.1, hS0_end.2] at hS_ibp
  rw [hC0_end.1, hC0_end.2] at hC_ibp
  have hcomb : ∫ y in a..(a + 2 * δ), (microBump y0 δ j y : ℂ) * Complex.exp (z * (y : ℂ)) =
      -(1 / z ^ 3) * ((∫ y in a..(a + δ), (S3 y : ℂ) * Complex.exp (z * (y : ℂ))) +
        (∫ y in (a + δ)..(a + 2 * δ), (C3 y : ℂ) * Complex.exp (z * (y : ℂ)))) := by
    rw [hsplit, hS_eq, hS_ibp, hC_eq, hC_ibp]; simp; ring
  rw [hcomb, norm_mul, norm_neg, norm_div, norm_one, norm_pow, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have htrig_bd : ∀ (v θ : ℝ), 0 ≤ v → v ≤ 1 →
      |c * smoothStep5Deriv3 v * Real.cos θ| +
      |3 * c ^ 2 * smoothStep5Deriv1 v * smoothStep5Deriv2 v * Real.sin θ| +
      |c ^ 3 * (smoothStep5Deriv1 v) ^ 3 * Real.cos θ| ≤ 600 ∧
      |c * smoothStep5Deriv3 v * Real.sin θ| +
      |3 * c ^ 2 * smoothStep5Deriv1 v * smoothStep5Deriv2 v * Real.cos θ| +
      |c ^ 3 * (smoothStep5Deriv1 v) ^ 3 * Real.sin θ| ≤ 600 := fun v θ hv0 hv1 => by
    obtain ⟨_, _, hp1, hp2, hp3⟩ := smoothStep5_bounds hv0 hv1
    have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hc1 : |c| ≤ 2 := by rw [abs_of_pos hc_pos]; exact hc_le
    have hc2 : |c ^ 2| ≤ 4 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hc1 2).trans (by norm_num)
    have hc3 : |c ^ 3| ≤ 8 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hc1 3).trans (by norm_num)
    have hp1_3 : |(smoothStep5Deriv1 v) ^ 3| ≤ 8 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hp1 3).trans (by norm_num)
    have hprod_le : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 →
        |c * smoothStep5Deriv3 v * x| +
        |3 * c ^ 2 * smoothStep5Deriv1 v * smoothStep5Deriv2 v * y| +
        |c ^ 3 * (smoothStep5Deriv1 v) ^ 3 * x| ≤ 600 := fun {x y} hx hy => by
      have ht1 : |c * smoothStep5Deriv3 v * x| ≤ 2 * 60 * 1 := by
        simp only [abs_mul]; gcongr
      have ht2 : |3 * c ^ 2 * smoothStep5Deriv1 v * smoothStep5Deriv2 v * y| ≤ 3 * 4 * 2 * 15 * 1 := by
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; gcongr
      have ht3 : |c ^ 3 * (smoothStep5Deriv1 v) ^ 3 * x| ≤ 8 * 8 * 1 := by
        simp only [abs_mul]; gcongr
      linarith
    exact ⟨hprod_le hcos hsin, hprod_le hsin hcos⟩
  have hS3_bd : ∀ y ∈ Set.uIoc a (a + δ), |S3 y| ≤ 600 / δ ^ 3 := fun y hy => by
    rw [Set.uIoc_of_le (by linarith)] at hy
    have h := (htrig_bd (vL y) (c * smoothStep5 (vL y))
      (by rw [le_div_iff₀ hδ]; linarith [hy.1]) (by rw [div_le_one hδ]; linarith [hy.2])).1
    dsimp only [S3]; rw [abs_div, abs_of_pos (pow_pos hδ 3)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith [abs_sub (c * smoothStep5Deriv3 (vL y) * Real.cos (c * smoothStep5 (vL y)) -
      3 * c ^ 2 * smoothStep5Deriv1 (vL y) * smoothStep5Deriv2 (vL y) * Real.sin (c * smoothStep5 (vL y)))
      (c ^ 3 * (smoothStep5Deriv1 (vL y)) ^ 3 * Real.cos (c * smoothStep5 (vL y))),
      abs_sub (c * smoothStep5Deriv3 (vL y) * Real.cos (c * smoothStep5 (vL y)))
      (3 * c ^ 2 * smoothStep5Deriv1 (vL y) * smoothStep5Deriv2 (vL y) * Real.sin (c * smoothStep5 (vL y)))]
  have hC3_bd : ∀ y ∈ Set.uIoc (a + δ) (a + 2 * δ), |C3 y| ≤ 600 / δ ^ 3 := fun y hy => by
    rw [Set.uIoc_of_le (by linarith)] at hy
    have h := (htrig_bd (vR y) (c * smoothStep5 (vR y))
      (by rw [le_div_iff₀ hδ]; linarith [hy.1]) (by rw [div_le_one hδ]; linarith [hy.2])).2
    dsimp only [C3]; rw [abs_div, abs_of_pos (pow_pos hδ 3)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := abs_add_le (-(c * smoothStep5Deriv3 (vR y) * Real.sin (c * smoothStep5 (vR y))) -
      3 * c ^ 2 * smoothStep5Deriv1 (vR y) * smoothStep5Deriv2 (vR y) * Real.cos (c * smoothStep5 (vR y)))
      (c ^ 3 * (smoothStep5Deriv1 (vR y)) ^ 3 * Real.sin (c * smoothStep5 (vR y)))
    have h2 := abs_sub (-(c * smoothStep5Deriv3 (vR y) * Real.sin (c * smoothStep5 (vR y))))
      (3 * c ^ 2 * smoothStep5Deriv1 (vR y) * smoothStep5Deriv2 (vR y) * Real.cos (c * smoothStep5 (vR y)))
    rw [abs_neg] at h2; linarith
  have hmax1 : max (Real.exp (z.re * a)) (Real.exp (z.re * (a + δ))) ≤
      max (Real.exp (z.re * a)) (Real.exp (z.re * (a + 2 * δ))) := by
    refine max_le (le_max_left _ _) ?_
    by_cases hre : 0 ≤ z.re
    · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_left _ _)
  have hmax2 : max (Real.exp (z.re * (a + δ))) (Real.exp (z.re * (a + 2 * δ))) ≤
      max (Real.exp (z.re * a)) (Real.exp (z.re * (a + 2 * δ))) := by
    refine max_le ?_ (le_max_right _ _)
    by_cases hre : 0 ≤ z.re
    · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
    · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_left _ _)
  have h1 := norm_exp_integral_le (by linarith : a ≤ a + δ) (by positivity) hS3_bd z
  have h2 := norm_exp_integral_le (by linarith : a + δ ≤ a + 2 * δ) (by positivity) hC3_bd z
  have hcalc : (600 / δ ^ 3) * max (Real.exp (z.re * a)) (Real.exp (z.re * (a + 2 * δ))) * δ +
      (600 / δ ^ 3) * max (Real.exp (z.re * a)) (Real.exp (z.re * (a + 2 * δ))) * δ =
      (1200 / δ ^ 2) * max (Real.exp (z.re * a)) (Real.exp (z.re * (a + 2 * δ))) := by
    field_simp [hδ.ne']; ring
  calc ‖(∫ y in a..(a + δ), (S3 y : ℂ) * Complex.exp (z * (y : ℂ))) +
          (∫ y in (a + δ)..(a + 2 * δ), (C3 y : ℂ) * Complex.exp (z * (y : ℂ)))‖
      ≤ ‖∫ y in a..(a + δ), (S3 y : ℂ) * Complex.exp (z * (y : ℂ))‖ +
        ‖∫ y in (a + δ)..(a + 2 * δ), (C3 y : ℂ) * Complex.exp (z * (y : ℂ))‖ := norm_add_le _ _
    _ ≤ (600 / δ ^ 3) * max (Real.exp (z.re * a)) (Real.exp (z.re * (a + δ))) * ((a + δ) - a) +
        (600 / δ ^ 3) * max (Real.exp (z.re * (a + δ))) (Real.exp (z.re * (a + 2 * δ))) * ((a + 2 * δ) - (a + δ)) :=
          add_le_add h1 h2
    _ ≤ (600 / δ ^ 3) * max (Real.exp (z.re * a)) (Real.exp (z.re * (a + 2 * δ))) * δ +
        (600 / δ ^ 3) * max (Real.exp (z.re * a)) (Real.exp (z.re * (a + 2 * δ))) * δ := by
          have hr1 : a + δ - a = δ := by ring
          have hr2 : a + 2 * δ - (a + δ) = δ := by ring
          rw [hr1, hr2]; gcongr
    _ = (1200 / δ ^ 2) * max (Real.exp (z.re * a)) (Real.exp (z.re * (a + 2 * δ))) := hcalc

/-! ## 4. Entire Short-Interval Mellin Kernel `shortIntervalMellinKernel` -/

/-- Entire short-interval difference factor `E_Δ(s) = ∫_0^Δ e^{s w} dw` (equals `(e^{Δ s} - 1) / s`
for `s ≠ 0`, and `Δ` at `s = 0`). -/
def shortIntervalDiffFactor (Δ : ℝ) (s : ℂ) : ℂ :=
  ∫ w in (0 : ℝ)..Δ, Complex.exp (s * (w : ℂ))

/-- Entire windowed Mellin/Laplace transform `Φ_{a,b,φ}(t; s) = ∫_a^b φ(y) e^{(s - i t) y} dy`. -/
def bumpMellinTransform (a b : ℝ) (φ : ℝ → ℝ) (t : ℝ) (s : ℂ) : ℂ :=
  ∫ y in a..b, (φ y : ℂ) * Complex.exp ((s - (t : ℂ) * Complex.I) * (y : ℂ))

/-- **Entire Short-Interval Mellin Kernel (`shortIntervalMellinKernel`):**
`K_{Δ, a, b, φ}(t; s) = (∫_0^Δ e^{s w} dw) * (∫_a^b φ(y) e^{(s - i t) y} dy)`. -/
def shortIntervalMellinKernel (Δ a b : ℝ) (φ : ℝ → ℝ) (t : ℝ) (s : ℂ) : ℂ :=
  shortIntervalDiffFactor Δ s * bumpMellinTransform a b φ t s

lemma shortIntervalDiffFactor_eq_div (Δ : ℝ) {s : ℂ} (hs : s ≠ 0) :
    shortIntervalDiffFactor Δ s = (Complex.exp (s * (Δ : ℂ)) - 1) / s := by
  unfold shortIntervalDiffFactor
  rw [integral_exp_mul_complex hs]
  simp

lemma norm_shortIntervalDiffFactor_le_length {Δ : ℝ} (hΔ : 0 ≤ Δ) (s : ℂ) :
    ‖shortIntervalDiffFactor Δ s‖ ≤ max 1 (Real.exp (s.re * Δ)) * Δ := by
  unfold shortIntervalDiffFactor
  calc ‖∫ w in (0 : ℝ)..Δ, Complex.exp (s * (w : ℂ))‖
      ≤ max 1 (Real.exp (s.re * Δ)) * |Δ - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun w hw => ?_
        rw [Set.uIoc_of_le hΔ] at hw
        rw [Complex.norm_exp, show (s * (w : ℂ)).re = s.re * w by simp]
        by_cases hre : 0 ≤ s.re
        · exact (Real.exp_le_exp.mpr (by nlinarith [hw.2])).trans (le_max_right _ _)
        · exact (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hre) hw.1.le)).trans
            (by rw [Real.exp_zero]; exact le_max_left _ _)
    _ = max 1 (Real.exp (s.re * Δ)) * Δ := by rw [sub_zero, abs_of_nonneg hΔ]

lemma norm_shortIntervalDiffFactor_le_div (Δ : ℝ) {s : ℂ} (him : s.im ≠ 0) :
    ‖shortIntervalDiffFactor Δ s‖ ≤ (Real.exp (s.re * Δ) + 1) / |s.im| := by
  have hs : s ≠ 0 := fun h => him (by rw [h]; simp)
  rw [shortIntervalDiffFactor_eq_div Δ hs, norm_div]
  have hnum : ‖Complex.exp (s * (Δ : ℂ)) - 1‖ ≤ Real.exp (s.re * Δ) + 1 := by
    calc ‖Complex.exp (s * (Δ : ℂ)) - 1‖
        ≤ ‖Complex.exp (s * (Δ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = Real.exp (s.re * Δ) + 1 := by
          rw [Complex.norm_exp, show (s * (Δ : ℂ)).re = s.re * Δ by simp, norm_one]
  exact div_le_div₀ (by positivity) hnum (abs_pos.mpr him) (Complex.abs_im_le_norm s)

/-- `shortIntervalDiffFactor Δ` is entire in `s : ℂ`. -/
lemma differentiable_shortIntervalDiffFactor (Δ : ℝ) :
    Differentiable ℂ (shortIntervalDiffFactor Δ) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s w => Complex.exp (s * (w : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s w => (w : ℂ) * F s w
  set M : ℝ := |Δ|
  set B : ℝ := M * Real.exp ((|s₀.re| + 1) * M)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (a := 0) (b := Δ) (F := F) (F' := F') (x₀ := s₀) (s := Metric.ball s₀ 1)
    (bound := fun _ => B) (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s =>
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
    ((Complex.continuous_ofReal.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w hw s hs => by
      have hwM : |w| ≤ M := by
        have hwI := Set.uIoc_subset_uIcc hw
        rw [Set.mem_uIcc] at hwI
        rcases hwI with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self Δ)
        · rw [abs_of_nonpos h2]; linarith [neg_abs_le Δ]
      have hsre : |s.re| ≤ |s₀.re| + 1 := by
        have hd : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre := (Complex.abs_re_le_norm (s - s₀)).trans hd.le
        simp only [Complex.sub_re] at hre
        have htri := abs_add_le (s.re - s₀.re) s₀.re
        rw [sub_add_cancel] at htri
        linarith
      dsimp only [F', F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          show (s * (w : ℂ)).re = s.re * w by simp]
      have hprod : s.re * w ≤ (|s₀.re| + 1) * M := by
        calc s.re * w ≤ |s.re * w| := le_abs_self _
          _ = |s.re| * |w| := abs_mul _ _
          _ ≤ (|s₀.re| + 1) * M := mul_le_mul hsre hwM (abs_nonneg _) (by positivity)
      exact mul_le_mul hwM (Real.exp_le_exp.mpr hprod) (Real.exp_pos _).le (le_trans (abs_nonneg _) hwM))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun w _ s _ => by
      dsimp only [F', F]
      have h1 : HasDerivAt (fun z : ℂ => z * (w : ℂ)) (w : ℂ) s := by
        simpa using (hasDerivAt_id s).mul_const (w : ℂ)
      exact ((Complex.hasDerivAt_exp _).comp s h1).congr_deriv (mul_comm _ _))
  exact hmain.2.differentiableAt

/-- `bumpMellinTransform a b φ t` is entire in `s : ℂ` for any bounded measurable `φ` on `[a, b]`. -/
lemma differentiable_bumpMellinTransform {a b M_φ : ℝ} (hab : a ≤ b) (hM : 0 ≤ M_φ)
    {φ : ℝ → ℝ} (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.uIoc a b)))
    (hφ_bd : ∀ y ∈ Set.uIoc a b, |φ y| ≤ M_φ) (t : ℝ) :
    Differentiable ℂ (bumpMellinTransform a b φ t) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s y => (φ y : ℂ) * Complex.exp ((s - (t : ℂ) * Complex.I) * (y : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s y => (y : ℂ) * F s y
  set M : ℝ := max |a| |b|
  set B : ℝ := M * M_φ * Real.exp ((|s₀.re| + 1) * M)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (a := a) (b := b) (F := F) (F' := F') (x₀ := s₀) (s := Metric.ball s₀ 1)
    (bound := fun _ => B) (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s =>
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_meas).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    (by
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := M_φ * Real.exp (|s₀.re| * M)))
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_meas).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      have hyM : |y| ≤ M := by
        have hyI := Set.uIoc_subset_uIcc hy; rw [Set.uIcc_of_le hab] at hyI
        exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hyI.1],
                          by linarith [le_abs_self b, le_max_right |a| |b|, hyI.2]⟩
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          show ((s₀ - (t : ℂ) * Complex.I) * (y : ℂ)).re = s₀.re * y by simp]
      have hprod : s₀.re * y ≤ |s₀.re| * M :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hyM (abs_nonneg _))
      exact mul_le_mul (hφ_bd y hy) (Real.exp_le_exp.mpr hprod) (Real.exp_pos _).le hM)
    (Complex.continuous_ofReal.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_meas).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable))
    (Filter.Eventually.of_forall fun y hy s hs => by
      have hyM : |y| ≤ M := by
        have hyI := Set.uIoc_subset_uIcc hy; rw [Set.uIcc_of_le hab] at hyI
        exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hyI.1],
                          by linarith [le_abs_self b, le_max_right |a| |b|, hyI.2]⟩
      have hsre : |s.re| ≤ |s₀.re| + 1 := by
        have hd : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre := (Complex.abs_re_le_norm (s - s₀)).trans hd.le
        simp only [Complex.sub_re] at hre
        have htri := abs_add_le (s.re - s₀.re) s₀.re
        rw [sub_add_cancel] at htri
        linarith
      dsimp only [F', F]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Complex.norm_exp, show ((s - (t : ℂ) * Complex.I) * (y : ℂ)).re = s.re * y by simp]
      have hprod : s.re * y ≤ (|s₀.re| + 1) * M := by
        calc s.re * y ≤ |s.re * y| := le_abs_self _
          _ = |s.re| * |y| := abs_mul _ _
          _ ≤ (|s₀.re| + 1) * M := mul_le_mul hsre hyM (abs_nonneg _) (by positivity)
      have hM_nn : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
      calc |y| * (|φ y| * Real.exp (s.re * y))
          ≤ M * (M_φ * Real.exp ((|s₀.re| + 1) * M)) :=
            mul_le_mul hyM (mul_le_mul (hφ_bd y hy) (Real.exp_le_exp.mpr hprod) (Real.exp_pos _).le hM)
              (by positivity) hM_nn
        _ = B := by dsimp only [B]; ring)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun y _ s _ => by
      dsimp only [F', F]
      have h1 : HasDerivAt (fun z : ℂ => (z - (t : ℂ) * Complex.I) * (y : ℂ)) (y : ℂ) s := by
        simpa using ((hasDerivAt_id s).sub_const ((t : ℂ) * Complex.I)).mul_const (y : ℂ)
      exact (((Complex.hasDerivAt_exp _).comp s h1).const_mul (φ y : ℂ)).congr_deriv (by ring))
  exact hmain.2.differentiableAt

/-- **`shortIntervalMellinKernel Δ a b φ t` is entire in `s : ℂ`!** -/
theorem differentiable_shortIntervalMellinKernel {Δ a b M_φ : ℝ} (hab : a ≤ b) (hM : 0 ≤ M_φ)
    {φ : ℝ → ℝ} (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.uIoc a b)))
    (hφ_bd : ∀ y ∈ Set.uIoc a b, |φ y| ≤ M_φ) (t : ℝ) :
    Differentiable ℂ (shortIntervalMellinKernel Δ a b φ t) :=
  (differentiable_shortIntervalDiffFactor Δ).mul (differentiable_bumpMellinTransform hab hM hφ_meas hφ_bd t)

/-- Direct 3-fold IBP decay bound for `bumpMellinTransform a b (macroBump a b r) t s` (`s.im ≠ t`). -/
theorem norm_bumpMellinTransform_macroBump_ibp3_le {a b r t : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ b - a)
    {s : ℂ} (hne : s.im ≠ t) :
    ‖bumpMellinTransform a b (macroBump a b r) t s‖ ≤
      (120 / r ^ 2) * max (Real.exp (s.re * a)) (Real.exp (s.re * b)) / |s.im - t| ^ 3 := by
  set z : ℂ := s - (t : ℂ) * Complex.I
  have hz : z ≠ 0 := fun h => hne (by
    have := congrArg Complex.im h; simp [z] at this; linarith)
  have hzre : z.re = s.re := by simp [z]
  have hzim : |s.im - t| ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z; simpa [z] using h
  have hbase := macroBump_ibp3_le hr h2r hz
  rw [hzre] at hbase
  calc ‖bumpMellinTransform a b (macroBump a b r) t s‖
      ≤ (120 / r ^ 2) * max (Real.exp (s.re * a)) (Real.exp (s.re * b)) / ‖z‖ ^ 3 := hbase
    _ ≤ (120 / r ^ 2) * max (Real.exp (s.re * a)) (Real.exp (s.re * b)) / |s.im - t| ^ 3 := by
        refine div_le_div_of_nonneg_left (by positivity) (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) 3)
          (pow_le_pow_left₀ (abs_nonneg _) hzim 3)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `smoothStep5` endpoints, exact `sum_sq_microBump_eq_one` at `K = 4, y = 2.5`,
and holomorphicity of `shortIntervalMellinKernel` on `[0, 1]`. -/
example :
    smoothStep5 0 = 0 ∧ smoothStep5 1 = 1 ∧
    ∑ j ∈ Finset.range 4, (microBump 0 1 j (5 / 2)) ^ 2 = 1 ∧
    Differentiable ℂ (shortIntervalMellinKernel (1 / 10) 0 1 (macroBump 0 1 (1 / 4)) 20) :=
  ⟨smoothStep5_endpoints.1, smoothStep5_endpoints.2.1,
   sum_sq_microBump_eq_one one_pos (by norm_num) (by norm_num) (by norm_num),
   differentiable_shortIntervalMellinKernel zero_le_one zero_le_one
     (continuous_macroBump (by norm_num) (by norm_num)).aestronglyMeasurable
     (fun y _ => by
       have h := macroBump_bounds (a := 0) (b := 1) (r := 1 / 4) (y := y) (by norm_num) (by norm_num)
       rw [abs_of_nonneg h.1]; exact h.2)
     20⟩

end ZeroHardGapAH.ParityPerron
