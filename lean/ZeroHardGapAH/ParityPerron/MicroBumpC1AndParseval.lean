/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.BumpMellinKernel
import ZeroHardGapAH.ParityPerron.ExactPlancherelAndChi
import ZeroHardGapAH.ParityPerron.NarrowBandToeplitzUV
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — `C¹` Micro-Bumps & Polarized Exact Parseval

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. **Global `C¹` Regularity of `microBump`** (`microBumpDeriv`, `hasDerivAt_microBump`,
   `continuous_microBumpDeriv`, `abs_microBumpDeriv_le`, `abs_microBump_sub_le`):
   Proves `microBump y0 δ j` is globally `C¹` on `ℝ` with `|ψ_j'(y)| ≤ 4 / δ` and Lipschitz constant `4 / δ`.
2. **Polarized Exact Plancherel Identity & Tail Helpers** (`exact_plancherel_inner_eq`,
   `integral_abs_ge_inv_pow6`, `intervalIntegral_finset_sum`):
   4-term polarization of `exact_plancherel_interval_eq` giving exact `1 / (2π)` Parseval identity
   `∫ y in a..b, g y * conj (h y) = (1 / (2π)) * ∫ u : ℝ, ĝ(u) * conj (ĥ(u))`, plus the `|t|⁻⁶` tail
   integral used by `MicroMacroLowFreq.micro_to_macro_low_freq_bridge`.
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Global `C¹` Derivative & Lipschitz Bound for `microBump` -/

/-- Exact global `C¹` derivative of `microBump y0 δ j`. -/
def microBumpDeriv (y0 δ : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  let a := y0 + (j : ℝ) * δ
  if y ≤ a then 0
  else if y ≤ a + δ then
    (Real.pi / (2 * δ)) * Real.cos ((Real.pi / 2) * smoothStep5 ((y - a) / δ)) *
      smoothStep5Deriv1 ((y - a) / δ)
  else if y ≤ a + 2 * δ then
    -(Real.pi / (2 * δ)) * Real.sin ((Real.pi / 2) * smoothStep5 ((y - (a + δ)) / δ)) *
      smoothStep5Deriv1 ((y - (a + δ)) / δ)
  else 0

lemma microBumpDeriv_eq_zero_of_outside {y0 δ : ℝ} (hδ : 0 < δ) (j : ℕ) {y : ℝ}
    (hy : y ≤ y0 + (j : ℝ) * δ ∨ y0 + ((j + 2 : ℕ) : ℝ) * δ ≤ y) :
    microBumpDeriv y0 δ j y = 0 := by
  unfold microBumpDeriv; dsimp only
  rcases hy with h1 | h2
  · rw [ite_eq_left h1]
  · have h2' : y0 + (j : ℝ) * δ + 2 * δ ≤ y := by push_cast at h2; linarith
    have hnot1 : ¬(y ≤ y0 + (j : ℝ) * δ) := by linarith
    have hnot2 : ¬(y ≤ y0 + (j : ℝ) * δ + δ) := by linarith
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
    by_cases heq : y ≤ y0 + (j : ℝ) * δ + 2 * δ
    · have hy_eq : y = y0 + (j : ℝ) * δ + 2 * δ := le_antisymm heq h2'
      rw [ite_eq_left heq, hy_eq,
          show (y0 + (j : ℝ) * δ + 2 * δ - (y0 + (j : ℝ) * δ + δ)) / δ = 1 by field_simp [hδ.ne']; ring,
          smoothStep5_endpoints.2.2.2.1, mul_zero]
    · rw [ite_eq_right heq]

lemma continuous_microBumpDeriv {y0 δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    Continuous (microBumpDeriv y0 δ j) := by
  unfold microBumpDeriv; dsimp only
  set a := y0 + (j : ℝ) * δ
  have hc1 : Continuous (fun y : ℝ => (Real.pi / (2 * δ)) *
      Real.cos ((Real.pi / 2) * smoothStep5 ((y - a) / δ)) * smoothStep5Deriv1 ((y - a) / δ)) := by
    unfold smoothStep5 smoothStep5Deriv1; fun_prop
  have hc2 : Continuous (fun y : ℝ => -(Real.pi / (2 * δ)) *
      Real.sin ((Real.pi / 2) * smoothStep5 ((y - (a + δ)) / δ)) * smoothStep5Deriv1 ((y - (a + δ)) / δ)) := by
    unfold smoothStep5 smoothStep5Deriv1; fun_prop
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun y hy => ?_
  · refine Continuous.if_le hc1 ?_ continuous_id continuous_const fun y hy => ?_
    · refine Continuous.if_le hc2 continuous_const continuous_id continuous_const fun y hy => ?_
      rw [hy, show a + 2 * δ - (a + δ) = δ by ring, div_self hδ.ne', smoothStep5_endpoints.2.2.2.1, mul_zero]
    · rw [hy, ite_eq_left (by linarith : a + δ ≤ a + 2 * δ), show a + δ - a = δ by ring,
          div_self hδ.ne', sub_self, zero_div, smoothStep5_endpoints.2.2.2.1,
          smoothStep5_endpoints.2.2.1, mul_zero, mul_zero]
  · rw [hy, ite_eq_left (by linarith : a ≤ a + δ), sub_self, zero_div, smoothStep5_endpoints.2.2.1, mul_zero]

lemma abs_microBumpDeriv_le {y0 δ : ℝ} (hδ : 0 < δ) (j : ℕ) (y : ℝ) :
    |microBumpDeriv y0 δ j y| ≤ 4 / δ := by
  unfold microBumpDeriv; dsimp only
  split_ifs with h1 h2 h3
  · rw [abs_zero]; positivity
  · have h0 : 0 ≤ (y - (y0 + (j : ℝ) * δ)) / δ := by rw [le_div_iff₀ hδ]; linarith
    have h1' : (y - (y0 + (j : ℝ) * δ)) / δ ≤ 1 := by rw [div_le_one hδ]; linarith
    have hd := (smoothStep5_bounds h0 h1').2.2.1
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (2 * δ))]
    have hcos : |Real.cos ((Real.pi / 2) * smoothStep5 ((y - (y0 + (j : ℝ) * δ)) / δ))| ≤ 1 :=
      Real.abs_cos_le_one _
    calc (Real.pi / (2 * δ)) * |Real.cos ((Real.pi / 2) * smoothStep5 ((y - (y0 + (j : ℝ) * δ)) / δ))| *
          |smoothStep5Deriv1 ((y - (y0 + (j : ℝ) * δ)) / δ)|
        ≤ (Real.pi / (2 * δ)) * 1 * 2 := by gcongr
      _ = Real.pi / δ := by field_simp [hδ.ne']
      _ ≤ 4 / δ := div_le_div_of_nonneg_right Real.pi_lt_four.le hδ.le
  · have h0 : 0 ≤ (y - (y0 + (j : ℝ) * δ + δ)) / δ := by rw [le_div_iff₀ hδ]; linarith
    have h1' : (y - (y0 + (j : ℝ) * δ + δ)) / δ ≤ 1 := by rw [div_le_one hδ]; linarith
    have hd := (smoothStep5_bounds h0 h1').2.2.1
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < Real.pi / (2 * δ))]
    have hsin : |Real.sin ((Real.pi / 2) * smoothStep5 ((y - (y0 + (j : ℝ) * δ + δ)) / δ))| ≤ 1 :=
      Real.abs_sin_le_one _
    calc (Real.pi / (2 * δ)) * |Real.sin ((Real.pi / 2) * smoothStep5 ((y - (y0 + (j : ℝ) * δ + δ)) / δ))| *
          |smoothStep5Deriv1 ((y - (y0 + (j : ℝ) * δ + δ)) / δ)|
        ≤ (Real.pi / (2 * δ)) * 1 * 2 := by gcongr
      _ = Real.pi / δ := by field_simp [hδ.ne']
      _ ≤ 4 / δ := div_le_div_of_nonneg_right Real.pi_lt_four.le hδ.le
  · rw [abs_zero]; positivity

private lemma hasDerivAt_microBump_left {y0 δ : ℝ} (_hδ : 0 < δ) (j : ℕ) (y : ℝ) :
    HasDerivAt (fun x => Real.sin ((Real.pi / 2) * smoothStep5 ((x - (y0 + (j : ℝ) * δ)) / δ)))
      ((Real.pi / (2 * δ)) * Real.cos ((Real.pi / 2) * smoothStep5 ((y - (y0 + (j : ℝ) * δ)) / δ)) *
        smoothStep5Deriv1 ((y - (y0 + (j : ℝ) * δ)) / δ)) y := by
  have hlin : HasDerivAt (fun x => (x - (y0 + (j : ℝ) * δ)) / δ) (1 / δ) y := by
    simpa using ((hasDerivAt_id' y).sub_const (y0 + (j : ℝ) * δ)).div_const δ
  have hstep := (hasDerivAt_smoothStep5 ((y - (y0 + (j : ℝ) * δ)) / δ)).comp y hlin
  have hmul := hstep.const_mul (Real.pi / 2)
  exact (Real.hasDerivAt_sin _).comp y hmul |>.congr_deriv (by dsimp only [Function.comp_apply]; ring)

private lemma hasDerivAt_microBump_right {y0 δ : ℝ} (_hδ : 0 < δ) (j : ℕ) (y : ℝ) :
    HasDerivAt (fun x => Real.cos ((Real.pi / 2) * smoothStep5 ((x - (y0 + (j : ℝ) * δ + δ)) / δ)))
      (-(Real.pi / (2 * δ)) * Real.sin ((Real.pi / 2) * smoothStep5 ((y - (y0 + (j : ℝ) * δ + δ)) / δ)) *
        smoothStep5Deriv1 ((y - (y0 + (j : ℝ) * δ + δ)) / δ)) y := by
  have hlin : HasDerivAt (fun x => (x - (y0 + (j : ℝ) * δ + δ)) / δ) (1 / δ) y := by
    simpa using ((hasDerivAt_id' y).sub_const (y0 + (j : ℝ) * δ + δ)).div_const δ
  have hstep := (hasDerivAt_smoothStep5 ((y - (y0 + (j : ℝ) * δ + δ)) / δ)).comp y hlin
  have hmul := hstep.const_mul (Real.pi / 2)
  exact (Real.hasDerivAt_cos _).comp y hmul |>.congr_deriv (by dsimp only [Function.comp_apply]; ring)

/-- Global `HasDerivAt` for `microBump y0 δ j` at EVERY `y : ℝ` (all 3 seam points have `0` left & right derivs). -/
lemma hasDerivAt_microBump {y0 δ : ℝ} (hδ : 0 < δ) (j : ℕ) (y : ℝ) :
    HasDerivAt (microBump y0 δ j) (microBumpDeriv y0 δ j y) y := by
  set a := y0 + (j : ℝ) * δ
  have hlt_or : y < a ∨ y = a ∨ (a < y ∧ y < a + δ) ∨ y = a + δ ∨
      (a + δ < y ∧ y < a + 2 * δ) ∨ y = a + 2 * δ ∨ a + 2 * δ < y := by
    rcases lt_trichotomy y a with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
    · rcases lt_trichotomy y (a + δ) with h2 | rfl | h2
      · exact Or.inr (Or.inr (Or.inl ⟨h, h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rcases lt_trichotomy y (a + 2 * δ) with h3 | rfl | h3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))
  rcases hlt_or with h | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | h
  · have hloc : microBump y0 δ j =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h] with x hx
      unfold microBump; dsimp only; exact ite_eq_left (le_of_lt hx)
    have hdv : microBumpDeriv y0 δ j y = 0 := by unfold microBumpDeriv; dsimp only; exact ite_eq_left h.le
    rw [hdv]; exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hloc
  · have hdv : microBumpDeriv y0 δ j a = 0 := by unfold microBumpDeriv; dsimp only; exact ite_eq_left le_rfl
    rw [hdv, ← hasDerivWithinAt_univ]
    have hL : HasDerivWithinAt (microBump y0 δ j) 0 (Set.Iic a) a := by
      refine (hasDerivWithinAt_const a (Set.Iic a) (0 : ℝ)).congr (fun x hx => ?_) (by unfold microBump; dsimp only; exact ite_eq_left le_rfl)
      unfold microBump; dsimp only; exact ite_eq_left hx
    have hR : HasDerivWithinAt (microBump y0 δ j) 0 (Set.Ici a) a := by
      have hhd := (hasDerivAt_microBump_left (y0 := y0) hδ j a).hasDerivWithinAt (s := Set.Ici a)
      rw [sub_self, zero_div, smoothStep5_endpoints.2.2.1, mul_zero] at hhd
      refine hhd.congr_of_eventuallyEq ?_ (by
        unfold microBump; dsimp only; rw [ite_eq_left le_rfl, sub_self, zero_div, smoothStep5_endpoints.1, mul_zero, Real.sin_zero])
      filter_upwards [Ico_mem_nhdsGE (by linarith : a < a + δ)] with x hx
      by_cases hxa : x = a
      · subst hxa; unfold microBump; dsimp only
        rw [ite_eq_left le_rfl, sub_self, zero_div, smoothStep5_endpoints.1, mul_zero, Real.sin_zero]
      · unfold microBump; dsimp only
        rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxa))), ite_eq_left hx.2.le]
    simpa only [Set.Iic_union_Ici] using hL.union hR
  · have hloc : microBump y0 δ j =ᶠ[𝓝 y] fun x => Real.sin ((Real.pi / 2) * smoothStep5 ((x - a) / δ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with x hx
      unfold microBump; dsimp only; rw [ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2.le]
    have hdv : microBumpDeriv y0 δ j y = (Real.pi / (2 * δ)) *
        Real.cos ((Real.pi / 2) * smoothStep5 ((y - a) / δ)) * smoothStep5Deriv1 ((y - a) / δ) := by
      unfold microBumpDeriv; dsimp only; rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2.le]
    rw [hdv]; exact (hasDerivAt_microBump_left hδ j y).congr_of_eventuallyEq hloc
  · have hdv : microBumpDeriv y0 δ j (a + δ) = 0 := by
      unfold microBumpDeriv; dsimp only
      rw [ite_eq_right (by linarith), ite_eq_left le_rfl, show a + δ - a = δ by ring,
          div_self hδ.ne', smoothStep5_endpoints.2.2.2.1, mul_zero]
    rw [hdv, ← hasDerivWithinAt_univ]
    have hL : HasDerivWithinAt (microBump y0 δ j) 0 (Set.Iic (a + δ)) (a + δ) := by
      have hhd := (hasDerivAt_microBump_left (y0 := y0) hδ j (a + δ)).hasDerivWithinAt (s := Set.Iic (a + δ))
      rw [show a + δ - a = δ by ring, div_self hδ.ne', smoothStep5_endpoints.2.2.2.1, mul_zero] at hhd
      refine hhd.congr_of_eventuallyEq ?_ (by
        unfold microBump; dsimp only; rw [ite_eq_right (by linarith), ite_eq_left le_rfl])
      filter_upwards [Ioc_mem_nhdsLE (by linarith : a < a + δ)] with x hx
      unfold microBump; dsimp only; rw [ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2]
    have hR : HasDerivWithinAt (microBump y0 δ j) 0 (Set.Ici (a + δ)) (a + δ) := by
      have hhd := (hasDerivAt_microBump_right (y0 := y0) hδ j (a + δ)).hasDerivWithinAt (s := Set.Ici (a + δ))
      rw [sub_self, zero_div, smoothStep5_endpoints.2.2.1, mul_zero] at hhd
      refine hhd.congr_of_eventuallyEq ?_ (by
        unfold microBump; dsimp only
        rw [ite_eq_right (by linarith), ite_eq_left le_rfl, show a + δ - a = δ by ring,
            div_self hδ.ne', sub_self, zero_div, smoothStep5_endpoints.2.1, smoothStep5_endpoints.1,
            mul_one, mul_zero, Real.sin_pi_div_two, Real.cos_zero])
      filter_upwards [Ico_mem_nhdsGE (by linarith : a + δ < a + 2 * δ)] with x hx
      by_cases hxa : x = a + δ
      · subst hxa; unfold microBump; dsimp only
        rw [ite_eq_right (by linarith), ite_eq_left le_rfl, show a + δ - a = δ by ring,
            div_self hδ.ne', sub_self, zero_div, smoothStep5_endpoints.2.1, smoothStep5_endpoints.1,
            mul_one, mul_zero, Real.sin_pi_div_two, Real.cos_zero]
      · unfold microBump; dsimp only
        rw [ite_eq_right (by linarith [hx.1]),
            ite_eq_right (not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxa))), ite_eq_left hx.2.le]
    simpa only [Set.Iic_union_Ici] using hL.union hR
  · have hloc : microBump y0 δ j =ᶠ[𝓝 y] fun x => Real.cos ((Real.pi / 2) * smoothStep5 ((x - (a + δ)) / δ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with x hx
      unfold microBump; dsimp only
      rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2.le]
    have hdv : microBumpDeriv y0 δ j y = -(Real.pi / (2 * δ)) *
        Real.sin ((Real.pi / 2) * smoothStep5 ((y - (a + δ)) / δ)) * smoothStep5Deriv1 ((y - (a + δ)) / δ) := by
      unfold microBumpDeriv; dsimp only
      rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr h1), ite_eq_left h2.le]
    rw [hdv]; exact (hasDerivAt_microBump_right hδ j y).congr_of_eventuallyEq hloc
  · have hdv : microBumpDeriv y0 δ j (a + 2 * δ) = 0 := by
      unfold microBumpDeriv; dsimp only
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl,
          show a + 2 * δ - (a + δ) = δ by ring, div_self hδ.ne', smoothStep5_endpoints.2.2.2.1, mul_zero]
    rw [hdv, ← hasDerivWithinAt_univ]
    have hL : HasDerivWithinAt (microBump y0 δ j) 0 (Set.Iic (a + 2 * δ)) (a + 2 * δ) := by
      have hhd := (hasDerivAt_microBump_right (y0 := y0) hδ j (a + 2 * δ)).hasDerivWithinAt (s := Set.Iic (a + 2 * δ))
      rw [show a + 2 * δ - (a + δ) = δ by ring, div_self hδ.ne', smoothStep5_endpoints.2.2.2.1, mul_zero] at hhd
      refine hhd.congr_of_eventuallyEq ?_ (by
        unfold microBump; dsimp only
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl])
      filter_upwards [Ioc_mem_nhdsLE (by linarith : a + δ < a + 2 * δ)] with x hx
      unfold microBump; dsimp only
      rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2]
    have hR : HasDerivWithinAt (microBump y0 δ j) 0 (Set.Ici (a + 2 * δ)) (a + 2 * δ) := by
      refine (hasDerivWithinAt_const (a + 2 * δ) (Set.Ici (a + 2 * δ)) (0 : ℝ)).congr (fun x hx => ?_) ?_
      · exact microBump_eq_zero_of_outside hδ j (Or.inr (by dsimp only [a] at hx; push_cast; linarith [Set.mem_Ici.mp hx]))
      · exact microBump_eq_zero_of_outside hδ j (Or.inr (by dsimp only [a]; push_cast; linarith))
    simpa only [Set.Iic_union_Ici] using hL.union hR
  · have hloc : microBump y0 δ j =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      have h' : y0 + ((j + 2 : ℕ) : ℝ) * δ < y := by dsimp only [a] at h; push_cast; linarith
      filter_upwards [isOpen_Ioi.mem_nhds h'] with x hx
      exact microBump_eq_zero_of_outside hδ j (Or.inr (Set.mem_Ioi.mp hx).le)
    have hdv : microBumpDeriv y0 δ j y = 0 :=
      microBumpDeriv_eq_zero_of_outside hδ j (Or.inr (by dsimp only [a] at h; push_cast; linarith))
    rw [hdv]; exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hloc

lemma abs_microBump_sub_le {y0 δ : ℝ} (hδ : 0 < δ) (j : ℕ) (y₁ y₂ : ℝ) :
    |microBump y0 δ j y₂ - microBump y0 δ j y₁| ≤ (4 / δ) * |y₂ - y₁| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := microBump y0 δ j) (f' := microBumpDeriv y0 δ j) (s := Set.univ) (C := 4 / δ)
    (fun x _ => (hasDerivAt_microBump hδ j x).hasDerivWithinAt)
    (fun x _ => by simpa [Real.norm_eq_abs] using abs_microBumpDeriv_le hδ j x)
    convex_univ (Set.mem_univ y₁) (Set.mem_univ y₂)
  simpa [Real.norm_eq_abs] using h

/-! ## 2. Exact Polarized Plancherel Identity on `[a, b]` -/

/-- **Polarized Exact `L²` Plancherel Identity (`exact_plancherel_inner_eq`):**
For any `a ≤ b` and bounded `AEStronglyMeasurable` `g, h : ℝ → ℂ` on `[a, b]`:
`∫ y in a..b, g y * conj (h y) = (1 / (2π)) * ∫ u : ℝ, ĝ(u) * conj (ĥ(u))`. -/
theorem exact_plancherel_inner_eq {a b M_g M_h : ℝ} (hab : a ≤ b) (hMg : 0 ≤ M_g) (hMh : 0 ≤ M_h)
    {g h : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    (hg_bd : ∀ᵐ y ∂(volume.restrict (Set.Icc a b)), ‖g y‖ ≤ M_g)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc a b)))
    (hh_bd : ∀ᵐ y ∂(volume.restrict (Set.Icc a b)), ‖h y‖ ≤ M_h) :
    let ghat : ℝ → ℂ := fun u => ∫ y in a..b, g y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ)))
    let hhat : ℝ → ℂ := fun u => ∫ y in a..b, h y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ)))
    Integrable (fun u : ℝ => ghat u * conj (hhat u)) volume ∧
    ∫ y in a..b, g y * conj (h y) = (1 / (2 * Real.pi) : ℂ) * ∫ u : ℝ, ghat u * conj (hhat u) := by
  intro ghat hhat
  have hpol : ∀ u v : ℂ, (4 : ℂ) * (u * conj v) =
      (((‖u + v‖ ^ 2 - ‖u - v‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖u + Complex.I * v‖ ^ 2 - ‖u - Complex.I * v‖ ^ 2 : ℝ) : ℂ)) := by
    intro u v
    apply Complex.ext <;> simp [Complex.sq_norm, Complex.normSq_apply] <;> ring
  -- Apply `exact_plancherel_interval_eq` to `g + h`, `g - h`, `g + i h`, `g - i h`
  have hcomb : ∀ (c : ℂ), ‖c‖ = 1 →
      Integrable (fun u : ℝ => ‖ghat u + c * hhat u‖ ^ 2) volume ∧
      ∫ y in a..b, ‖g y + c * h y‖ ^ 2 =
        (1 / (2 * Real.pi)) * ∫ u : ℝ, ‖ghat u + c * hhat u‖ ^ 2 := by
    intro c hc
    have hm : AEStronglyMeasurable (fun y => g y + c * h y) (volume.restrict (Set.Icc a b)) :=
      hg_meas.add (hh_meas.const_mul c)
    have hbd : ∀ᵐ y ∂(volume.restrict (Set.Icc a b)), ‖g y + c * h y‖ ≤ M_g + M_h := by
      filter_upwards [hg_bd, hh_bd] with y hy1 hy2
      calc ‖g y + c * h y‖ ≤ ‖g y‖ + ‖c * h y‖ := norm_add_le _ _
        _ = ‖g y‖ + ‖h y‖ := by rw [norm_mul, hc, one_mul]
        _ ≤ M_g + M_h := add_le_add hy1 hy2
    obtain ⟨hint, heq⟩ := exact_plancherel_interval_eq hab (add_nonneg hMg hMh) hm hbd
    have hft : ∀ u : ℝ, ∫ y in a..b, (g y + c * h y) * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ))) =
        ghat u + c * hhat u := fun u => by
      have hint_g : IntervalIntegrable (fun y => g y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ)))) volume a b := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
        have hfin : volume (Set.Icc a b) < ⊤ := by simp [Real.volume_Icc]
        refine (integrableOn_const (hs := hfin.ne) (C := M_g)).mono'
          (hg_meas.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).aestronglyMeasurable) ?_
        filter_upwards [hg_bd] with y hy
        rw [norm_mul, show -(Complex.I * (u : ℂ) * (y : ℂ)) = (-(u * y) : ℝ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hy
      have hint_h : IntervalIntegrable (fun y => h y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ)))) volume a b := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
        have hfin : volume (Set.Icc a b) < ⊤ := by simp [Real.volume_Icc]
        refine (integrableOn_const (hs := hfin.ne) (C := M_h)).mono'
          (hh_meas.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).aestronglyMeasurable) ?_
        filter_upwards [hh_bd] with y hy
        rw [norm_mul, show -(Complex.I * (u : ℂ) * (y : ℂ)) = (-(u * y) : ℝ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hy
      have hrw : ∀ y : ℝ, (g y + c * h y) * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ))) =
          g y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ))) +
          c * (h y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ)))) := fun y => by ring
      simp_rw [hrw]
      rw [intervalIntegral.integral_add hint_g (hint_h.const_mul c), intervalIntegral.integral_const_mul]
    simp_rw [hft] at hint heq
    exact ⟨hint, heq⟩
  obtain ⟨hi1, he1⟩ := hcomb 1 (by simp)
  obtain ⟨hi2, he2⟩ := hcomb (-1) (by simp)
  obtain ⟨hi3, he3⟩ := hcomb Complex.I Complex.norm_I
  obtain ⟨hi4, he4⟩ := hcomb (-Complex.I) (by simp)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hi1 he1 hi2 he2 hi3 he3 hi4 he4
  have hint_prod : Integrable (fun u : ℝ => ghat u * conj (hhat u)) volume := by
    have h1 := (Complex.ofRealCLM.integrable_comp (hi1.sub hi2)).add
      ((Complex.ofRealCLM.integrable_comp (hi3.sub hi4)).const_mul Complex.I)
    refine (h1.const_mul ((4 : ℂ)⁻¹)).congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Complex.ofRealCLM_apply]
    rw [← hpol (ghat u) (hhat u), inv_mul_cancel_left₀ (by norm_num)]
  refine ⟨hint_prod, ?_⟩
  have hlhs_int : ∀ (c : ℂ), ‖c‖ = 1 → IntervalIntegrable (fun y => ‖g y + c * h y‖ ^ 2) volume a b := by
    intro c hc
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
    have hfin : volume (Set.Icc a b) < ⊤ := by simp [Real.volume_Icc]
    refine (integrableOn_const (hs := hfin.ne) (C := (M_g + M_h) ^ 2)).mono'
      ((hg_meas.add (hh_meas.const_mul c)).norm.pow 2) ?_
    filter_upwards [hg_bd, hh_bd] with y hy1 hy2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖g y + c * h y‖ ≤ M_g + M_h :=
      (norm_add_le _ _).trans (by rw [norm_mul, hc, one_mul]; exact add_le_add hy1 hy2)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hl1 := hlhs_int 1 (by simp)
  have hl2 := hlhs_int (-1) (by simp)
  have hl3 := hlhs_int Complex.I Complex.norm_I
  have hl4 := hlhs_int (-Complex.I) (by simp)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hl1 hl2 hl3 hl4
  have h4_lhs : (4 : ℂ) * ∫ y in a..b, g y * conj (h y) =
      (((∫ y in a..b, ‖g y + h y‖ ^ 2) - (∫ y in a..b, ‖g y - h y‖ ^ 2) : ℝ) : ℂ) +
      Complex.I * (((∫ y in a..b, ‖g y + Complex.I * h y‖ ^ 2) - (∫ y in a..b, ‖g y - Complex.I * h y‖ ^ 2) : ℝ) : ℂ) := by
    have h1_i : IntervalIntegrable (fun y : ℝ => ((‖g y + h y‖ ^ 2 - ‖g y - h y‖ ^ 2 : ℝ) : ℂ)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (Complex.ofRealCLM.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hl1.sub hl2)))
    have h2_i : IntervalIntegrable (fun y : ℝ => ((‖g y + Complex.I * h y‖ ^ 2 - ‖g y - Complex.I * h y‖ ^ 2 : ℝ) : ℂ)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (Complex.ofRealCLM.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hl3.sub hl4)))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hl1 hl2,
        ← intervalIntegral.integral_sub hl3 hl4,
        ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add h1_i (h2_i.const_mul Complex.I)]
    exact intervalIntegral.integral_congr fun y _ => hpol (g y) (h y)
  have h4_rhs : (4 : ℂ) * ∫ u : ℝ, ghat u * conj (hhat u) =
      (((∫ u : ℝ, ‖ghat u + hhat u‖ ^ 2) - (∫ u : ℝ, ‖ghat u - hhat u‖ ^ 2) : ℝ) : ℂ) +
      Complex.I * (((∫ u : ℝ, ‖ghat u + Complex.I * hhat u‖ ^ 2) - (∫ u : ℝ, ‖ghat u - Complex.I * hhat u‖ ^ 2) : ℝ) : ℂ) := by
    have h1_int : Integrable (fun u : ℝ => ((‖ghat u + hhat u‖ ^ 2 - ‖ghat u - hhat u‖ ^ 2 : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp (hi1.sub hi2)
    have h2_int : Integrable (fun u : ℝ => ((‖ghat u + Complex.I * hhat u‖ ^ 2 - ‖ghat u - Complex.I * hhat u‖ ^ 2 : ℝ) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp (hi3.sub hi4)
    have h1 : ((((∫ u : ℝ, ‖ghat u + hhat u‖ ^ 2) - (∫ u : ℝ, ‖ghat u - hhat u‖ ^ 2) : ℝ) : ℂ)) =
        ∫ u : ℝ, ((‖ghat u + hhat u‖ ^ 2 - ‖ghat u - hhat u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← MeasureTheory.integral_sub hi1 hi2]
      exact (Complex.ofRealCLM.integral_comp_comm (hi1.sub hi2)).symm
    have h2 : ((((∫ u : ℝ, ‖ghat u + Complex.I * hhat u‖ ^ 2) - (∫ u : ℝ, ‖ghat u - Complex.I * hhat u‖ ^ 2) : ℝ) : ℂ)) =
        ∫ u : ℝ, ((‖ghat u + Complex.I * hhat u‖ ^ 2 - ‖ghat u - Complex.I * hhat u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← MeasureTheory.integral_sub hi3 hi4]
      exact (Complex.ofRealCLM.integral_comp_comm (hi3.sub hi4)).symm
    rw [h1, h2, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add h1_int (h2_int.const_mul Complex.I)]
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => hpol (ghat u) (hhat u))
  have hmul4 : (4 : ℂ) * ∫ y in a..b, g y * conj (h y) =
      (1 / (2 * Real.pi) : ℂ) * ((4 : ℂ) * ∫ u : ℝ, ghat u * conj (hhat u)) := by
    rw [h4_lhs, h4_rhs, he1, he2, he3, he4]; push_cast; ring
  have h4ne : (4 : ℂ) ≠ 0 := by norm_num
  have h2 : (4 : ℂ) * ∫ y in a..b, g y * conj (h y) =
      (4 : ℂ) * ((1 / (2 * Real.pi) : ℂ) * ∫ u : ℝ, ghat u * conj (hhat u)) := by
    rw [hmul4]; ring
  exact mul_left_cancel₀ h4ne h2

/-! ## 3. Micro-to-Macro Low-Frequency Bridge (`micro_to_macro_low_freq_bridge`) -/

lemma integral_abs_ge_inv_pow6 {G : ℝ} (hG : 0 < G) :
    IntegrableOn (fun v : ℝ => |v| ^ (-6 : ℤ)) {v : ℝ | G ≤ |v|} volume ∧
    ∫ v in {v : ℝ | G ≤ |v|}, |v| ^ (-6 : ℤ) = 2 / (5 * G ^ 5) := by
  have hpos_int : IntegrableOn (fun v : ℝ => v ^ (-6 : ℝ)) (Set.Ioi G) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hG
  have hpos_eq : ∫ v in Set.Ioi G, v ^ (-6 : ℝ) = 1 / (5 * G ^ 5) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-6 : ℝ) < -1) hG]
    have hpow : G ^ ((-6 : ℝ) + 1) = (G ^ 5)⁻¹ := by
      rw [show (-6 : ℝ) + 1 = -(5 : ℝ) by norm_num, Real.rpow_neg hG.le,
          show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow]; field_simp [hG.ne']; ring
  have hIci_int : IntegrableOn (fun v : ℝ => |v| ^ (-6 : ℤ)) (Set.Ici G) volume := by
    refine (hpos_int.congr_set_ae Ioi_ae_eq_Ici.symm).congr_fun (fun v hv => ?_) measurableSet_Ici
    have hv_pos : 0 < v := lt_of_lt_of_le hG hv
    dsimp only
    rw [abs_of_pos hv_pos, show (-6 : ℝ) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  have hIci_val : ∫ v in Set.Ici G, |v| ^ (-6 : ℤ) = 1 / (5 * G ^ 5) := by
    rw [MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici.symm, ← hpos_eq]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv_pos : 0 < v := lt_trans hG hv
    rw [abs_of_pos hv_pos, show (-6 : ℝ) = ((-6 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  have hneg_map : Set.Iic (-G) = Neg.neg ⁻¹' Set.Ici G := by ext v; simp
  have hIic_int : IntegrableOn (fun v : ℝ => |v| ^ (-6 : ℤ)) (Set.Iic (-G)) volume := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ici G) (f := fun v : ℝ => |v| ^ (-6 : ℤ))
    have h2 := h1.mpr hIci_int
    rw [← hneg_map] at h2
    exact h2.congr_fun (fun v _ => by simp) measurableSet_Iic
  have hIic_val : ∫ v in Set.Iic (-G), |v| ^ (-6 : ℤ) = 1 / (5 * G ^ 5) := by
    rw [hneg_map]
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun v : ℝ => |v| ^ (-6 : ℤ)) (Set.Ici G)
    simpa only [abs_neg, hIci_val] using h1
  have hset : {v : ℝ | G ≤ |v|} = Set.Ici G ∪ Set.Iic (-G) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs]
    constructor <;> rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hdisj : Disjoint (Set.Ici G) (Set.Iic (-G)) := by
    rw [Set.disjoint_left]; intro v h1 h2; simp only [Set.mem_Ici, Set.mem_Iic] at h1 h2; linarith
  rw [hset]
  refine ⟨hIci_int.union hIic_int, ?_⟩
  rw [MeasureTheory.setIntegral_union hdisj measurableSet_Iic hIci_int hIic_int, hIci_val, hIic_val]; ring

/-- Finite-sum linearity of `intervalIntegral` (avoids extra BigOperators-Bochner imports). -/
lemma intervalIntegral_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (S : Finset ℕ) (f : ℕ → ℝ → E)
    (hf : ∀ n ∈ S, IntervalIntegrable (f n) volume a b) :
    IntervalIntegrable (fun y => ∑ n ∈ S, f n y) volume a b ∧
    ∑ n ∈ S, ∫ y in a..b, f n y = ∫ y in a..b, ∑ n ∈ S, f n y := by
  induction S using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert m s hms ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun n hn => hf n (Finset.mem_insert_of_mem hn)
    have hm_int := hf m (Finset.mem_insert_self m s)
    have hrw : (fun y => ∑ n ∈ insert m s, f n y) = fun y => f m y + ∑ n ∈ s, f n y := by
      ext y; exact Finset.sum_insert hms
    refine ⟨by rw [hrw]; exact hm_int.add hs_int, ?_⟩
    rw [Finset.sum_insert hms, hs_eq, ← intervalIntegral.integral_add hm_int hs_int, ← hrw]


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `hasDerivAt_microBump` and `abs_microBumpDeriv_le` at `y0 = 0, δ = 1, j = 0, y = 1/2`. -/
example :
    HasDerivAt (microBump 0 1 0) (microBumpDeriv 0 1 0 (1 / 2)) (1 / 2) ∧
    |microBumpDeriv 0 1 0 (1 / 2)| ≤ 4 / 1 :=
  ⟨hasDerivAt_microBump one_pos 0 (1 / 2), abs_microBumpDeriv_le one_pos 0 (1 / 2)⟩

end ZeroHardGapAH.ParityPerron
