/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.PerfBoxDefs
import Mathlib.Tactic

/-!
# Paper B2-2A (`this-series`) — Pointwise Excised-Box Contour Bound (`PerfBoxEnergy`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions):
Exports `norm_boxContourIntegral_le`: uniform pointwise bound on all 4 edges of `boxContourIntegral`
directly in terms of `boxAmp B = vertWallAmp B + horWallAmp B`.
-/

set_option autoImplicit false

open scoped BigOperators Topology ComplexConjugate
open Real Complex MeasureTheory Set Filter Finset
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

/-- **Pointwise Excised-Box Contour Bound:**
Under `RiemannHypothesis`, for ANY shell-admissible box `B` (`ValidShellBox T₀ B`), `c₀ ≥ 2`,
`T₀ ≥ 32`, `X₁ = c₀ T₀ / (2π)`, and ANY phase `θ : ℝ → ℝ`:
`‖boxContourIntegral θ X₁ (2 * X₁) t B‖ ≤ (16 * e⁸ / π) * ((2 X₁)^{B.α} + 1) * boxAmp B / (1 + |B.u_lo - t|)`. -/
theorem norm_boxContourIntegral_le (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {c₀ T₀ t : ℝ}
    (hc₀ : 2 ≤ c₀) (hT₀ : 32 ≤ T₀) {B : ExcisedBox} (hB : ValidShellBox T₀ B) :
    let X₁ := c₀ * T₀ / (2 * Real.pi)
    ‖boxContourIntegral θ X₁ (2 * X₁) t B‖ ≤
      (16 * Real.exp 8 / Real.pi) * ((2 * X₁) ^ B.α + 1) * boxAmp B / (1 + |B.u_lo - t|) := by
  intro X₁
  rcases hB with ⟨hBv, hlo, hhi, hspan⟩
  have ⟨hα0, hα8, hu_lt, hζ_lo, hζ_hi⟩ := hBv
  have hX₁ : 0 < X₁ := by dsimp only [X₁]; positivity
  have hX₁_ge1 : 1 ≤ X₁ := by
    dsimp only [X₁]; rw [one_le_div (by positivity)]; nlinarith [Real.pi_lt_four]
  have h12_lo : 12 ≤ B.u_lo := by linarith
  have he48 : Real.exp 4 ≤ Real.exp 8 := Real.exp_le_exp.mpr (by norm_num)
  have hmax_pos : ∀ β : ℝ, 0 ≤ β → β ≤ B.α → max (X₁ ^ β) ((2 * X₁) ^ β) ≤ (2 * X₁) ^ B.α := fun β hβ0 hβa =>
    max_le ((Real.rpow_le_rpow hX₁.le (by linarith) hβ0).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hβa))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hβa)
  have hmax_neg : ∀ β : ℝ, 0 ≤ β → max (X₁ ^ (-β)) ((2 * X₁) ^ (-β)) = X₁ ^ (-β) := fun β hβ0 =>
    max_eq_left (Real.rpow_le_rpow_of_nonpos hX₁ (by linarith) (by linarith))
  have hshift_t : ∀ u ∈ Set.Icc B.u_lo B.u_hi, 1 / (1 + |u - t|) ≤ 2 / (1 + |B.u_lo - t|) := fun u hu => by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have htri : |B.u_lo - t| ≤ |B.u_lo - u| + |u - t| := abs_sub_le B.u_lo u t
    have hdu : |B.u_lo - u| ≤ 1 := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
    linarith [abs_nonneg (u - t)]
  have hint_vert_inv : IntervalIntegrable
      (fun u => ‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) volume B.u_lo B.u_hi :=
    (continuousOn_inv_norm_zeta_vert hRH hα0 h12_lo).intervalIntegrable_of_Icc hu_lt.le
  have hVR : ‖∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      16 * Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) * vertWallAmp B := by
    refine (intervalIntegral.norm_integral_le_integral_norm hu_lt.le).trans ?_
    unfold vertWallAmp
    rw [← intervalIntegral.integral_const_mul]
    by_cases hint : IntervalIntegrable (fun u => ‖cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) volume B.u_lo B.u_hi
    · refine intervalIntegral.integral_mono_on hu_lt.le hint (hint_vert_inv.const_mul _) fun u hu => ?_
      rw [cpIntegrand_eq_cpPref_mul, norm_mul]
      have h1 := norm_cpPref_right_le (θ := θ) (u := u) hα0.le (by linarith) (by linarith [hu.1])
      have h2 := norm_psiSharp_le_inv_one_add hX₁ B.α u t
      have hpsi : ‖psiSharp X₁ (2 * X₁) t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) := by
        calc _ ≤ 4 * (2 * X₁) ^ B.α / (1 + |u - t|) :=
              h2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmax_pos B.α hα0.le le_rfl) (by norm_num)) (by positivity))
          _ = 4 * (2 * X₁) ^ B.α * (1 / (1 + |u - t|)) := by ring
          _ ≤ 4 * (2 * X₁) ^ B.α * (2 / (1 + |B.u_lo - t|)) := mul_le_mul_of_nonneg_left (hshift_t u hu) (by positivity)
          _ = 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) := by ring
      calc ‖cpPref θ _‖ * ‖psiSharp X₁ (2 * X₁) t _‖
          ≤ (2 * Real.exp 8 * ‖riemannZeta _‖⁻¹) * (8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|)) :=
            mul_le_mul h1 hpsi (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [intervalIntegral.integral_undef hint]
      exact intervalIntegral.integral_nonneg hu_lt.le fun _ _ => by positivity
  have hVL : ‖∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      32 * Real.exp 8 / (1 + |B.u_lo - t|) * vertWallAmp B := by
    refine (intervalIntegral.norm_integral_le_integral_norm hu_lt.le).trans ?_
    unfold vertWallAmp
    rw [← intervalIntegral.integral_const_mul]
    by_cases hint : IntervalIntegrable (fun u => ‖cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) volume B.u_lo B.u_hi
    · refine intervalIntegral.integral_mono_on hu_lt.le hint (hint_vert_inv.const_mul _) fun u hu => ?_
      rw [cpIntegrand_eq_cpPref_mul, norm_mul]
      have h1 := norm_cpPref_left_mul_rpow_le (θ := θ) (u := u) hc₀ hT₀ hα0.le (by linarith) (by linarith [hu.1]) (by linarith [hu.2])
      have h2 := norm_psiSharp_le_inv_one_add hX₁ (-B.α) u t
      rw [show (1 / 2 + -B.α : ℝ) = 1 / 2 - B.α by ring, hmax_neg B.α hα0.le] at h2
      have hpsi : ‖psiSharp X₁ (2 * X₁) t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          8 * X₁ ^ (-B.α) / (1 + |B.u_lo - t|) := by
        calc _ ≤ 4 * X₁ ^ (-B.α) * (1 / (1 + |u - t|)) := by linarith [h2, show 4 * X₁ ^ (-B.α) / (1 + |u - t|) = 4 * X₁ ^ (-B.α) * (1 / (1 + |u - t|)) by ring]
          _ ≤ 4 * X₁ ^ (-B.α) * (2 / (1 + |B.u_lo - t|)) := mul_le_mul_of_nonneg_left (hshift_t u hu) (by positivity)
          _ = 8 * X₁ ^ (-B.α) / (1 + |B.u_lo - t|) := by ring
      calc ‖cpPref θ _‖ * ‖psiSharp X₁ (2 * X₁) t _‖
          ≤ ‖cpPref θ _‖ * (8 * X₁ ^ (-B.α) / (1 + |B.u_lo - t|)) := mul_le_mul_of_nonneg_left hpsi (norm_nonneg _)
        _ = (8 / (1 + |B.u_lo - t|)) * (‖cpPref θ _‖ * X₁ ^ (-B.α)) := by ring
        _ ≤ (8 / (1 + |B.u_lo - t|)) * (4 * Real.exp 4 * ‖riemannZeta _‖⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 32 * Real.exp 8 / (1 + |B.u_lo - t|) * ‖riemannZeta _‖⁻¹ := by
            have hnn : 0 ≤ ‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ / (1 + |B.u_lo - t|) := by positivity
            nlinarith [he48, hnn,
              show (8 / (1 + |B.u_lo - t|)) * (4 * Real.exp 4 * ‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) =
                32 * Real.exp 4 * (‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ / (1 + |B.u_lo - t|)) by ring,
              show 32 * Real.exp 8 / (1 + |B.u_lo - t|) * ‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ =
                32 * Real.exp 8 * (‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ / (1 + |B.u_lo - t|)) by ring]
    · rw [intervalIntegral.integral_undef hint]
      exact intervalIntegral.integral_nonneg hu_lt.le fun _ _ => by positivity
  have hH_edge : ∀ u : ℝ, u ∈ Set.Icc B.u_lo B.u_hi → riemannZeta (sline u) ≠ 0 →
      ‖∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        32 * Real.exp 8 * ((2 * X₁) ^ B.α + 1) / (1 + |B.u_lo - t|) *
          ∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
    intro u hu hζu
    have hu12 : 12 ≤ u := h12_lo.trans hu.1
    have hcont_h : ContinuousOn (fun σ : ℝ => cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I))
        (Set.Icc (1 / 2 - B.α) (1 / 2 + B.α)) :=
      (continuousOn_cpPref_hor hRH hα8 hu12 hζu (θ := θ)).mul
        ((differentiable_psiSharp X₁ (2 * X₁) t).continuous.continuousOn.comp
          (Complex.continuous_ofReal.add continuous_const).continuousOn (Set.mapsTo_univ _ _))
    have hiL : IntervalIntegrable (fun σ : ℝ => cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I))
        volume (1 / 2 - B.α) (1 / 2) :=
      (hcont_h.mono (show Set.Icc (1 / 2 - B.α) (1 / 2) ⊆ Set.Icc (1 / 2 - B.α) (1 / 2 + B.α) from
        fun σ hσ => ⟨hσ.1, by linarith [hσ.2, hα0]⟩)).intervalIntegrable_of_Icc (by linarith)
    have hiR : IntervalIntegrable (fun σ : ℝ => cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I))
        volume (1 / 2) (1 / 2 + B.α) :=
      (hcont_h.mono (show Set.Icc (1 / 2) (1 / 2 + B.α) ⊆ Set.Icc (1 / 2 - B.α) (1 / 2 + B.α) from
        fun σ hσ => ⟨by linarith [hσ.1, hα0], hσ.2⟩)).intervalIntegrable_of_Icc (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR]
    have hint_inv : IntervalIntegrable (fun β => ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) volume 0 B.α :=
      (continuousOn_inv_norm_zeta_hor hRH hu12 hζu).intervalIntegrable_of_Icc hα0.le
    have hHR : ‖∫ σ in (1 / 2 : ℝ)..(1 / 2 + B.α), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        16 * Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) *
          ∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
      have hsub := intervalIntegral.integral_comp_add_left
        (fun σ : ℝ => cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) (1 / 2) (a := 0) (b := B.α)
      simp only [add_zero] at hsub
      rw [← hsub]
      refine (intervalIntegral.norm_integral_le_integral_norm hα0.le).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      have hiR' : IntervalIntegrable (fun β : ℝ => ‖cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) volume 0 B.α := by
        have hc' : ContinuousOn (fun β : ℝ => cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc 0 B.α) :=
          hcont_h.comp (continuous_const.add continuous_id).continuousOn fun β hβ => ⟨by linarith [hβ.1, hα0], by linarith [hβ.2]⟩
        exact hc'.norm.intervalIntegrable_of_Icc hα0.le
      refine intervalIntegral.integral_mono_on hα0.le hiR' (hint_inv.const_mul _) fun β hβ => ?_
      rw [cpIntegrand_eq_cpPref_mul, norm_mul]
      have h1 := norm_cpPref_right_le (θ := θ) hβ.1 (by linarith [hβ.2]) hu12
      have h2 := norm_psiSharp_le_inv_one_add hX₁ β u t
      have hpsi : ‖psiSharp X₁ (2 * X₁) t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) := by
        calc _ ≤ 4 * (2 * X₁) ^ B.α / (1 + |u - t|) :=
              h2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hmax_pos β hβ.1 hβ.2) (by norm_num)) (by positivity))
          _ = 4 * (2 * X₁) ^ B.α * (1 / (1 + |u - t|)) := by ring
          _ ≤ 4 * (2 * X₁) ^ B.α * (2 / (1 + |B.u_lo - t|)) := mul_le_mul_of_nonneg_left (hshift_t u hu) (by positivity)
          _ = 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) := by ring
      calc ‖cpPref θ _‖ * ‖psiSharp X₁ (2 * X₁) t _‖
          ≤ (2 * Real.exp 8 * ‖riemannZeta _‖⁻¹) * (8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|)) :=
            mul_le_mul h1 hpsi (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hHL : ‖∫ σ in (1 / 2 - B.α)..(1 / 2 : ℝ), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        32 * Real.exp 8 / (1 + |B.u_lo - t|) *
          ∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun σ : ℝ => cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (u : ℂ) * Complex.I)) (1 / 2) (a := 0) (b := B.α)
      simp only [sub_zero] at hsub
      rw [← hsub]
      refine (intervalIntegral.norm_integral_le_integral_norm hα0.le).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      have hiL' : IntervalIntegrable (fun β : ℝ => ‖cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) volume 0 B.α := by
        have hc' : ContinuousOn (fun β : ℝ => cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc 0 B.α) :=
          hcont_h.comp (continuous_const.sub continuous_id).continuousOn fun β hβ => ⟨by linarith [hβ.2], by linarith [hβ.1, hα0]⟩
        exact hc'.norm.intervalIntegrable_of_Icc hα0.le
      refine intervalIntegral.integral_mono_on hα0.le hiL' (hint_inv.const_mul _) fun β hβ => ?_
      rw [cpIntegrand_eq_cpPref_mul, norm_mul]
      have h1 := norm_cpPref_left_mul_rpow_le (θ := θ) hc₀ hT₀ hβ.1 (by linarith [hβ.2]) hu12 (by linarith [hu.2])
      have h2 := norm_psiSharp_le_inv_one_add hX₁ (-β) u t
      rw [show (1 / 2 + -β : ℝ) = 1 / 2 - β by ring, hmax_neg β hβ.1] at h2
      have hpsi : ‖psiSharp X₁ (2 * X₁) t (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          8 * X₁ ^ (-β) / (1 + |B.u_lo - t|) := by
        calc _ ≤ 4 * X₁ ^ (-β) * (1 / (1 + |u - t|)) := by linarith [h2, show 4 * X₁ ^ (-β) / (1 + |u - t|) = 4 * X₁ ^ (-β) * (1 / (1 + |u - t|)) by ring]
          _ ≤ 4 * X₁ ^ (-β) * (2 / (1 + |B.u_lo - t|)) := mul_le_mul_of_nonneg_left (hshift_t u hu) (by positivity)
          _ = 8 * X₁ ^ (-β) / (1 + |B.u_lo - t|) := by ring
      calc ‖cpPref θ _‖ * ‖psiSharp X₁ (2 * X₁) t _‖
          ≤ ‖cpPref θ _‖ * (8 * X₁ ^ (-β) / (1 + |B.u_lo - t|)) := mul_le_mul_of_nonneg_left hpsi (norm_nonneg _)
        _ = (8 / (1 + |B.u_lo - t|)) * (‖cpPref θ _‖ * X₁ ^ (-β)) := by ring
        _ ≤ (8 / (1 + |B.u_lo - t|)) * (4 * Real.exp 4 * ‖riemannZeta _‖⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 32 * Real.exp 8 / (1 + |B.u_lo - t|) * ‖riemannZeta _‖⁻¹ := by
            have hnn : 0 ≤ ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ / (1 + |B.u_lo - t|) := by positivity
            nlinarith [he48, hnn,
              show (8 / (1 + |B.u_lo - t|)) * (4 * Real.exp 4 * ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) =
                32 * Real.exp 4 * (‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ / (1 + |B.u_lo - t|)) by ring,
              show 32 * Real.exp 8 / (1 + |B.u_lo - t|) * ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ =
                32 * Real.exp 8 * (‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ / (1 + |B.u_lo - t|)) by ring]
    have hi_nn : 0 ≤ ∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ :=
      intervalIntegral.integral_nonneg hα0.le fun _ _ => inv_nonneg.mpr (norm_nonneg _)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ 32 * Real.exp 8 / (1 + |B.u_lo - t|) * _ + 16 * Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) * _ :=
          add_le_add hHL hHR
      _ ≤ 32 * Real.exp 8 * ((2 * X₁) ^ B.α + 1) / (1 + |B.u_lo - t|) * _ := by
          have hfac : 0 ≤ Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) *
              ∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by positivity
          have hrew : 32 * Real.exp 8 * ((2 * X₁) ^ B.α + 1) / (1 + |B.u_lo - t|) *
              (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) =
              32 * Real.exp 8 / (1 + |B.u_lo - t|) *
                (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) +
              32 * (Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) *
                (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹)) := by ring
          have hrew2 : 16 * Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) *
              (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) =
              16 * (Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) *
                (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹)) := by ring
          linarith
  have hHT := hH_edge B.u_hi ⟨hu_lt.le, le_rfl⟩ hζ_hi
  have hHB := hH_edge B.u_lo ⟨le_rfl, hu_lt.le⟩ hζ_lo
  unfold boxContourIntegral
  rw [norm_mul, show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]]
  have htri : ‖(∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
        (∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
        Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (B.u_hi : ℂ) * Complex.I)) -
        Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (B.u_lo : ℂ) * Complex.I))‖ ≤
      ‖∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ +
      ‖∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ +
      ‖∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (B.u_hi : ℂ) * Complex.I)‖ +
      ‖∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (B.u_lo : ℂ) * Complex.I)‖ := by
    have h1 := norm_sub_le
      ((∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
       (∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
       Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (B.u_hi : ℂ) * Complex.I)))
      (Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (B.u_lo : ℂ) * Complex.I)))
    have h2 := norm_add_le
      ((∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
       (∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)))
      (Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (B.u_hi : ℂ) * Complex.I)))
    have h3 := norm_sub_le
      (∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I))
      (∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I))
    rw [norm_mul, Complex.norm_I, one_mul] at h1 h2
    linarith
  have hv_nn : 0 ≤ vertWallAmp B := (boxAmp_nonneg hBv).1
  have hsum4 :
      ‖∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ +
      ‖∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ (2 * X₁) t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ +
      ‖∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (B.u_hi : ℂ) * Complex.I)‖ +
      ‖∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ (2 * X₁) t ((σ : ℂ) + (B.u_lo : ℂ) * Complex.I)‖ ≤
      32 * Real.exp 8 * ((2 * X₁) ^ B.α + 1) / (1 + |B.u_lo - t|) * boxAmp B := by
    unfold boxAmp horWallAmp
    have h1 : 16 * Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) * vertWallAmp B +
        32 * Real.exp 8 / (1 + |B.u_lo - t|) * vertWallAmp B ≤
        32 * Real.exp 8 * ((2 * X₁) ^ B.α + 1) / (1 + |B.u_lo - t|) * vertWallAmp B := by
      have hnn : 0 ≤ Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) * vertWallAmp B := by positivity
      have hrew : 32 * Real.exp 8 * ((2 * X₁) ^ B.α + 1) / (1 + |B.u_lo - t|) * vertWallAmp B =
          32 * Real.exp 8 / (1 + |B.u_lo - t|) * vertWallAmp B +
          32 * (Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) * vertWallAmp B) := by ring
      have hrew2 : 16 * Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) * vertWallAmp B =
          16 * (Real.exp 8 * (2 * X₁) ^ B.α / (1 + |B.u_lo - t|) * vertWallAmp B) := by ring
      linarith
    have hrew3 : 32 * Real.exp 8 * ((2 * X₁) ^ B.α + 1) / (1 + |B.u_lo - t|) *
        (vertWallAmp B +
          ((∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹) +
           (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹))) =
        32 * Real.exp 8 * ((2 * X₁) ^ B.α + 1) / (1 + |B.u_lo - t|) * vertWallAmp B +
        32 * Real.exp 8 * ((2 * X₁) ^ B.α + 1) / (1 + |B.u_lo - t|) *
          (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹) +
        32 * Real.exp 8 * ((2 * X₁) ^ B.α + 1) / (1 + |B.u_lo - t|) *
          (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹) := by ring
    linarith [hVR, hVL, hHT, hHB, h1, hrew3]
  calc (1 / (2 * Real.pi)) * _
      ≤ (1 / (2 * Real.pi)) * (32 * Real.exp 8 * ((2 * X₁) ^ B.α + 1) / (1 + |B.u_lo - t|) * boxAmp B) :=
        mul_le_mul_of_nonneg_left (htri.trans hsum4) (by positivity)
    _ = (16 * Real.exp 8 / Real.pi) * ((2 * X₁) ^ B.α + 1) * boxAmp B / (1 + |B.u_lo - t|) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `norm_boxContourIntegral_le` instantiates cleanly on any shell-admissible box
under `RiemannHypothesis` at `c₀ = 2, T₀ = 32, t = 40`. -/
example (hRH : RiemannHypothesis) (B : ExcisedBox) (hB : ValidShellBox 32 B) :
    let X₁ := (2 : ℝ) * 32 / (2 * Real.pi)
    ‖boxContourIntegral (fun _ => 0) X₁ (2 * X₁) 40 B‖ ≤
      (16 * Real.exp 8 / Real.pi) * ((2 * X₁) ^ B.α + 1) * boxAmp B / (1 + |B.u_lo - 40|) :=
  norm_boxContourIntegral_le hRH (by norm_num) (by norm_num) hB

end ZeroHardGapAH.PerfBoxBridges
