/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.Seam2GevreyPerfOps

/-!
# Paper B2-2A (`this-series`) — Seam 2 Gevrey-`G^σ` End-to-End `TT25` Drift-Lift Bridge

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions):
Wires `Seam2GevreyPerfOps.{gevreyPerfEdge_l2_bound, gevreyPerfDbar_l2_bound}` to
`B22ShiftedHarper.gevrey_zero_hardgap_tt25_drift_lift` and `B22TT25Chowla.tt25_sharp_shell_diag_bounds`,
proving `b22a_gevrey_perf_strip_tt25_bridge`: for EVERY `ψ = o(L_2 / (log L_2)^σ)`,
`gevreyPerfStripEnergy < shellEnergySmooth (Real.exp ω_m) T₀`!
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.ShiftedHarper
open ZeroHardGapAH.ChowlaShell
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

private lemma norm_add_sq_le_two_sum (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b)]

/-- Fejér-smoothed combined perforated-strip `∂̄` + shifted-edge Cauchy–Pompeiu shell energy. -/
def gevreyPerfStripEnergySmooth (k : ℕ) (θ : ℝ → ℝ) (c₀ α_box c_L' T₀ : ℝ) (G : Set ℝ) : ℝ :=
  let X₁ := c₀ * T₀ / (2 * Real.pi)
  ∫ t in T₀..(2 * T₀),
    (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
      ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t +
       gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2

private lemma shellEnergySmooth_le_two_mul_unweighted {c₀ T₀ : ℝ} (hT₀ : 0 < T₀) :
    shellEnergySmooth c₀ T₀ ≤ 2 * shellEnergyUnweighted c₀ T₀ := by
  unfold shellEnergySmooth shellEnergyUnweighted
  set X₁ := c₀ * T₀ / (2 * Real.pi)
  have hcont : Continuous (fun t : ℝ => shellPoly X₁ (2 * X₁) t) := continuous_shellPoly X₁ (2 * X₁)
  have hi_sq : IntervalIntegrable (fun t => ‖shellPoly X₁ (2 * X₁) t‖ ^ 2) volume T₀ (2 * T₀) :=
    (hcont.norm.pow 2).intervalIntegrable _ _
  have hi_sm : IntervalIntegrable (fun t => (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
      ‖shellPoly X₁ (2 * X₁) t‖ ^ 2) volume T₀ (2 * T₀) :=
    ((continuous_const.mul (continuous_fejerWindow.comp ((continuous_id.sub continuous_const).div_const T₀))).mul
      (hcont.norm.pow 2)).intervalIntegrable _ _
  calc ∫ t in T₀..(2 * T₀), (1 / T₀) * fejerWindow ((t - T₀) / T₀) * ‖shellPoly X₁ (2 * X₁) t‖ ^ 2
      ≤ ∫ t in T₀..(2 * T₀), (2 * (1 / T₀)) * ‖shellPoly X₁ (2 * X₁) t‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith) hi_sm (hi_sq.const_mul _) fun t _ => ?_
        have hfw := fejerWindow_le_two ((t - T₀) / T₀)
        have h1 : (1 / T₀) * fejerWindow ((t - T₀) / T₀) ≤ 2 * (1 / T₀) := by nlinarith [hfw, show 0 < 1 / T₀ by positivity]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = 2 * ((1 / T₀) * ∫ t in T₀..(2 * T₀), ‖shellPoly X₁ (2 * X₁) t‖ ^ 2) := by
        rw [intervalIntegral.integral_const_mul]; ring

private lemma gevreyPerfStripEnergy_le_two_sum (hRH : RiemannHypothesis)
    {σ ψ ω_m T₀ α_box c_L' : ℝ} {θ : ℝ → ℝ} {k : ℕ} {G : Set ℝ}
    (hGθ : IsGevreyClass σ ψ θ (Set.Icc T₀ (2 * T₀)))
    (hT32 : 32 ≤ T₀) (hα_pos : 0 < α_box) (hα_lt_cL : α_box < c_L') (hc4 : c_L' ≤ 1 / 4)
    (hGm : MeasurableSet G) :
    let X₁ : ℝ := Real.exp ω_m * T₀ / (2 * Real.pi)
    gevreyPerfStripEnergySmooth k θ (Real.exp ω_m) α_box c_L' T₀ G ≤
      2 * gevreyPerfStripEnergy k θ (Real.exp ω_m) α_box c_L' T₀ G ∧
    gevreyPerfStripEnergy k θ (Real.exp ω_m) α_box c_L' T₀ G ≤
      2 * ((1 / T₀) * ∫ t in T₀..(2 * T₀), ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t‖ ^ 2) +
      2 * ((1 / T₀) * ∫ t in T₀..(2 * T₀), ‖gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2) := by
  intro X₁
  have hvol_lt : volume (Set.Icc T₀ (2 * T₀) ∩ G) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hX₁_p : 0 < X₁ := by dsimp only [X₁]; positivity
  have hcE : Continuous (fun t => gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t) := by
    unfold gevreyPerfEdgeOp
    have hψc : Continuous (fun q : ℝ × ℝ => psiSharp X₁ (2 * X₁) q.1 (((1 / 2 - c_L' : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I)) := by
      unfold psiSharp
      have hK : Continuous (fun z : (ℝ × ℝ) × ℝ =>
          Complex.exp (((((1 / 2 - c_L' : ℝ) : ℂ) + (z.1.2 : ℂ) * Complex.I) - 1 / 2 - (z.1.1 : ℂ) * Complex.I) * (z.2 : ℂ))) := by fun_prop
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK (Real.log X₁) (Real.log (2 * X₁))
    have hfc : ContinuousOn (fun u : ℝ => (1 - gevreyPhaseExt k θ (-c_L') u * chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2) /
        riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ (2 * T₀)) := by
      have hF : ContinuousOn (fun u : ℝ => gevreyPhaseExt k θ (-c_L') u) (Set.Icc T₀ (2 * T₀)) := fun u hu =>
        ((continuousAt_gevreyPhaseExt hGθ k (p := (-c_L', u)) hu).comp
          ((continuous_const (y := -c_L')).prodMk continuous_id).continuousAt).continuousWithinAt
      have hline : Continuous (fun u : ℝ => ((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hχ : ContinuousOn (fun u : ℝ => chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ (2 * T₀)) :=
        fun u hu => (ContinuousAt.comp (g := chiFE) (f := fun u : ℝ => ((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)
          (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt hline.continuousAt).continuousWithinAt
      have hζ : ContinuousOn (fun u : ℝ => riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ (2 * T₀)) :=
        fun u hu => (ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => ((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)
          (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousAt).continuousWithinAt
      exact ((continuousOn_const (c := (1 : ℂ))).sub (hF.mul (hχ.pow 2))).div hζ fun u hu =>
        riemannZeta_ne_zero_off_half hRH (by simp; linarith) (by simp; linarith [hα_pos.trans hα_lt_cL]) (by simp; linarith [hu.1])
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    have hMf_nn : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf T₀ ⟨le_rfl, by linarith⟩)
    have hMψ : ∀ t u : ℝ, ‖psiSharp X₁ (2 * X₁) t (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        X₁ ^ (-c_L') * Real.log 2 := fun t u => by
      have h1 := norm_psiSharp_le_length (X₂ := 2 * X₁) (t := t) hX₁_p (by linarith) (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)
      rw [show (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2 = -c_L' by simp,
        show 2 * X₁ / X₁ = 2 by field_simp [hX₁_p.ne'],
        max_eq_left (Real.rpow_le_rpow_of_nonpos hX₁_p (by linarith) (by linarith [hα_pos.trans hα_lt_cL]))] at h1
      exact h1
    refine continuous_const.mul (MeasureTheory.continuous_of_dominated (bound := fun _ => Mf * (X₁ ^ (-c_L') * Real.log 2)) ?_ ?_ ?_ ?_)
    · intro t
      have h2 : Continuous (fun u : ℝ => psiSharp X₁ (2 * X₁) t (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
        simpa only [Function.comp_def, id_eq] using hψc.comp ((continuous_const (y := t)).prodMk continuous_id)
      exact ((hfc.mul h2.continuousOn).mono Set.inter_subset_left).aestronglyMeasurable (measurableSet_Icc.inter hGm)
    · intro t
      exact (ae_restrict_mem (measurableSet_Icc.inter hGm)).mono fun u hu => by
        rw [norm_mul]; exact mul_le_mul (hMf u hu.1) (hMψ t u) (norm_nonneg _) hMf_nn
    · exact integrableOn_const hvol_lt.ne
    · exact ae_of_all _ fun u => by
        have h2 : Continuous (fun t : ℝ => psiSharp X₁ (2 * X₁) t (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
          simpa only [Function.comp_def, id_eq] using hψc.comp (continuous_id.prodMk (continuous_const (y := u)))
        exact continuous_const.mul h2
  have hcD : Continuous (fun t => gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t) := by
    unfold gevreyPerfDbarOp
    have hdbar := continuousOn_gevreyPhaseDbar hGθ k (Set.Icc α_box c_L')
    have hline : Continuous (fun p : ℝ × ℝ => ((1 / 2 - p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hχ_p : ContinuousOn (fun p : ℝ × ℝ => chiFE (((1 / 2 - p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I))
        (Set.Icc α_box c_L' ×ˢ Set.Icc T₀ (2 * T₀)) := fun p hp =>
      (ContinuousAt.comp (g := chiFE) (f := fun p : ℝ × ℝ => ((1 / 2 - p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)
        (chiFE_analyticAt (by simp; linarith [hp.2.1])).continuousAt hline.continuousAt).continuousWithinAt
    have hζ_p : ContinuousOn (fun p : ℝ × ℝ => riemannZeta (((1 / 2 - p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I))
        (Set.Icc α_box c_L' ×ˢ Set.Icc T₀ (2 * T₀)) := fun p hp =>
      (ContinuousAt.comp (g := riemannZeta) (f := fun p : ℝ × ℝ => ((1 / 2 - p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hp.2.1]))).continuousAt hline.continuousAt).continuousWithinAt
    have hg_c : ContinuousOn (fun p : ℝ × ℝ => gevreyPhaseDbar k θ p.1 p.2 *
        chiFE (((1 / 2 - p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) ^ 2 /
        riemannZeta (((1 / 2 - p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc α_box c_L' ×ˢ Set.Icc T₀ (2 * T₀)) :=
      (hdbar.mul (hχ_p.pow 2)).div hζ_p fun p hp =>
        riemannZeta_ne_zero_off_half hRH (by simp; linarith [hp.1.2]) (by simp; linarith [hp.1.1]) (by simp; linarith [hp.2.1])
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_c
    have hMg_nn : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg (α_box, T₀) ⟨⟨le_rfl, hα_lt_cL.le⟩, ⟨le_rfl, by linarith⟩⟩)
    set Mψ : ℝ := max (X₁ ^ (-α_box)) (X₁ ^ (-c_L')) * Real.log 2
    have hpsi_c : Continuous (fun r : (ℝ × ℝ) × ℝ =>
        psiSharp X₁ (2 * X₁) r.1.2 (((1 / 2 - r.1.1 : ℝ) : ℂ) + (r.2 : ℂ) * Complex.I)) := by
      unfold psiSharp
      have hK : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
          Complex.exp (((((1 / 2 - z.1.1.1 : ℝ) : ℂ) + (z.1.2 : ℂ) * Complex.I) - 1 / 2 - (z.1.1.2 : ℂ) * Complex.I) * (z.2 : ℂ))) := by fun_prop
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK (Real.log X₁) (Real.log (2 * X₁))
    have hMψ_bd : ∀ α ∈ Set.Icc α_box c_L', ∀ t u : ℝ,
        ‖psiSharp X₁ (2 * X₁) t (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ Mψ := fun α hα t u => by
      have h1 := norm_psiSharp_le_length (X₂ := 2 * X₁) (t := t) hX₁_p (by linarith) (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)
      rw [show (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2 = -α by simp,
        show 2 * X₁ / X₁ = 2 by field_simp [hX₁_p.ne'],
        max_eq_left (Real.rpow_le_rpow_of_nonpos hX₁_p (by linarith) (by linarith [hα.1]))] at h1
      have hmono : X₁ ^ (-α) ≤ max (X₁ ^ (-α_box)) (X₁ ^ (-c_L')) := by
        by_cases hX1 : 1 ≤ X₁
        · exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hα.1])).trans (le_max_left _ _)
        · push Not at hX1; exact (Real.rpow_le_rpow_of_exponent_ge hX₁_p hX1.le (by linarith [hα.2])).trans (le_max_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_right hmono (Real.log_nonneg (by norm_num)))
    have hV_c : ContinuousOn (fun q : ℝ × ℝ => ∫ u in Set.Icc T₀ (2 * T₀) ∩ G,
        (gevreyPhaseDbar k θ q.1 u * chiFE (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
          riemannZeta (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
        psiSharp X₁ (2 * X₁) q.2 (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc α_box c_L' ×ˢ Set.univ) := by
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => Mg * Mψ) ?_ ?_ ?_ ?_
      · intro q hq
        have h1 : ContinuousOn (fun u : ℝ => gevreyPhaseDbar k θ q.1 u * chiFE (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
            riemannZeta (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ (2 * T₀)) := fun u hu =>
          ContinuousWithinAt.comp (f := fun u : ℝ => (q.1, u)) (hg_c (q.1, u) ⟨hq.1, hu⟩)
            ((continuous_const (y := q.1)).prodMk continuous_id).continuousWithinAt fun _ h => ⟨hq.1, h⟩
        have h2 : Continuous (fun u : ℝ => psiSharp X₁ (2 * X₁) q.2 (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
          simpa only [Function.comp_def, id_eq] using hpsi_c.comp ((continuous_const (y := q)).prodMk continuous_id)
        exact ((h1.mul h2.continuousOn).mono Set.inter_subset_left).aestronglyMeasurable (measurableSet_Icc.inter hGm)
      · intro q hq
        exact (ae_restrict_mem (measurableSet_Icc.inter hGm)).mono fun u hu => by
          rw [norm_mul]; exact mul_le_mul (hMg (q.1, u) ⟨hq.1, hu.1⟩) (hMψ_bd q.1 hq.1 q.2 u) (norm_nonneg _) hMg_nn
      · exact integrableOn_const hvol_lt.ne
      · exact (ae_restrict_mem (measurableSet_Icc.inter hGm)).mono fun u hu => by
          have h1 : ContinuousOn (fun q : ℝ × ℝ => gevreyPhaseDbar k θ q.1 u * chiFE (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
              riemannZeta (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc α_box c_L' ×ˢ Set.univ) := fun q hq =>
            ContinuousWithinAt.comp (f := fun q : ℝ × ℝ => (q.1, u)) (hg_c (q.1, u) ⟨hq.1, hu.1⟩)
              (continuous_fst.prodMk (continuous_const (y := u))).continuousWithinAt fun _ h => ⟨h.1, hu.1⟩
          have h2 : Continuous (fun q : ℝ × ℝ => psiSharp X₁ (2 * X₁) q.2 (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
            simpa only [Function.comp_def, id_eq] using hpsi_c.comp (continuous_id.prodMk (continuous_const (y := u)))
          exact h1.mul h2.continuousOn
    refine continuous_const.mul (intervalIntegral.continuous_of_dominated_interval (bound := fun _ => Mg * Mψ * T₀) ?_ ?_ intervalIntegrable_const ?_)
    · intro t
      have hVt : ContinuousOn (fun α : ℝ => ∫ u in Set.Icc T₀ (2 * T₀) ∩ G,
          (gevreyPhaseDbar k θ α u * chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
            riemannZeta (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
          psiSharp X₁ (2 * X₁) t (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc α_box c_L') := fun α hα =>
        ContinuousWithinAt.comp (f := fun α : ℝ => (α, t)) (hV_c (α, t) ⟨hα, trivial⟩)
          (continuous_id.prodMk (continuous_const (y := t))).continuousWithinAt fun _ h => ⟨h, trivial⟩
      exact (hVt.mono (by rw [Set.uIoc_of_le hα_lt_cL.le]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
    · intro t
      refine ae_of_all volume fun α hα => ?_
      rw [Set.uIoc_of_le hα_lt_cL.le] at hα
      have h1 : ‖∫ u in Set.Icc T₀ (2 * T₀) ∩ G,
          (gevreyPhaseDbar k θ α u * chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
            riemannZeta (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
          psiSharp X₁ (2 * X₁) t (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          Mg * Mψ * volume.real (Set.Icc T₀ (2 * T₀) ∩ G) :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt fun u hu => by
          rw [norm_mul]
          exact mul_le_mul (hMg (α, u) ⟨Set.Ioc_subset_Icc_self hα, hu.1⟩)
            (hMψ_bd α (Set.Ioc_subset_Icc_self hα) t u) (norm_nonneg _) hMg_nn
      have hvol : (volume (Set.Icc T₀ (2 * T₀) ∩ G)).toReal ≤ T₀ := by
        have hto := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          (measure_mono (μ := volume) (Set.inter_subset_left : Set.Icc T₀ (2 * T₀) ∩ G ⊆ Set.Icc T₀ (2 * T₀)))
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hto; linarith
      have hnn : 0 ≤ Mg * Mψ := mul_nonneg hMg_nn
        (mul_nonneg (le_trans (Real.rpow_nonneg hX₁_p.le _) (le_max_left _ _)) (Real.log_nonneg (by norm_num)))
      exact h1.trans (by rw [MeasureTheory.measureReal_def]; exact mul_le_mul_of_nonneg_left hvol hnn)
    · refine ae_of_all volume fun α hα => ?_
      rw [Set.uIoc_of_le hα_lt_cL.le] at hα
      exact continuousOn_univ.mp fun t _ =>
        ContinuousWithinAt.comp (f := fun t : ℝ => (α, t)) (hV_c (α, t) ⟨Set.Ioc_subset_Icc_self hα, trivial⟩)
          ((continuous_const (y := α)).prodMk continuous_id).continuousWithinAt fun _ _ => ⟨Set.Ioc_subset_Icc_self hα, trivial⟩
  unfold gevreyPerfStripEnergySmooth gevreyPerfStripEnergy
  have hi1 : IntervalIntegrable (fun t => ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t +
      gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2) volume T₀ (2 * T₀) :=
    ((hcD.add hcE).norm.pow 2).intervalIntegrable T₀ (2 * T₀)
  have hi_sm : IntervalIntegrable (fun t => (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
      ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t +
       gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2) volume T₀ (2 * T₀) :=
    ((continuous_const.mul (continuous_fejerWindow.comp ((continuous_id.sub continuous_const).div_const T₀))).mul
      ((hcD.add hcE).norm.pow 2)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t‖ ^ 2)
      volume T₀ (2 * T₀) := (hcD.norm.pow 2).intervalIntegrable T₀ (2 * T₀)
  have hi3 : IntervalIntegrable (fun t => ‖gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2)
      volume T₀ (2 * T₀) := (hcE.norm.pow 2).intervalIntegrable T₀ (2 * T₀)
  refine ⟨?_, ?_⟩
  · calc ∫ t in T₀..(2 * T₀), (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
            ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t + gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2
        ≤ ∫ t in T₀..(2 * T₀), (2 * (1 / T₀)) *
            ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t + gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on (by linarith) hi_sm (hi1.const_mul _) fun t _ => ?_
          have hfw := fejerWindow_le_two ((t - T₀) / T₀)
          have h1 : (1 / T₀) * fejerWindow ((t - T₀) / T₀) ≤ 2 * (1 / T₀) := by nlinarith [hfw, show 0 < 1 / T₀ by positivity]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = 2 * ((1 / T₀) * ∫ t in T₀..(2 * T₀),
            ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t + gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2) := by
          rw [intervalIntegral.integral_const_mul]; ring
  · have hmono := intervalIntegral.integral_mono_on (by linarith : T₀ ≤ 2 * T₀) hi1
      ((hi2.const_mul 2).add (hi3.const_mul 2)) fun t _ => norm_add_sq_le_two_sum _ _
    rw [intervalIntegral.integral_add (hi2.const_mul 2) (hi3.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    calc (1 / T₀) * ∫ t in T₀..(2 * T₀), _ ≤ (1 / T₀) * (2 * _ + 2 * _) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by ring

/-! ## 3. End-to-End Zero-Hard-Gap Gevrey-`G^σ` Perforated-Strip Bridge to `B22TT25Chowla` -/

/-- **End-to-End Gevrey-`G^σ` Perforated-Strip `∂̄` + Edge Bridge (`b22a_gevrey_perf_strip_tt25_bridge`):**
Wired 100% end-to-end under `RiemannHypothesis` to `B22TT25Chowla.tt25_sharp_shell_diag_bounds`,
`B22ShiftedHarper.gevrey_zero_hardgap_tt25_drift_lift`, and `B22PureAHBase`:
For ANY Gevrey index `σ > 1`, `δ ∈ (0, 1/2]`, `lam > 0`, `δ_b ≥ 1`, and ANY drift schedule
`ψ(T) = o(L_2(T) / (log L_2(T))^σ)`, outside a log-density `≤ C' (log X)^{-c'}` exceptional set
`E_exc ⊆ [√X, X]`, at `ω_m = β log log X`, there exists `k ≥ 1` and strip width
`c_L' = min (1/4) (gevreyStripWidth σ (ψ T₀) k)` strictly containing every tiny excised box
`α_box = 2π δ_b / L_T T₀ < c_L'` such that for EVERY `ZeroHardGapSplit δ T₀ E` and EVERY
Gevrey-`G^σ` phase `θ` obeying `IsGevreyClass σ (ψ T₀) θ [T₀, 2 T₀]`, the genuine perforated-strip
`∂̄` + shifted-edge Cauchy–Pompeiu shell energy satisfies
`gevreyPerfStripEnergy k θ (Real.exp ω_m) (2π δ_b / L_T T₀) c_L' T₀ (G_bulk E T₀ lam) < shellEnergySmooth (Real.exp ω_m) T₀`! -/
theorem b22a_gevrey_perf_strip_tt25_bridge (hRH : RiemannHypothesis)
    {σ δ lam δ_b : ℝ} (hσ : 1 < σ) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hlam : 0 < lam) (hδb : 1 ≤ δ_b)
    {ψ : ℝ → ℝ} (hψ_pos : ∀ T : ℝ, 16 ≤ T → 0 < ψ T)
    (hψ_o : Tendsto (fun T : ℝ => ψ T * (L_3 T) ^ σ / L_2 T) atTop (𝓝 0)) :
    ∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 32 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E_exc : Set ℝ, MeasurableSet E_exc ∧ E_exc ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E_exc, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_exc →
            let ω_m : ℝ := β * Real.log (Real.log X)
            (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω_m) T₀ ∧
            (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω_m) T₀ ∧
            ∃ k : ℕ, 1 ≤ k ∧
              let c_L' : ℝ := min (1 / 4) (gevreyStripWidth σ (ψ T₀) k)
              let α_box : ℝ := 2 * Real.pi * δ_b / L_T T₀
              0 < α_box ∧ α_box < c_L' ∧ c_L' ≤ 1 / 4 ∧
              ∀ {E : Finset ℝ} {θ : ℝ → ℝ},
                ZeroHardGapSplit δ T₀ E →
                IsGevreyClass σ (ψ T₀) θ (Set.Icc T₀ (2 * T₀)) →
                gevreyPerfStripEnergy k θ (Real.exp ω_m) α_box c_L' T₀ (G_bulk E T₀ lam) <
                  shellEnergyUnweighted (Real.exp ω_m) T₀ ∧
                gevreyPerfStripEnergySmooth k θ (Real.exp ω_m) α_box c_L' T₀ (G_bulk E T₀ lam) <
                  shellEnergySmooth (Real.exp ω_m) T₀ := by
  -- Apply `gevrey_zero_hardgap_tt25_drift_lift` to the scaled schedule `ψ_M := 10^10 * ψ`!
  set M : ℝ := (10 : ℝ) ^ 10
  have hM_pos : 0 < M := by positivity
  have hψM_pos : ∀ T : ℝ, 16 ≤ T → 0 < M * ψ T := fun T hT => mul_pos hM_pos (hψ_pos T hT)
  have hψM_o : Tendsto (fun T : ℝ => (M * ψ T) * (L_3 T) ^ σ / L_2 T) atTop (𝓝 0) := by
    have h1 := hψ_o.const_mul M
    rw [mul_zero] at h1
    exact h1.congr fun T => by ring
  obtain ⟨β, c', C', C_sub, X_g, hβ, hc', hC', hCsub, hXg16, hgev_main⟩ :=
    gevrey_zero_hardgap_tt25_drift_lift hRH hσ hδ0 hδ_half hlam hδb hψM_pos hψM_o
  -- Choose `X₀ ≥ max X_g 32` large enough so `T₀ ≥ 100`, `L_T T₀ > 8π δ_b`, and `32 e⁹ (1 + e^{4π})² C_sub e^{-ω_m/2} < 1/12`
  set ω_cut : ℝ := max 4 (2 * (Real.log (384 * Real.exp 9 * (1 + Real.exp (4 * Real.pi)) ^ 2 * C_sub + 1) + 1))
  set T_cut : ℝ := max 100 (Real.exp (2 * Real.pi * (8 * Real.pi * δ_b + 1)))
  set X_cut : ℝ := max (max X_g (T_cut ^ 2)) (Real.exp (Real.exp (ω_cut / β)))
  refine ⟨β, c', C', max 32 X_cut, hβ, hc', hC', le_max_left _ _, fun {X} hX => ?_⟩
  have hXg_le : X_g ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ((le_max_right _ _).trans hX)
  obtain ⟨E_exc, hEm, hEs, hEd, hT_all⟩ := hgev_main hXg_le
  refine ⟨E_exc, hEm, hEs, hEd, fun {T₀} hT₀ => ?_⟩
  set ω_m : ℝ := β * Real.log (Real.log X)
  have hω_ge : ω_cut ≤ ω_m := by
    have h1 : Real.exp (Real.exp (ω_cut / β)) ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
    have h2 : Real.exp (ω_cut / β) ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
    have h3 : ω_cut / β ≤ Real.log (Real.log X) := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2
    exact (div_le_iff₀ hβ).mp h3 |>.trans_eq (mul_comm _ _)
  have hω_pos : 0 < ω_m := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hω_ge
  have hT_cut_le : T_cut ≤ T₀ := by
    have hsq : T_cut ^ 2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hX))
    have hnn : 0 ≤ T_cut := le_trans (by norm_num) (le_max_left _ _)
    exact ((Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hsq)).trans hT₀.1.1
  have hT100 : 100 ≤ T₀ := (le_max_left _ _).trans hT_cut_le
  have hT32 : 32 ≤ T₀ := by linarith
  have hLT_pos : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
  have hLT_big : 8 * Real.pi * δ_b < L_T T₀ := by
    have h1 : Real.exp (2 * Real.pi * (8 * Real.pi * δ_b + 1)) ≤ T₀ := (le_max_right _ _).trans hT_cut_le
    have h2 : 2 * Real.pi * (8 * Real.pi * δ_b + 1) ≤ Real.log T₀ := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
    have h3 := half_log_le_L_T hT100
    nlinarith [Real.pi_gt_three, hδb]
  obtain ⟨hE_lo, hE_hi, hIneg_all, k, hk1, hcLpM_pos, hcLpM_half, hcLpM_gev, hα_lt_M, hsq_lt⟩ := hT_all hT₀
  have hE_unw : (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω_m) T₀ := by
    have := shellEnergySmooth_le_two_mul_unweighted (c₀ := Real.exp ω_m) (by linarith : 0 < T₀); linarith
  refine ⟨hE_lo, hE_unw, k, hk1, ?_⟩
  set w : ℝ := gevreyStripWidth σ (ψ T₀) k
  set c_L' : ℝ := min (1 / 4) w
  set α_box : ℝ := 2 * Real.pi * δ_b / L_T T₀
  have hα_pos : 0 < α_box := by dsimp only [α_box]; positivity
  have hα_lt_quarter : α_box < 1 / 4 := by
    dsimp only [α_box]; rw [div_lt_iff₀ hLT_pos]; linarith
  have hw_M : gevreyStripWidth σ (M * ψ T₀) k = w / M := by
    unfold w gevreyStripWidth; field_simp [hM_pos.ne']
  have hcLpM_le_w : min (1 / 2) (gevreyStripWidth σ (M * ψ T₀) k) < w := by
    rw [hw_M]
    have hw_pos : 0 < w := by
      have h1 : 0 < w / M := by rw [← hw_M]; exact lt_of_lt_of_le hcLpM_pos hcLpM_gev
      nlinarith
    exact (min_le_right _ _).trans_lt (div_lt_self hw_pos (by dsimp only [M]; norm_num))
  have hα_lt_cL : α_box < c_L' := lt_min hα_lt_quarter (hα_lt_M.trans hcLpM_le_w)
  refine ⟨hα_pos, hα_lt_cL, min_le_left _ _, fun {E θ} hZ hGθ => ?_⟩
  set T1_M : ℝ := 4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
    ((Nat.factorial k : ℝ) ^ (σ - 1)) * (M * ψ T₀) ^ (k + 1) * Real.sqrt C_sub *
    (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2))
  set T1 : ℝ := 4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
    ((Nat.factorial k : ℝ) ^ (σ - 1)) * (ψ T₀) ^ (k + 1) * Real.sqrt C_sub *
    (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2))
  set c_LpM : ℝ := min (1 / 2) (gevreyStripWidth σ (M * ψ T₀) k)
  set T2_M : ℝ := (1 + Real.exp (4 * Real.pi)) * Real.sqrt (C_sub / c_LpM) * Real.exp (-(ω_m * c_LpM))
  set T2 : ℝ := (1 + Real.exp (4 * Real.pi)) * Real.sqrt (C_sub / c_L') * Real.exp (-(ω_m * c_L'))
  have hT1M_nn : 0 ≤ T1_M := by have := hψ_pos T₀ (by linarith); dsimp only [T1_M]; positivity
  have hT2M_nn : 0 ≤ T2_M := by dsimp only [T2_M]; positivity
  have hsum_lt1 : T1_M + T2_M < 1 := by
    have hsq1 : (T1_M + T2_M) ^ 2 < 1 := lt_of_lt_of_le hsq_lt (by linarith)
    nlinarith [hT1M_nn, hT2M_nn]
  have hT1M_lt1 : T1_M < 1 := by linarith
  have hT2M_lt1 : T2_M < 1 := by linarith
  have he9_lt : Real.exp 9 < 20000 := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he9 : Real.exp 9 = (Real.exp 1) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he9]; calc (Real.exp 1) ^ 9 < (3 : ℝ) ^ 9 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      _ < 20000 := by norm_num
  have hT1_bd : 8 * Real.exp 9 * T1 ^ 2 < 1 / 12 := by
    have hT1_eq : T1_M = M ^ (k + 1) * T1 := by dsimp only [T1_M, T1]; rw [mul_pow]; ring
    have hM2 : (10 : ℝ) ^ 20 ≤ M ^ (k + 1) := by
      have h2k : 2 ≤ k + 1 := by omega
      calc (10 : ℝ) ^ 20 = M ^ 2 := by dsimp only [M]; norm_num
        _ ≤ M ^ (k + 1) := pow_le_pow_right₀ (by dsimp only [M]; norm_num) h2k
    have hT1_nn : 0 ≤ T1 := by have := hψ_pos T₀ (by linarith); dsimp only [T1]; positivity
    have hT1_le : T1 ≤ 1 / (10 : ℝ) ^ 20 := by
      have h1 : (10 : ℝ) ^ 20 * T1 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hM2 hT1_nn).trans (hT1_eq.symm.trans_le hT1M_lt1.le)
      exact (le_div_iff₀ (by positivity)).mpr (by linarith [h1])
    have hsq : T1 ^ 2 ≤ (1 : ℝ) / (10 : ℝ) ^ 40 := by
      calc T1 ^ 2 ≤ (1 / (10 : ℝ) ^ 20) ^ 2 := pow_le_pow_left₀ hT1_nn hT1_le 2
        _ = (1 : ℝ) / (10 : ℝ) ^ 40 := by norm_num
    calc 8 * Real.exp 9 * T1 ^ 2 ≤ 8 * Real.exp 9 * ((1 : ℝ) / (10 : ℝ) ^ 40) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ < 8 * 20000 * ((1 : ℝ) / (10 : ℝ) ^ 40) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left he9_lt (by norm_num)) (by positivity)
      _ < 1 / 12 := by norm_num
  have hT2_bd : 8 * Real.exp 9 * T2 ^ 2 < 1 / 12 := by
    by_cases hw4 : w ≤ 1 / 4
    · have hcL_eq : c_L' = w := min_eq_right hw4
      have hcLpM_eq : c_LpM = w / M := by
        dsimp only [c_LpM]; rw [hw_M, min_eq_right (by dsimp only [M]; linarith)]
      have hcL_rel : c_L' = M * c_LpM := by rw [hcL_eq, hcLpM_eq]; field_simp [hM_pos.ne']
      have hT2_le : T2 ≤ (1 / Real.sqrt M) * T2_M := by
        dsimp only [T2, T2_M]; rw [hcL_rel]
        have hrt : Real.sqrt (C_sub / (M * c_LpM)) = (1 / Real.sqrt M) * Real.sqrt (C_sub / c_LpM) := by
          rw [div_mul_eq_div_div, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
            Real.sqrt_div (by positivity), one_div]; ring
        have hexp_le : Real.exp (-(ω_m * (M * c_LpM))) ≤ Real.exp (-(ω_m * c_LpM)) := by
          have hM1 : (1 : ℝ) ≤ M := by dsimp only [M]; norm_num
          exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hcLpM_pos.le hM1) hω_pos.le))
        rw [hrt]
        calc (1 + Real.exp (4 * Real.pi)) * ((1 / Real.sqrt M) * Real.sqrt (C_sub / c_LpM)) *
              Real.exp (-(ω_m * (M * c_LpM)))
            ≤ (1 + Real.exp (4 * Real.pi)) * ((1 / Real.sqrt M) * Real.sqrt (C_sub / c_LpM)) *
              Real.exp (-(ω_m * c_LpM)) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = (1 / Real.sqrt M) * ((1 + Real.exp (4 * Real.pi)) * Real.sqrt (C_sub / c_LpM) *
              Real.exp (-(ω_m * c_LpM))) := by ring
      have hT2_nn : 0 ≤ T2 := by dsimp only [T2]; positivity
      have hsq : T2 ^ 2 ≤ (1 / M) := by
        have h1 : T2 ≤ 1 / Real.sqrt M := hT2_le.trans (mul_le_of_le_one_right (by positivity) hT2M_lt1.le)
        calc T2 ^ 2 ≤ (1 / Real.sqrt M) ^ 2 := pow_le_pow_left₀ hT2_nn h1 2
          _ = 1 / M := by rw [div_pow, one_pow, Real.sq_sqrt hM_pos.le]
      calc 8 * Real.exp 9 * T2 ^ 2 ≤ 8 * Real.exp 9 * (1 / M) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ < 8 * 20000 * (1 / M) := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left he9_lt (by norm_num)) (by positivity)
        _ < 1 / 12 := by dsimp only [M]; norm_num
    · push Not at hw4
      have hcL_eq : c_L' = 1 / 4 := min_eq_left hw4.le
      have hT2_sq : 8 * Real.exp 9 * T2 ^ 2 =
          32 * Real.exp 9 * (1 + Real.exp (4 * Real.pi)) ^ 2 * C_sub * Real.exp (-(ω_m / 2)) := by
        dsimp only [T2]; rw [hcL_eq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        have hrew : (2 : ℕ) * -(ω_m * (1 / 4 : ℝ)) = -(ω_m / 2) := by push_cast; ring
        rw [hrew]; ring
      rw [hT2_sq]
      set K_c : ℝ := 384 * Real.exp 9 * (1 + Real.exp (4 * Real.pi)) ^ 2 * C_sub + 1
      have hω_half : Real.log K_c + 1 ≤ ω_m / 2 := by
        have h1 : 2 * (Real.log K_c + 1) ≤ ω_cut := le_max_right _ _
        linarith
      have hexp_lt : Real.exp (-(ω_m / 2)) < 1 / K_c := by
        rw [Real.exp_neg, one_div]
        refine inv_strictAnti₀ (by dsimp only [K_c]; positivity) ?_
        calc K_c = Real.exp (Real.log K_c) := (Real.exp_log (by dsimp only [K_c]; positivity)).symm
          _ < Real.exp (Real.log K_c + 1) := Real.exp_lt_exp.mpr (by linarith)
          _ ≤ Real.exp (ω_m / 2) := Real.exp_le_exp.mpr hω_half
      have h1 : 32 * Real.exp 9 * (1 + Real.exp (4 * Real.pi)) ^ 2 * C_sub * Real.exp (-(ω_m / 2)) <
          32 * Real.exp 9 * (1 + Real.exp (4 * Real.pi)) ^ 2 * C_sub * (1 / K_c) :=
        mul_lt_mul_of_pos_left hexp_lt (by positivity)
      have h2 : 32 * Real.exp 9 * (1 + Real.exp (4 * Real.pi)) ^ 2 * C_sub * (1 / K_c) < 1 / 12 := by
        rw [mul_one_div, div_lt_div_iff₀ (by dsimp only [K_c]; positivity) (by norm_num)]
        dsimp only [K_c]; linarith
      exact h1.trans h2
  -- Combine `gevreyPerfDbar_l2_bound` and `gevreyPerfEdge_l2_bound` via `‖a + b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`
  set X₁ : ℝ := Real.exp ω_m * T₀ / (2 * Real.pi)
  have hGm : MeasurableSet (G_bulk E T₀ lam) := measurableSet_G_bulk E (by linarith [Real.pi_lt_four]) hlam
  have hDbar := gevreyPerfDbar_l2_bound hRH hGθ hk1 hω_pos hT32 hα_pos hα_lt_cL.le (min_le_left _ _) (min_le_right _ _)
    hGm hCsub fun α hα => hIneg_all hZ (lt_of_lt_of_le hα_pos hα.1) (hα.2.trans (by linarith [min_le_left (1 / 4 : ℝ) w]))
  have hEdge := gevreyPerfEdge_l2_bound hRH hGθ hk1 hω_pos hT32 (hα_pos.trans hα_lt_cL) (min_le_left _ _) (min_le_right _ _) hGm
  have hEdge_C : (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ (G_bulk E T₀ lam) t‖ ^ 2 ≤
      4 * Real.exp 9 * T2 ^ 2 := by
    refine hEdge.trans ?_
    have hI := hIneg_all hZ (hα_pos.trans hα_lt_cL) ((min_le_left _ _).trans (by norm_num))
    calc 4 * Real.exp 9 * (1 + Real.exp (4 * Real.pi)) ^ 2 * Real.exp (-(2 * ω_m * c_L')) *
          I_neg_subset 1 c_L' T₀ (G_bulk E T₀ lam)
        ≤ 4 * Real.exp 9 * (1 + Real.exp (4 * Real.pi)) ^ 2 * Real.exp (-(2 * ω_m * c_L')) * (C_sub / c_L') :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = 4 * Real.exp 9 * T2 ^ 2 := by
          dsimp only [T2]
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hCsub.le (hα_pos.trans hα_lt_cL).le),
            ← Real.exp_nat_mul, show (2 : ℕ) * -(ω_m * c_L') = -(2 * ω_m * c_L') by push_cast; ring]; ring
  obtain ⟨hsm_le, hcomb⟩ := gevreyPerfStripEnergy_le_two_sum hRH (ω_m := ω_m) (k := k) hGθ hT32 hα_pos hα_lt_cL (min_le_left _ _) hGm
  have hlt6 : gevreyPerfStripEnergy k θ (Real.exp ω_m) α_box c_L' T₀ (G_bulk E T₀ lam) < 1 / 6 :=
    calc gevreyPerfStripEnergy k θ (Real.exp ω_m) α_box c_L' T₀ (G_bulk E T₀ lam)
        ≤ 2 * (4 * Real.exp 9 * T1 ^ 2) + 2 * (4 * Real.exp 9 * T2 ^ 2) :=
          hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left hDbar zero_le_two) (mul_le_mul_of_nonneg_left hEdge_C zero_le_two))
      _ = 8 * Real.exp 9 * T1 ^ 2 + 8 * Real.exp 9 * T2 ^ 2 := by ring
      _ < 1 / 12 + 1 / 12 := add_lt_add hT1_bd hT2_bd
      _ = 1 / 6 := by norm_num
  exact ⟨hlt6.trans_le hE_unw, (hsm_le.trans_lt (by linarith [hlt6])).trans_le hE_lo⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `b22a_gevrey_perf_strip_tt25_bridge` instantiates cleanly under
`RiemannHypothesis` at `σ = 2, δ = 1/4, lam = 1, δ_b = 1, ψ(T) = 1`. -/
example (hRH : RiemannHypothesis) :
    ∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 32 ≤ X₀ := by
  have ht : Tendsto (fun T : ℝ => (1 : ℝ) * (L_3 T) ^ (2 : ℝ) / L_2 T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp tendsto_id
    have hL2 : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    refine (h1.comp hL2).congr' ?_
    filter_upwards [hL2.eventually_ge_atTop 1] with T _
    unfold L_3; simp
  obtain ⟨β, c', C', X₀, h1, h2, h3, h4, _⟩ :=
    b22a_gevrey_perf_strip_tt25_bridge hRH (σ := 2) (δ := 1 / 4) (lam := 1) (δ_b := 1)
      (by norm_num) (by norm_num) (by norm_num) one_pos le_rfl (fun _ _ => one_pos) ht
  exact ⟨β, c', C', X₀, h1, h2, h3, h4⟩

end ZeroHardGapAH.PerfBoxBridges
