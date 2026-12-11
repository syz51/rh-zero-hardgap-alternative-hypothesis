/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.PerfBoxFourierBase

/-!
# Paper B2-2A (`this-series`) — Fixed-`ω` Plancherel–Fejér Quadratic-Decay Kernel

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions):
1. `perfBoxShellEnergy_le_fejerBoxCross_sum`: exact Plancherel + Fejér window reduction of
   `perfBoxShellEnergy` to `∑_{j, k} (fejerBoxCross θ c₀ T₀ B_j B_k).re`;
2. `norm_fejerBoxCross_le`: exact `1 / (1 + (boxGap B₁ B₂)²)` decay across all 36 wall-pair pieces;
3. `perfBoxShellEnergy_fixed_omega_quad_bound`: master fixed-`ω` quadratic-decay energy bound
   consumed by both Seam 2 (omniscient clustered) and Seam 3 (`B22MergedClumps` CZ-excised boxes).
-/

set_option autoImplicit false

open scoped BigOperators Topology ComplexConjugate
open Real Complex MeasureTheory Set Filter Finset
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1
open ZeroHardGapAH.PureAHBase
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

set_option maxHeartbeats 600000 in
private lemma norm_fejer_bilinear_wall_le
    {a₁ b₁ a₂ b₂ x₀ gap : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    {g₁ g₂ : ℝ → ℂ} {β₁ u₁ β₂ u₂ M₁ M₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc a₁ b₁)) (hg₂ : ContinuousOn g₂ (Set.Icc a₂ b₂))
    (hβ₁ : Continuous β₁) (hu₁ : Continuous u₁) (hβ₂ : Continuous β₂) (hu₂ : Continuous u₂)
    (hM₁ : ContinuousOn M₁ (Set.Icc a₁ b₁)) (hM₂ : ContinuousOn M₂ (Set.Icc a₂ b₂))
    (hβ_bd : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, |β₁ s + β₂ t| * (2 * Real.log 2) ≤ 1)
    (hgap : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, gap ≤ |u₁ s - u₂ t|)
    (hgap_nn : 0 ≤ gap)
    (hbd₁ : ∀ s ∈ Set.Icc a₁ b₁, ‖g₁ s‖ * Real.exp (β₁ s * x₀) ≤ M₁ s)
    (hbd₂ : ∀ t ∈ Set.Icc a₂ b₂, ‖g₂ t‖ * Real.exp (β₂ t * x₀) ≤ M₂ t) :
    let h := 2 * Real.log 2
    let F₁ : ℝ → ℂ := fun x => ∫ s in a₁..b₁, g₁ s * Complex.exp (((β₁ s : ℂ) + (u₁ s : ℂ) * Complex.I) * (x : ℂ))
    let F₂ : ℝ → ℂ := fun x => ∫ t in a₂..b₂, g₂ t * Complex.exp (((β₂ t : ℂ) + (u₂ t : ℂ) * Complex.I) * (x : ℂ))
    ‖∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * F₁ (x₀ + h * y) * starRingEnd ℂ (F₂ (x₀ + h * y))‖ ≤
      (40 / (1 + gap ^ 2)) * (∫ s in a₁..b₁, M₁ s) * (∫ t in a₂..b₂, M₂ t) := by
  intro h F₁ F₂
  have hh_pos : 0 < h := by dsimp only [h]; exact mul_pos two_pos (Real.log_pos (by norm_num))
  let W : ℝ → ℝ → ℂ := fun s t => (((β₁ s + β₂ t : ℝ) : ℂ) + ((u₁ s - u₂ t : ℝ) : ℂ) * Complex.I)
  let K : ℝ → ℝ → ℝ → ℂ := fun y s t =>
    (fejerWindow y : ℂ) * g₁ s * starRingEnd ℂ (g₂ t) * Complex.exp (W s t * ((x₀ + h * y : ℝ) : ℂ))
  have hprod : ∀ y : ℝ, (fejerWindow y : ℂ) * F₁ (x₀ + h * y) * starRingEnd ℂ (F₂ (x₀ + h * y)) =
      ∫ s in a₁..b₁, ∫ t in a₂..b₂, K y s t := fun y => by
    dsimp only [F₁, F₂]
    have hconj : starRingEnd ℂ (∫ t in a₂..b₂, g₂ t * Complex.exp (((β₂ t : ℂ) + (u₂ t : ℂ) * Complex.I) * ((x₀ + h * y : ℝ) : ℂ))) =
        ∫ t in a₂..b₂, starRingEnd ℂ (g₂ t * Complex.exp (((β₂ t : ℂ) + (u₂ t : ℂ) * Complex.I) * ((x₀ + h * y : ℝ) : ℂ))) :=
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        ((hg₂.mul (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp hβ₂).add ((Complex.continuous_ofReal.comp hu₂).mul continuous_const)).mul
            continuous_const)).continuousOn).intervalIntegrable_of_Icc hab₂)).symm
    rw [hconj, ← intervalIntegral.integral_const_mul (r := (fejerWindow y : ℂ)), ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [K, W]
    rw [map_mul, ← Complex.exp_conj]
    have hce : (starRingEnd ℂ) (((β₂ t : ℂ) + (u₂ t : ℂ) * Complex.I) * ((x₀ + h * y : ℝ) : ℂ)) =
        ((β₂ t : ℂ) - (u₂ t : ℂ) * Complex.I) * ((x₀ + h * y : ℝ) : ℂ) := by
      simp [map_mul, map_add, Complex.conj_I, sub_eq_add_neg]
    rw [hce]
    have hreord : (fejerWindow y : ℂ) * (g₁ s * Complex.exp (((β₁ s : ℂ) + (u₁ s : ℂ) * Complex.I) * ((x₀ + h * y : ℝ) : ℂ))) *
        (starRingEnd ℂ (g₂ t) * Complex.exp (((β₂ t : ℂ) - (u₂ t : ℂ) * Complex.I) * ((x₀ + h * y : ℝ) : ℂ))) =
        (fejerWindow y : ℂ) * g₁ s * starRingEnd ℂ (g₂ t) *
        (Complex.exp (((β₁ s : ℂ) + (u₁ s : ℂ) * Complex.I) * ((x₀ + h * y : ℝ) : ℂ)) *
          Complex.exp (((β₂ t : ℂ) - (u₂ t : ℂ) * Complex.I) * ((x₀ + h * y : ℝ) : ℂ))) := by ring
    rw [hreord, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hprod]
  have hK_on : ∀ {α : Type} [TopologicalSpace α] (S : Set α) (πy πs πt : α → ℝ),
      Continuous πy → Continuous πs → Continuous πt →
      (∀ x ∈ S, πs x ∈ Set.Icc a₁ b₁) → (∀ x ∈ S, πt x ∈ Set.Icc a₂ b₂) →
      ContinuousOn (fun x => K (πy x) (πs x) (πt x)) S := fun S πy πs πt hπy hπs hπt hSs hSt => by
    have hfw : Continuous (fun x => (fejerWindow (πy x) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_fejerWindow.comp hπy)
    have h1 : ContinuousOn (fun x => g₁ (πs x)) S := fun x hx =>
      (hg₁ (πs x) (hSs x hx)).comp hπs.continuousWithinAt fun y hy => hSs y hy
    have h2 : ContinuousOn (fun x => starRingEnd ℂ (g₂ (πt x))) S := fun x hx =>
      Complex.continuous_conj.continuousAt.comp_continuousWithinAt
        ((hg₂ (πt x) (hSt x hx)).comp hπt.continuousWithinAt fun y hy => hSt y hy)
    have he : Continuous (fun x => Complex.exp (W (πs x) (πt x) * ((x₀ + h * πy x : ℝ) : ℂ))) := by
      dsimp only [W]
      exact Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp ((hβ₁.comp hπs).add (hβ₂.comp hπt))).add
          ((Complex.continuous_ofReal.comp ((hu₁.comp hπs).sub (hu₂.comp hπt))).mul continuous_const)).mul
          (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul hπy))))
    exact ((hfw.continuousOn.mul h1).mul h2).mul he.continuousOn
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2)
      (Set.Icc 0 1 ×ˢ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) :=
    hK_on (Set.Icc 0 1 ×ˢ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂))
      (fun p : ℝ × ℝ × ℝ => p.1) (fun p : ℝ × ℝ × ℝ => p.2.1) (fun p : ℝ × ℝ × ℝ => p.2.2)
      continuous_fst (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
      (fun _ hp => hp.2.1) (fun _ hp => hp.2.2)
  have hswap1 : ∫ y in (0 : ℝ)..1, ∫ s in a₁..b₁, ∫ t in a₂..b₂, K y s t =
      ∫ s in a₁..b₁, ∫ y in (0 : ℝ)..1, ∫ t in a₂..b₂, K y s t := by
    have hint_ys : Integrable (fun p : ℝ × ℝ => ∫ t in a₂..b₂, K p.1 p.2 t)
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a₁ b₁))) := by
      have hint_all : Integrable (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2)
          (((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a₁ b₁))).prod (volume.restrict (Set.Ioc a₂ b₂))) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]
        have hcont_re : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => K p.1.1 p.1.2 p.2)
            ((Set.Icc 0 1 ×ˢ Set.Icc a₁ b₁) ×ˢ Set.Icc a₂ b₂) :=
          hK_on ((Set.Icc 0 1 ×ˢ Set.Icc a₁ b₁) ×ˢ Set.Icc a₂ b₂)
            (fun p : (ℝ × ℝ) × ℝ => p.1.1) (fun p : (ℝ × ℝ) × ℝ => p.1.2) (fun p : (ℝ × ℝ) × ℝ => p.2)
            (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd
            (fun _ hp => hp.1.2) (fun _ hp => hp.2)
        exact (hcont_re.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)).mono_set
          (Set.prod_mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self) Set.Ioc_subset_Icc_self)
      simpa [intervalIntegral.integral_of_le hab₂] using hint_all.integral_prod_left
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le hab₁, intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_integral_swap hint_ys
  rw [hswap1]
  have hswap2 : ∀ s ∈ Set.Icc a₁ b₁,
      ∫ y in (0 : ℝ)..1, ∫ t in a₂..b₂, K y s t = ∫ t in a₂..b₂, ∫ y in (0 : ℝ)..1, K y s t := by
    intro s hs
    have hcont_yt : ContinuousOn (fun p : ℝ × ℝ => K p.1 s p.2) (Set.Icc 0 1 ×ˢ Set.Icc a₂ b₂) :=
      hK_on (Set.Icc 0 1 ×ˢ Set.Icc a₂ b₂) (fun p : ℝ × ℝ => p.1) (fun _ => s) (fun p : ℝ × ℝ => p.2)
        continuous_fst continuous_const continuous_snd (fun _ _ => hs) (fun _ hp => hp.2)
    have hint_yt : Integrable (fun p : ℝ × ℝ => K p.1 s p.2)
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a₂ b₂))) := by
      rw [Measure.prod_restrict]
      exact (hcont_yt.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le hab₂, intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_integral_swap hint_yt
  have hinner_bd : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂,
      ‖∫ y in (0 : ℝ)..1, K y s t‖ ≤ (40 / (1 + gap ^ 2)) * M₁ s * M₂ t := by
    intro s hs t ht
    have hfac : ∀ y : ℝ, K y s t =
        (g₁ s * starRingEnd ℂ (g₂ t) * Complex.exp (W s t * (x₀ : ℂ))) *
          ((fejerWindow y : ℂ) * Complex.exp ((W s t * (h : ℂ)) * (y : ℂ))) := fun y => by
      have hexp : Complex.exp (W s t * ((x₀ + h * y : ℝ) : ℂ)) =
          Complex.exp (W s t * (x₀ : ℂ)) * Complex.exp ((W s t * (h : ℂ)) * (y : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp only [K]; rw [hexp]; ring
    simp_rw [hfac, intervalIntegral.integral_const_mul, norm_mul]
    have hre_le : |(W s t * (h : ℂ)).re| ≤ 1 := by
      have hre_eq : (W s t * (h : ℂ)).re = (β₁ s + β₂ t) * h := by dsimp only [W]; simp
      rw [hre_eq, abs_mul, abs_of_pos hh_pos]; exact hβ_bd s hs t ht
    have hfj := norm_fejer_complex_exp_integral_le hre_le
    have him_eq : (W s t * (h : ℂ)).im / (2 * Real.log 2) = u₁ s - u₂ t := by
      have him_w : (W s t * (h : ℂ)).im = (u₁ s - u₂ t) * h := by dsimp only [W]; simp
      rw [him_w]; dsimp only [h]; field_simp [hh_pos.ne']
    rw [him_eq] at hfj
    have hfj_gap : 40 / (1 + (u₁ s - u₂ t) ^ 2) ≤ 40 / (1 + gap ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by nlinarith [sq_abs (u₁ s - u₂ t), hgap s hs t ht, hgap_nn])
    have hpre : ‖g₁ s * starRingEnd ℂ (g₂ t) * Complex.exp (W s t * (x₀ : ℂ))‖ ≤ M₁ s * M₂ t := by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp,
        show (W s t * (x₀ : ℂ)).re = β₁ s * x₀ + β₂ t * x₀ by dsimp only [W]; simp; ring,
        Real.exp_add]
      calc ‖g₁ s‖ * ‖g₂ t‖ * (Real.exp (β₁ s * x₀) * Real.exp (β₂ t * x₀))
          = (‖g₁ s‖ * Real.exp (β₁ s * x₀)) * (‖g₂ t‖ * Real.exp (β₂ t * x₀)) := by ring
        _ ≤ M₁ s * M₂ t := mul_le_mul (hbd₁ s hs) (hbd₂ t ht) (by positivity)
            (le_trans (by positivity) (hbd₁ s hs))
    calc _ ≤ (M₁ s * M₂ t) * (40 / (1 + gap ^ 2)) := by
          rw [← norm_mul, ← norm_mul]
          exact mul_le_mul hpre (hfj.trans hfj_gap) (norm_nonneg _)
            (mul_nonneg (le_trans (by positivity) (hbd₁ s hs)) (le_trans (by positivity) (hbd₂ t ht)))
      _ = (40 / (1 + gap ^ 2)) * M₁ s * M₂ t := by ring
  calc ‖∫ s in a₁..b₁, ∫ y in (0 : ℝ)..1, ∫ t in a₂..b₂, K y s t‖
      ≤ ∫ s in a₁..b₁, ‖∫ y in (0 : ℝ)..1, ∫ t in a₂..b₂, K y s t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab₁
    _ ≤ ∫ s in a₁..b₁, (40 / (1 + gap ^ 2)) * M₁ s * (∫ t in a₂..b₂, M₂ t) := by
        have hint_lhs : IntervalIntegrable (fun s => ‖∫ y in (0 : ℝ)..1, ∫ t in a₂..b₂, K y s t‖) volume a₁ b₁ := by
          have hint_syt : Integrable (fun p : ℝ × (ℝ × ℝ) => K p.2.1 p.1 p.2.2)
              ((volume.restrict (Set.Ioc a₁ b₁)).prod ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a₂ b₂)))) := by
            rw [Measure.prod_restrict, Measure.prod_restrict]
            have hcont_syt : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => K p.2.1 p.1 p.2.2)
                (Set.Icc a₁ b₁ ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc a₂ b₂)) :=
              hK_on (Set.Icc a₁ b₁ ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc a₂ b₂))
                (fun p : ℝ × (ℝ × ℝ) => p.2.1) (fun p : ℝ × (ℝ × ℝ) => p.1) (fun p : ℝ × (ℝ × ℝ) => p.2.2)
                (continuous_fst.comp continuous_snd) continuous_fst (continuous_snd.comp continuous_snd)
                (fun _ hp => hp.1) (fun _ hp => hp.2.2)
            exact (hcont_syt.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
              (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
          have h2 : IntegrableOn (fun s => ∫ y in (0 : ℝ)..1, ∫ t in a₂..b₂, K y s t) (Set.Ioc a₁ b₁) volume := by
            refine IntegrableOn.congr_fun hint_syt.integral_prod_left (fun s hs => ?_) measurableSet_Ioc
            rw [intervalIntegral.integral_of_le zero_le_one]
            simp_rw [intervalIntegral.integral_of_le hab₂]
            have hcont_yt : ContinuousOn (fun p : ℝ × ℝ => K p.1 s p.2) (Set.Icc 0 1 ×ˢ Set.Icc a₂ b₂) :=
              hK_on (Set.Icc 0 1 ×ˢ Set.Icc a₂ b₂) (fun p : ℝ × ℝ => p.1) (fun _ => s) (fun p : ℝ × ℝ => p.2)
                continuous_fst continuous_const continuous_snd (fun _ _ => Set.Ioc_subset_Icc_self hs) (fun _ hp => hp.2)
            have hint_yt : Integrable (fun p : ℝ × ℝ => K p.1 s p.2)
                ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a₂ b₂))) := by
              rw [Measure.prod_restrict]
              exact (hcont_yt.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
                (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
            exact MeasureTheory.integral_prod _ hint_yt
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab₁).mpr h2.norm
        refine intervalIntegral.integral_mono_on hab₁ hint_lhs
          (((hM₁.intervalIntegrable_of_Icc hab₁).const_mul _).mul_const _) fun s hs => ?_
        rw [hswap2 s hs, ← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.norm_integral_le_integral_norm hab₂).trans ?_
        have hcont_t : ContinuousOn (fun t => ∫ y in (0 : ℝ)..1, K y s t) (Set.Icc a₂ b₂) := by
          obtain ⟨MK, hMK⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hK_cont
          simp_rw [intervalIntegral.integral_of_le zero_le_one]
          refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => MK)
            (fun t ht => ((hK_on (Set.Icc 0 1) id (fun _ => s) (fun _ => t) continuous_id continuous_const continuous_const
              (fun _ _ => hs) (fun _ _ => ht)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
            (fun t ht => (ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
              hMK (y, s, t) ⟨Set.Ioc_subset_Icc_self hy, hs, ht⟩)
            (integrableOn_const (by simp [Real.volume_Ioc]))
            ((ae_restrict_mem measurableSet_Ioc).mono fun y _ =>
              hK_on (Set.Icc a₂ b₂) (fun _ => y) (fun _ => s) id continuous_const continuous_const continuous_id
                (fun _ _ => hs) (fun _ ht => ht))
        exact intervalIntegral.integral_mono_on hab₂ (hcont_t.norm.intervalIntegrable_of_Icc hab₂)
          ((hM₂.intervalIntegrable_of_Icc hab₂).const_mul _) fun t ht => hinner_bd s hs t ht
    _ = (40 / (1 + gap ^ 2)) * (∫ s in a₁..b₁, M₁ s) * (∫ t in a₂..b₂, M₂ t) := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- Exact Plancherel–Fejér upper bound on `perfBoxShellEnergy` in terms of `fejerBoxCross`. -/
theorem perfBoxShellEnergy_le_fejerBoxCross_sum (hRH : RiemannHypothesis)
    {θ : ℝ → ℝ} {c₀ T₀ : ℝ} (hc₀ : 2 ≤ c₀) (hT₀ : 32 ≤ T₀) {boxes : List ExcisedBox}
    (hvalid : ∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi)) :
    perfBoxShellEnergy θ c₀ T₀ boxes ≤
      (4 * Real.pi * Real.exp (1 / 2) * Real.log 2 / T₀) *
        ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
          (fejerBoxCross θ c₀ T₀ (boxes.get j) (boxes.get k)).re := by
  set X₁ : ℝ := c₀ * T₀ / (2 * Real.pi)
  have hX₁ : 0 < X₁ := by dsimp only [X₁]; positivity
  set f : Fin boxes.length → ℝ → ℂ := fun j x => boxFourierCoeff θ (boxes.get j) x
  have hf_cont : ∀ j : Fin boxes.length, Continuous (f j) := fun j => by
    have hv := hvalid (boxes.get j) (List.get_mem _ _)
    exact continuous_boxFourierCoeff hRH hv.1.1 (by linarith [hv.1.2.1]) hv.2
  have hsum_cont : Continuous (fun x : ℝ => ∑ j : Fin boxes.length, f j x) :=
    continuous_finsetSum _ fun j _ => hf_cont j
  have hperf_eq : ∀ t : ℝ, perfBoxSum θ X₁ (2 * X₁) t boxes =
      ∫ x in Real.log X₁..Real.log (2 * X₁),
        (∑ j : Fin boxes.length, f j x) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) := fun t => by
    have hlist : perfBoxSum θ X₁ (2 * X₁) t boxes = ∑ j : Fin boxes.length,
        boxContourIntegral θ X₁ (2 * X₁) t (boxes.get j) := by
      unfold perfBoxSum
      clear hsum_cont hf_cont f hvalid
      induction boxes with
      | nil => simp
      | cons B rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
        congr 1
    rw [hlist]; simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum (f := fun j x => f j x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))) fun j _ =>
      ((hf_cont j).mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg))).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hv := hvalid (boxes.get j) (List.get_mem _ _)
    exact boxContourIntegral_eq_fourier hRH hX₁ (by linarith) hv.1.1 (by linarith [hv.1.2.1]) hv.2
  have hlog_le : Real.log X₁ ≤ Real.log (2 * X₁) := Real.log_le_log hX₁ (by linarith)
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hsum_cont.continuousOn (s := Set.Icc (Real.log X₁) (Real.log (2 * X₁)))
  have hMf_nn : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf (Real.log X₁) ⟨le_rfl, hlog_le⟩)
  have hpl := l2_fourier_interval_le_ae (a := Real.log X₁) (b := Real.log (2 * X₁))
    (c := T₀) (d := 2 * T₀) (M_f := Mf) hlog_le (by linarith) hMf_nn
    hsum_cont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc hMf)
  set x₀ : ℝ := Real.log X₁ - Real.log 2 / 2
  set h : ℝ := 2 * Real.log 2
  have hh_pos : 0 < h := mul_pos two_pos (Real.log_pos (by norm_num))
  have hlog2x : Real.log (2 * X₁) = Real.log X₁ + Real.log 2 := by
    rw [Real.log_mul (by norm_num) hX₁.ne', add_comm]
  have hfejer_ge1 : ∀ y ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ), (1 : ℝ) ≤ fejerWindow y := fun y hy => by
    by_cases hyh : y ≤ 1 / 2
    · rw [fejerWindow_eq_four_mul (by linarith [hy.1]) hyh]; linarith [hy.1]
    · rw [fejerWindow_eq_four_sub (by linarith) (by linarith [hy.2])]; linarith [hy.2]
  have hsubst : ∫ x in Real.log X₁..Real.log (2 * X₁), ‖∑ j : Fin boxes.length, f j x‖ ^ 2 ≤
      h * ∫ y in (0 : ℝ)..1, fejerWindow y * ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun x => ‖∑ j : Fin boxes.length, f j x‖ ^ 2) hh_pos.ne' x₀ (a := 1 / 4) (b := 3 / 4)
    have hlo_eq : h * (1 / 4 : ℝ) + x₀ = Real.log X₁ := by dsimp only [h, x₀]; ring
    have hhi_eq : h * (3 / 4 : ℝ) + x₀ = Real.log (2 * X₁) := by rw [hlog2x]; dsimp only [h, x₀]; ring
    rw [hlo_eq, hhi_eq] at hcomp
    have h1 : ∫ x in Real.log X₁..Real.log (2 * X₁), ‖∑ j : Fin boxes.length, f j x‖ ^ 2 =
        h * ∫ y in (1 / 4 : ℝ)..(3 / 4 : ℝ), ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2 := by
      have hcomm : ∀ y, h * y + x₀ = x₀ + h * y := fun y => add_comm _ _
      simp_rw [hcomm] at hcomp; rw [smul_eq_mul] at hcomp; rw [hcomp]; field_simp [hh_pos.ne']
    rw [h1]; refine mul_le_mul_of_nonneg_left ?_ hh_pos.le
    have hc_sq : Continuous (fun y : ℝ => ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2) :=
      ((hsum_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).norm).pow 2
    have hc_fw : Continuous (fun y : ℝ => fejerWindow y * ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2) :=
      continuous_fejerWindow.mul hc_sq
    calc ∫ y in (1 / 4 : ℝ)..(3 / 4 : ℝ), ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2
        ≤ ∫ y in (1 / 4 : ℝ)..(3 / 4 : ℝ), fejerWindow y * ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2 :=
          intervalIntegral.integral_mono_on (by norm_num) (hc_sq.intervalIntegrable _ _) (hc_fw.intervalIntegrable _ _)
            fun y hy => le_mul_of_one_le_left (sq_nonneg _) (hfejer_ge1 y hy)
      _ ≤ ∫ y in (0 : ℝ)..1, fejerWindow y * ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2 := by
          rw [← intervalIntegral.integral_add_adjacent_intervals (hc_fw.intervalIntegrable 0 (1 / 4)) (hc_fw.intervalIntegrable (1 / 4) 1),
              ← intervalIntegral.integral_add_adjacent_intervals (hc_fw.intervalIntegrable (1 / 4) (3 / 4)) (hc_fw.intervalIntegrable (3 / 4) 1)]
          have hnn1 : 0 ≤ ∫ y in (0 : ℝ)..(1 / 4 : ℝ), fejerWindow y * ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2 :=
            intervalIntegral.integral_nonneg (by norm_num) fun y _ => mul_nonneg (fejerWindow_nonneg y) (sq_nonneg _)
          have hnn2 : 0 ≤ ∫ y in (3 / 4 : ℝ)..1, fejerWindow y * ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2 :=
            intervalIntegral.integral_nonneg (by norm_num) fun y _ => mul_nonneg (fejerWindow_nonneg y) (sq_nonneg _)
          linarith
  have hexpand : ∫ y in (0 : ℝ)..1, fejerWindow y * ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2 =
      ∑ j : Fin boxes.length, ∑ k : Fin boxes.length, (fejerBoxCross θ c₀ T₀ (boxes.get j) (boxes.get k)).re := by
    have hpt : ∀ y : ℝ, fejerWindow y * ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2 =
        ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
          ((fejerWindow y : ℂ) * f j (x₀ + h * y) * starRingEnd ℂ (f k (x₀ + h * y))).re := fun y => by
      have hsq : ((‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2 : ℝ) : ℂ) =
          ∑ j : Fin boxes.length, ∑ k : Fin boxes.length, f j (x₀ + h * y) * starRingEnd ℂ (f k (x₀ + h * y)) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      have hmul : ((fejerWindow y * ‖∑ j : Fin boxes.length, f j (x₀ + h * y)‖ ^ 2 : ℝ) : ℂ) =
          ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
            (fejerWindow y : ℂ) * f j (x₀ + h * y) * starRingEnd ℂ (f k (x₀ + h * y)) := by
        rw [Complex.ofReal_mul, hsq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      simpa only [Complex.ofReal_re, Complex.re_sum] using congrArg Complex.re hmul
    simp_rw [hpt]
    have hcont_jk : ∀ j k : Fin boxes.length,
        Continuous (fun y : ℝ => (fejerWindow y : ℂ) * f j (x₀ + h * y) * starRingEnd ℂ (f k (x₀ + h * y))) := fun j k =>
      ((Complex.continuous_ofReal.comp continuous_fejerWindow).mul
        ((hf_cont j).comp (continuous_const.add (continuous_const.mul continuous_id)))).mul
        (Complex.continuous_conj.comp ((hf_cont k).comp (continuous_const.add (continuous_const.mul continuous_id))))
    rw [intervalIntegral.integral_finsetSum
      (f := fun j y => ∑ k : Fin boxes.length, ((fejerWindow y : ℂ) * f j (x₀ + h * y) * starRingEnd ℂ (f k (x₀ + h * y))).re)
      fun j _ => (continuous_finsetSum _ fun k _ => Complex.continuous_re.comp (hcont_jk j k)).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_finsetSum
      (f := fun k y => ((fejerWindow y : ℂ) * f j (x₀ + h * y) * starRingEnd ℂ (f k (x₀ + h * y))).re)
      fun k _ => (Complex.continuous_re.comp (hcont_jk j k)).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold fejerBoxCross
    change ∫ y in (0 : ℝ)..1, ((fejerWindow y : ℂ) * f j (x₀ + h * y) * starRingEnd ℂ (f k (x₀ + h * y))).re =
      (∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * f j (x₀ + h * y) * starRingEnd ℂ (f k (x₀ + h * y))).re
    simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm ((hcont_jk j k).intervalIntegrable _ _)
  unfold perfBoxShellEnergy
  change (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖perfBoxSum θ X₁ (2 * X₁) t boxes‖ ^ 2 ≤ _
  simp_rw [hperf_eq]
  calc (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖∫ x in Real.log X₁..Real.log (2 * X₁),
          (∑ j : Fin boxes.length, f j x) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2
      ≤ (1 / T₀) * ((2 * Real.pi) * Real.exp (1 / 2) *
          ∫ x in Real.log X₁..Real.log (2 * X₁), ‖∑ j : Fin boxes.length, f j x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hpl (by positivity)
    _ ≤ (1 / T₀) * ((2 * Real.pi) * Real.exp (1 / 2) *
          (h * ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
            (fejerBoxCross θ c₀ T₀ (boxes.get j) (boxes.get k)).re)) := by
        rw [← hexpand]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsubst (by positivity)) (by positivity)
    _ = (4 * Real.pi * Real.exp (1 / 2) * Real.log 2 / T₀) *
          ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
            (fejerBoxCross θ c₀ T₀ (boxes.get j) (boxes.get k)).re := by
        dsimp only [h]; ring

/-- **Box-Pair Quadratic Fejér Decay Bound (`norm_fejerBoxCross_le`):**
For any two shell-admissible boxes `B₁, B₂`, `c₀ ≥ 2`, `T₀ ≥ 32`, `X₁ = c₀ T₀ / (2π)`:
`‖fejerBoxCross θ c₀ T₀ B₁ B₂‖ ≤ (640 * e¹⁶ / π²) * ((X₁^{B₁.α} + 1) * (X₁^{B₂.α} + 1) * boxAmp B₁ * boxAmp B₂) / (1 + (boxGap B₁ B₂)²)`. -/
theorem norm_fejerBoxCross_le (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {c₀ T₀ : ℝ}
    (hc₀ : 2 ≤ c₀) (hT₀ : 32 ≤ T₀) {B₁ B₂ : ExcisedBox}
    (hB₁ : ValidShellBox T₀ B₁) (hθ₁ : ContinuousOn θ (Set.Icc B₁.u_lo B₁.u_hi))
    (hB₂ : ValidShellBox T₀ B₂) (hθ₂ : ContinuousOn θ (Set.Icc B₂.u_lo B₂.u_hi)) :
    let X₁ := c₀ * T₀ / (2 * Real.pi)
    ‖fejerBoxCross θ c₀ T₀ B₁ B₂‖ ≤
      (640 * Real.exp 16 / Real.pi ^ 2) *
        (((X₁ ^ B₁.α + 1) * (X₁ ^ B₂.α + 1) * (boxAmp B₁ * boxAmp B₂)) / (1 + (boxGap B₁ B₂) ^ 2)) := by
  intro X₁
  have hX₁_ge1 : 1 ≤ X₁ := by
    dsimp only [X₁]; rw [one_le_div (by positivity)]; nlinarith [Real.pi_lt_four]
  set x₀ : ℝ := Real.log X₁ - Real.log 2 / 2
  set h : ℝ := 2 * Real.log 2
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hSc : ∀ c ∈ ({c₀} : Set ℝ), 2 ≤ c ∧ c * T₀ / (2 * Real.pi) ≤ X₁ := fun c hc => by
    rw [Set.mem_singleton_iff] at hc; subst hc; exact ⟨hc₀, le_rfl⟩
  have hpiece_bd : ∀ i j : Fin 6,
      ‖∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * boxWallPiece θ B₁ i (x₀ + h * y) *
        starRingEnd ℂ (boxWallPiece θ B₂ j (x₀ + h * y))‖ ≤
        (40 / (1 + (boxGap B₁ B₂) ^ 2)) * boxWallAmp X₁ B₁ i * boxWallAmp X₁ B₂ j := by
    intro i j
    obtain ⟨a₁, b₁, g₁, β₁, u₁, M₁, hab₁, hg₁, hβ₁, hu₁, hM₁, hdom₁, hbd₁, hamp₁, hp₁⟩ :=
      boxWallSpec_bounds hRH hT₀ hX₁_ge1 hSc hB₁ hθ₁ i
    obtain ⟨a₂, b₂, g₂, β₂, u₂, M₂, hab₂, hg₂, hβ₂, hu₂, hM₂, hdom₂, hbd₂, hamp₂, hp₂⟩ :=
      boxWallSpec_bounds hRH hT₀ hX₁_ge1 hSc hB₂ hθ₂ j
    have hbd := norm_fejer_bilinear_wall_le (x₀ := x₀) (gap := boxGap B₁ B₂)
      hab₁ hab₂ hg₁ hg₂ hβ₁ hu₁ hβ₂ hu₂ hM₁ hM₂
      (fun s hs t ht => by
        have htri : |β₁ s + β₂ t| ≤ 1 / 4 := (abs_add_le _ _).trans (by linarith [(hdom₁ s hs).1, (hdom₂ t ht).1])
        nlinarith [hlog2_lt, abs_nonneg (β₁ s + β₂ t)])
      (fun s hs t ht => boxGap_le_abs_sub (hdom₁ s hs).2 (hdom₂ t ht).2)
      (boxGap_nonneg B₁ B₂)
      (fun s hs => hbd₁ c₀ rfl s hs) (fun t ht => hbd₂ c₀ rfl t ht)
    rw [hamp₁, hamp₂] at hbd
    simpa only [← hp₁, ← hp₂] using hbd
  unfold fejerBoxCross
  change ‖∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * boxFourierCoeff θ B₁ (x₀ + h * y) *
    starRingEnd ℂ (boxFourierCoeff θ B₂ (x₀ + h * y))‖ ≤ _
  have hpi_factor : ∀ y : ℝ, (fejerWindow y : ℂ) * boxFourierCoeff θ B₁ (x₀ + h * y) *
      starRingEnd ℂ (boxFourierCoeff θ B₂ (x₀ + h * y)) =
      ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
        ∑ i : Fin 6, ∑ j : Fin 6,
          (fejerWindow y : ℂ) * boxWallPiece θ B₁ i (x₀ + h * y) * starRingEnd ℂ (boxWallPiece θ B₂ j (x₀ + h * y)) := fun y => by
    rw [boxFourierCoeff_eq_sum_pieces, boxFourierCoeff_eq_sum_pieces, map_mul, map_sum]
    have hconj_pi : starRingEnd ℂ (1 / (2 * Real.pi : ℂ)) = 1 / (2 * Real.pi : ℂ) := by
      simp [map_mul, map_ofNat]
    rw [hconj_pi]
    have h1 : (1 / (2 * Real.pi : ℂ)) * (1 / (2 * Real.pi : ℂ)) = ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) := by
      push_cast; field_simp [Real.pi_pos.ne']; ring
    have hmul : (fejerWindow y : ℂ) * ((1 / (2 * Real.pi : ℂ)) * ∑ i : Fin 6, boxWallPiece θ B₁ i (x₀ + h * y)) *
        ((1 / (2 * Real.pi : ℂ)) * ∑ j : Fin 6, starRingEnd ℂ (boxWallPiece θ B₂ j (x₀ + h * y))) =
        ((1 / (2 * Real.pi : ℂ)) * (1 / (2 * Real.pi : ℂ))) *
          ((fejerWindow y : ℂ) * ((∑ i : Fin 6, boxWallPiece θ B₁ i (x₀ + h * y)) *
            ∑ j : Fin 6, starRingEnd ℂ (boxWallPiece θ B₂ j (x₀ + h * y)))) := by ring
    rw [hmul, h1]; congr 1
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hpi_factor]
  rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hc_ij : ∀ i j : Fin 6, Continuous (fun y : ℝ =>
      (fejerWindow y : ℂ) * boxWallPiece θ B₁ i (x₀ + h * y) * starRingEnd ℂ (boxWallPiece θ B₂ j (x₀ + h * y))) := fun i j =>
    ((Complex.continuous_ofReal.comp continuous_fejerWindow).mul
      ((continuous_boxWallPiece hRH hB₁.1 (by linarith [hB₁.2.1]) hθ₁ i).comp (continuous_const.add (continuous_const.mul continuous_id)))).mul
      (Complex.continuous_conj.comp
        ((continuous_boxWallPiece hRH hB₂.1 (by linarith [hB₂.2.1]) hθ₂ j).comp (continuous_const.add (continuous_const.mul continuous_id))))
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_finsetSum _ fun j _ => hc_ij i j).intervalIntegrable _ _]
  calc (1 / (4 * Real.pi ^ 2)) * ‖∑ i : Fin 6, ∫ y in (0 : ℝ)..1, ∑ j : Fin 6,
          (fejerWindow y : ℂ) * boxWallPiece θ B₁ i (x₀ + h * y) * starRingEnd ℂ (boxWallPiece θ B₂ j (x₀ + h * y))‖
      ≤ (1 / (4 * Real.pi ^ 2)) * ∑ i : Fin 6, ∑ j : Fin 6,
          (40 / (1 + (boxGap B₁ B₂) ^ 2)) * boxWallAmp X₁ B₁ i * boxWallAmp X₁ B₂ j := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
        rw [intervalIntegral.integral_finsetSum fun j _ => (hc_ij i j).intervalIntegrable _ _]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpiece_bd i j)
    _ = (1 / (4 * Real.pi ^ 2)) * ((40 / (1 + (boxGap B₁ B₂) ^ 2)) *
          (∑ i : Fin 6, boxWallAmp X₁ B₁ i) * (∑ j : Fin 6, boxWallAmp X₁ B₂ j)) := by
        congr 1; simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (640 * Real.exp 16 / Real.pi ^ 2) *
          (((X₁ ^ B₁.α + 1) * (X₁ ^ B₂.α + 1) * (boxAmp B₁ * boxAmp B₂)) / (1 + (boxGap B₁ B₂) ^ 2)) := by
        rw [boxWallAmp_sum, boxWallAmp_sum]
        have he16 : Real.exp 8 * Real.exp 8 = Real.exp 16 := by rw [← Real.exp_add]; norm_num
        calc (1 / (4 * Real.pi ^ 2)) * ((40 / (1 + (boxGap B₁ B₂) ^ 2)) *
              (8 * Real.exp 8 * (X₁ ^ B₁.α + 1) * boxAmp B₁) *
              (8 * Real.exp 8 * (X₁ ^ B₂.α + 1) * boxAmp B₂))
            = (640 * (Real.exp 8 * Real.exp 8) / Real.pi ^ 2) *
              (((X₁ ^ B₁.α + 1) * (X₁ ^ B₂.α + 1) * (boxAmp B₁ * boxAmp B₂)) / (1 + (boxGap B₁ B₂) ^ 2)) := by ring
          _ = _ := by rw [he16]

/-- **Fixed-`ω` Quadratic-Decay Perforated-Box Shell Energy Theorem:**
For any shell-admissible list `boxes`, `c₀ ≥ 2`, `T₀ ≥ 32`, `X₁ = c₀ T₀ / (2π)`:
`perfBoxShellEnergy θ c₀ T₀ boxes ≤ (2560 e^{33/2} log 2 / (π T₀)) * ∑_{j, k} ((X₁^{B_j.α} + 1)(X₁^{B_k.α} + 1) boxAmp B_j boxAmp B_k) / (1 + (boxGap B_j B_k)²)`. -/
theorem perfBoxShellEnergy_fixed_omega_quad_bound (hRH : RiemannHypothesis)
    {θ : ℝ → ℝ} {c₀ T₀ : ℝ} (hc₀ : 2 ≤ c₀) (hT₀ : 32 ≤ T₀) {boxes : List ExcisedBox}
    (hvalid : ∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi)) :
    let X₁ := c₀ * T₀ / (2 * Real.pi)
    perfBoxShellEnergy θ c₀ T₀ boxes ≤
      (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / (Real.pi * T₀)) *
        ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
          ((X₁ ^ (boxes.get j).α + 1) * (X₁ ^ (boxes.get k).α + 1) *
            (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
            (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) := by
  intro X₁
  have h1 := perfBoxShellEnergy_le_fejerBoxCross_sum hRH hc₀ hT₀ hvalid
  have h2 : ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
        (fejerBoxCross θ c₀ T₀ (boxes.get j) (boxes.get k)).re ≤
      (640 * Real.exp 16 / Real.pi ^ 2) *
        ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
          ((X₁ ^ (boxes.get j).α + 1) * (X₁ ^ (boxes.get k).α + 1) *
            (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
            (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
    have hj := hvalid (boxes.get j) (List.get_mem _ _)
    have hk := hvalid (boxes.get k) (List.get_mem _ _)
    exact (Complex.re_le_norm _).trans (norm_fejerBoxCross_le hRH hc₀ hT₀ hj.1 hj.2 hk.1 hk.2)
  have he33 : Real.exp (1 / 2 : ℝ) * Real.exp 16 = Real.exp (33 / 2 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set S : ℝ := ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
    ((X₁ ^ (boxes.get j).α + 1) * (X₁ ^ (boxes.get k).α + 1) *
      (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
      (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)
  calc perfBoxShellEnergy θ c₀ T₀ boxes
      ≤ (4 * Real.pi * Real.exp (1 / 2) * Real.log 2 / T₀) * ((640 * Real.exp 16 / Real.pi ^ 2) * S) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (2560 * (Real.exp (1 / 2) * Real.exp 16) * Real.log 2 / (Real.pi * T₀)) * S := by
        field_simp [Real.pi_pos.ne', (by linarith : T₀ ≠ 0)]; ring
    _ = (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / (Real.pi * T₀)) * S := by rw [he33]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `perfBoxShellEnergy_fixed_omega_quad_bound` instantiates cleanly on the empty
excised-box list at `c₀ = 2, T₀ = 32` under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    perfBoxShellEnergy (fun _ => 0) 2 32 [] ≤ 0 := by
  have h := perfBoxShellEnergy_fixed_omega_quad_bound hRH (θ := fun _ => 0) (c₀ := 2) (T₀ := 32)
    le_rfl le_rfl (boxes := []) (fun _ hB => by simp at hB)
  simpa using h

end ZeroHardGapAH.PerfBoxBridges
