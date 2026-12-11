/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.PerfBoxFourierFixed

/-!
# Paper B2-2A (`this-series`) — `ω`-Averaged Cubic-Decay Perforated-Box Kernel

Pure-Mathlib (`Bucket B = 0`) `ω`-averaged cubic-decay Fejér cross-term bound (`norm_fejerBoxCrossOmegaAvg_le`),
continuity (`continuous_perfBoxShellEnergy_omega`), master kernel bound (`perfBoxShellEnergyOmegaAvg_kernel_bound`),
and mean-value pigeonhole witness (`exists_omega_perfBoxShellEnergy_le_avg`) over `ω ∈ [ω_m / 2, ω_m]`.
-/

set_option autoImplicit false

open scoped BigOperators Topology ComplexConjugate
open Real Complex MeasureTheory Set Filter Finset Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1 ZeroHardGapAH.PureAHBase MultiscaleBulk.Bulk HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

set_option maxHeartbeats 600000 in
private lemma norm_fejer_omega_bilinear_wall_le
    {a₁ b₁ a₂ b₂ ω_m x_base gap : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (hω : 0 < ω_m)
    {g₁ g₂ : ℝ → ℂ} {β₁ u₁ β₂ u₂ M₁ M₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc a₁ b₁)) (hg₂ : ContinuousOn g₂ (Set.Icc a₂ b₂))
    (hβ₁ : Continuous β₁) (hu₁ : Continuous u₁) (hβ₂ : Continuous β₂) (hu₂ : Continuous u₂)
    (hM₁ : ContinuousOn M₁ (Set.Icc a₁ b₁)) (hM₂ : ContinuousOn M₂ (Set.Icc a₂ b₂))
    (hβ_bd : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, |β₁ s + β₂ t| * (2 * Real.log 2) ≤ 1)
    (hgap : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, gap ≤ |u₁ s - u₂ t|)
    (hgap_nn : 0 ≤ gap)
    (hbd₁ : ∀ ω ∈ ({ω_m / 2, ω_m} : Set ℝ), ∀ s ∈ Set.Icc a₁ b₁, ‖g₁ s‖ * Real.exp (β₁ s * (ω + x_base)) ≤ M₁ s)
    (hbd₂ : ∀ ω ∈ ({ω_m / 2, ω_m} : Set ℝ), ∀ t ∈ Set.Icc a₂ b₂, ‖g₂ t‖ * Real.exp (β₂ t * (ω + x_base)) ≤ M₂ t) :
    let h := 2 * Real.log 2
    let F₁ : ℝ → ℂ := fun x => ∫ s in a₁..b₁, g₁ s * Complex.exp (((β₁ s : ℂ) + (u₁ s : ℂ) * Complex.I) * (x : ℂ))
    let F₂ : ℝ → ℂ := fun x => ∫ t in a₂..b₂, g₂ t * Complex.exp (((β₂ t : ℂ) + (u₂ t : ℂ) * Complex.I) * (x : ℂ))
    ‖((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m,
        ∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * F₁ (ω + x_base + h * y) *
          starRingEnd ℂ (F₂ (ω + x_base + h * y))‖ ≤
      (320 / ((1 + gap ^ 2) * (1 + ω_m * gap))) * (∫ s in a₁..b₁, M₁ s) * (∫ t in a₂..b₂, M₂ t) := by
  intro h F₁ F₂
  have hh_pos : 0 < h := by dsimp only [h]; exact mul_pos two_pos (Real.log_pos (by norm_num))
  let W : ℝ → ℝ → ℂ := fun s t => (((β₁ s + β₂ t : ℝ) : ℂ) + ((u₁ s - u₂ t : ℝ) : ℂ) * Complex.I)
  let G : ℝ → ℝ → ℝ → ℂ := fun ω s t =>
    g₁ s * starRingEnd ℂ (g₂ t) * Complex.exp (W s t * ((ω + x_base : ℝ) : ℂ)) *
      (∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * Complex.exp ((W s t * (h : ℂ)) * (y : ℂ)))
  have hG_on : ∀ {α : Type} [TopologicalSpace α] (S : Set α) (πω πs πt : α → ℝ),
      Continuous πω → Continuous πs → Continuous πt →
      (∀ x ∈ S, πs x ∈ Set.Icc a₁ b₁) → (∀ x ∈ S, πt x ∈ Set.Icc a₂ b₂) →
      ContinuousOn (fun x => G (πω x) (πs x) (πt x)) S := fun S πω πs πt hπω hπs hπt hSs hSt => by
    have h1 : ContinuousOn (fun x => g₁ (πs x)) S := fun x hx =>
      (hg₁ (πs x) (hSs x hx)).comp hπs.continuousWithinAt fun y hy => hSs y hy
    have h2 : ContinuousOn (fun x => starRingEnd ℂ (g₂ (πt x))) S := fun x hx =>
      Complex.continuous_conj.continuousAt.comp_continuousWithinAt
        ((hg₂ (πt x) (hSt x hx)).comp hπt.continuousWithinAt fun y hy => hSt y hy)
    have hW_c : Continuous (fun x => W (πs x) (πt x)) := by
      dsimp only [W]
      exact (Complex.continuous_ofReal.comp ((hβ₁.comp hπs).add (hβ₂.comp hπt))).add
        ((Complex.continuous_ofReal.comp ((hu₁.comp hπs).sub (hu₂.comp hπt))).mul continuous_const)
    have he1 : Continuous (fun x => Complex.exp (W (πs x) (πt x) * ((πω x + x_base : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (hW_c.mul (Complex.continuous_ofReal.comp (hπω.add continuous_const)))
    have hfj_c : Continuous (fun x => ∫ y in (0 : ℝ)..1,
        (fejerWindow y : ℂ) * Complex.exp ((W (πs x) (πt x) * (h : ℂ)) * (y : ℂ))) := by
      have hKfj : Continuous (fun q : _ × ℝ =>
          (fejerWindow q.2 : ℂ) * Complex.exp ((W (πs q.1) (πt q.1) * (h : ℂ)) * (q.2 : ℂ))) :=
        (Complex.continuous_ofReal.comp (continuous_fejerWindow.comp continuous_snd)).mul
          (Complex.continuous_exp.comp (((hW_c.comp continuous_fst).mul continuous_const).mul
            (Complex.continuous_ofReal.comp continuous_snd)))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hKfj 0 1
    exact ((h1.mul h2).mul he1.continuousOn).mul hfj_c.continuousOn
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
      (Set.Icc (ω_m / 2) ω_m ×ˢ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) :=
    hG_on (Set.Icc (ω_m / 2) ω_m ×ˢ (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂))
      (fun p : ℝ × ℝ × ℝ => p.1) (fun p : ℝ × ℝ × ℝ => p.2.1) (fun p : ℝ × ℝ × ℝ => p.2.2)
      continuous_fst (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
      (fun _ hp => hp.2.1) (fun _ hp => hp.2.2)
  have hω_eq : ∀ ω ∈ Set.Icc (ω_m / 2) ω_m,
      ∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * F₁ (ω + x_base + h * y) *
          starRingEnd ℂ (F₂ (ω + x_base + h * y)) =
        ∫ s in a₁..b₁, ∫ t in a₂..b₂, G ω s t := by
    intro ω _
    let K : ℝ → ℝ → ℝ → ℂ := fun y s t =>
      (fejerWindow y : ℂ) * g₁ s * starRingEnd ℂ (g₂ t) *
        Complex.exp (W s t * ((ω + x_base + h * y : ℝ) : ℂ))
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
      have he : Continuous (fun x => Complex.exp (W (πs x) (πt x) * ((ω + x_base + h * πy x : ℝ) : ℂ))) := by
        dsimp only [W]
        exact Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp ((hβ₁.comp hπs).add (hβ₂.comp hπt))).add
            ((Complex.continuous_ofReal.comp ((hu₁.comp hπs).sub (hu₂.comp hπt))).mul continuous_const)).mul
            (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul hπy))))
      exact ((hfw.continuousOn.mul h1).mul h2).mul he.continuousOn
    have hprod : ∀ y : ℝ, (fejerWindow y : ℂ) * F₁ (ω + x_base + h * y) *
        starRingEnd ℂ (F₂ (ω + x_base + h * y)) = ∫ s in a₁..b₁, ∫ t in a₂..b₂, K y s t := fun y => by
      dsimp only [F₁, F₂]
      have hconj : starRingEnd ℂ (∫ t in a₂..b₂, g₂ t * Complex.exp (((β₂ t : ℂ) + (u₂ t : ℂ) * Complex.I) * ((ω + x_base + h * y : ℝ) : ℂ))) =
          ∫ t in a₂..b₂, starRingEnd ℂ (g₂ t * Complex.exp (((β₂ t : ℂ) + (u₂ t : ℂ) * Complex.I) * ((ω + x_base + h * y : ℝ) : ℂ))) :=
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
      have hce : (starRingEnd ℂ) (((β₂ t : ℂ) + (u₂ t : ℂ) * Complex.I) * ((ω + x_base + h * y : ℝ) : ℂ)) =
          ((β₂ t : ℂ) - (u₂ t : ℂ) * Complex.I) * ((ω + x_base + h * y : ℝ) : ℂ) := by
        simp [map_mul, map_add, Complex.conj_I, sub_eq_add_neg]
      rw [hce]
      have hreord : (fejerWindow y : ℂ) * (g₁ s * Complex.exp (((β₁ s : ℂ) + (u₁ s : ℂ) * Complex.I) * ((ω + x_base + h * y : ℝ) : ℂ))) *
          (starRingEnd ℂ (g₂ t) * Complex.exp (((β₂ t : ℂ) - (u₂ t : ℂ) * Complex.I) * ((ω + x_base + h * y : ℝ) : ℂ))) =
          (fejerWindow y : ℂ) * g₁ s * starRingEnd ℂ (g₂ t) *
          (Complex.exp (((β₁ s : ℂ) + (u₁ s : ℂ) * Complex.I) * ((ω + x_base + h * y : ℝ) : ℂ)) *
            Complex.exp (((β₂ t : ℂ) - (u₂ t : ℂ) * Complex.I) * ((ω + x_base + h * y : ℝ) : ℂ))) := by ring
      rw [hreord, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hprod]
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
    have hsw1 : ∫ y in (0 : ℝ)..1, ∫ s in a₁..b₁, ∫ t in a₂..b₂, K y s t = ∫ s in a₁..b₁, ∫ y in (0 : ℝ)..1, ∫ t in a₂..b₂, K y s t := by
      have hint_ys : Integrable (fun p : ℝ × ℝ => ∫ t in a₂..b₂, K p.1 p.2 t) ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a₁ b₁))) := by
        simpa [intervalIntegral.integral_of_le hab₂] using hint_all.integral_prod_left
      rw [intervalIntegral.integral_of_le zero_le_one]; simp_rw [intervalIntegral.integral_of_le hab₁, intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.integral_integral_swap hint_ys
    rw [hsw1]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hab₁] at hs
    have hcont_yt : ContinuousOn (fun p : ℝ × ℝ => K p.1 s p.2) (Set.Icc 0 1 ×ˢ Set.Icc a₂ b₂) :=
      hK_on (Set.Icc 0 1 ×ˢ Set.Icc a₂ b₂) (fun p : ℝ × ℝ => p.1) (fun _ => s) (fun p : ℝ × ℝ => p.2)
        continuous_fst continuous_const continuous_snd (fun _ _ => hs) (fun _ hp => hp.2)
    have hint_yt : Integrable (fun p : ℝ × ℝ => K p.1 s p.2)
        ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc a₂ b₂))) := by
      rw [Measure.prod_restrict]
      exact (hcont_yt.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le hab₂]
    rw [MeasureTheory.integral_integral_swap hint_yt]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [G]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    have hexp : Complex.exp (W s t * ((ω + x_base + h * y : ℝ) : ℂ)) =
        Complex.exp (W s t * ((ω + x_base : ℝ) : ℂ)) * Complex.exp ((W s t * (h : ℂ)) * (y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only [K]; rw [hexp]; ring
  have hcongr_ω : ∫ ω in (ω_m / 2)..ω_m, ∫ y in (0 : ℝ)..1,
        (fejerWindow y : ℂ) * F₁ (ω + x_base + h * y) * starRingEnd ℂ (F₂ (ω + x_base + h * y)) =
      ∫ ω in (ω_m / 2)..ω_m, ∫ s in a₁..b₁, ∫ t in a₂..b₂, G ω s t :=
    intervalIntegral.integral_congr fun ω hωm => hω_eq ω (by rwa [Set.uIcc_of_le (by linarith)] at hωm)
  rw [hcongr_ω]
  have hint_G : Integrable (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
      (((volume.restrict (Set.Ioc (ω_m / 2) ω_m)).prod (volume.restrict (Set.Ioc a₁ b₁))).prod (volume.restrict (Set.Ioc a₂ b₂))) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    have hcont_re : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)
        ((Set.Icc (ω_m / 2) ω_m ×ˢ Set.Icc a₁ b₁) ×ˢ Set.Icc a₂ b₂) :=
      hG_on ((Set.Icc (ω_m / 2) ω_m ×ˢ Set.Icc a₁ b₁) ×ˢ Set.Icc a₂ b₂)
        (fun p : (ℝ × ℝ) × ℝ => p.1.1) (fun p : (ℝ × ℝ) × ℝ => p.1.2) (fun p : (ℝ × ℝ) × ℝ => p.2)
        (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd
        (fun _ hp => hp.1.2) (fun _ hp => hp.2)
    exact (hcont_re.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)).mono_set
      (Set.prod_mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self) Set.Ioc_subset_Icc_self)
  have hsw_ω1 : ∫ ω in (ω_m / 2)..ω_m, ∫ s in a₁..b₁, ∫ t in a₂..b₂, G ω s t =
      ∫ s in a₁..b₁, ∫ ω in (ω_m / 2)..ω_m, ∫ t in a₂..b₂, G ω s t := by
    have hint_ωs : Integrable (fun p : ℝ × ℝ => ∫ t in a₂..b₂, G p.1 p.2 t)
        ((volume.restrict (Set.Ioc (ω_m / 2) ω_m)).prod (volume.restrict (Set.Ioc a₁ b₁))) := by
      simpa [intervalIntegral.integral_of_le hab₂] using hint_G.integral_prod_left
    rw [intervalIntegral.integral_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le hab₁, intervalIntegral.integral_of_le (by linarith : ω_m / 2 ≤ ω_m)]
    exact MeasureTheory.integral_integral_swap hint_ωs
  rw [hsw_ω1, ← intervalIntegral.integral_const_mul]
  have hinner_ω : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂,
      ‖((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m, G ω s t‖ ≤
        (320 / ((1 + gap ^ 2) * (1 + ω_m * gap))) * M₁ s * M₂ t := by
    intro s hs t ht
    have hfac : ∀ ω : ℝ, G ω s t =
        (g₁ s * starRingEnd ℂ (g₂ t) * Complex.exp (W s t * (x_base : ℂ)) *
          (∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * Complex.exp ((W s t * (h : ℂ)) * (y : ℂ)))) *
          Complex.exp (W s t * (ω : ℂ)) := fun ω => by
      dsimp only [G]
      rw [show W s t * ((ω + x_base : ℝ) : ℂ) = W s t * (x_base : ℂ) + W s t * (ω : ℂ) by push_cast; ring,
        Complex.exp_add]; ring
    simp_rw [hfac, intervalIntegral.integral_const_mul]
    rw [show ((2 / ω_m : ℝ) : ℂ) * (_ * _) =
        (g₁ s * starRingEnd ℂ (g₂ t) * Complex.exp (W s t * (x_base : ℂ)) *
          (∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * Complex.exp ((W s t * (h : ℂ)) * (y : ℂ)))) *
        (((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m, Complex.exp (W s t * (ω : ℂ))) by ring,
      norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj]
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
    have hω_bd := norm_omega_avg_cexp_le hω (W s t)
    have hW_re : (W s t).re = β₁ s + β₂ t := by dsimp only [W]; simp
    have hW_im : (W s t).im = u₁ s - u₂ t := by dsimp only [W]; simp
    rw [hW_re, hW_im] at hω_bd
    have hω_gap : 8 * max (Real.exp ((β₁ s + β₂ t) * (ω_m / 2))) (Real.exp ((β₁ s + β₂ t) * ω_m)) /
        (1 + ω_m * |u₁ s - u₂ t|) ≤
        8 * max (Real.exp ((β₁ s + β₂ t) * (ω_m / 2))) (Real.exp ((β₁ s + β₂ t) * ω_m)) /
        (1 + ω_m * gap) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hgap s hs t ht, hω])
    have hM_prod : ‖g₁ s‖ * ‖g₂ t‖ * ‖Complex.exp (W s t * (x_base : ℂ))‖ *
        max (Real.exp ((β₁ s + β₂ t) * (ω_m / 2))) (Real.exp ((β₁ s + β₂ t) * ω_m)) ≤ M₁ s * M₂ t := by
      rw [Complex.norm_exp, show (W s t * (x_base : ℂ)).re = (β₁ s + β₂ t) * x_base by dsimp only [W]; simp]
      have hmax_le : ∀ ω ∈ ({ω_m / 2, ω_m} : Set ℝ),
          ‖g₁ s‖ * ‖g₂ t‖ * Real.exp ((β₁ s + β₂ t) * x_base) * Real.exp ((β₁ s + β₂ t) * ω) ≤ M₁ s * M₂ t := by
        intro ω hωm
        have hrew : ‖g₁ s‖ * ‖g₂ t‖ * Real.exp ((β₁ s + β₂ t) * x_base) * Real.exp ((β₁ s + β₂ t) * ω) =
            (‖g₁ s‖ * Real.exp (β₁ s * (ω + x_base))) * (‖g₂ t‖ * Real.exp (β₂ t * (ω + x_base))) := by
          rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add,
            show (β₁ s + β₂ t) * x_base + (β₁ s + β₂ t) * ω = β₁ s * (ω + x_base) + β₂ t * (ω + x_base) by ring,
            Real.exp_add]; ring
        rw [hrew]
        exact mul_le_mul (hbd₁ ω hωm s hs) (hbd₂ ω hωm t ht) (by positivity)
          (le_trans (by positivity) (hbd₁ ω hωm s hs))
      rw [mul_max_of_nonneg _ _ (by positivity)]
      exact max_le (hmax_le (ω_m / 2) (Or.inl rfl)) (hmax_le ω_m (Or.inr rfl))
    calc _ ≤ ‖g₁ s‖ * ‖g₂ t‖ * ‖Complex.exp (W s t * (x_base : ℂ))‖ *
            (40 / (1 + gap ^ 2)) *
            (8 * max (Real.exp ((β₁ s + β₂ t) * (ω_m / 2))) (Real.exp ((β₁ s + β₂ t) * ω_m)) / (1 + ω_m * gap)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hfj.trans hfj_gap) (by positivity))
            (hω_bd.trans hω_gap) (norm_nonneg _) (by positivity)
      _ = (320 / ((1 + gap ^ 2) * (1 + ω_m * gap))) *
            (‖g₁ s‖ * ‖g₂ t‖ * ‖Complex.exp (W s t * (x_base : ℂ))‖ *
              max (Real.exp ((β₁ s + β₂ t) * (ω_m / 2))) (Real.exp ((β₁ s + β₂ t) * ω_m))) := by
          field_simp [(by positivity : (0 : ℝ) < 1 + gap ^ 2).ne', (by positivity : (0 : ℝ) < 1 + ω_m * gap).ne']; ring
      _ ≤ (320 / ((1 + gap ^ 2) * (1 + ω_m * gap))) * (M₁ s * M₂ t) :=
          mul_le_mul_of_nonneg_left hM_prod (by positivity)
      _ = (320 / ((1 + gap ^ 2) * (1 + ω_m * gap))) * M₁ s * M₂ t := by ring
  calc ‖∫ s in a₁..b₁, ((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m, ∫ t in a₂..b₂, G ω s t‖
      ≤ ∫ s in a₁..b₁, ‖((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m, ∫ t in a₂..b₂, G ω s t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab₁
    _ ≤ ∫ s in a₁..b₁, (320 / ((1 + gap ^ 2) * (1 + ω_m * gap))) * M₁ s * (∫ t in a₂..b₂, M₂ t) := by
        have hint_lhs : IntervalIntegrable (fun s => ‖((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m, ∫ t in a₂..b₂, G ω s t‖) volume a₁ b₁ := by
          have hint_sωt : Integrable (fun p : ℝ × (ℝ × ℝ) => G p.2.1 p.1 p.2.2)
              ((volume.restrict (Set.Ioc a₁ b₁)).prod ((volume.restrict (Set.Ioc (ω_m / 2) ω_m)).prod (volume.restrict (Set.Ioc a₂ b₂)))) := by
            rw [Measure.prod_restrict, Measure.prod_restrict]
            have hcont_sωt : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => G p.2.1 p.1 p.2.2)
                (Set.Icc a₁ b₁ ×ˢ (Set.Icc (ω_m / 2) ω_m ×ˢ Set.Icc a₂ b₂)) :=
              hG_on (Set.Icc a₁ b₁ ×ˢ (Set.Icc (ω_m / 2) ω_m ×ˢ Set.Icc a₂ b₂))
                (fun p : ℝ × (ℝ × ℝ) => p.2.1) (fun p : ℝ × (ℝ × ℝ) => p.1) (fun p : ℝ × (ℝ × ℝ) => p.2.2)
                (continuous_fst.comp continuous_snd) continuous_fst (continuous_snd.comp continuous_snd)
                (fun _ hp => hp.1) (fun _ hp => hp.2.2)
            exact (hcont_sωt.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
              (Set.prod_mono Set.Ioc_subset_Icc_self (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
          have h2 : IntegrableOn (fun s => ∫ ω in (ω_m / 2)..ω_m, ∫ t in a₂..b₂, G ω s t) (Set.Ioc a₁ b₁) volume := by
            refine IntegrableOn.congr_fun hint_sωt.integral_prod_left (fun s hs => ?_) measurableSet_Ioc
            rw [intervalIntegral.integral_of_le (by linarith)]
            simp_rw [intervalIntegral.integral_of_le hab₂]
            have hcont_ωt : ContinuousOn (fun p : ℝ × ℝ => G p.1 s p.2) (Set.Icc (ω_m / 2) ω_m ×ˢ Set.Icc a₂ b₂) :=
              hG_on (Set.Icc (ω_m / 2) ω_m ×ˢ Set.Icc a₂ b₂) (fun p : ℝ × ℝ => p.1) (fun _ => s) (fun p : ℝ × ℝ => p.2)
                continuous_fst continuous_const continuous_snd (fun _ _ => Set.Ioc_subset_Icc_self hs) (fun _ hp => hp.2)
            have hint_ωt : Integrable (fun p : ℝ × ℝ => G p.1 s p.2)
                ((volume.restrict (Set.Ioc (ω_m / 2) ω_m)).prod (volume.restrict (Set.Ioc a₂ b₂))) := by
              rw [Measure.prod_restrict]
              exact (hcont_ωt.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
                (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
            exact MeasureTheory.integral_prod _ hint_ωt
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab₁).mpr (h2.const_mul _).norm
        refine intervalIntegral.integral_mono_on hab₁ hint_lhs
          (((hM₁.intervalIntegrable_of_Icc hab₁).const_mul _).mul_const _) fun s hs => ?_
        have hcont_ωt : ContinuousOn (fun p : ℝ × ℝ => G p.1 s p.2) (Set.Icc (ω_m / 2) ω_m ×ˢ Set.Icc a₂ b₂) :=
          hG_on (Set.Icc (ω_m / 2) ω_m ×ˢ Set.Icc a₂ b₂) (fun p : ℝ × ℝ => p.1) (fun _ => s) (fun p : ℝ × ℝ => p.2)
            continuous_fst continuous_const continuous_snd (fun _ _ => hs) (fun _ hp => hp.2)
        have hint_ωt : Integrable (fun p : ℝ × ℝ => G p.1 s p.2)
            ((volume.restrict (Set.Ioc (ω_m / 2) ω_m)).prod (volume.restrict (Set.Ioc a₂ b₂))) := by
          rw [Measure.prod_restrict]
          exact (hcont_ωt.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        have hsw : ∫ ω in (ω_m / 2)..ω_m, ∫ t in a₂..b₂, G ω s t = ∫ t in a₂..b₂, ∫ ω in (ω_m / 2)..ω_m, G ω s t := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          simp_rw [intervalIntegral.integral_of_le hab₂, intervalIntegral.integral_of_le (by linarith : ω_m / 2 ≤ ω_m)]
          exact MeasureTheory.integral_integral_swap hint_ωt
        rw [hsw, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.norm_integral_le_integral_norm hab₂).trans ?_
        have hcont_t : ContinuousOn (fun t => ((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m, G ω s t) (Set.Icc a₂ b₂) := by
          obtain ⟨MG, hMG⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hG_cont
          simp_rw [intervalIntegral.integral_of_le (by linarith : ω_m / 2 ≤ ω_m)]
          exact continuousOn_const.mul (MeasureTheory.continuousOn_of_dominated (bound := fun _ => MG)
            (fun t ht => ((hG_on (Set.Icc (ω_m / 2) ω_m) id (fun _ => s) (fun _ => t) continuous_id continuous_const continuous_const
              (fun _ _ => hs) (fun _ _ => ht)).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
            (fun t ht => (ae_restrict_mem measurableSet_Ioc).mono fun ω hω' =>
              hMG (ω, s, t) ⟨Set.Ioc_subset_Icc_self hω', hs, ht⟩)
            (integrableOn_const (by simp [Real.volume_Ioc]))
            ((ae_restrict_mem measurableSet_Ioc).mono fun ω _ =>
              hG_on (Set.Icc a₂ b₂) (fun _ => ω) (fun _ => s) id continuous_const continuous_const continuous_id
                (fun _ _ => hs) (fun _ ht => ht)))
        exact intervalIntegral.integral_mono_on hab₂ (hcont_t.norm.intervalIntegrable_of_Icc hab₂)
          ((hM₂.intervalIntegrable_of_Icc hab₂).const_mul _) fun t ht => hinner_ω s hs t ht
    _ = (320 / ((1 + gap ^ 2) * (1 + ω_m * gap))) * (∫ s in a₁..b₁, M₁ s) * (∫ t in a₂..b₂, M₂ t) := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- **Box-Pair `ω`-Averaged Cubic-Decay Bound (`norm_fejerBoxCrossOmegaAvg_le`):**
For `ω_m ≥ 2`, `T₀ ≥ 32`, `X_m = exp ω_m * T₀ / (2π)`, and any two shell-admissible boxes `B₁, B₂`:
`‖fejerBoxCrossOmegaAvg θ ω_m T₀ B₁ B₂‖ ≤ (5120 * e¹⁶ / π²) * ((X_m^{B₁.α} + 1)(X_m^{B₂.α} + 1) boxAmp B₁ boxAmp B₂) / ((1 + (boxGap B₁ B₂)²) * (1 + ω_m * boxGap B₁ B₂))`. -/
theorem norm_fejerBoxCrossOmegaAvg_le (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {ω_m T₀ : ℝ}
    (hω : 2 ≤ ω_m) (hT₀ : 32 ≤ T₀) {B₁ B₂ : ExcisedBox}
    (hB₁ : ValidShellBox T₀ B₁) (hθ₁ : ContinuousOn θ (Set.Icc B₁.u_lo B₁.u_hi))
    (hB₂ : ValidShellBox T₀ B₂) (hθ₂ : ContinuousOn θ (Set.Icc B₂.u_lo B₂.u_hi)) :
    let X_m := Real.exp ω_m * T₀ / (2 * Real.pi)
    ‖fejerBoxCrossOmegaAvg θ ω_m T₀ B₁ B₂‖ ≤
      (5120 * Real.exp 16 / Real.pi ^ 2) *
        (((X_m ^ B₁.α + 1) * (X_m ^ B₂.α + 1) * (boxAmp B₁ * boxAmp B₂)) /
          ((1 + (boxGap B₁ B₂) ^ 2) * (1 + ω_m * boxGap B₁ B₂))) := by
  intro X_m
  have hω_pos : 0 < ω_m := by linarith
  have hXm_ge1 : 1 ≤ X_m := by
    have he2 : (2 : ℝ) ≤ Real.exp ω_m := (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by linarith))
    dsimp only [X_m]; rw [one_le_div (by positivity)]; nlinarith [Real.pi_lt_four]
  set x_base : ℝ := Real.log (T₀ / (2 * Real.pi)) - Real.log 2 / 2
  set h : ℝ := 2 * Real.log 2
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hx0_eq : ∀ ω : ℝ, Real.log (Real.exp ω * T₀ / (2 * Real.pi)) - Real.log 2 / 2 = ω + x_base := fun ω => by
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos ω).ne' (by positivity), Real.log_exp]; dsimp only [x_base]; ring
  set S_c : Set ℝ := {Real.exp (ω_m / 2), Real.exp ω_m}
  have hSc : ∀ c ∈ S_c, 2 ≤ c ∧ c * T₀ / (2 * Real.pi) ≤ X_m := fun c hc => by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rcases hc with rfl | rfl
    · exact ⟨he1.trans (Real.exp_le_exp.mpr (by linarith)),
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by linarith)) (by positivity)⟩
    · exact ⟨he1.trans (Real.exp_le_exp.mpr (by linarith)), le_rfl⟩
  have hpiece_bd : ∀ i j : Fin 6,
      ‖((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m, ∫ y in (0 : ℝ)..1,
          (fejerWindow y : ℂ) * boxWallPiece θ B₁ i (ω + x_base + h * y) *
            starRingEnd ℂ (boxWallPiece θ B₂ j (ω + x_base + h * y))‖ ≤
        (320 / ((1 + (boxGap B₁ B₂) ^ 2) * (1 + ω_m * boxGap B₁ B₂))) *
          boxWallAmp X_m B₁ i * boxWallAmp X_m B₂ j := by
    intro i j
    obtain ⟨a₁, b₁, g₁, β₁, u₁, M₁, hab₁, hg₁, hβ₁, hu₁, hM₁, hdom₁, hbd₁, hamp₁, hp₁⟩ :=
      boxWallSpec_bounds hRH hT₀ hXm_ge1 hSc hB₁ hθ₁ i
    obtain ⟨a₂, b₂, g₂, β₂, u₂, M₂, hab₂, hg₂, hβ₂, hu₂, hM₂, hdom₂, hbd₂, hamp₂, hp₂⟩ :=
      boxWallSpec_bounds hRH hT₀ hXm_ge1 hSc hB₂ hθ₂ j
    have hbd := norm_fejer_omega_bilinear_wall_le (ω_m := ω_m) (x_base := x_base) (gap := boxGap B₁ B₂)
      hab₁ hab₂ hω_pos hg₁ hg₂ hβ₁ hu₁ hβ₂ hu₂ hM₁ hM₂
      (fun s hs t ht => by
        have htri : |β₁ s + β₂ t| ≤ 1 / 4 := (abs_add_le _ _).trans (by linarith [(hdom₁ s hs).1, (hdom₂ t ht).1])
        nlinarith [hlog2_lt, abs_nonneg (β₁ s + β₂ t)])
      (fun s hs t ht => boxGap_le_abs_sub (hdom₁ s hs).2 (hdom₂ t ht).2)
      (boxGap_nonneg B₁ B₂)
      (fun ω hωm s hs => by
        rw [← hx0_eq ω]
        exact hbd₁ (Real.exp ω) (by rcases hωm with rfl | rfl <;> simp [S_c]) s hs)
      (fun ω hωm t ht => by
        rw [← hx0_eq ω]
        exact hbd₂ (Real.exp ω) (by rcases hωm with rfl | rfl <;> simp [S_c]) t ht)
    rw [hamp₁, hamp₂] at hbd
    simpa only [← hp₁, ← hp₂] using hbd
  unfold fejerBoxCrossOmegaAvg fejerBoxCross
  have hc_ωij : ∀ i j : Fin 6, Continuous (fun ω : ℝ => ∫ y in (0 : ℝ)..1,
      (fejerWindow y : ℂ) * boxWallPiece θ B₁ i (ω + x_base + h * y) *
        starRingEnd ℂ (boxWallPiece θ B₂ j (ω + x_base + h * y))) := fun i j => by
    have hK : Continuous (fun q : ℝ × ℝ =>
        (fejerWindow q.2 : ℂ) * boxWallPiece θ B₁ i (q.1 + x_base + h * q.2) *
          starRingEnd ℂ (boxWallPiece θ B₂ j (q.1 + x_base + h * q.2))) :=
      ((Complex.continuous_ofReal.comp (continuous_fejerWindow.comp continuous_snd)).mul
        ((continuous_boxWallPiece hRH hB₁.1 (by linarith [hB₁.2.1]) hθ₁ i).comp
          ((continuous_fst.add continuous_const).add (continuous_const.mul continuous_snd)))).mul
        (Complex.continuous_conj.comp
          ((continuous_boxWallPiece hRH hB₂.1 (by linarith [hB₂.2.1]) hθ₂ j).comp
            ((continuous_fst.add continuous_const).add (continuous_const.mul continuous_snd))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK 0 1
  have hpi_ω : ∀ ω : ℝ,
      ∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) *
          boxFourierCoeff θ B₁ (Real.log (Real.exp ω * T₀ / (2 * Real.pi)) - Real.log 2 / 2 + 2 * Real.log 2 * y) *
          starRingEnd ℂ (boxFourierCoeff θ B₂ (Real.log (Real.exp ω * T₀ / (2 * Real.pi)) - Real.log 2 / 2 + 2 * Real.log 2 * y)) =
      ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
        ∑ i : Fin 6, ∑ j : Fin 6,
          ∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * boxWallPiece θ B₁ i (ω + x_base + h * y) *
            starRingEnd ℂ (boxWallPiece θ B₂ j (ω + x_base + h * y)) := fun ω => by
    simp_rw [hx0_eq ω]
    have hpt : ∀ y : ℝ, (fejerWindow y : ℂ) * boxFourierCoeff θ B₁ (ω + x_base + h * y) *
        starRingEnd ℂ (boxFourierCoeff θ B₂ (ω + x_base + h * y)) =
        ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
          ∑ i : Fin 6, ∑ j : Fin 6,
            (fejerWindow y : ℂ) * boxWallPiece θ B₁ i (ω + x_base + h * y) *
              starRingEnd ℂ (boxWallPiece θ B₂ j (ω + x_base + h * y)) := fun y => by
      rw [boxFourierCoeff_eq_sum_pieces, boxFourierCoeff_eq_sum_pieces, map_mul, map_sum]
      have hconj_pi : starRingEnd ℂ (1 / (2 * Real.pi : ℂ)) = 1 / (2 * Real.pi : ℂ) := by simp [map_mul, map_ofNat]
      rw [hconj_pi]
      have h1 : (1 / (2 * Real.pi : ℂ)) * (1 / (2 * Real.pi : ℂ)) = ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) := by
        push_cast; field_simp [Real.pi_pos.ne']; ring
      have hmul : (fejerWindow y : ℂ) * ((1 / (2 * Real.pi : ℂ)) * ∑ i : Fin 6, boxWallPiece θ B₁ i (ω + x_base + h * y)) *
          ((1 / (2 * Real.pi : ℂ)) * ∑ j : Fin 6, starRingEnd ℂ (boxWallPiece θ B₂ j (ω + x_base + h * y))) =
          ((1 / (2 * Real.pi : ℂ)) * (1 / (2 * Real.pi : ℂ))) *
            ((fejerWindow y : ℂ) * ((∑ i : Fin 6, boxWallPiece θ B₁ i (ω + x_base + h * y)) *
              ∑ j : Fin 6, starRingEnd ℂ (boxWallPiece θ B₂ j (ω + x_base + h * y)))) := by ring
      rw [hmul, h1]; congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    change ∫ y in (0 : ℝ)..1, (fejerWindow y : ℂ) * boxFourierCoeff θ B₁ (ω + x_base + h * y) *
      starRingEnd ℂ (boxFourierCoeff θ B₂ (ω + x_base + h * y)) = _
    simp_rw [hpt]; rw [intervalIntegral.integral_const_mul]; congr 1
    have hcy : ∀ i j : Fin 6, Continuous (fun y : ℝ =>
        (fejerWindow y : ℂ) * boxWallPiece θ B₁ i (ω + x_base + h * y) *
          starRingEnd ℂ (boxWallPiece θ B₂ j (ω + x_base + h * y))) := fun i j =>
      ((Complex.continuous_ofReal.comp continuous_fejerWindow).mul
        ((continuous_boxWallPiece hRH hB₁.1 (by linarith [hB₁.2.1]) hθ₁ i).comp (continuous_const.add (continuous_const.mul continuous_id)))).mul
        (Complex.continuous_conj.comp
          ((continuous_boxWallPiece hRH hB₂.1 (by linarith [hB₂.2.1]) hθ₂ j).comp (continuous_const.add (continuous_const.mul continuous_id))))
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun j _ => hcy i j).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum fun j _ => (hcy i j).intervalIntegrable _ _
  simp_rw [hpi_ω]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun i _ =>
      (continuous_finsetSum _ fun j _ => hc_ωij i j).intervalIntegrable _ _,
    show ((2 / ω_m : ℝ) : ℂ) * (((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * _) =
      ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * ∑ i : Fin 6, ∑ j : Fin 6,
        ((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m, ∫ y in (0 : ℝ)..1,
          (fejerWindow y : ℂ) * boxWallPiece θ B₁ i (ω + x_base + h * y) *
            starRingEnd ℂ (boxWallPiece θ B₂ j (ω + x_base + h * y)) by
      rw [← mul_assoc, mul_comm ((2 / ω_m : ℝ) : ℂ), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum fun j _ => (hc_ωij i j).intervalIntegrable _ _, Finset.mul_sum],
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc (1 / (4 * Real.pi ^ 2)) * ‖∑ i : Fin 6, ∑ j : Fin 6, _‖
      ≤ (1 / (4 * Real.pi ^ 2)) * ∑ i : Fin 6, ∑ j : Fin 6,
          (320 / ((1 + (boxGap B₁ B₂) ^ 2) * (1 + ω_m * boxGap B₁ B₂))) *
            boxWallAmp X_m B₁ i * boxWallAmp X_m B₂ j :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hpiece_bd i j))) (by positivity)
    _ = (1 / (4 * Real.pi ^ 2)) *
          ((320 / ((1 + (boxGap B₁ B₂) ^ 2) * (1 + ω_m * boxGap B₁ B₂))) *
            (∑ i : Fin 6, boxWallAmp X_m B₁ i) * (∑ j : Fin 6, boxWallAmp X_m B₂ j)) := by
        congr 1; simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (5120 * Real.exp 16 / Real.pi ^ 2) *
          (((X_m ^ B₁.α + 1) * (X_m ^ B₂.α + 1) * (boxAmp B₁ * boxAmp B₂)) /
            ((1 + (boxGap B₁ B₂) ^ 2) * (1 + ω_m * boxGap B₁ B₂))) := by
        rw [boxWallAmp_sum, boxWallAmp_sum]
        have he16 : Real.exp 8 * Real.exp 8 = Real.exp 16 := by rw [← Real.exp_add]; norm_num
        calc (1 / (4 * Real.pi ^ 2)) *
              ((320 / ((1 + (boxGap B₁ B₂) ^ 2) * (1 + ω_m * boxGap B₁ B₂))) *
                (8 * Real.exp 8 * (X_m ^ B₁.α + 1) * boxAmp B₁) *
                (8 * Real.exp 8 * (X_m ^ B₂.α + 1) * boxAmp B₂))
            = (5120 * (Real.exp 8 * Real.exp 8) / Real.pi ^ 2) *
              (((X_m ^ B₁.α + 1) * (X_m ^ B₂.α + 1) * (boxAmp B₁ * boxAmp B₂)) /
                ((1 + (boxGap B₁ B₂) ^ 2) * (1 + ω_m * boxGap B₁ B₂))) := by ring
          _ = _ := by rw [he16]

/-- Continuity of `ω ↦ perfBoxShellEnergy θ (exp ω) T₀ boxes` for shell-admissible boxes. -/
theorem continuous_perfBoxShellEnergy_omega (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {T₀ : ℝ}
    (hT₀ : 32 ≤ T₀) {boxes : List ExcisedBox}
    (hvalid : ∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi)) :
    Continuous (fun ω : ℝ => perfBoxShellEnergy θ (Real.exp ω) T₀ boxes) := by
  unfold perfBoxShellEnergy
  refine continuous_const.mul ?_
  have hK : Continuous (fun q : ℝ × ℝ => ‖perfBoxSum θ (Real.exp q.1 * T₀ / (2 * Real.pi))
      (2 * (Real.exp q.1 * T₀ / (2 * Real.pi))) q.2 boxes‖ ^ 2) := by
    have hsum_c : Continuous (fun q : ℝ × ℝ => perfBoxSum θ (Real.exp q.1 * T₀ / (2 * Real.pi))
        (2 * (Real.exp q.1 * T₀ / (2 * Real.pi))) q.2 boxes) := by
      have hperf : ∀ q : ℝ × ℝ, perfBoxSum θ (Real.exp q.1 * T₀ / (2 * Real.pi))
          (2 * (Real.exp q.1 * T₀ / (2 * Real.pi))) q.2 boxes =
          ∑ j : Fin boxes.length, ∫ x in (0 : ℝ)..(Real.log 2),
            boxFourierCoeff θ (boxes.get j) (q.1 + Real.log (T₀ / (2 * Real.pi)) + x) *
              Complex.exp (-(Complex.I * (q.2 : ℂ) * ((q.1 + Real.log (T₀ / (2 * Real.pi)) + x : ℝ) : ℂ))) := fun q => by
        have hX₁ : 0 < Real.exp q.1 * T₀ / (2 * Real.pi) := by positivity
        have hlist : perfBoxSum θ (Real.exp q.1 * T₀ / (2 * Real.pi)) (2 * (Real.exp q.1 * T₀ / (2 * Real.pi))) q.2 boxes =
            ∑ j : Fin boxes.length, boxContourIntegral θ (Real.exp q.1 * T₀ / (2 * Real.pi))
              (2 * (Real.exp q.1 * T₀ / (2 * Real.pi))) q.2 (boxes.get j) := by
          unfold perfBoxSum
          induction boxes with
          | nil => simp
          | cons B rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
            congr 1; exact ih fun B' hB' => hvalid B' (List.mem_cons_of_mem _ hB')
        rw [hlist]; refine Finset.sum_congr rfl fun j _ => ?_
        have hv := hvalid (boxes.get j) (List.get_mem _ _)
        rw [boxContourIntegral_eq_fourier hRH hX₁ (by linarith) hv.1.1 (by linarith [hv.1.2.1]) hv.2]
        have hlogX : Real.log (Real.exp q.1 * T₀ / (2 * Real.pi)) = q.1 + Real.log (T₀ / (2 * Real.pi)) := by
          rw [mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
        have hlog2X : Real.log (2 * (Real.exp q.1 * T₀ / (2 * Real.pi))) =
            q.1 + Real.log (T₀ / (2 * Real.pi)) + Real.log 2 := by
          rw [Real.log_mul (by norm_num) hX₁.ne', hlogX]; ring
        rw [hlogX, hlog2X]
        have hsh := intervalIntegral.integral_comp_add_left
          (fun x => boxFourierCoeff θ (boxes.get j) x * Complex.exp (-(Complex.I * (q.2 : ℂ) * (x : ℂ))))
          (q.1 + Real.log (T₀ / (2 * Real.pi))) (a := 0) (b := Real.log 2)
        simpa [add_zero] using hsh.symm
      simp_rw [hperf]
      refine continuous_finsetSum _ fun j _ => ?_
      have hv := hvalid (boxes.get j) (List.get_mem _ _)
      have hfc := continuous_boxFourierCoeff hRH hv.1.1 (by linarith [hv.1.2.1]) hv.2
      have hK2 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          boxFourierCoeff θ (boxes.get j) (p.1.1 + Real.log (T₀ / (2 * Real.pi)) + p.2) *
            Complex.exp (-(Complex.I * (p.1.2 : ℂ) * ((p.1.1 + Real.log (T₀ / (2 * Real.pi)) + p.2 : ℝ) : ℂ)))) :=
        (hfc.comp ((continuous_fst.fst.add continuous_const).add continuous_snd)).mul
          (Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst.snd)).mul
            (Complex.continuous_ofReal.comp ((continuous_fst.fst.add continuous_const).add continuous_snd))).neg))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK2 0 (Real.log 2)
    exact hsum_c.norm.pow 2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK T₀ (2 * T₀)

/-- **`ω`-Averaged Cubic-Decay Perforated-Box Shell Energy Theorem (with Optional Decoherence `r_e`):**
For `ω_m ≥ 2`, `T₀ ≥ 32`, `X_m = exp ω_m * T₀ / (2π)`, any shell-admissible `boxes`, and any `r_e ≥ 0`
controlling off-diagonal `fejerBoxCrossOmegaAvg` (note `r_e = 1` holds UNCONDITIONALLY by
`norm_fejerBoxCrossOmegaAvg_le`!):
`perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes ≤ (20480 e^{33/2} log 2 / (π T₀)) * (∑_j diag_j + r_e * ∑_{j ≠ k} off_{j, k})`. -/
theorem perfBoxShellEnergyOmegaAvg_kernel_bound (hRH : RiemannHypothesis)
    {θ : ℝ → ℝ} {ω_m T₀ r_e : ℝ} (hω : 2 ≤ ω_m) (hT₀ : 32 ≤ T₀) (_hr_e : 0 ≤ r_e)
    {boxes : List ExcisedBox}
    (hvalid : ∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi))
    (hdecoh : ∀ j k : Fin boxes.length, j ≠ k →
      let X_m := Real.exp ω_m * T₀ / (2 * Real.pi)
      ‖fejerBoxCrossOmegaAvg θ ω_m T₀ (boxes.get j) (boxes.get k)‖ ≤
        r_e * ((5120 * Real.exp 16 / Real.pi ^ 2) *
          (((X_m ^ (boxes.get j).α + 1) * (X_m ^ (boxes.get k).α + 1) *
            (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
            ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
              (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))))) :
    let X_m := Real.exp ω_m * T₀ / (2 * Real.pi)
    perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes ≤
      (20480 * Real.exp (33 / 2 : ℝ) * Real.log 2 / (Real.pi * T₀)) *
        ((∑ j : Fin boxes.length, ((X_m ^ (boxes.get j).α + 1) ^ 2 * (boxAmp (boxes.get j)) ^ 2)) +
          r_e * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
            ((X_m ^ (boxes.get j).α + 1) * (X_m ^ (boxes.get k).α + 1) *
              (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
              ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
                (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))) := by
  intro X_m
  have hω_pos : 0 < ω_m := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_fejer : ∀ j k : Fin boxes.length, Continuous (fun ω : ℝ => fejerBoxCross θ (Real.exp ω) T₀ (boxes.get j) (boxes.get k)) := by
    intro j k
    have hvj := hvalid (boxes.get j) (List.get_mem _ _)
    have hvk := hvalid (boxes.get k) (List.get_mem _ _)
    have hfj := continuous_boxFourierCoeff hRH hvj.1.1 (by linarith [hvj.1.2.1]) hvj.2
    have hfk := continuous_boxFourierCoeff hRH hvk.1.1 (by linarith [hvk.1.2.1]) hvk.2
    have hK : Continuous (fun q : ℝ × ℝ => (fejerWindow q.2 : ℂ) *
        boxFourierCoeff θ (boxes.get j) (Real.log (Real.exp q.1 * T₀ / (2 * Real.pi)) - Real.log 2 / 2 + 2 * Real.log 2 * q.2) *
        starRingEnd ℂ (boxFourierCoeff θ (boxes.get k) (Real.log (Real.exp q.1 * T₀ / (2 * Real.pi)) - Real.log 2 / 2 + 2 * Real.log 2 * q.2))) := by
      have harg : Continuous (fun q : ℝ × ℝ => Real.log (Real.exp q.1 * T₀ / (2 * Real.pi)) - Real.log 2 / 2 + 2 * Real.log 2 * q.2) :=
        ((Continuous.log (((Real.continuous_exp.comp continuous_fst).mul continuous_const).div_const _)
          fun q => ne_of_gt (div_pos (mul_pos (Real.exp_pos _) (by linarith)) (by positivity))).sub continuous_const).add
          (continuous_const.mul continuous_snd)
      exact ((Complex.continuous_ofReal.comp (continuous_fejerWindow.comp continuous_snd)).mul (hfj.comp harg)).mul
        (Complex.continuous_conj.comp (hfk.comp harg))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK 0 1
  have havg_le : perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes ≤
      (4 * Real.pi * Real.exp (1 / 2) * Real.log 2 / T₀) *
        ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
          (fejerBoxCrossOmegaAvg θ ω_m T₀ (boxes.get j) (boxes.get k)).re := by
    unfold perfBoxShellEnergyOmegaAvg
    have hpt : ∀ ω ∈ Set.Icc (ω_m / 2) ω_m, perfBoxShellEnergy θ (Real.exp ω) T₀ boxes ≤
        (4 * Real.pi * Real.exp (1 / 2) * Real.log 2 / T₀) *
          ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
            (fejerBoxCross θ (Real.exp ω) T₀ (boxes.get j) (boxes.get k)).re := fun ω hωm => by
      have hc2 : 2 ≤ Real.exp ω :=
        (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by linarith [hωm.1]))
      exact perfBoxShellEnergy_le_fejerBoxCross_sum hRH hc2 hT₀ hvalid
    have hi1 := (continuous_perfBoxShellEnergy_omega hRH hT₀ hvalid).intervalIntegrable (μ := volume) (ω_m / 2) ω_m
    have hi2 : IntervalIntegrable (fun ω => (4 * Real.pi * Real.exp (1 / 2) * Real.log 2 / T₀) *
        ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
          (fejerBoxCross θ (Real.exp ω) T₀ (boxes.get j) (boxes.get k)).re) volume (ω_m / 2) ω_m :=
      (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        Complex.continuous_re.comp (hc_fejer j k))).intervalIntegrable _ _
    calc (2 / ω_m) * ∫ ω in (ω_m / 2)..ω_m, perfBoxShellEnergy θ (Real.exp ω) T₀ boxes
        ≤ (2 / ω_m) * ∫ ω in (ω_m / 2)..ω_m, (4 * Real.pi * Real.exp (1 / 2) * Real.log 2 / T₀) *
            ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
              (fejerBoxCross θ (Real.exp ω) T₀ (boxes.get j) (boxes.get k)).re :=
          mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith) hi1 hi2 hpt) (by positivity)
      _ = (4 * Real.pi * Real.exp (1 / 2) * Real.log 2 / T₀) *
            ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
              (fejerBoxCrossOmegaAvg θ ω_m T₀ (boxes.get j) (boxes.get k)).re := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finsetSum
              (f := fun j ω => ∑ k : Fin boxes.length, (fejerBoxCross θ (Real.exp ω) T₀ (boxes.get j) (boxes.get k)).re)
              fun j _ => (continuous_finsetSum _ fun k _ => Complex.continuous_re.comp (hc_fejer j k)).intervalIntegrable _ _]
          rw [← mul_assoc, mul_comm (2 / ω_m), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_finsetSum
              (f := fun k ω => (fejerBoxCross θ (Real.exp ω) T₀ (boxes.get j) (boxes.get k)).re)
              fun k _ => (Complex.continuous_re.comp (hc_fejer j k)).intervalIntegrable _ _,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold fejerBoxCrossOmegaAvg
          rw [Complex.re_ofReal_mul]
          congr 1
          simpa only [Complex.reCLM_apply] using
            Complex.reCLM.intervalIntegral_comp_comm ((hc_fejer j k).intervalIntegrable (μ := volume) _ _)
  have hsplit : ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
        (fejerBoxCrossOmegaAvg θ ω_m T₀ (boxes.get j) (boxes.get k)).re =
      (∑ j : Fin boxes.length, (fejerBoxCrossOmegaAvg θ ω_m T₀ (boxes.get j) (boxes.get j)).re) +
      (∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
        (fejerBoxCrossOmegaAvg θ ω_m T₀ (boxes.get j) (boxes.get k)).re) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hdiag : ∑ j : Fin boxes.length, (fejerBoxCrossOmegaAvg θ ω_m T₀ (boxes.get j) (boxes.get j)).re ≤
      (5120 * Real.exp 16 / Real.pi ^ 2) *
        ∑ j : Fin boxes.length, (X_m ^ (boxes.get j).α + 1) ^ 2 * (boxAmp (boxes.get j)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    have hj := hvalid (boxes.get j) (List.get_mem _ _)
    have h1 := (Complex.re_le_norm _).trans (norm_fejerBoxCrossOmegaAvg_le hRH hω hT₀ hj.1 hj.2 hj.1 hj.2)
    have hgap0 : boxGap (boxes.get j) (boxes.get j) = 0 := by
      unfold boxGap; rw [max_self, max_eq_left (by linarith [hj.1.1.2.2.1])]
    rw [hgap0] at h1; simpa [sq] using h1
  have hoff : ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
        (fejerBoxCrossOmegaAvg θ ω_m T₀ (boxes.get j) (boxes.get k)).re ≤
      (5120 * Real.exp 16 / Real.pi ^ 2) * (r_e * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
        ((X_m ^ (boxes.get j).α + 1) * (X_m ^ (boxes.get k).α + 1) *
          (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
          ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
            (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
    have h1 := (Complex.re_le_norm _).trans (hdecoh j k (Finset.ne_of_mem_erase hk).symm)
    exact h1.trans_eq (by ring)
  have he33 : Real.exp (1 / 2 : ℝ) * Real.exp 16 = Real.exp (33 / 2 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  set S_tot : ℝ :=
    (∑ j : Fin boxes.length, (X_m ^ (boxes.get j).α + 1) ^ 2 * (boxAmp (boxes.get j)) ^ 2) +
    r_e * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
      ((X_m ^ (boxes.get j).α + 1) * (X_m ^ (boxes.get k).α + 1) *
        (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
        ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
          (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))
  calc perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes
      ≤ (4 * Real.pi * Real.exp (1 / 2) * Real.log 2 / T₀) * ((5120 * Real.exp 16 / Real.pi ^ 2) * S_tot) := by
        rw [hsplit] at havg_le
        refine havg_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        dsimp only [S_tot]; rw [mul_add]; exact add_le_add hdiag hoff
    _ = (20480 * (Real.exp (1 / 2) * Real.exp 16) * Real.log 2 / (Real.pi * T₀)) * S_tot := by
        field_simp [Real.pi_pos.ne', (by linarith : T₀ ≠ 0)]; ring
    _ = _ := by rw [he33]

/-- **Mean-Value Pigeonhole Witness for `ω ∈ [ω_m / 2, ω_m]`:**
There exists `ω ∈ [ω_m / 2, ω_m]` achieving `perfBoxShellEnergy θ (exp ω) T₀ boxes ≤ perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes`. -/
theorem exists_omega_perfBoxShellEnergy_le_avg (hRH : RiemannHypothesis)
    {θ : ℝ → ℝ} {ω_m T₀ : ℝ} (hω : 0 < ω_m) (hT₀ : 32 ≤ T₀) {boxes : List ExcisedBox}
    (hvalid : ∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi)) :
    ∃ ω ∈ Set.Icc (ω_m / 2) ω_m,
      perfBoxShellEnergy θ (Real.exp ω) T₀ boxes ≤ perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes := by
  have hcont := continuous_perfBoxShellEnergy_omega hRH hT₀ hvalid
  obtain ⟨ω₀, hω₀_mem, hω₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨ω_m / 2, le_rfl, (by linarith : ω_m / 2 ≤ ω_m)⟩ hcont.continuousOn
  refine ⟨ω₀, hω₀_mem, ?_⟩
  unfold perfBoxShellEnergyOmegaAvg
  have h1 : (ω_m / 2) * perfBoxShellEnergy θ (Real.exp ω₀) T₀ boxes ≤
      ∫ ω in (ω_m / 2)..ω_m, perfBoxShellEnergy θ (Real.exp ω) T₀ boxes := by
    have hconst : ∫ _ω in (ω_m / 2)..ω_m, perfBoxShellEnergy θ (Real.exp ω₀) T₀ boxes =
        (ω_m / 2) * perfBoxShellEnergy θ (Real.exp ω₀) T₀ boxes := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun ω hωm => hω₀_min hωm
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / ω_m)
  have hcancel : (2 / ω_m) * ((ω_m / 2) * perfBoxShellEnergy θ (Real.exp ω₀) T₀ boxes) =
      perfBoxShellEnergy θ (Real.exp ω₀) T₀ boxes := by field_simp [hω.ne']
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `exists_omega_perfBoxShellEnergy_le_avg` instantiates cleanly on the empty
excised-box list at `ω_m = 4, T₀ = 32` under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    ∃ ω ∈ Set.Icc (2 : ℝ) 4,
      perfBoxShellEnergy (fun _ => 0) (Real.exp ω) 32 [] ≤
        perfBoxShellEnergyOmegaAvg (fun _ => 0) 4 32 [] := by
  simpa [show (4 : ℝ) / 2 = 2 by norm_num] using
    exists_omega_perfBoxShellEnergy_le_avg hRH (θ := fun _ => 0) (ω_m := 4) (T₀ := 32)
      (by norm_num) le_rfl (boxes := []) (fun _ hB => by simp at hB)

end ZeroHardGapAH.PerfBoxBridges
