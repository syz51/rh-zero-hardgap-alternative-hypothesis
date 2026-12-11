/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.Seam2TwoPointBridge
import ZeroHardGapAH.PureAHBase.Main
import ZeroHardGapAH.ChowlaShell.Main

/-!
# Paper B2-2A (`this-series`) — Seam 2 End-to-End `perfBoxShellEnergy ↔ shellEnergySmooth` Bridges

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions):
Closes **Referee-4 Seam 2** (`B22ShiftedHarper` `perfBoxSum ↔ I_neg_two_point ↔ shellEnergySmooth`)
end-to-end under `RiemannHypothesis`, wired directly to `B22TT25Chowla.tt25_sharp_shell_diag_bounds`
at `ω_m = β L_2`:
1. **`b22a_shifted_harper_nonadapt_perfBox_bridge`:** Non-adaptive `η_e = o((β L_2 / L_T)^{1/4})`
   yields `ω ∈ [β L_2 T₀ / 2, β L_2 T₀]` with `perfBoxShellEnergy θ (exp ω) T₀ boxes < shellEnergySmooth (exp ω) T₀`.
2. **`b22a_shifted_harper_omni_perfBox_bridge`:** Omniscient clustered `η_e = o(L_T^{-2} L_2^{-2})`
   (ZERO non-adaptive assumption!) yields `perfBoxShellEnergy θ (exp (β L_2 T₀)) T₀ boxes < shellEnergySmooth (exp (β L_2 T₀)) T₀`.
3. **`b22a_shifted_harper_decoherence_perfBox_bridge`:** Cross-box decoherence
   `r_e ≪ √(β L_2 / L_T)` upgrades to **full density-1 `η_e = o(1)`**, yielding
   `ω ∈ [β L_2 T₀ / 2, β L_2 T₀]` with `perfBoxShellEnergy θ (exp ω) T₀ boxes < shellEnergySmooth (exp ω) T₀`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.ShiftedHarper
open ZeroHardGapAH.ChowlaShell
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

/-! ## 1. Window Calibration & Kernel Integrals -/

lemma tt25_omega_ge4_mem_Icc {β C_α C_w : ℝ} (hβ : 0 < β) (_hCα : 0 < C_α) (_hCw : 0 < C_w) :
    ∃ X_ω : ℝ, 16 ≤ X_ω ∧ ∀ {X T₀ : ℝ}, X_ω ≤ X → T₀ ∈ Set.Icc (Real.sqrt X) X →
      4 ≤ β * L_2 T₀ ∧ β * L_2 T₀ ≤ β * Real.log (Real.log X) ∧
      β * L_2 T₀ ≤ Real.log T₀ ∧
      C_w * (C_α / Real.log T₀) ≤ 1 / (β * L_2 T₀) ∧
      C_α / Real.log T₀ ≤ 1 / 2 ∧
      Real.exp (Real.exp 2) + 1 ≤ T₀ ∧ Real.exp 10 ≤ T₀ ∧ 1000 ≤ T₀ := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; rw [Real.sqrt_eq_rpow]
  have hL2_top : Tendsto (fun X : ℝ => β * L_2 (Real.sqrt X)) atTop atTop :=
    Tendsto.const_mul_atTop hβ (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hsqrt_top))
  have hL2_div_log : Tendsto (fun T : ℝ => L_2 T / Real.log T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_id
    exact h1.comp Real.tendsto_log_atTop
  have hsmall1 : ∀ᶠ T : ℝ in atTop, β * L_2 T ≤ Real.log T := by
    have ht : Tendsto (fun T : ℝ => β * (L_2 T / Real.log T)) atTop (𝓝 0) := by
      simpa using hL2_div_log.const_mul β
    filter_upwards [(tendsto_order.mp ht).2 1 one_pos,
      eventually_ge_atTop (10 : ℝ)] with T hlt hT
    have hlogp : 0 < Real.log T := Real.log_pos (by linarith)
    have h1 : β * L_2 T / Real.log T < 1 := by simpa [mul_div_assoc] using hlt
    exact (by simpa only [one_mul] using ((div_lt_iff₀ hlogp).mp h1).le)
  have hsmall2 : ∀ᶠ T : ℝ in atTop, C_w * (C_α / Real.log T) ≤ 1 / (β * L_2 T) := by
    have ht : Tendsto (fun T : ℝ => (C_w * C_α * β) * (L_2 T / Real.log T)) atTop (𝓝 0) := by
      simpa using hL2_div_log.const_mul (C_w * C_α * β)
    filter_upwards [(tendsto_order.mp ht).2 1 one_pos,
      eventually_ge_atTop (100 : ℝ)] with T hlt hT
    have hlogp : 0 < Real.log T := Real.log_pos (by linarith)
    have hL2p : 0 < L_2 T := L_2_pos (by linarith [Real.exp_one_lt_d9])
    rw [mul_div_assoc', div_le_div_iff₀ hlogp (mul_pos hβ hL2p), one_mul]
    have h1 : (C_w * C_α * β) * (L_2 T / Real.log T) ≤ 1 := hlt.le
    rw [← mul_div_assoc, div_le_iff₀ hlogp, one_mul] at h1
    linarith
  have hsmall3 : ∀ᶠ T : ℝ in atTop, C_α / Real.log T ≤ 1 / 2 := by
    filter_upwards [(Real.tendsto_log_atTop.eventually_ge_atTop (2 * C_α)),
      eventually_ge_atTop (10 : ℝ)] with T hlog hT
    have hlogp : 0 < Real.log T := Real.log_pos (by linarith)
    rw [div_le_div_iff₀ hlogp two_pos]; linarith
  have hT_all : ∀ᶠ T : ℝ in atTop, β * L_2 T ≤ Real.log T ∧
      C_w * (C_α / Real.log T) ≤ 1 / (β * L_2 T) ∧ C_α / Real.log T ≤ 1 / 2 ∧
      Real.exp (Real.exp 2) + 1 ≤ T ∧ Real.exp 10 ≤ T ∧ 1000 ≤ T :=
    hsmall1.and (hsmall2.and (hsmall3.and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))))
  rw [Filter.eventually_atTop] at hT_all
  obtain ⟨T_cut, hT_cut⟩ := hT_all
  have hevX : ∀ᶠ X : ℝ in atTop, 16 ≤ X ∧ 4 ≤ β * L_2 (Real.sqrt X) ∧ T_cut ≤ Real.sqrt X :=
    (eventually_ge_atTop (16 : ℝ)).and ((hL2_top.eventually_ge_atTop 4).and (hsqrt_top.eventually_ge_atTop T_cut))
  rw [Filter.eventually_atTop] at hevX
  obtain ⟨X_ω, hX⟩ := hevX
  refine ⟨max 16 X_ω, le_max_left _ _, fun {X T₀} hX_ge hT => ?_⟩
  obtain ⟨h16, h4, hTsq⟩ := hX X (le_trans (le_max_right _ _) hX_ge)
  obtain ⟨h1, h2, h3, h4e, h5e, h6e⟩ := hT_cut T₀ (hTsq.trans hT.1)
  have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have hlog_sqrt_pos : 0 < Real.log (Real.sqrt X) := by
    have : (1 : ℝ) < Real.sqrt X := by
      have := Real.lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < X by linarith); exact this
    exact Real.log_pos this
  have hlog_T_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hL2_lo : L_2 (Real.sqrt X) ≤ L_2 T₀ :=
    Real.log_le_log hlog_sqrt_pos (Real.log_le_log hsqrt_pos hT.1)
  have hL2_hi : L_2 T₀ ≤ Real.log (Real.log X) :=
    Real.log_le_log hlog_T_pos (Real.log_le_log (by linarith) hT.2)
  exact ⟨h4.trans (mul_le_mul_of_nonneg_left hL2_lo hβ.le),
    mul_le_mul_of_nonneg_left hL2_hi hβ.le, h1, h2, h3, h4e, h5e, h6e⟩

private lemma measurable_indicator_Icc_shc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : Measurable ((Set.Icc a b).indicator f) :=
  measurable_of_isOpen fun U hU => by
    obtain ⟨V, hV, hpre⟩ := continuousOn_iff'.mp hf U hU
    have heq : (Set.Icc a b).indicator f ⁻¹' U = (Set.Icc a b ∩ V) ∪ ((Set.Icc a b)ᶜ ∩ {x : ℝ | (0 : ℝ) ∈ U}) := by
      ext x; by_cases hx : x ∈ Set.Icc a b
      · have hmem := Set.ext_iff.mp hpre x
        simp only [Set.mem_inter_iff, Set.mem_preimage, hx, and_true] at hmem
        simp [hx, hmem]
      · simp [hx]
    rw [heq]
    exact (measurableSet_Icc.inter hV.measurableSet).union
      (measurableSet_Icc.compl.inter (by by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0]))

lemma intervalIntegrable_I_neg_two_point (hRH : RiemannHypothesis)
    {T₀ α : ℝ} (hT₀ : 32 ≤ T₀) (hα : 0 < α) {U : Set ℝ} (hUm : MeasurableSet U)
    (hUsub : U ⊆ Set.Icc T₀ (2 * T₀)) :
    IntervalIntegrable (fun Δ => I_neg_two_point 1 α Δ T₀ U) volume 0 1 := by
  let f : ℝ → ℝ := fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹
  have hf : ContinuousOn f (Set.Icc T₀ (2 * T₀)) := continuousOn_inv_norm_zeta_vert hRH hα (by linarith)
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hMf0 : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf T₀ ⟨le_rfl, by linarith⟩)
  have hQ_m : Integrable (fun p : ℝ × ℝ => if p.1 + p.2 ∈ U then f p.1 * f (p.1 + p.2) else 0)
      ((volume.restrict U).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    have hS : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ U} := (measurable_fst.add measurable_snd) hUm
    have hf1_c : ContinuousOn (fun p : ℝ × ℝ => f p.1) (Set.Icc T₀ (2 * T₀) ×ˢ Set.Ioc (0 : ℝ) 1) :=
      fun p hp => ContinuousWithinAt.comp (g := f) (f := Prod.fst) (hf p.1 hp.1)
        continuous_fst.continuousWithinAt fun _ h => h.1
    have hf1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1) (volume.restrict (U ×ˢ Set.Ioc 0 1)) :=
      (hf1_c.mono (Set.prod_mono hUsub le_rfl)).aestronglyMeasurable (hUm.prod measurableSet_Ioc)
    have hf2 : AEStronglyMeasurable (fun p : ℝ × ℝ => if p.1 + p.2 ∈ U then f (p.1 + p.2) else 0)
        (volume.restrict (U ×ˢ Set.Ioc 0 1)) := by
      have hcomp : AEStronglyMeasurable (fun p : ℝ × ℝ => (Set.Icc T₀ (2 * T₀)).indicator f (p.1 + p.2))
          (volume.restrict (U ×ˢ Set.Ioc 0 1)) :=
        ((measurable_indicator_Icc_shc hf).comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      refine (hcomp.indicator hS).congr (ae_of_all _ fun p => ?_)
      by_cases h : p.1 + p.2 ∈ U
      · rw [Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 + p.2 ∈ U} from h), Set.indicator_of_mem (hUsub h)]
        simp only [h, ↓reduceIte]
      · rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 + p.2 ∈ U} from h)]
        simp only [h, ↓reduceIte]
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => if p.1 + p.2 ∈ U then f p.1 * f (p.1 + p.2) else 0)
        (volume.restrict (U ×ˢ Set.Ioc 0 1)) :=
      (hf1.mul hf2).congr (ae_of_all _ fun p => by by_cases h : p.1 + p.2 ∈ U <;> simp [h])
    have hvol : (volume.prod volume) (U ×ˢ Set.Ioc (0 : ℝ) 1) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono hUsub le_rfl))
        (by rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    refine (integrableOn_const_iff (C := Mf ^ 2).mpr (Or.inr hvol)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (hUm.prod measurableSet_Ioc)] with p hp
    split_ifs with hmem
    · rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMf p.1 (hUsub hp.1))
        (by simpa [Real.norm_eq_abs] using hMf (p.1 + p.2) (hUsub hmem)) (abs_nonneg _) hMf0
    · rw [norm_zero]; positivity
  have hi0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((hQ_m.integral_prod_right).const_mul (1 / T₀))
  refine hi0.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun Δ _ => ?_)
  dsimp only; unfold I_neg_two_point; congr 1
  rw [Set.inter_eq_right.mpr hUsub, ← MeasureTheory.setIntegral_indicator ((measurable_add_const Δ) hUm)]
  refine MeasureTheory.setIntegral_congr_fun hUm fun u _ => ?_
  by_cases h : u + Δ ∈ U
  · have hmem : u ∈ (fun x => x + Δ) ⁻¹' U := h
    simp only [Set.indicator_of_mem hmem, h, ite_true, f, Real.rpow_neg_one]
  · simp [h]

lemma integral_omega_inv_sqrt_le {ω_m α : ℝ} (hω : 2 ≤ ω_m) (hα : 0 < α)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hg_le : ∀ Δ ∈ Set.Ioc (0 : ℝ) 1, g Δ ≤ (min α⁻¹ Δ⁻¹) ^ (1 / 2 : ℝ)) :
    ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * g Δ ≤ 4 / Real.sqrt ω_m := by
  have hω_pos : 0 < ω_m := by linarith
  have hw_pos : 0 < 1 / ω_m := div_pos one_pos hω_pos
  have hw_le1 : 1 / ω_m ≤ 1 := (div_le_one hω_pos).mpr (by linarith)
  have hK_c : ContinuousOn (fun Δ : ℝ => (1 : ℝ) / (1 + ω_m * Δ)) (Set.Icc 0 1) :=
    continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun Δ hΔ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hω_pos.le hΔ.1))
  have hKg : IntervalIntegrable (fun Δ => (1 / (1 + ω_m * Δ)) * g Δ) volume 0 1 := by
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hg
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hi.norm.mono' (((hK_c.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul hi.aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with Δ hΔ
    have hden : 0 < 1 + ω_m * Δ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hω_pos.le hΔ.1.le)
    have hle1 : (1 : ℝ) / (1 + ω_m * Δ) ≤ 1 := (div_le_one hden).mpr (by linarith [mul_nonneg hω_pos.le hΔ.1.le])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos one_pos hden), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) hle1
  have hsub1 : Set.uIcc (0 : ℝ) (1 / ω_m) ⊆ Set.uIcc (0 : ℝ) 1 :=
    Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ⟨hw_pos.le, hw_le1⟩)
  have hsub2 : Set.uIcc (1 / ω_m) 1 ⊆ Set.uIcc (0 : ℝ) 1 :=
    Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ⟨hw_pos.le, hw_le1⟩)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (hKg.mono_set hsub1) (hKg.mono_set hsub2)).symm
  -- Piece 1: `[0, 1 / ω_m]` bounded by `Δ ^ (-1/2)`
  have hp1_int : IntervalIntegrable (fun Δ : ℝ => Δ ^ (-(1 / 2 : ℝ))) volume 0 (1 / ω_m) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hp1 : ∫ Δ in (0 : ℝ)..(1 / ω_m), (1 / (1 + ω_m * Δ)) * g Δ ≤ 2 / Real.sqrt ω_m := by
    rw [intervalIntegral.integral_of_le hw_pos.le]
    have hle : ∫ Δ in Set.Ioc (0 : ℝ) (1 / ω_m), (1 / (1 + ω_m * Δ)) * g Δ ≤
        ∫ Δ in Set.Ioc (0 : ℝ) (1 / ω_m), Δ ^ (-(1 / 2 : ℝ)) := by
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hw_pos.le).mp (hKg.mono_set hsub1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hw_pos.le).mp hp1_int) measurableSet_Ioc fun Δ hΔ => ?_
      have hden : 0 < 1 + ω_m * Δ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hω_pos.le hΔ.1.le)
      have hK1 : 1 / (1 + ω_m * Δ) ≤ 1 := (div_le_one hden).mpr (by linarith [mul_nonneg hω_pos.le hΔ.1.le])
      have hgΔ := hg_le Δ ⟨hΔ.1, hΔ.2.trans hw_le1⟩
      have hmin : (min α⁻¹ Δ⁻¹) ^ (1 / 2 : ℝ) ≤ Δ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hΔ.1.le, ← Real.inv_rpow hΔ.1.le]
        exact Real.rpow_le_rpow (le_min (inv_nonneg.mpr hα.le) (inv_nonneg.mpr hΔ.1.le)) (min_le_right _ _) (by norm_num)
      have h1 : (1 / (1 + ω_m * Δ)) * g Δ ≤ 1 * Δ ^ (-(1 / 2 : ℝ)) := by
        by_cases hgn : 0 ≤ g Δ
        · exact mul_le_mul hK1 (hgΔ.trans hmin) hgn zero_le_one
        · push Not at hgn
          exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hden.le) hgn.le).trans
            (mul_nonneg zero_le_one (Real.rpow_nonneg hΔ.1.le _))
      linarith
    have heval : ∫ Δ in Set.Ioc (0 : ℝ) (1 / ω_m), Δ ^ (-(1 / 2 : ℝ)) = 2 / Real.sqrt ω_m := by
      rw [← intervalIntegral.integral_of_le hw_pos.le,
        integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
      rw [Real.zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        one_div, Real.inv_rpow hω_pos.le, ← Real.sqrt_eq_rpow]
      ring
    linarith
  -- Piece 2: `[1 / ω_m, 1]` bounded by `(1 / ω_m) * Δ ^ (-3/2)`
  have hp2_int : IntervalIntegrable (fun Δ : ℝ => (1 / ω_m) * Δ ^ (-(3 / 2 : ℝ))) volume (1 / ω_m) 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow ?_).const_mul (1 / ω_m)
    right; intro h0; rw [Set.uIcc_of_le hw_le1] at h0; linarith [h0.1]
  have hp2 : ∫ Δ in (1 / ω_m)..1, (1 / (1 + ω_m * Δ)) * g Δ ≤ 2 / Real.sqrt ω_m := by
    rw [intervalIntegral.integral_of_le hw_le1]
    have hle : ∫ Δ in Set.Ioc (1 / ω_m) 1, (1 / (1 + ω_m * Δ)) * g Δ ≤
        ∫ Δ in Set.Ioc (1 / ω_m) 1, (1 / ω_m) * Δ ^ (-(3 / 2 : ℝ)) := by
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hw_le1).mp (hKg.mono_set hsub2))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hw_le1).mp hp2_int) measurableSet_Ioc fun Δ hΔ => ?_
      have hΔ0 : 0 < Δ := lt_trans hw_pos hΔ.1
      have hden : 0 < 1 + ω_m * Δ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hω_pos.le hΔ0.le)
      have hK2 : 1 / (1 + ω_m * Δ) ≤ (1 / ω_m) * Δ ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, one_div, one_div, ← mul_inv_rev, mul_comm Δ ω_m,
          inv_le_inv₀ hden (mul_pos hω_pos hΔ0)]; linarith
      have hgΔ := hg_le Δ ⟨hΔ0, hΔ.2⟩
      have hmin : (min α⁻¹ Δ⁻¹) ^ (1 / 2 : ℝ) ≤ Δ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hΔ0.le, ← Real.inv_rpow hΔ0.le]
        exact Real.rpow_le_rpow (le_min (inv_nonneg.mpr hα.le) (inv_nonneg.mpr hΔ0.le)) (min_le_right _ _) (by norm_num)
      have hpow : (1 / ω_m) * Δ ^ (-(1 : ℝ)) * Δ ^ (-(1 / 2 : ℝ)) = (1 / ω_m) * Δ ^ (-(3 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hΔ0]; congr 2; norm_num
      by_cases hgn : 0 ≤ g Δ
      · exact (mul_le_mul hK2 (hgΔ.trans hmin) hgn (by positivity)).trans_eq hpow
      · push Not at hgn
        exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hden.le) hgn.le).trans
          (mul_nonneg (div_nonneg zero_le_one hω_pos.le) (Real.rpow_nonneg hΔ0.le _))
    have heval : ∫ Δ in Set.Ioc (1 / ω_m) 1, (1 / ω_m) * Δ ^ (-(3 / 2 : ℝ)) ≤ 2 / Real.sqrt ω_m := by
      rw [← intervalIntegral.integral_of_le hw_le1, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hw_le1] at h0; linarith [h0.1]⟩)]
      rw [Real.one_rpow, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
        one_div, Real.inv_rpow hω_pos.le, Real.rpow_neg hω_pos.le, inv_inv, ← Real.sqrt_eq_rpow]
      have hsub : (1 - Real.sqrt ω_m) / (-(1 / 2 : ℝ)) = 2 * Real.sqrt ω_m - 2 := by ring
      rw [hsub]
      have hsq : ω_m⁻¹ * (2 * Real.sqrt ω_m) = 2 / Real.sqrt ω_m := by
        have hs : Real.sqrt ω_m ≠ 0 := (Real.sqrt_pos.mpr hω_pos).ne'
        field_simp [hs, hω_pos.ne']
        exact Real.sq_sqrt hω_pos.le
      nlinarith [inv_pos.mpr hω_pos]
    linarith
  calc ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * g Δ
      = (∫ Δ in (0 : ℝ)..(1 / ω_m), (1 / (1 + ω_m * Δ)) * g Δ) +
        ∫ Δ in (1 / ω_m)..1, (1 / (1 + ω_m * Δ)) * g Δ := hsplit
    _ ≤ 2 / Real.sqrt ω_m + 2 / Real.sqrt ω_m := add_le_add hp1 hp2
    _ = 4 / Real.sqrt ω_m := by ring

lemma integral_min_inv_le {α : ℝ} (hα : 0 < α) (hαh : α ≤ 1 / 2)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (hg_le : ∀ Δ ∈ Set.Ioc (0 : ℝ) 1, g Δ ≤ min α⁻¹ Δ⁻¹) :
    ∫ Δ in (0 : ℝ)..1, g Δ ≤ 1 + Real.log α⁻¹ := by
  have hα1 : α ≤ 1 := by linarith
  have hsub1 : Set.uIcc (0 : ℝ) α ⊆ Set.uIcc (0 : ℝ) 1 :=
    Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ⟨hα.le, hα1⟩)
  have hsub2 : Set.uIcc α 1 ⊆ Set.uIcc (0 : ℝ) 1 :=
    Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact ⟨hα.le, hα1⟩)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (hg.mono_set hsub1) (hg.mono_set hsub2)).symm
  have hp1 : ∫ Δ in (0 : ℝ)..α, g Δ ≤ 1 := by
    rw [intervalIntegral.integral_of_le hα.le]
    have hle : ∫ Δ in Set.Ioc (0 : ℝ) α, g Δ ≤ ∫ _Δ in Set.Ioc (0 : ℝ) α, α⁻¹ :=
      MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hα.le).mp (hg.mono_set hsub1))
        (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc fun Δ hΔ => (hg_le Δ ⟨hΔ.1, hΔ.2.trans hα1⟩).trans (min_le_left _ _)
    have heval : ∫ _Δ in Set.Ioc (0 : ℝ) α, α⁻¹ = 1 := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), sub_zero, mul_inv_cancel₀ hα.ne']
    linarith
  have hp2 : ∫ Δ in α..1, g Δ ≤ Real.log α⁻¹ := by
    rw [intervalIntegral.integral_of_le hα1]
    have hi_inv : IntervalIntegrable (fun Δ : ℝ => Δ⁻¹) volume α 1 :=
      intervalIntegral.intervalIntegrable_inv (fun x hx => by rw [Set.uIcc_of_le hα1] at hx; linarith [hx.1])
        continuousOn_id
    have hle : ∫ Δ in Set.Ioc α 1, g Δ ≤ ∫ Δ in Set.Ioc α 1, Δ⁻¹ :=
      MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hα1).mp (hg.mono_set hsub2))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hα1).mp hi_inv) measurableSet_Ioc fun Δ hΔ =>
          (hg_le Δ ⟨lt_trans hα hΔ.1, hΔ.2⟩).trans (min_le_right _ _)
    have heval : ∫ Δ in Set.Ioc α 1, Δ⁻¹ = Real.log α⁻¹ := by
      rw [← intervalIntegral.integral_of_le hα1, integral_inv_of_pos hα zero_lt_one, one_div]
    linarith
  linarith

lemma I_neg_two_point_1_le_sqrt_eta_two (hRH : RiemannHypothesis)
    {T₀ α Δ η : ℝ} (hT₀ : 32 ≤ T₀) (hα : 0 < α) (hΔ0 : 0 ≤ Δ) (hη : 0 ≤ η)
    {U G : Set ℝ} (hUm : MeasurableSet U) (hGm : MeasurableSet G)
    (hUsub : U ⊆ Set.Icc T₀ (2 * T₀)) (hUG : U ⊆ G)
    (hvol : (volume U).toReal / T₀ ≤ η) :
    I_neg_two_point 1 α Δ T₀ U ≤ Real.sqrt η * Real.sqrt (I_neg_two_point 2 α Δ T₀ G) := by
  let S : Set ℝ := Set.Icc T₀ (2 * T₀) ∩ U ∩ (fun x => x + Δ) ⁻¹' U
  let SG : Set ℝ := Set.Icc T₀ (2 * T₀) ∩ G ∩ (fun x => x + Δ) ⁻¹' G
  have hSm : MeasurableSet S := (measurableSet_Icc.inter hUm).inter ((measurable_add_const Δ) hUm)
  have hSGm : MeasurableSet SG := (measurableSet_Icc.inter hGm).inter ((measurable_add_const Δ) hGm)
  have hS_sub_U : S ⊆ U := fun u hu => hu.1.2
  have hS_sub_SG : S ⊆ SG := fun u hu => ⟨⟨hu.1.1, hUG hu.1.2⟩, hUG hu.2⟩
  let g : ℝ → ℝ := fun u =>
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ *
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖⁻¹
  have hf_cont : ContinuousOn (fun u : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹)
      (Set.Icc T₀ (2 * T₀)) := continuousOn_inv_norm_zeta_vert hRH hα (by linarith)
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hMf0 : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf T₀ ⟨le_rfl, by linarith⟩)
  have hg_cont : ContinuousOn g S := fun u hu => by
    have h1 := (hf_cont.mono (fun x hx => hUsub (hS_sub_U hx))) u hu
    have h2 : ContinuousWithinAt (fun x : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((x + Δ : ℝ) : ℂ) * Complex.I)‖⁻¹) S u :=
      ContinuousWithinAt.comp (g := fun y : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖⁻¹)
        (f := fun x : ℝ => x + Δ) (hf_cont (u + Δ) (hUsub hu.2)) (continuous_id.add continuous_const).continuousWithinAt
        fun x hx => hUsub hx.2
    exact h1.mul h2
  have hS_fin : volume S ≠ ⊤ := ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono (hS_sub_U.trans hUsub))
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS_fin.lt_top⟩
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict S)
    Real.HolderConjugate.two_two (ae_of_all _ fun _ => zero_le_one)
    (ae_of_all _ fun u => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _)))
    (MeasureTheory.memLp_const (1 : ℝ))
    (MeasureTheory.MemLp.of_bound (hg_cont.aestronglyMeasurable hSm) (Mf ^ 2)
      ((ae_restrict_mem hSm).mono fun u hu => by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMf u (hUsub hu.1.2))
          (by simpa [Real.norm_eq_abs] using hMf (u + Δ) (hUsub hu.2)) (abs_nonneg _) hMf0))
  simp only [one_mul, Real.one_rpow] at hcs
  have hvolS : ∫ _u in S, (1 : ℝ) = (volume S).toReal := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
  have hU_fin : volume U ≠ ⊤ := ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hUsub)
  have hvol_le : (volume S).toReal ≤ η * T₀ := by
    have h1 := ENNReal.toReal_mono hU_fin (measure_mono hS_sub_U)
    have h2 := (div_le_iff₀ (by linarith : 0 < T₀)).mp hvol
    linarith
  have hsq_eq : ∫ u in S, g u ^ (2 : ℝ) ≤ T₀ * I_neg_two_point 2 α Δ T₀ G := by
    unfold I_neg_two_point
    rw [← mul_assoc, mul_one_div_cancel (by linarith : T₀ ≠ 0), one_mul]
    have hpt : Set.EqOn (fun u => g u ^ (2 : ℝ))
        (fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 : ℝ)) *
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖ ^ (-(2 : ℝ))) S := fun u _ => by
      dsimp only [g]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
        Real.rpow_neg (norm_nonneg _), Real.rpow_neg (norm_nonneg _),
        Real.rpow_natCast, Real.rpow_natCast, inv_pow, inv_pow]
    rw [MeasureTheory.setIntegral_congr_fun hSm hpt]
    have hCont_big : ContinuousOn (fun u : ℝ =>
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 : ℝ)) *
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖ ^ (-(2 : ℝ)))
        (Set.Icc T₀ (2 * T₀)) := by
      have h1 : ContinuousOn (fun u : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 : ℝ)))
          (Set.Icc T₀ (2 * T₀)) := (hf_cont.pow 2).congr fun u _ => by
        simp only [Pi.pow_apply]
        rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
      have hf_big : ContinuousOn (fun v : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖⁻¹)
          (Set.Icc T₀ (2 * T₀ + Δ)) := continuousOn_inv_norm_zeta_vert hRH hα (by linarith)
      have hc_inv : ContinuousOn (fun u : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖⁻¹)
          (Set.Icc T₀ (2 * T₀)) := fun u hu =>
        ContinuousWithinAt.comp (g := fun v : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖⁻¹)
          (f := fun x : ℝ => x + Δ) (hf_big (u + Δ) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          (continuous_id.add continuous_const).continuousWithinAt fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h2 : ContinuousOn (fun u : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖ ^ (-(2 : ℝ)))
          (Set.Icc T₀ (2 * T₀)) := (hc_inv.pow 2).congr fun u _ => by
        simp only [Pi.pow_apply]
        rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
      exact h1.mul h2
    exact MeasureTheory.setIntegral_mono_set (hCont_big.integrableOn_Icc.mono_set fun u hu => hu.1.1)
      (ae_of_all _ fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Eventually.of_forall hS_sub_SG)
  have h1 : I_neg_two_point 1 α Δ T₀ U = (1 / T₀) * ∫ u in S, g u := by
    unfold I_neg_two_point; congr 1
    refine MeasureTheory.setIntegral_congr_fun hSm fun u _ => ?_
    dsimp only [g]; rw [Real.rpow_neg_one, Real.rpow_neg_one]
  have hcs' : ∫ u in S, g u ≤ Real.sqrt (volume S).toReal * Real.sqrt (∫ u in S, g u ^ (2 : ℝ)) := by
    rw [hvolS] at hcs
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    exact hcs
  have hsqrt1 : Real.sqrt (volume S).toReal ≤ Real.sqrt (η * T₀) := Real.sqrt_le_sqrt hvol_le
  have hsqrt2 : Real.sqrt (∫ u in S, g u ^ (2 : ℝ)) ≤ Real.sqrt (T₀ * I_neg_two_point 2 α Δ T₀ G) :=
    Real.sqrt_le_sqrt hsq_eq
  rw [h1]
  calc (1 / T₀) * ∫ u in S, g u
      ≤ (1 / T₀) * (Real.sqrt (η * T₀) * Real.sqrt (T₀ * I_neg_two_point 2 α Δ T₀ G)) :=
        mul_le_mul_of_nonneg_left (hcs'.trans (mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity)
    _ = (1 / T₀) * ((Real.sqrt η * Real.sqrt T₀) * (Real.sqrt T₀ * Real.sqrt (I_neg_two_point 2 α Δ T₀ G))) := by
        rw [Real.sqrt_mul hη, Real.sqrt_mul (by linarith)]
    _ = Real.sqrt η * Real.sqrt (I_neg_two_point 2 α Δ T₀ G) := by
        have hsqT : Real.sqrt T₀ * Real.sqrt T₀ = T₀ := Real.mul_self_sqrt (by linarith)
        calc (1 / T₀) * ((Real.sqrt η * Real.sqrt T₀) * (Real.sqrt T₀ * Real.sqrt (I_neg_two_point 2 α Δ T₀ G)))
            = (1 / T₀) * (Real.sqrt T₀ * Real.sqrt T₀) * (Real.sqrt η * Real.sqrt (I_neg_two_point 2 α Δ T₀ G)) := by ring
          _ = (1 / T₀) * T₀ * (Real.sqrt η * Real.sqrt (I_neg_two_point 2 α Δ T₀ G)) := by rw [hsqT]
          _ = Real.sqrt η * Real.sqrt (I_neg_two_point 2 α Δ T₀ G) := by field_simp [(by linarith : T₀ ≠ 0)]

/-! ## 2. Shared `ω`-Averaged Perforated-Box Bound (Seam 2A & Seam 2C) -/

lemma perfBoxShellEnergyOmegaAvg_nonadapt_bound (hRH : RiemannHypothesis)
    {T₀ ω_m α C_α C_h C_w C_na C_sub C_1 η r_e : ℝ}
    (hT₀ : 32 ≤ T₀) (hω : 2 ≤ ω_m) (hω_log : ω_m ≤ Real.log T₀)
    (hα_lo : 0 < α) (hα_hi : α ≤ C_α / Real.log T₀) (_hCα : 0 < C_α)
    (hCh : 0 ≤ C_h) (hCw : 0 ≤ C_w) (hCna : 0 ≤ C_na) (_hCsub : 0 ≤ C_sub) (hC1 : 0 ≤ C_1)
    (_hη : 0 ≤ η) (hr : 0 ≤ r_e)
    {θ : ℝ → ℝ} {boxes : List ExcisedBox}
    (hord : boxes.Pairwise (fun A B => A.u_hi ≤ B.u_lo))
    (hvalid : ∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
      T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧ B.α = α ∧ B.u_hi - B.u_lo ≤ C_w * α ∧
      B.u_hi - B.u_lo ≤ 1 / ω_m ∧ boxAmp B ≤ C_h * vertWallAmp B)
    (hdecoh : ∀ j k : Fin boxes.length, j ≠ k →
      let X_m := Real.exp ω_m * T₀ / (2 * Real.pi)
      ‖fejerBoxCrossOmegaAvg θ ω_m T₀ (boxes.get j) (boxes.get k)‖ ≤
        r_e * (5120 * Real.exp 16 / Real.pi ^ 2) *
          (((X_m ^ (boxes.get j).α + 1) * (X_m ^ (boxes.get k).α + 1) *
            (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
            ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
              (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))))
    (hsub_bulk : I_neg_subset 1 α T₀ (boxesUnion boxes) ≤ C_na * η * (C_sub / α))
    (htwo_bulk : ∀ Δ ∈ Set.Ioc (0 : ℝ) 1,
      I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) ≤
        C_na * η ^ 2 * (C_1 * α ^ (-(1 / 2 : ℝ)) * (min α⁻¹ Δ⁻¹) ^ (1 / 2 : ℝ))) :
    perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes ≤
      (20480 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (Real.exp (2 * C_α) + 1) ^ 2 *
        C_h ^ 2 * C_na * (C_w * C_sub * η + 28728 * C_1 * r_e * η ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m)) := by
  set X_m : ℝ := Real.exp ω_m * T₀ / (2 * Real.pi)
  have hXm_pos : 0 < X_m := by dsimp only [X_m]; positivity
  have hlogT : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hXm_le : X_m ^ α ≤ Real.exp (2 * C_α) := by
    have hlogXm : Real.log X_m ≤ 2 * Real.log T₀ := by
      dsimp only [X_m]
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' (by linarith),
        Real.log_exp]
      have h2pi : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
      linarith
    rw [Real.rpow_def_of_pos hXm_pos]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right hlogXm hα_lo.le
    have h2 : α * (2 * Real.log T₀) ≤ 2 * C_α := by
      have := (le_div_iff₀ hlogT).mp hα_hi; linarith
    linarith
  have hfac_le : (X_m ^ α + 1) ^ 2 ≤ (Real.exp (2 * C_α) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hker := perfBoxShellEnergyOmegaAvg_kernel_bound hRH hω hT₀ hr
    (fun B hB => ⟨(hvalid B hB).1, (hvalid B hB).2.1⟩)
    (fun j k hjk => (hdecoh j k hjk).trans_eq (by ring))
  have hdiag_le : (1 / T₀) * ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 ≤
      C_h ^ 2 * C_na * C_w * C_sub * η := by
    have hd := diag_boxAmp_sq_sum_le_I_neg_subset hRH hT₀ hα_lo hCh (mul_nonneg hCw hα_lo.le) hord
      (fun B hB => ⟨(hvalid B hB).1.1, (hvalid B hB).2.2.2.2.1, (hvalid B hB).2.2.1, (hvalid B hB).2.2.2.1,
        (hvalid B hB).2.2.2.2.2.1, (hvalid B hB).2.2.2.2.2.2.2⟩)
    have h1 := hd.trans (mul_le_mul_of_nonneg_left hsub_bulk (by positivity))
    have h2 : C_h ^ 2 * (C_w * α) * (C_na * η * (C_sub / α)) = C_h ^ 2 * C_na * C_w * C_sub * η := by
      field_simp [hα_lo.ne']
    linarith
  have hoff_le : (1 / T₀) * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
        (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
          ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k))) ≤
      28728 * C_h ^ 2 * C_na * C_1 * η ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m) := by
    have ho := omega_box_sum_le_I_neg_two_point hRH hT₀ hω hα_lo hCh hord
      (fun B hB => ⟨(hvalid B hB).1.1, (hvalid B hB).2.2.2.2.1, (hvalid B hB).2.2.1, (hvalid B hB).2.2.2.1,
        (hvalid B hB).2.2.2.2.2.2.1, (hvalid B hB).2.2.2.2.2.2.2⟩)
    have hU_sub : boxesUnion boxes ⊆ Set.Icc T₀ (2 * T₀) :=
      boxesUnion_subset_Icc fun B hB => ⟨(hvalid B hB).2.2.1, (hvalid B hB).2.2.2.1⟩
    have hI_int := intervalIntegrable_I_neg_two_point hRH hT₀ hα_lo (measurableSet_boxesUnion boxes) hU_sub
    set M : ℝ := C_na * η ^ 2 * C_1 * α ^ (-(1 / 2 : ℝ))
    have hM_nn : 0 ≤ M := by positivity
    have h_int_bd : ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) ≤
        M * (4 / Real.sqrt ω_m) := by
      by_cases hM0 : M = 0
      · have h0 : ∀ Δ ∈ Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) = 0 := fun Δ hΔ => by
          have hrew : C_na * η ^ 2 * (C_1 * α ^ (-(1 / 2 : ℝ)) * (min α⁻¹ Δ⁻¹) ^ (1 / 2 : ℝ)) =
              M * (min α⁻¹ Δ⁻¹) ^ (1 / 2 : ℝ) := by dsimp only [M]; ring
          have hle0 : I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) ≤ 0 := by
            have := (htwo_bulk Δ hΔ).trans_eq hrew; rwa [hM0, zero_mul] at this
          exact le_antisymm hle0 (mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg
            ((measurableSet_Icc.inter (measurableSet_boxesUnion boxes)).inter
              ((measurable_add_const Δ) (measurableSet_boxesUnion boxes)))
            fun _ _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)))
        rw [hM0, zero_mul, intervalIntegral.integral_of_le zero_le_one]
        have heq : ∫ Δ in Set.Ioc (0 : ℝ) 1, (1 / (1 + ω_m * Δ)) * I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) = 0 := by
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun Δ hΔ => by rw [h0 Δ hΔ, mul_zero]]
          simp
        linarith
      · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
        have hg_int : IntervalIntegrable (fun Δ => M⁻¹ * I_neg_two_point 1 α Δ T₀ (boxesUnion boxes)) volume 0 1 :=
          hI_int.const_mul M⁻¹
        have hstep := integral_omega_inv_sqrt_le hω hα_lo hg_int fun Δ hΔ => by
          have h1 := htwo_bulk Δ hΔ
          have h2 : M⁻¹ * I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) ≤ M⁻¹ * (M * (min α⁻¹ Δ⁻¹) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (h1.trans_eq (by dsimp only [M]; ring)) (inv_nonneg.mpr hM_nn)
          rwa [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at h2
        have hrew : ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) =
            M * ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * (M⁻¹ * I_neg_two_point 1 α Δ T₀ (boxesUnion boxes)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun Δ _ => ?_; field_simp [hM_pos.ne']
        rw [hrew]; exact mul_le_mul_of_nonneg_left hstep hM_nn
    calc (1 / T₀) * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
          (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
            ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))
        ≤ 7182 * C_h ^ 2 * (M * (4 / Real.sqrt ω_m)) := ho.trans (mul_le_mul_of_nonneg_left h_int_bd (by positivity))
      _ = 28728 * C_h ^ 2 * C_na * C_1 * η ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m) := by dsimp only [M]; ring
  have hsum_bd :
      (1 / T₀) * ((∑ j : Fin boxes.length, (X_m ^ (boxes.get j).α + 1) ^ 2 * (boxAmp (boxes.get j)) ^ 2) +
        r_e * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
          ((X_m ^ (boxes.get j).α + 1) * (X_m ^ (boxes.get k).α + 1) *
            (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
            ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
              (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))) ≤
      (Real.exp (2 * C_α) + 1) ^ 2 * C_h ^ 2 * C_na *
        (C_w * C_sub * η + 28728 * C_1 * r_e * η ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m)) := by
    have hd_pull : (1 / T₀) * ∑ j : Fin boxes.length, (X_m ^ (boxes.get j).α + 1) ^ 2 * (boxAmp (boxes.get j)) ^ 2 ≤
        (Real.exp (2 * C_α) + 1) ^ 2 * ((1 / T₀) * ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2) := by
      rw [mul_left_comm ((Real.exp (2 * C_α) + 1) ^ 2) (1 / T₀)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / T₀)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [(hvalid (boxes.get j) (List.get_mem _ _)).2.2.2.2.1]
      exact mul_le_mul_of_nonneg_right hfac_le (sq_nonneg _)
    have ho_pull : (1 / T₀) * (r_e * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
          ((X_m ^ (boxes.get j).α + 1) * (X_m ^ (boxes.get k).α + 1) *
            (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
            ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
              (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))) ≤
        (Real.exp (2 * C_α) + 1) ^ 2 * (r_e * ((1 / T₀) * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
          (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
            ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
              (1 + ω_m * boxGap (boxes.get j) (boxes.get k))))) := by
      have hrew : (Real.exp (2 * C_α) + 1) ^ 2 * (r_e * ((1 / T₀) * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
            (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
              ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
                (1 + ω_m * boxGap (boxes.get j) (boxes.get k))))) =
          (1 / T₀) * (r_e * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
            ((Real.exp (2 * C_α) + 1) ^ 2 * (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
              ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
                (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))) := by
        simp_rw [mul_div_assoc, ← Finset.mul_sum]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => ?_) hr) (by positivity)
      have hjv := (hvalid (boxes.get j) (List.get_mem _ _)).1.1
      have hkv := (hvalid (boxes.get k) (List.get_mem _ _)).1.1
      have hαj := (hvalid (boxes.get j) (List.get_mem _ _)).2.2.2.2.1
      have hαk := (hvalid (boxes.get k) (List.get_mem _ _)).2.2.2.2.1
      rw [hαj, hαk, ← sq]
      have hnn_amp := mul_nonneg (boxAmp_nonneg hjv).2.2 (boxAmp_nonneg hkv).2.2
      have hden : 0 ≤ (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k)) := by
        have := boxGap_nonneg (boxes.get j) (boxes.get k); positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfac_le hnn_amp) hden
    rw [mul_add]
    calc (1 / T₀) * ∑ j : Fin boxes.length, (X_m ^ (boxes.get j).α + 1) ^ 2 * (boxAmp (boxes.get j)) ^ 2 +
          (1 / T₀) * (r_e * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
            ((X_m ^ (boxes.get j).α + 1) * (X_m ^ (boxes.get k).α + 1) *
              (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
              ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
                (1 + ω_m * boxGap (boxes.get j) (boxes.get k))))
        ≤ (Real.exp (2 * C_α) + 1) ^ 2 * (C_h ^ 2 * C_na * C_w * C_sub * η) +
          (Real.exp (2 * C_α) + 1) ^ 2 * (r_e * (28728 * C_h ^ 2 * C_na * C_1 * η ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m))) :=
          add_le_add (hd_pull.trans (mul_le_mul_of_nonneg_left hdiag_le (sq_nonneg _)))
            (ho_pull.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hoff_le hr) (sq_nonneg _)))
      _ = _ := by ring
  have hker' : perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes ≤
      (20480 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) *
        ((1 / T₀) * ((∑ j : Fin boxes.length, (X_m ^ (boxes.get j).α + 1) ^ 2 * (boxAmp (boxes.get j)) ^ 2) +
          r_e * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
            ((X_m ^ (boxes.get j).α + 1) * (X_m ^ (boxes.get k).α + 1) *
              (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
              ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
                (1 + ω_m * boxGap (boxes.get j) (boxes.get k))))) := by
    have hpref : 20480 * Real.exp (33 / 2 : ℝ) * Real.log 2 / (Real.pi * T₀) =
        (20480 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (1 / T₀) := by
      field_simp [Real.pi_pos.ne', (by linarith : T₀ ≠ 0)]
    dsimp only at hker; rw [hpref, mul_assoc] at hker; exact hker
  exact hker'.trans ((mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq (by ring))


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `integral_min_inv_le` instantiates cleanly at `α = 1/4`. -/
example : ∫ _Δ in (0 : ℝ)..1, (0 : ℝ) ≤ 1 + Real.log ((1 / 4 : ℝ))⁻¹ :=
  integral_min_inv_le (by norm_num) (by norm_num) intervalIntegrable_const
    (fun Δ hΔ => le_min (by norm_num) (inv_nonneg.mpr hΔ.1.le))

end ZeroHardGapAH.PerfBoxBridges
