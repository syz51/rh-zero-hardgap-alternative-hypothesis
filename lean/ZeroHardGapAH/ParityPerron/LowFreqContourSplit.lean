/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.LowFreqAndMirrorBounds
import ZeroHardGapAH.ParityPerron.PerforatedParityResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Macro-Band Low-Frequency Contour Split

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
Assembles `ExactMellinPerron` (`Re(s) = 5/4`) + `InvZetaAndMellinTails` (ray tails) +
`LowFreqAndMirrorBounds` (central shift `5/4 → 9/16` & right-edge mirror) +
`ChiRightStripAndLowerCap` (lower cap at `u = T₀`) + `UpperCapAndLeftEdge` (upper cap at `u = T_U'`
& exponential-decay left edge `Re = 1/2 - c_L`) + `PerforatedParityContour` /
`PerforatedParityResidual` (perforated tiny-box Cauchy shift & `η_s → 0⁺` residual annihilation)
with **exact algebraic cancellation** of the `[9/16, 5/4]` `+invZeta` segment at `u = T₀` to prove
`macro_low_freq_l2_from_contour`: an explicit 10-term `L²` split bounding
`(1 / π) ∫_0^{T_U^*} ‖F_mac(t)‖² dt` for downstream vanishing in `LowFreqContourVanishing`!
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Reusable Continuity & Algebraic Split Lemmas -/

private lemma continuous_mellin_line_integral {Δ a b r u₁ u₂ : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ b - a)
    (hu : u₁ ≤ u₂) {g : ℝ → ℂ} {γ : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc u₁ u₂)) (hγ : ContinuousOn γ (Set.Icc u₁ u₂)) :
    Continuous (fun t : ℝ => ∫ x in u₁..u₂, g x * shortIntervalMellinKernel Δ a b (macroBump a b r) t (γ x)) := by
  have hab : a ≤ b := by linarith
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := u₁) (b := u₂)).exists_bound_of_continuousOn
    (hg.mul ((differentiable_shortIntervalDiffFactor Δ).continuous.comp_continuousOn hγ))
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := u₁) (b := u₂)).exists_bound_of_continuousOn
    (Complex.continuous_re.comp_continuousOn hγ)
  set C_bd : ℝ := max M₁ 0 * (Real.exp (max M₂ 0 * max |a| |b|) * (b - a))
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => C_bd) ?_ ?_
    (intervalIntegrable_const (μ := volume)) ?_
  · intro t
    have hK_c := (differentiable_shortIntervalMellinKernel (Δ := Δ) hab zero_le_one
      (continuous_macroBump hr h2r).aestronglyMeasurable (fun y _ => by
        have h := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r; rw [abs_of_nonneg h.1]; exact h.2) t).continuous
    exact ((hg.mul (hK_c.comp_continuousOn hγ)).mono
      (by rw [Set.uIoc_of_le hu]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
  · intro t; refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le hu] at hx
    have hxI : x ∈ Set.Icc u₁ u₂ := Set.Ioc_subset_Icc_self hx
    unfold shortIntervalMellinKernel bumpMellinTransform
    rw [← mul_assoc, norm_mul]
    have h1 : ‖g x * shortIntervalDiffFactor Δ (γ x)‖ ≤ max M₁ 0 := (hM₁ x hxI).trans (le_max_left _ _)
    have hre : |(γ x).re| ≤ max M₂ 0 := (by simpa [Real.norm_eq_abs] using hM₂ x hxI : |(γ x).re| ≤ M₂).trans (le_max_left _ _)
    have h2 : ‖∫ y in a..b, (macroBump a b r y : ℂ) * Complex.exp ((γ x - (t : ℂ) * Complex.I) * (y : ℂ))‖ ≤
        Real.exp (max M₂ 0 * max |a| |b|) * (b - a) := by
      have hc := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (C := Real.exp (max M₂ 0 * max |a| |b|))
        (f := fun y : ℝ => (macroBump a b r y : ℂ) * Complex.exp ((γ x - (t : ℂ) * Complex.I) * (y : ℂ))) fun y hy => by
          rw [Set.uIoc_of_le hab] at hy
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
              show ((γ x - (t : ℂ) * Complex.I) * (y : ℂ)).re = (γ x).re * y by simp]
          have hmb := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r
          rw [abs_of_nonneg hmb.1]
          have hy_abs : |y| ≤ max |a| |b| := abs_le.mpr
            ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hy.1],
             by linarith [le_abs_self b, le_max_right |a| |b|, hy.2]⟩
          have hsy : (γ x).re * y ≤ max M₂ 0 * max |a| |b| :=
            (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hre hy_abs (abs_nonneg _) (le_max_right _ _))
          exact (mul_le_mul hmb.2 (Real.exp_le_exp.mpr hsy) (Real.exp_pos _).le zero_le_one).trans (by rw [one_mul])
      rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hc
    exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
  · refine Eventually.of_forall fun x _ => ?_
    unfold shortIntervalMellinKernel bumpMellinTransform
    refine continuous_const.mul (continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (t : ℝ) (y : ℝ) => (macroBump a b r y : ℂ) * Complex.exp ((γ x - (t : ℂ) * Complex.I) * (y : ℂ))) ?_ a b))
    exact (Complex.continuous_ofReal.comp ((continuous_macroBump hr h2r).comp continuous_snd)).mul (by fun_prop)

private lemma continuous_parityPerfBoxSum (hRH : RiemannHypothesis) {θ₀ Δ a b r : ℝ}
    (hr : 0 < r) (h2r : 2 * r ≤ b - a) :
    ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ), 12 ≤ T₁ → PerforatedConfig 0 (fun _ => θ₀) T₁ T₂ boxes →
      Continuous (fun t : ℝ => parityPerfBoxSum θ₀ Δ a b r t boxes) := by
  intro boxes; induction boxes with
  | nil => intro _ _ _ _; unfold parityPerfBoxSum; simp [continuous_const]
  | cons B rest ih =>
    intro T₁ T₂ h12 hcfg
    obtain ⟨hT₁B, hBv, _, _, _, hrest⟩ := hcfg
    obtain ⟨hα0, _, hlu, hζ_lo, hζ_hi⟩ := hBv
    have h12_lo : 12 ≤ B.u_lo := h12.trans hT₁B
    have h12_hi : 12 ≤ B.u_hi := h12_lo.trans hlu.le
    have hfac_v : ∀ (σ : ℝ), σ ≠ 1 / 2 → ContinuousOn (fun u : ℝ =>
        invZeta ((σ : ℂ) + (u : ℂ) * Complex.I) -
        F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 * invZeta ((σ : ℂ) + (u : ℂ) * Complex.I))
        (Set.Icc B.u_lo B.u_hi) := fun σ hne => by
      have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hζ_ne : ∀ u ∈ Set.Icc B.u_lo B.u_hi, riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun u hu => by
        by_cases hp : 0 < σ
        · exact riemannZeta_ne_zero_off_half hRH (by simp [hp]) (by simpa using hne) (by simp; linarith [hu.1])
        · rw [zeta_eq_chiFE_mul (by simp; linarith [hu.1])]
          exact mul_ne_zero (chiFE_ne_zero (by simp; linarith [hu.1])) (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
      have hinv : ContinuousOn (fun u : ℝ => invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc B.u_lo B.u_hi) := by
        refine ContinuousOn.congr (f := fun u : ℝ => (riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹) ?_
          (fun (u : ℝ) hu => invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith [hu.1])))
        exact ContinuousOn.inv₀ (fun u hu => (differentiableAt_riemannZeta
          (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt.comp_continuousWithinAt hline.continuousWithinAt) hζ_ne
      have hχ : ContinuousOn (fun u : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc B.u_lo B.u_hi) := fun u hu =>
        (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt.comp_continuousWithinAt hline.continuousWithinAt
      exact hinv.sub ((continuousOn_const.mul (hχ.pow 2)).mul hinv)
    have hfac_h : ∀ (u : ℝ), 12 ≤ u → riemannZeta (sline u) ≠ 0 → ContinuousOn (fun σ : ℝ =>
        invZeta ((σ : ℂ) + (u : ℂ) * Complex.I) -
        F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 * invZeta ((σ : ℂ) + (u : ℂ) * Complex.I))
        (Set.Icc (1 / 2 - B.α) (1 / 2 + B.α)) := fun u hu12 hζu => by
      have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) := Complex.continuous_ofReal.add continuous_const
      have hζ_ne : ∀ σ ∈ Set.Icc (1 / 2 - B.α) (1 / 2 + B.α), riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun σ _ => by
        by_cases hh : σ = 1 / 2
        · subst hh; simpa [sline] using hζu
        · by_cases hp : 0 < σ
          · exact riemannZeta_ne_zero_off_half hRH (by simp [hp]) (by simpa using hh) (by simp; linarith)
          · rw [zeta_eq_chiFE_mul (by simp; linarith)]
            exact mul_ne_zero (chiFE_ne_zero (by simp; linarith)) (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
      have hinv : ContinuousOn (fun σ : ℝ => invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 2 - B.α) (1 / 2 + B.α)) := by
        refine ContinuousOn.congr (f := fun σ : ℝ => (riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹) ?_
          (fun (σ : ℝ) _ => invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith)))
        exact ContinuousOn.inv₀ (fun σ _ => (differentiableAt_riemannZeta
          (ne_one_of_im_ne_zero (by simp; linarith))).continuousAt.comp_continuousWithinAt hline.continuousWithinAt) hζ_ne
      have hχ : ContinuousOn (fun σ : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 2 - B.α) (1 / 2 + B.α)) := fun σ _ =>
        (chiFE_analyticAt (by simp; linarith)).continuousAt.comp_continuousWithinAt hline.continuousWithinAt
      exact hinv.sub ((continuousOn_const.mul (hχ.pow 2)).mul hinv)
    have hB_cont : Continuous (fun t => parityBoxContour θ₀ Δ a b r t B) := by
      unfold parityBoxContour parityCPIntegrand
      refine continuous_const.mul ((((continuous_mellin_line_integral hr h2r hlu.le (hfac_v (1 / 2 + B.α) (by linarith))
        (by fun_prop : Continuous (fun u : ℝ => ((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)).continuousOn).sub
        (continuous_mellin_line_integral hr h2r hlu.le (hfac_v (1 / 2 - B.α) (by linarith))
          (by fun_prop : Continuous (fun u : ℝ => ((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)).continuousOn)).add
        (continuous_const.mul (continuous_mellin_line_integral hr h2r (by linarith) (hfac_h B.u_hi h12_hi hζ_hi)
          (Complex.continuous_ofReal.add continuous_const).continuousOn))).sub
        (continuous_const.mul (continuous_mellin_line_integral hr h2r (by linarith) (hfac_h B.u_lo h12_lo hζ_lo)
          (Complex.continuous_ofReal.add continuous_const).continuousOn)))
    unfold parityPerfBoxSum; simp only [List.map_cons, List.sum_cons]
    exact hB_cont.add (ih B.u_hi T₂ h12_hi hrest)

set_option maxHeartbeats 400000 in
/-- **Exact 13-Term Perforated Parity Contour Identity (Zero `∂̄` Bulk, Exact `u = T₀` Cancellation):**
Splits `F_mac t` on `Re = 5/4` into 10 fixed terms (`T_neg, T_pos, V_cent, C_bot, M_right, L_edge,
U_cap, L_cap_left, L_cap_mir, BoxSum`) plus 3 `η_s`-vanishing terms (`PerfRes, Neck_top, Neck_bot`),
cancelling `± (I/(2π)) ∫_{9/16}^{5/4} invZeta(σ + i T₀) K dσ` identically! -/
private lemma parity_contour_pointwise_split (hRH : RiemannHypothesis) (c_L : ℕ) (hcL : 1 ≤ c_L)
    {θ₀ Δ a b r t T₀ T_U' η_s : ℝ} (hΔ : 0 < Δ) (hr : 0 < r) (h2r : 2 * r ≤ b - a) (ha0 : 0 ≤ a)
    (hT₀12 : 12 ≤ T₀) (hTT : T₀ ≤ T_U') (hη0 : 0 < η_s) (hη8 : η_s < 1 / 8)
    (hζ_T₀ : riemannZeta (sline T₀) ≠ 0) (hζ_TU' : riemannZeta (sline T_U') ≠ 0)
    {boxes : List ExcisedBox} (hcfg : PerforatedConfig 0 (fun _ => θ₀) T₀ T_U' boxes) :
    ∫ y in a..b, (macroBump a b r y : ℂ) * (mobiusMultSum Δ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
      ((1 / (2 * Real.pi) : ℂ) * ∫ u in Set.Iic (-T₀),
          (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) +
      ((1 / (2 * Real.pi) : ℂ) * ∫ u in Set.Ioi T_U',
          (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) +
      ((1 / (2 * Real.pi) : ℂ) * ∫ u in (-T₀)..T₀,
          invZeta ((9 / 16 : ℂ) + (u : ℂ) * Complex.I) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)) +
      ((1 / (2 * Real.pi) : ℂ) * (Complex.I * ∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
          invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) - (T₀ : ℂ) * Complex.I))) +
      ((1 / (2 * Real.pi) : ℂ) * ∫ u in T₀..T_U',
          (F0Phase (fun _ => θ₀) 0 * chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 *
            invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) +
      ((1 / (2 * Real.pi) : ℂ) * ∫ u in T₀..T_U',
          parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
      ((Complex.I / (2 * Real.pi)) * ∫ σ in (1 / 2 - (c_L : ℝ))..(5 / 4 : ℝ),
          parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (T_U' : ℂ) * Complex.I)) +
      ((Complex.I / (2 * Real.pi)) * ∫ σ in (1 / 2 - (c_L : ℝ))..(9 / 16 : ℝ),
          parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) -
      ((Complex.I / (2 * Real.pi)) * ∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
          (F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 *
            invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) +
      parityPerfBoxSum θ₀ Δ a b r t boxes +
      parityPerfResidual θ₀ Δ a b r t η_s T₀ T_U' boxes +
      parityHorNeck θ₀ Δ a b r t η_s T_U' -
      parityHorNeck θ₀ Δ a b r t η_s T₀ := by
  have h54_ne1 : ∀ u : ℝ, ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ≠ 1 := fun u h => by
    have := congrArg Complex.re h; simp at this; norm_num at this
  have hmel := fourier_macroBump_mobiusMultSum_eq_mellin (t := t) hΔ hr h2r ha0
  let g54 : ℝ → ℂ := fun u => (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
    shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)
  have hg54_int : Integrable g54 volume := by
    have h54 : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; rfl
    have hK_int : Integrable (fun u : ℝ =>
        shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) volume := by
      simpa only [h54] using integrable_shortIntervalMellinKernel_macroBump (Δ := Δ) (a := a) (b := b) (r := r) (t := t)
        (σ := 5 / 4) hΔ.le hr h2r
    have hζ_cont : Continuous (fun u : ℝ => (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹) :=
      Continuous.inv₀ (continuous_iff_continuousAt.mpr fun u =>
        ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta (h54_ne1 u)).continuousAt
          ((by fun_prop : Continuous (fun v : ℝ => (5 / 4 : ℂ) + (v : ℂ) * Complex.I)).continuousAt))
        fun u => riemannZeta_ne_zero_of_one_le_re (by simp; norm_num)
    exact (hK_int.norm.const_mul 5).mono' (hζ_cont.aestronglyMeasurable.mul hK_int.aestronglyMeasurable)
      (Eventually.of_forall fun u => by
        dsimp only [g54]; rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_inv_riemannZeta_le_five (by simp)) (norm_nonneg _))
  -- Split `∫ u : ℝ, g54 u` into `Iic (-T₀) ∪ Ioc (-T₀) T₀ ∪ Ioc T₀ T_U' ∪ Ioi T_U'`!
  have hsplit_R : ∫ u : ℝ, g54 u =
      (∫ u in Set.Iic (-T₀), g54 u) + (∫ u in (-T₀)..T₀, g54 u) +
      (∫ u in T₀..T_U', g54 u) + (∫ u in Set.Ioi T_U', g54 u) := by
    have h1 : ∫ u : ℝ, g54 u = (∫ u in Set.Iic (-T₀), g54 u) + ∫ u in Set.Ioi (-T₀), g54 u := by
      rw [← MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg54_int.integrableOn hg54_int.integrableOn, Set.Iic_union_Ioi, MeasureTheory.setIntegral_univ]
    have h2 : ∫ u in Set.Ioi (-T₀), g54 u = (∫ u in Set.Ioc (-T₀) T₀, g54 u) + ∫ u in Set.Ioi T₀, g54 u := by
      rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        hg54_int.integrableOn hg54_int.integrableOn, Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
    have h3 : ∫ u in Set.Ioi T₀, g54 u = (∫ u in Set.Ioc T₀ T_U', g54 u) + ∫ u in Set.Ioi T_U', g54 u := by
      rw [← MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        hg54_int.integrableOn hg54_int.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hTT]
    rw [intervalIntegral.integral_of_le (by linarith : -T₀ ≤ T₀), intervalIntegral.integral_of_le hTT]
    linear_combination h1 + h2 + h3
  have hg54_inv : ∀ u : ℝ, g54 u = invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) *
      shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) := fun u => by
    dsimp only [g54]; rw [invZeta_eq_inv (h54_ne1 u)]
  have hcent := central_band_cauchy_shift_eq hRH (Δ := Δ) (a := a) (b := b) (r := r) (t := t) (T₀ := T₀) hr h2r
  have hcent_eq : ∫ u in (-T₀)..T₀, g54 u = ∫ u in (-T₀)..T₀, invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) *
      shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) :=
    intervalIntegral.integral_congr fun u _ => hg54_inv u
  have hhi_split : ∫ u in T₀..T_U', g54 u =
      (∫ u in T₀..T_U', parityCPIntegrand θ₀ Δ a b r t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) +
      (∫ u in T₀..T_U', (F0Phase (fun _ => θ₀) 0 * chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 *
          invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
        shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) := by
    have hi1 : IntervalIntegrable (fun u => parityCPIntegrand θ₀ Δ a b r t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) volume T₀ T_U' :=
      ContinuousOn.intervalIntegrable_of_Icc hTT fun u hu =>
        (parityCPIntegrand_holomorphic_off_half hRH hr h2r (by simp; norm_num) (by simp; linarith [hu.1])).continuousAt.comp_continuousWithinAt
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt
    have hi2 : IntervalIntegrable (fun u : ℝ => (F0Phase (fun _ => θ₀) 0 * chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 *
        invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
        shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) volume T₀ T_U' := by
      have hfun : (fun u : ℝ => (F0Phase (fun _ => θ₀) 0 * chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 *
          invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) =
        fun u : ℝ => g54 u - parityCPIntegrand θ₀ Δ a b r t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) := by
        ext u; rw [hg54_inv u]; unfold parityCPIntegrand; ring
      rw [hfun]; exact (hg54_int.intervalIntegrable (a := T₀) (b := T_U')).sub hi1
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun u _ => by rw [hg54_inv u]; unfold parityCPIntegrand; ring
  have hperf := perforated_parity_contour_identity hRH c_L hcL (θ₀ := θ₀) (Δ := Δ) (a := a) (b := b) (r := r) (t := t)
    (η_s := η_s) hr h2r hη0 hη8 boxes T₀ T_U' hT₀12 hcfg
  -- Reconstruct full horizontal edges `parityHorCut + neck = full integral` at `T_U'` and `T₀`!
  have hcL1 : (1 : ℝ) ≤ (c_L : ℝ) := by exact_mod_cast hcL
  have hcut_full : ∀ (u : ℝ), 12 ≤ u → riemannZeta (sline u) ≠ 0 →
      (Complex.I / (2 * Real.pi)) * parityHorCut c_L θ₀ Δ a b r t η_s u =
        (Complex.I / (2 * Real.pi)) * (∫ σ in (1 / 2 - (c_L : ℝ))..(5 / 4 : ℝ),
          parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) -
        parityHorNeck θ₀ Δ a b r t η_s u := fun u hu hζu => by
    have hc := continuousOn_parityCP_hor_zeroFree hRH (θ₀ := θ₀) (Δ := Δ) (a := a) (b := b) (r := r) (t := t)
      hr h2r (by linarith) hζu (1 / 2 - (c_L : ℝ)) (5 / 4)
    have hi1 : IntervalIntegrable (fun σ => parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I))
        volume (1 / 2 - (c_L : ℝ)) (1 / 2 - η_s) :=
      (hc.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable (fun σ => parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I))
        volume (1 / 2 - η_s) (1 / 2 + η_s) :=
      (hc.mono (Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hi3 : IntervalIntegrable (fun σ => parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I))
        volume (1 / 2 + η_s) (5 / 4) :=
      (hc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    unfold parityHorCut parityHorNeck
    linear_combination (Complex.I / (2 * Real.pi)) * hsp1 + (Complex.I / (2 * Real.pi)) * hsp2
  -- Split `∫_{1/2 - c_L}^{5/4} parityCPIntegrand(σ + i T₀)` at `σ = 9/16` and separate `invZeta` vs mirror!
  have hT₀_full := hcut_full T₀ hT₀12 hζ_T₀
  have hTU'_full := hcut_full T_U' (hT₀12.trans hTT) hζ_TU'
  have hT₀_split : ∫ σ in (1 / 2 - (c_L : ℝ))..(5 / 4 : ℝ), parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (T₀ : ℂ) * Complex.I) =
      (∫ σ in (1 / 2 - (c_L : ℝ))..(9 / 16 : ℝ), parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) +
      (∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ), invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I) *
        shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) -
      (∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ), (F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 *
        invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) *
        shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) := by
    have hc := continuousOn_parityCP_hor_zeroFree hRH (θ₀ := θ₀) (Δ := Δ) (a := a) (b := b) (r := r) (t := t)
      hr h2r (by linarith) hζ_T₀ (1 / 2 - (c_L : ℝ)) (5 / 4)
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Set.Icc_subset_Icc le_rfl (by norm_num : (9 / 16 : ℝ) ≤ 5 / 4))).intervalIntegrable_of_Icc (μ := volume) (by linarith))
      ((hc.mono (Set.Icc_subset_Icc (by linarith : (1 / 2 - (c_L : ℝ)) ≤ 9 / 16) le_rfl)).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
    have hinv_int : IntervalIntegrable (fun σ => invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I) *
        shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) volume (9 / 16) (5 / 4) := by
      have hK_c := (differentiable_shortIntervalMellinKernel (Δ := Δ) (a := a) (b := b) (by linarith) zero_le_one
        (continuous_macroBump hr h2r).aestronglyMeasurable (fun y _ => by
          have h := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r; rw [abs_of_nonneg h.1]; exact h.2) t).continuous
      have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (T₀ : ℂ) * Complex.I) := Complex.continuous_ofReal.add continuous_const
      have hζ_c : ContinuousOn (fun σ : ℝ => invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) (Set.Icc (9 / 16) (5 / 4)) :=
        (differentiableOn_invZeta_half_gt hRH).continuousOn.comp hline.continuousOn fun σ hσ => by simp; linarith [hσ.1]
      exact (hζ_c.mul (hK_c.comp hline).continuousOn).intervalIntegrable_of_Icc (by norm_num)
    have hpar_int : IntervalIntegrable (fun σ => parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) volume (9 / 16) (5 / 4) :=
      (hc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by norm_num)
    have hmir_int : IntervalIntegrable (fun σ : ℝ => (F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 *
        invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) *
        shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) volume (9 / 16) (5 / 4) := by
      have hfun : (fun σ : ℝ => (F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 *
          invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) =
        fun σ : ℝ => invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I) *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I) -
          parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (T₀ : ℂ) * Complex.I) := by
        ext σ; unfold parityCPIntegrand; ring
      rw [hfun]; exact hinv_int.sub hpar_int
    have hsub_eq : ∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ), parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (T₀ : ℂ) * Complex.I) =
        (∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ), invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I) *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) -
        (∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ), (F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 *
          invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_sub hinv_int hmir_int]
      exact intervalIntegral.integral_congr fun σ _ => by unfold parityCPIntegrand; ring
    linear_combination -hsp1 + hsub_eq
  -- Assemble: `± (I/(2π)) ∫_{9/16}^{5/4} invZeta(σ + i T₀) K dσ` CANCELS IDENTICALLY!
  linear_combination hmel + (1 / (2 * Real.pi) : ℂ) * hsplit_R + (1 / (2 * Real.pi) : ℂ) * hcent_eq +
    (1 / (2 * Real.pi) : ℂ) * hcent + (1 / (2 * Real.pi) : ℂ) * hhi_split + hperf - hTU'_full + hT₀_full +
    (Complex.I / (2 * Real.pi)) * hT₀_split

/-! ## 2. Macro-Band Low-Frequency `L²` Contour Split (`macro_low_freq_l2_from_contour`) -/

private lemma norm_sq_sum13_le (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ y₁ y₂ y₃ : ℂ) :
    ‖x₁ + x₂ + x₃ + x₄ + x₅ + x₆ - x₇ + x₈ - x₉ + x₁₀ + y₁ + y₂ - y₃‖ ^ 2 ≤
      20 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 + ‖x₄‖ ^ 2 + ‖x₅‖ ^ 2 +
            ‖x₆‖ ^ 2 + ‖x₇‖ ^ 2 + ‖x₈‖ ^ 2 + ‖x₉‖ ^ 2 + ‖x₁₀‖ ^ 2) +
      6 * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 + ‖y₃‖ ^ 2) := by
  set F : ℂ := x₁ + x₂ + x₃ + x₄ + x₅ + x₆ - x₇ + x₈ - x₉ + x₁₀
  set R : ℂ := y₁ + y₂ - y₃
  have h1 : ‖F + R‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 + 2 * ‖R‖ ^ 2 := by
    have htri := norm_add_le F R
    nlinarith [sq_nonneg (‖F‖ - ‖R‖), pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have hF : ‖F‖ ≤ ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ + ‖x₆‖ + ‖x₇‖ + ‖x₈‖ + ‖x₉‖ + ‖x₁₀‖ := by
    dsimp only [F]
    have := norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ - x₇ + x₈ - x₉) x₁₀
    have := norm_sub_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ - x₇ + x₈) x₉
    have := norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ - x₇) x₈
    have := norm_sub_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) x₇
    have := norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆
    have := norm_add_le (x₁ + x₂ + x₃ + x₄) x₅
    have := norm_add_le (x₁ + x₂ + x₃) x₄
    have := norm_add_le (x₁ + x₂) x₃
    have := norm_add_le x₁ x₂
    linarith
  have hR : ‖R‖ ≤ ‖y₁‖ + ‖y₂‖ + ‖y₃‖ := by
    dsimp only [R]; linarith [norm_sub_le (y₁ + y₂) y₃, norm_add_le y₁ y₂]
  have hcs10 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : ℝ,
      (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀) ^ 2 ≤
      10 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 + a₆ ^ 2 + a₇ ^ 2 + a₈ ^ 2 + a₉ ^ 2 + a₁₀ ^ 2) := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀
    have h5 : ∀ u₁ u₂ u₃ u₄ u₅ : ℝ, (u₁ + u₂ + u₃ + u₄ + u₅) ^ 2 ≤ 5 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2 + u₅ ^ 2) :=
      fun u₁ u₂ u₃ u₄ u₅ => by
        nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg (u₁ - u₃), sq_nonneg (u₁ - u₄), sq_nonneg (u₁ - u₅),
          sq_nonneg (u₂ - u₃), sq_nonneg (u₂ - u₄), sq_nonneg (u₂ - u₅),
          sq_nonneg (u₃ - u₄), sq_nonneg (u₃ - u₅), sq_nonneg (u₄ - u₅)]
    nlinarith [h5 a₁ a₂ a₃ a₄ a₅, h5 a₆ a₇ a₈ a₉ a₁₀,
      sq_nonneg ((a₁ + a₂ + a₃ + a₄ + a₅) - (a₆ + a₇ + a₈ + a₉ + a₁₀))]
  have hcs3 : ∀ u₁ u₂ u₃ : ℝ, (u₁ + u₂ + u₃) ^ 2 ≤ 3 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) := fun u₁ u₂ u₃ => by
    nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg (u₁ - u₃), sq_nonneg (u₂ - u₃)]
  have hF2 := (pow_le_pow_left₀ (norm_nonneg _) hF 2).trans (hcs10 _ _ _ _ _ _ _ _ _ _)
  have hR2 := (pow_le_pow_left₀ (norm_nonneg _) hR 2).trans (hcs3 _ _ _)
  have hrew : x₁ + x₂ + x₃ + x₄ + x₅ + x₆ - x₇ + x₈ - x₉ + x₁₀ + y₁ + y₂ - y₃ = F + R := by dsimp [F, R]; ring
  rw [hrew]; linarith

set_option maxHeartbeats 600000 in
theorem macro_low_freq_l2_from_contour (hRH : RiemannHypothesis) (c_L : ℕ) (hcL : 2 ≤ c_L)
    {θ₀ Δ A B r T₀ T_U' T_U_star d M₀ M₁ ε : ℝ}
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hr : 0 < r) (h2r : 2 * r ≤ B - A) (hA0 : 0 ≤ A)
    (hTU : 0 ≤ T_U_star) (hd : 0 < d) (hgap : T_U_star + d ≤ T_U')
    (hT₀12 : 12 ≤ T₀) (hTT : T₀ ≤ T_U')
    (hT₀_lo : 2 * Real.pi * Real.exp (B / 2) ≤ T₀) (hT₀_hi : T₀ ≤ 2 * Real.pi * Real.exp A)
    (hTU'_hi : T_U' ≤ 2 * Real.pi * Real.exp A) (hM₀5 : 5 ≤ M₀) (hM₁5 : 5 ≤ M₁) (hε : 0 < ε)
    (hζ_T₀ : riemannZeta ((1 / 2 : ℂ) + (T₀ : ℂ) * Complex.I) ≠ 0)
    (hζ_TU' : riemannZeta ((1 / 2 : ℂ) + (T_U' : ℂ) * Complex.I) ≠ 0)
    (hbd_T₀ : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4), ‖invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ ≤ M₀)
    (hbd_TU' : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4), ‖invZeta ((σ : ℂ) + (T_U' : ℂ) * Complex.I)‖ ≤ M₁)
    {boxes : List ExcisedBox} (hcfg : PerforatedConfig 0 (fun _ => θ₀) T₀ T_U' boxes)
    (hC1 : (1 / Real.pi) * (T_U_star * ((5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) *
        ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / T₀ ^ 2)) ^ 2) ≤ ε / 400)
    (hC2 : (1 / Real.pi) * (T_U_star * ((5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) *
        ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / d ^ 2)) ^ 2) ≤ ε / 400)
    {C_v C_b : ℝ}
    (hV : ∫ t in (0 : ℝ)..T_U_star, ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in (-T₀)..T₀,
        invZeta ((9 / 16 : ℂ) + (u : ℂ) * Complex.I) *
          shortIntervalMellinKernel Δ A B (macroBump A B r) t ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤ C_v)
    (hC3 : (1 / Real.pi) * C_v ≤ ε / 400)
    (hB : ∫ t in (0 : ℝ)..T_U_star, ‖(1 / (2 * Real.pi) : ℂ) * (Complex.I * ∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
        invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I) *
          shortIntervalMellinKernel Δ A B (macroBump A B r) t ((σ : ℂ) - (T₀ : ℂ) * Complex.I))‖ ^ 2 ≤ C_b)
    (hC4 : (1 / Real.pi) * C_b ≤ ε / 400)
    (hC5 : (1 / Real.pi) * (Real.exp ((5 / 2) * B) * (Real.exp ((5 / 4) * Δ) * Δ) ^ 2 *
        (25 * (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3) / (2 * T₀ ^ 2)) ≤ ε / 400)
    (hC6 : (400 / (2 * Real.pi ^ 2 * (2 * (c_L : ℝ) - 1))) * (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ (2 * c_L) *
        (T_U' / (2 * Real.pi * Real.exp A)) ^ (2 * c_L - 1) ≤ ε / 400)
    (hC7 : (((c_L : ℝ) + 3 / 4) ^ 2 * (2400 * Real.exp (5 / 4)) ^ 2 / (4 * Real.pi ^ 3) *
        (2 * (Real.exp 4 * (1 + ((c_L : ℝ) + 2) ^ 2 / 144) ^ (c_L + 1)) + 4 * Real.exp 8 + 1) ^ 2) *
        T_U_star * M₁ ^ 2 * Real.exp ((5 / 2 : ℝ) * B) / (T_U' ^ 2 * r ^ 4 * d ^ 6) ≤ ε / 400)
    (hC8 : (((c_L : ℝ) + 1 / 16) ^ 2 * (2 * Real.exp (5 / 4)) ^ 2 / (2 * Real.pi ^ 2) *
        (2 * (Real.exp 4 * (1 + ((c_L : ℝ) + 2) ^ 2 / 144) ^ (c_L + 1)) + 4 * Real.exp 8 + 1) ^ 2) *
        (B - A) * M₀ ^ 2 * Real.exp ((9 / 8 : ℝ) * B) / T₀ ^ 2 ≤ ε / 400)
    (hC9 : ((11 / 16 : ℝ) ^ 2 * (2 * Real.exp (5 / 4)) ^ 2 / (2 * Real.pi ^ 2) * (4 * Real.exp 8) ^ 2) *
        (B - A) * M₀ ^ 2 * Real.exp B / T₀ ^ 2 ≤ ε / 400)
    (hC10 : (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star, ‖parityPerfBoxSum θ₀ Δ A B r t boxes‖ ^ 2 ≤ ε / 400) :
    (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star,
      ‖∫ y in A..B, (macroBump A B r y : ℂ) * (mobiusMultSum Δ y : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2 ≤ ε := by
  have hΔ0 : 0 ≤ Δ := hΔ.le
  have hAB : A ≤ B := by linarith
  have hζ_T₀' : riemannZeta (sline T₀) ≠ 0 := by simpa [sline] using hζ_T₀
  have hζ_TU'' : riemannZeta (sline T_U') ≠ 0 := by simpa [sline] using hζ_TU'
  -- Pick one small `η_s ∈ (0, 1/8)` making all 3 `η_s`-vanishing terms `≤ ε / 36`!
  obtain ⟨hres_t, hres_c⟩ := perforated_parity_residual_l2_tendsto_zero hRH hΔ0 hr h2r hTU boxes T₀ T_U' hT₀12 hcfg
  obtain ⟨hntop_t, hntop_c⟩ := parity_hor_neck_l2_tendsto_zero hRH (θ₀ := θ₀) hΔ0 hr h2r hTU (hT₀12.trans hTT) hζ_TU''
  obtain ⟨hnbot_t, hnbot_c⟩ := parity_hor_neck_l2_tendsto_zero hRH (θ₀ := θ₀) hΔ0 hr h2r hTU hT₀12 hζ_T₀'
  have hev_all : ∀ᶠ η_s in 𝓝[>] (0 : ℝ),
      (0 < η_s ∧ η_s < 1 / 8) ∧
      ((1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star, ‖parityPerfResidual θ₀ Δ A B r t η_s T₀ T_U' boxes‖ ^ 2 ≤ ε / 36) ∧
      ((1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star, ‖parityHorNeck θ₀ Δ A B r t η_s T_U'‖ ^ 2 ≤ ε / 36) ∧
      ((1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star, ‖parityHorNeck θ₀ Δ A B r t η_s T₀‖ ^ 2 ≤ ε / 36) ∧
      Continuous (fun t => parityPerfResidual θ₀ Δ A B r t η_s T₀ T_U' boxes) ∧
      Continuous (fun t => parityHorNeck θ₀ Δ A B r t η_s T_U') ∧
      Continuous (fun t => parityHorNeck θ₀ Δ A B r t η_s T₀) := by
    have h1 := (show Tendsto (fun η_s => (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star,
        ‖parityPerfResidual θ₀ Δ A B r t η_s T₀ T_U' boxes‖ ^ 2) (𝓝[>] 0) (𝓝 0) by
      simpa only [mul_zero] using hres_t.const_mul (1 / Real.pi)).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 36))
    have h2 := (show Tendsto (fun η_s => (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star,
        ‖parityHorNeck θ₀ Δ A B r t η_s T_U'‖ ^ 2) (𝓝[>] 0) (𝓝 0) by
      simpa only [mul_zero] using hntop_t.const_mul (1 / Real.pi)).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 36))
    have h3 := (show Tendsto (fun η_s => (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star,
        ‖parityHorNeck θ₀ Δ A B r t η_s T₀‖ ^ 2) (𝓝[>] 0) (𝓝 0) by
      simpa only [mul_zero] using hnbot_t.const_mul (1 / Real.pi)).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 36))
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num), h1, h2, h3, hres_c, hntop_c, hnbot_c]
      with η_s hη hb1 hb2 hb3 hc1 hc2 hc3
    exact ⟨hη, hb1, hb2, hb3, hc1, hc2, hc3⟩
  obtain ⟨η_s, ⟨hη0, hη8⟩, hR1, hR2, hR3, hRc1, hRc2, hRc3⟩ := hev_all.exists
  -- Constants for the 2 tail rays `T_neg` (`u ≤ -T₀`) and `T_pos` (`u > T_U'`)
  set B_neg : ℝ := (5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / T₀ ^ 2)
  set B_pos : ℝ := (5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / d ^ 2)
  -- Name the 8 `L²`-bounded fixed integrands cleanly!
  let f₃ : ℝ → ℂ := fun t => (1 / (2 * Real.pi) : ℂ) * ∫ u in (-T₀)..T₀,
    invZeta ((9 / 16 : ℂ) + (u : ℂ) * Complex.I) * shortIntervalMellinKernel Δ A B (macroBump A B r) t ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)
  let f₄ : ℝ → ℂ := fun t => (1 / (2 * Real.pi) : ℂ) * (Complex.I * ∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
    invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I) * shortIntervalMellinKernel Δ A B (macroBump A B r) t ((σ : ℂ) - (T₀ : ℂ) * Complex.I))
  let f₅ : ℝ → ℂ := fun t => (1 / (2 * Real.pi) : ℂ) * ∫ u in T₀..T_U',
    (F0Phase (fun _ => θ₀) 0 * chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 * invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
      shortIntervalMellinKernel Δ A B (macroBump A B r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)
  let f₆ : ℝ → ℂ := fun t => (1 / (2 * Real.pi) : ℂ) * ∫ u in T₀..T_U',
    parityCPIntegrand θ₀ Δ A B r t (((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)
  let f₇ : ℝ → ℂ := fun t => (Complex.I / (2 * Real.pi)) * ∫ σ in (1 / 2 - (c_L : ℝ))..(5 / 4 : ℝ),
    parityCPIntegrand θ₀ Δ A B r t ((σ : ℂ) + (T_U' : ℂ) * Complex.I)
  let f₈ : ℝ → ℂ := fun t => (Complex.I / (2 * Real.pi)) * ∫ σ in (1 / 2 - (c_L : ℝ))..(9 / 16 : ℝ),
    parityCPIntegrand θ₀ Δ A B r t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)
  let f₉ : ℝ → ℂ := fun t => (Complex.I / (2 * Real.pi)) * ∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
    (F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 * invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) *
      shortIntervalMellinKernel Δ A B (macroBump A B r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)
  let f₁₀ : ℝ → ℂ := fun t => parityPerfBoxSum θ₀ Δ A B r t boxes
  -- Continuity of `F_mac` and `f₃..f₁₀`
  have hFmac_c : Continuous (fun t : ℝ => ∫ y in A..B, (macroBump A B r y : ℂ) * (mobiusMultSum Δ y : ℂ) *
      Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) := by
    set M_s : ℝ := (Nat.floor (Real.exp (B + Δ)) : ℝ)
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => M_s) ?_ ?_ intervalIntegrable_const
      (Eventually.of_forall fun _ _ => continuous_const.mul (by fun_prop))
    · intro t
      exact ((Complex.continuous_ofReal.comp (continuous_macroBump hr h2r)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_mobiusMultSum Δ)).aestronglyMeasurable).mul
        (by fun_prop : Continuous (fun y : ℝ => Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))).aestronglyMeasurable
    · intro t; refine Eventually.of_forall fun y hy => ?_
      rw [Set.uIoc_of_le hAB] at hy
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          show -(Complex.I * (t : ℂ) * (y : ℂ)) = ((-(t * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hmb := macroBump_bounds (a := A) (b := B) (r := r) (y := y) hr h2r
      rw [abs_of_nonneg hmb.1]
      have hms : |mobiusMultSum Δ y| ≤ M_s := (abs_mobiusMultSum_le hΔ0).trans (by
        dsimp only [M_s]; exact_mod_cast Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [hy.2])))
      exact (mul_le_mul hmb.2 hms (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hc3 : Continuous f₃ := continuous_const.mul (continuous_mellin_line_integral hr h2r (by linarith)
    ((differentiableOn_invZeta_half_gt hRH).continuousOn.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun _ _ => by simp; norm_num) (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
  have hc4 : Continuous f₄ := continuous_const.mul (continuous_const.mul (continuous_mellin_line_integral hr h2r (by norm_num)
    ((differentiableOn_invZeta_half_gt hRH).continuousOn.comp (Complex.continuous_ofReal.sub continuous_const).continuousOn
      fun σ hσ => by simp; linarith [hσ.1]) (Complex.continuous_ofReal.sub continuous_const).continuousOn))
  have hc5 : Continuous f₅ := by
    have hline : Continuous (fun u : ℝ => (5 / 4 : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hinv : ContinuousOn (fun u : ℝ => invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ T_U') :=
      (differentiableOn_invZeta_half_gt hRH).continuousOn.comp hline.continuousOn fun _ _ => by simp; norm_num
    have hχ : ContinuousOn (fun u : ℝ => chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ T_U') := fun u hu =>
      (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt.comp_continuousWithinAt hline.continuousWithinAt
    exact continuous_const.mul (continuous_mellin_line_integral hr h2r hTT ((continuousOn_const.mul (hχ.pow 2)).mul hinv) hline.continuousOn)
  have hc6 : Continuous f₆ := by
    set σ : ℝ := 1 / 2 - (c_L : ℝ)
    have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hζ_ne : ∀ u ∈ Set.Icc T₀ T_U', riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun u hu => by
      rw [zeta_eq_chiFE_mul (by simp; linarith [hu.1])]
      exact mul_ne_zero (chiFE_ne_zero (by simp; linarith [hu.1]))
        (riemannZeta_ne_zero_of_one_le_re (by simp [σ]; linarith [show (2 : ℝ) ≤ (c_L : ℝ) by exact_mod_cast hcL]))
    have hinv : ContinuousOn (fun u : ℝ => invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ T_U') :=
      (ContinuousOn.inv₀ (fun u hu => (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt.comp_continuousWithinAt
        hline.continuousWithinAt) hζ_ne).congr (fun u hu => invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith [hu.1])))
    have hχ : ContinuousOn (fun u : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ T_U') := fun u hu =>
      (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt.comp_continuousWithinAt hline.continuousWithinAt
    exact continuous_const.mul (continuous_mellin_line_integral hr h2r hTT (hinv.sub ((continuousOn_const.mul (hχ.pow 2)).mul hinv)) hline.continuousOn)
  have hfac_hor : ∀ (u σ₁ σ₂ : ℝ), 12 ≤ u → riemannZeta (sline u) ≠ 0 → ContinuousOn (fun σ : ℝ =>
      invZeta ((σ : ℂ) + (u : ℂ) * Complex.I) -
      F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 * invZeta ((σ : ℂ) + (u : ℂ) * Complex.I))
      (Set.Icc σ₁ σ₂) := fun u σ₁ σ₂ hu hζu => by
    have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) := Complex.continuous_ofReal.add continuous_const
    have hζ_ne : ∀ σ ∈ Set.Icc σ₁ σ₂, riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun σ _ => by
      by_cases hh : σ = 1 / 2
      · subst hh; simpa [sline] using hζu
      · by_cases hp : 0 < σ
        · exact riemannZeta_ne_zero_off_half hRH (by simp [hp]) (by simpa using hh) (by simp; linarith)
        · rw [zeta_eq_chiFE_mul (by simp; linarith)]
          exact mul_ne_zero (chiFE_ne_zero (by simp; linarith)) (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    have hinv : ContinuousOn (fun σ : ℝ => invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc σ₁ σ₂) :=
      (ContinuousOn.inv₀ (fun σ _ => (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith))).continuousAt.comp_continuousWithinAt
        hline.continuousWithinAt) hζ_ne).congr (fun σ _ => invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith)))
    have hχ : ContinuousOn (fun σ : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc σ₁ σ₂) := fun σ _ =>
      (chiFE_analyticAt (by simp; linarith)).continuousAt.comp_continuousWithinAt hline.continuousWithinAt
    exact hinv.sub ((continuousOn_const.mul (hχ.pow 2)).mul hinv)
  have hcL2 : (2 : ℝ) ≤ (c_L : ℝ) := by exact_mod_cast hcL
  have hc7 : Continuous f₇ := continuous_const.mul (continuous_mellin_line_integral hr h2r (by linarith)
    (hfac_hor T_U' _ _ (hT₀12.trans hTT) hζ_TU'') (Complex.continuous_ofReal.add continuous_const).continuousOn)
  have hc8 : Continuous f₈ := continuous_const.mul (continuous_mellin_line_integral hr h2r (by linarith)
    (hfac_hor T₀ _ _ hT₀12 hζ_T₀') (Complex.continuous_ofReal.add continuous_const).continuousOn)
  have hc9 : Continuous f₉ := by
    have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (T₀ : ℂ) * Complex.I) := Complex.continuous_ofReal.add continuous_const
    have hinv : ContinuousOn (fun σ : ℝ => invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) (Set.Icc (9 / 16) (5 / 4)) :=
      (differentiableOn_invZeta_half_gt hRH).continuousOn.comp hline.continuousOn fun σ hσ => by simp; linarith [hσ.1]
    have hχ : ContinuousOn (fun σ : ℝ => chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) (Set.Icc (9 / 16) (5 / 4)) := fun σ _ =>
      (chiFE_analyticAt (by simp; linarith)).continuousAt.comp_continuousWithinAt hline.continuousWithinAt
    exact continuous_const.mul (continuous_mellin_line_integral hr h2r (by norm_num) ((continuousOn_const.mul (hχ.pow 2)).mul hinv) hline.continuousOn)
  have hc10 : Continuous f₁₀ := continuous_parityPerfBoxSum hRH hr h2r boxes T₀ T_U' hT₀12 hcfg
  -- Pointwise bound on `[0, T_U_star]`
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T_U_star,
      ‖∫ y in A..B, (macroBump A B r y : ℂ) * (mobiusMultSum Δ y : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2 ≤
      20 * (B_neg ^ 2 + B_pos ^ 2 + ‖f₃ t‖ ^ 2 + ‖f₄ t‖ ^ 2 + ‖f₅ t‖ ^ 2 +
            ‖f₆ t‖ ^ 2 + ‖f₇ t‖ ^ 2 + ‖f₈ t‖ ^ 2 + ‖f₉ t‖ ^ 2 + ‖f₁₀ t‖ ^ 2) +
      6 * (‖parityPerfResidual θ₀ Δ A B r t η_s T₀ T_U' boxes‖ ^ 2 +
           ‖parityHorNeck θ₀ Δ A B r t η_s T_U'‖ ^ 2 +
           ‖parityHorNeck θ₀ Δ A B r t η_s T₀‖ ^ 2) := fun t ht => by
    rw [parity_contour_pointwise_split hRH c_L (by omega) hΔ hr h2r hA0 hT₀12 hTT hη0 hη8 hζ_T₀' hζ_TU'' hcfg]
    have hneg_bd := mellin_tail_ray_bound (Δ := Δ) (a := A) (b := B) (r := r) (t := t) (d := T₀)
      (S := Set.Iic (-T₀)) hΔ0 hr h2r (by linarith) measurableSet_Iic fun u hu => by
        rw [show u - t = -(t - u) by ring, abs_neg, abs_of_nonneg (by linarith [Set.mem_Iic.mp hu, ht.1])]; linarith [Set.mem_Iic.mp hu, ht.1]
    have hpos_bd := mellin_tail_ray_bound (Δ := Δ) (a := A) (b := B) (r := r) (t := t) (d := d)
      (S := Set.Ioi T_U') hΔ0 hr h2r hd measurableSet_Ioi fun u hu => by
        rw [abs_of_nonneg (by linarith [Set.mem_Ioi.mp hu, ht.2, hgap])]; linarith [Set.mem_Ioi.mp hu, ht.2, hgap]
    have h1 := norm_sq_sum13_le
      ((1 / (2 * Real.pi) : ℂ) * ∫ u in Set.Iic (-T₀), (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
        shortIntervalMellinKernel Δ A B (macroBump A B r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))
      ((1 / (2 * Real.pi) : ℂ) * ∫ u in Set.Ioi T_U', (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
        shortIntervalMellinKernel Δ A B (macroBump A B r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))
      (f₃ t) (f₄ t) (f₅ t) (f₆ t) (f₇ t) (f₈ t) (f₉ t) (f₁₀ t)
      (parityPerfResidual θ₀ Δ A B r t η_s T₀ T_U' boxes)
      (parityHorNeck θ₀ Δ A B r t η_s T_U') (parityHorNeck θ₀ Δ A B r t η_s T₀)
    have hneg2 : ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in Set.Iic (-T₀), (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
        shortIntervalMellinKernel Δ A B (macroBump A B r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤ B_neg ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hneg_bd 2
    have hpos2 : ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in Set.Ioi T_U', (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
        shortIntervalMellinKernel Δ A B (macroBump A B r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤ B_pos ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hpos_bd 2
    dsimp only [f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀] at h1 ⊢
    linarith
  -- Integrate `hpt` over `[0, T_U_star]` and apply the 13 `L²` bounds!
  have hint_c : ∀ {g : ℝ → ℂ}, Continuous g → IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 T_U_star :=
    fun hg => (hg.norm.pow 2).intervalIntegrable 0 T_U_star
  have hi3 := hint_c hc3; have hi4 := hint_c hc4; have hi5 := hint_c hc5; have hi6 := hint_c hc6
  have hi7 := hint_c hc7; have hi8 := hint_c hc8; have hi9 := hint_c hc9; have hi10 := hint_c hc10
  have hir1 := hint_c hRc1; have hir2 := hint_c hRc2; have hir3 := hint_c hRc3
  have hRHS_int : IntervalIntegrable (fun t =>
      20 * (B_neg ^ 2 + B_pos ^ 2 + ‖f₃ t‖ ^ 2 + ‖f₄ t‖ ^ 2 + ‖f₅ t‖ ^ 2 +
            ‖f₆ t‖ ^ 2 + ‖f₇ t‖ ^ 2 + ‖f₈ t‖ ^ 2 + ‖f₉ t‖ ^ 2 + ‖f₁₀ t‖ ^ 2) +
      6 * (‖parityPerfResidual θ₀ Δ A B r t η_s T₀ T_U' boxes‖ ^ 2 +
           ‖parityHorNeck θ₀ Δ A B r t η_s T_U'‖ ^ 2 +
           ‖parityHorNeck θ₀ Δ A B r t η_s T₀‖ ^ 2)) volume 0 T_U_star := by
    have h1 := (((((((((intervalIntegrable_const (c := B_neg ^ 2)).add
      (intervalIntegrable_const (c := B_pos ^ 2))).add hi3).add hi4).add hi5).add hi6).add hi7).add hi8).add hi9).add hi10
    exact (h1.const_mul 20).add (((hir1.add hir2).add hir3).const_mul 6)
  have hmono := intervalIntegral.integral_mono_on hTU (hint_c hFmac_c) hRHS_int hpt
  have hF_sum : IntervalIntegrable (fun t => B_neg ^ 2 + B_pos ^ 2 + ‖f₃ t‖ ^ 2 + ‖f₄ t‖ ^ 2 + ‖f₅ t‖ ^ 2 +
      ‖f₆ t‖ ^ 2 + ‖f₇ t‖ ^ 2 + ‖f₈ t‖ ^ 2 + ‖f₉ t‖ ^ 2 + ‖f₁₀ t‖ ^ 2) volume 0 T_U_star :=
    ((((((((intervalIntegrable_const.add intervalIntegrable_const).add hi3).add hi4).add hi5).add hi6).add hi7).add hi8).add hi9).add hi10
  rw [intervalIntegral.integral_add (hF_sum.const_mul 20) (((hir1.add hir2).add hir3).const_mul 6),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hir1.add hir2) hir3, intervalIntegral.integral_add hir1 hir2] at hmono
  have hexpand : ∫ t in (0 : ℝ)..T_U_star, (B_neg ^ 2 + B_pos ^ 2 + ‖f₃ t‖ ^ 2 + ‖f₄ t‖ ^ 2 + ‖f₅ t‖ ^ 2 +
      ‖f₆ t‖ ^ 2 + ‖f₇ t‖ ^ 2 + ‖f₈ t‖ ^ 2 + ‖f₉ t‖ ^ 2 + ‖f₁₀ t‖ ^ 2) =
      T_U_star * B_neg ^ 2 + T_U_star * B_pos ^ 2 + (∫ t in (0 : ℝ)..T_U_star, ‖f₃ t‖ ^ 2) +
      (∫ t in (0 : ℝ)..T_U_star, ‖f₄ t‖ ^ 2) + (∫ t in (0 : ℝ)..T_U_star, ‖f₅ t‖ ^ 2) +
      (∫ t in (0 : ℝ)..T_U_star, ‖f₆ t‖ ^ 2) + (∫ t in (0 : ℝ)..T_U_star, ‖f₇ t‖ ^ 2) +
      (∫ t in (0 : ℝ)..T_U_star, ‖f₈ t‖ ^ 2) + (∫ t in (0 : ℝ)..T_U_star, ‖f₉ t‖ ^ 2) +
      (∫ t in (0 : ℝ)..T_U_star, ‖f₁₀ t‖ ^ 2) := by
    have h2 : IntervalIntegrable (fun _ : ℝ => B_neg ^ 2 + B_pos ^ 2) volume 0 T_U_star := intervalIntegrable_const
    rw [intervalIntegral.integral_add (((((((h2.add hi3).add hi4).add hi5).add hi6).add hi7).add hi8).add hi9) hi10,
        intervalIntegral.integral_add ((((((h2.add hi3).add hi4).add hi5).add hi6).add hi7).add hi8) hi9,
        intervalIntegral.integral_add (((((h2.add hi3).add hi4).add hi5).add hi6).add hi7) hi8,
        intervalIntegral.integral_add ((((h2.add hi3).add hi4).add hi5).add hi6) hi7,
        intervalIntegral.integral_add (((h2.add hi3).add hi4).add hi5) hi6,
        intervalIntegral.integral_add ((h2.add hi3).add hi4) hi5,
        intervalIntegral.integral_add (h2.add hi3) hi4,
        intervalIntegral.integral_add h2 hi3,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rw [hexpand] at hmono
  have h5_bd := right_edge_mirror_l2_bound (Δ := Δ) (a := A) (b := B) (r := r) (T₀ := T₀) (T_U' := T_U')
    (T_U_star := T_U_star) (θ₀ := θ₀) hΔ0 hr h2r hT₀12 hTT hTU
  have h6_bd := left_edge_l2_bound c_L hcL (Δ := Δ) (a := A) (b := B) (r := r) (T₀ := T₀) (T_U' := T_U')
    (T_U_star := T_U_star) (θ₀ := θ₀) hr h2r hΔ0 hT₀12 hTT hTU
  have h7_bd := upper_cap_l2_bound hRH c_L (Δ := Δ) (a := A) (b := B) (r := r) (T_U' := T_U') (T_U_star := T_U_star)
    (d := d) (M := M₁) (θ₀ := θ₀) hr h2r hA0 hΔ0 hΔ1 hTU hd hgap (hT₀12.trans hTT) hTU'_hi hM₁5 hζ_TU' hbd_TU'
  have h89_bd := lower_cap_remaining_l2_bound hRH c_L (Δ := Δ) (a := A) (b := B) (r := r) (T₀ := T₀) (T_U_star := T_U_star)
    (M := M₀) (θ₀ := θ₀) hr h2r hA0 hΔ0 hΔ1 hTU hT₀12 hT₀_lo hT₀_hi hM₀5 hζ_T₀ hbd_T₀
  have h3_le : (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star, ‖f₃ t‖ ^ 2 ≤ ε / 400 :=
    (mul_le_mul_of_nonneg_left hV (by positivity)).trans hC3
  have h4_le : (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star, ‖f₄ t‖ ^ 2 ≤ ε / 400 :=
    (mul_le_mul_of_nonneg_left hB (by positivity)).trans hC4
  have h5_le : (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star, ‖f₅ t‖ ^ 2 ≤ ε / 400 :=
    (mul_le_mul_of_nonneg_left h5_bd (by positivity)).trans hC5
  have h6_le : (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star, ‖f₆ t‖ ^ 2 ≤ ε / 400 := h6_bd.trans hC6
  have h7_le : (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star, ‖f₇ t‖ ^ 2 ≤ ε / 400 := h7_bd.trans hC7
  have h8_le : (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star, ‖f₈ t‖ ^ 2 ≤ ε / 400 := h89_bd.1.trans hC8
  have h9_le : (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star, ‖f₉ t‖ ^ 2 ≤ ε / 400 := h89_bd.2.trans hC9
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / Real.pi)
  linarith [hC1, hC2, h3_le, h4_le, h5_le, h6_le, h7_le, h8_le, h9_le, hC10, hR1, hR2, hR3]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `continuous_mellin_line_integral` on `[0, 1]`. -/
example : Continuous (fun t : ℝ => ∫ x in (0 : ℝ)..1,
    (1 : ℂ) * shortIntervalMellinKernel (1 / 10) 0 1 (macroBump 0 1 (1 / 4)) t ((5 / 4 : ℂ) + (x : ℂ) * Complex.I)) :=
  continuous_mellin_line_integral (by norm_num) (by norm_num) (by norm_num) continuousOn_const
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn

end ZeroHardGapAH.ParityPerron
