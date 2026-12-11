/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.PerforatedParityContour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Perforated Parity Residual & Cap-Neck `L²` Annihilation

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `parityCP_factor_uniform_bound`: uniform boundedness of `((1 - F₀ χ(s)²) / ζ(s))` on
   `cpRectC (1/4) (3/4) T₁ T₂ \ {Re = 1/2}` on any good slab with `SimpleZerosOn` + `PhaseInterpolantOn 0`.
2. `parity_hor_neck_l2_tendsto_zero`: proves `∫_0^{T_U^*} ‖parityHorNeck ... η_s u‖² → 0` as `η_s → 0⁺`
   at any zero-free height `u ≥ 12` (closes both box necks and cap necks at `T₀, T_U'`).
3. `perforated_parity_residual_l2_tendsto_zero`: proves `∫_0^{T_U^*} ‖parityPerfResidual η_s‖² → 0`
   as `η_s → 0⁺` under `RiemannHypothesis` via good-slab removable-singularity cancellation and DCT.
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.ParityPerron

noncomputable section

private lemma parityCP_factor_uniform_bound (hRH : RiemannHypothesis)
    {θ₀ T₁ T₂ : ℝ} (h12 : 12 ≤ T₁) (hT : T₁ ≤ T₂)
    (hsimp : SimpleZerosOn T₁ T₂) (hP : PhaseInterpolantOn T₁ T₂ 0 (fun _ => θ₀)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, s ∈ cpRectC (1 / 4) (3 / 4) T₁ T₂ → s.re ≠ 1 / 2 →
      ‖invZeta s - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 * invZeta s‖ ≤ M := by
  have hloc : ∀ s₀ ∈ cpRectC (1 / 4) (3 / 4) T₁ T₂,
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ s ∈ Metric.ball s₀ r, s ∈ cpRectC (1 / 4) (3 / 4) T₁ T₂ → s.re ≠ 1 / 2 →
        ‖invZeta s - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 * invZeta s‖ ≤ C := by
    intro s₀ hs₀
    have hs₀_im : 12 ≤ s₀.im := h12.trans hs₀.2.1
    have hs₀_ne1 : s₀ ≠ 1 := ne_one_of_im_ne_zero (by linarith)
    by_cases hζ0 : riemannZeta s₀ = 0
    · have hre_half : s₀.re = 1 / 2 := by
        by_contra hne
        exact riemannZeta_ne_zero_off_half hRH (by linarith [hs₀.1.1]) hne (by linarith) hζ0
      have hs₀_eq : s₀ = sline s₀.im := Complex.ext (by simp [sline, hre_half]) (by simp [sline])
      have hζγ : riemannZeta (sline s₀.im) = 0 := hs₀_eq ▸ hζ0
      have hζ' : deriv riemannZeta s₀ ≠ 0 := hs₀_eq ▸ (hsimp s₀.im hs₀.2 hζγ).2
      obtain ⟨m, hm⟩ := hP.2.2.1 s₀.im hs₀.2 hζγ
      have hcancel : F0Phase (fun _ => θ₀) 0 * chiFE s₀ ^ 2 = 1 := by
        rw [hs₀_eq]; unfold F0Phase
        rw [show (((4 * Real.pi * θ₀ : ℝ) : ℂ) * Complex.I) = 4 * (Real.pi : ℂ) * Complex.I * (θ₀ : ℂ) by push_cast; ring]
        exact exp_four_pi_I_mul_chiFE_sq_of_half_int hm
      have hζ_lim : Tendsto (fun s : ℂ => ‖(riemannZeta s - riemannZeta s₀) / (s - s₀)‖)
          (𝓝[≠] s₀) (𝓝 ‖deriv riemannZeta s₀‖) :=
        (hasDerivAt_iff_tendsto_slope.mp (differentiableAt_riemannZeta hs₀_ne1).hasDerivAt).norm.congr fun s => by simp [slope_def_field]
      have hζ'_pos : 0 < ‖deriv riemannZeta s₀‖ := norm_pos_iff.mpr hζ'
      have hev1 : ∀ᶠ s in 𝓝[≠] s₀, ‖deriv riemannZeta s₀‖ / 2 ≤ ‖riemannZeta s / (s - s₀)‖ := by
        filter_upwards [hζ_lim.eventually (Ici_mem_nhds (by linarith : ‖deriv riemannZeta s₀‖ / 2 < ‖deriv riemannZeta s₀‖))] with s hs
        simpa [hζ0] using hs
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev1
      obtain ⟨r₁, hr₁, hball1⟩ := hev1
      have hχ2_lim : Tendsto (fun s : ℂ => ‖(chiFE s ^ 2 - chiFE s₀ ^ 2) / (s - s₀)‖)
          (𝓝[≠] s₀) (𝓝 ‖deriv (fun z => chiFE z ^ 2) s₀‖) :=
        (hasDerivAt_iff_tendsto_slope.mp ((chiFE_analyticAt (by linarith)).differentiableAt.pow 2).hasDerivAt).norm.congr fun s => by simp [slope_def_field]
      have hev2 := hχ2_lim.eventually (Iic_mem_nhds (by linarith : ‖deriv (fun z => chiFE z ^ 2) s₀‖ < ‖deriv (fun z => chiFE z ^ 2) s₀‖ + 1))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev2
      obtain ⟨r₂, hr₂, hball2⟩ := hev2
      set r : ℝ := min r₁ r₂
      set C : ℝ := (‖deriv (fun z => chiFE z ^ 2) s₀‖ + 1) / (‖deriv riemannZeta s₀‖ / 2)
      refine ⟨r, C, lt_min hr₁ hr₂, by positivity, fun s hs hsI hre => ?_⟩
      have hne : s ≠ s₀ := fun heq => hre (heq ▸ hre_half)
      have hs1 : s ≠ 1 := ne_one_of_im_ne_zero (by linarith [hsI.2.1])
      have hdist : dist s s₀ < r := Metric.mem_ball.mp hs
      have hζ_lb : (‖deriv riemannZeta s₀‖ / 2) * ‖s - s₀‖ ≤ ‖riemannZeta s‖ := by
        have h1 := hball1 (lt_of_lt_of_le hdist (min_le_left _ _)) hne
        rwa [norm_div, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))] at h1
      have hχ_ub : ‖chiFE s ^ 2 - chiFE s₀ ^ 2‖ ≤ (‖deriv (fun z => chiFE z ^ 2) s₀‖ + 1) * ‖s - s₀‖ := by
        have h2 := hball2 (lt_of_lt_of_le hdist (min_le_right _ _)) hne
        rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))] at h2
      have hnum : ‖1 - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2‖ ≤ (‖deriv (fun z => chiFE z ^ 2) s₀‖ + 1) * ‖s - s₀‖ := by
        rw [show (1 : ℂ) - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 =
            -(F0Phase (fun _ => θ₀) 0 * (chiFE s ^ 2 - chiFE s₀ ^ 2)) by linear_combination -hcancel,
            norm_neg, norm_mul, norm_F0Phase, one_mul]
        exact hχ_ub
      have hrew : invZeta s - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 * invZeta s =
          (1 - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2) / riemannZeta s := by
        rw [invZeta_eq_inv hs1]; ring
      rw [hrew, norm_div]
      have hζs_pos : 0 < ‖riemannZeta s‖ :=
        lt_of_lt_of_le (mul_pos (half_pos hζ'_pos) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) hζ_lb
      rw [div_le_iff₀ hζs_pos]
      calc ‖1 - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2‖
          ≤ (‖deriv (fun z => chiFE z ^ 2) s₀‖ + 1) * ‖s - s₀‖ := hnum
        _ = C * ((‖deriv riemannZeta s₀‖ / 2) * ‖s - s₀‖) := by dsimp only [C]; field_simp [hζ'_pos.ne']
        _ ≤ C * ‖riemannZeta s‖ := mul_le_mul_of_nonneg_left hζ_lb (by positivity)
    · have hcont : ContinuousAt (fun s : ℂ => (1 - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2) / riemannZeta s) s₀ :=
        ((continuousAt_const.sub (continuousAt_const.mul ((chiFE_analyticAt (by linarith)).continuousAt.pow 2))).div
          (differentiableAt_riemannZeta hs₀_ne1).continuousAt hζ0)
      have hev := hcont.norm.eventually (Iic_mem_nhds (lt_add_one ‖(1 - F0Phase (fun _ => θ₀) 0 * chiFE s₀ ^ 2) / riemannZeta s₀‖))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      refine ⟨r, ‖(1 - F0Phase (fun _ => θ₀) 0 * chiFE s₀ ^ 2) / riemannZeta s₀‖ + 1, hr, by positivity, fun s hs hsI _ => ?_⟩
      have hs1 : s ≠ 1 := ne_one_of_im_ne_zero (by linarith [hsI.2.1])
      rw [show invZeta s - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 * invZeta s =
          (1 - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2) / riemannZeta s by rw [invZeta_eq_inv hs1]; ring]
      exact hball (Metric.mem_ball.mp hs)
  choose r C hr hC hbd using hloc
  let U : ℂ → Set ℂ := fun s₀ => if hs : s₀ ∈ cpRectC (1 / 4) (3 / 4) T₁ T₂ then Metric.ball s₀ (r s₀ hs) else ∅
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := (isCompact_cpRectC (1 / 4) (3 / 4) T₁ T₂).elim_finite_subcover_image
    (c := U) (fun s₀ hs₀ => by simp only [U, hs₀, ↓reduceDIte]; exact Metric.isOpen_ball)
    (fun s₀ hs₀ => Set.mem_biUnion hs₀ (by simp only [U, hs₀, ↓reduceDIte]; exact Metric.mem_ball_self (hr s₀ hs₀)))
  let Sf : Finset ℂ := hS_fin.toFinset
  have hSf_ne : Sf.Nonempty := by
    by_contra h0; simp only [Finset.not_nonempty_iff_eq_empty] at h0
    have hmem : ((1 / 4 : ℝ) : ℂ) + (T₁ : ℂ) * Complex.I ∈ cpRectC (1 / 4) (3 / 4) T₁ T₂ :=
      ⟨⟨by simp, by simp; norm_num⟩, ⟨by simp, by simp [hT]⟩⟩
    obtain ⟨s₀, hs₀S, _⟩ := Set.mem_iUnion₂.mp (hS_cov hmem)
    have : s₀ ∈ Sf := hS_fin.mem_toFinset.mpr hs₀S
    rw [h0] at this; exact Finset.notMem_empty _ this
  let fC : ℂ → ℝ := fun s₀ => if hs : s₀ ∈ cpRectC (1 / 4) (3 / 4) T₁ T₂ then C s₀ hs else 0
  refine ⟨Sf.sup' hSf_ne fC, ?_, ?_⟩
  · obtain ⟨s₁, hs₁⟩ := hSf_ne
    have hs₁' : s₁ ∈ cpRectC (1 / 4) (3 / 4) T₁ T₂ := hS_sub (hS_fin.mem_toFinset.mp hs₁)
    exact (hC s₁ hs₁').trans (by simpa only [fC, hs₁', ↓reduceDIte] using Finset.le_sup' fC hs₁)
  · intro s hs hre
    obtain ⟨s₀, hs₀S, hs_ball⟩ := Set.mem_iUnion₂.mp (hS_cov hs)
    have hs₀ : s₀ ∈ cpRectC (1 / 4) (3 / 4) T₁ T₂ := hS_sub hs₀S
    simp only [U, hs₀, ↓reduceDIte] at hs_ball
    exact (hbd s₀ hs₀ s hs_ball hs hre).trans
      (by simpa only [fC, hs₀, ↓reduceDIte] using Finset.le_sup' fC (hS_fin.mem_toFinset.mpr hs₀S))

private lemma norm_shortIntervalMellinKernel_cpRect_le {Δ a b r t : ℝ} {s : ℂ}
    (hΔ : 0 ≤ Δ) (hr : 0 < r) (h2r : 2 * r ≤ b - a) (hσ1 : 1 / 4 ≤ s.re) (hσ2 : s.re ≤ 3 / 4) :
    ‖shortIntervalMellinKernel Δ a b (macroBump a b r) t s‖ ≤
      (Real.exp ((3 / 4) * Δ) * Δ) * (Real.exp ((3 / 4) * max |a| |b|) * (b - a)) := by
  have hab : a ≤ b := by linarith
  unfold shortIntervalMellinKernel bumpMellinTransform
  rw [norm_mul]
  have hE := norm_shortIntervalDiffFactor_le_length hΔ s
  rw [max_eq_right (Real.one_le_exp (by nlinarith))] at hE
  have hE' : ‖shortIntervalDiffFactor Δ s‖ ≤ Real.exp ((3 / 4) * Δ) * Δ :=
    hE.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hΔ)
  have hΦ : ‖∫ y in a..b, (macroBump a b r y : ℂ) * Complex.exp ((s - (t : ℂ) * Complex.I) * (y : ℂ))‖ ≤
      Real.exp ((3 / 4) * max |a| |b|) * (b - a) := by
    have hc := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp ((3 / 4) * max |a| |b|))
      (f := fun y : ℝ => (macroBump a b r y : ℂ) * Complex.exp ((s - (t : ℂ) * Complex.I) * (y : ℂ)))
      fun y hy => by
        rw [Set.uIoc_of_le hab] at hy
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
            show ((s - (t : ℂ) * Complex.I) * (y : ℂ)).re = s.re * y by simp]
        have hmb := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r
        rw [abs_of_nonneg hmb.1]
        have hy_abs : |y| ≤ max |a| |b| := abs_le.mpr
          ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hy.1],
           by linarith [le_abs_self b, le_max_right |a| |b|, hy.2]⟩
        have hsy : s.re * y ≤ (3 / 4) * max |a| |b| := by
          have : s.re * y ≤ s.re * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) (by linarith)
          nlinarith [abs_nonneg y]
        exact (mul_le_mul hmb.2 (Real.exp_le_exp.mpr hsy) (Real.exp_pos _).le zero_le_one).trans (by rw [one_mul])
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hc
  exact mul_le_mul hE' hΦ (norm_nonneg _) (by positivity)

private lemma continuous_shortIntervalMellinKernel_t {Δ a b r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ b - a) (s : ℂ) :
    Continuous (fun t : ℝ => shortIntervalMellinKernel Δ a b (macroBump a b r) t s) := by
  unfold shortIntervalMellinKernel bumpMellinTransform
  refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b)
  exact (Complex.continuous_ofReal.comp ((continuous_macroBump hr h2r).comp continuous_snd)).mul (by fun_prop)

/-- **Horizontal Neck `L²` Annihilation at Any Zero-Free Height `u ≥ 12`:**
Returns both `∫_0^{T_U^*} ‖parityHorNeck ... η_s u‖² → 0` as `η_s → 0⁺` and eventual continuity in `t`. -/
theorem parity_hor_neck_l2_tendsto_zero (hRH : RiemannHypothesis)
    {θ₀ Δ a b r T_U_star u : ℝ} (hΔ : 0 ≤ Δ) (hr : 0 < r) (h2r : 2 * r ≤ b - a) (hTU : 0 ≤ T_U_star)
    (hu12 : 12 ≤ u) (hζu : riemannZeta (sline u) ≠ 0) :
    Tendsto (fun η_s : ℝ => ∫ t in (0 : ℝ)..T_U_star, ‖parityHorNeck θ₀ Δ a b r t η_s u‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ η_s in 𝓝[>] (0 : ℝ), Continuous (fun t => parityHorNeck θ₀ Δ a b r t η_s u) := by
  have hab : a ≤ b := by linarith
  set M_K : ℝ := (Real.exp ((3 / 4) * Δ) * Δ) * (Real.exp ((3 / 4) * max |a| |b|) * (b - a))
  have hfac_cont : ContinuousOn (fun σ : ℝ =>
      invZeta ((σ : ℂ) + (u : ℂ) * Complex.I) -
      F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 * invZeta ((σ : ℂ) + (u : ℂ) * Complex.I))
      (Set.Icc (1 / 4) (3 / 4)) := by
    have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) := Complex.continuous_ofReal.add continuous_const
    have hinv : ContinuousOn (fun σ : ℝ => invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (3 / 4)) := by
      refine ContinuousOn.congr (f := fun σ : ℝ => (riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹) ?_
        fun (σ : ℝ) _ => invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith))
      refine ContinuousOn.inv₀ (fun σ _ => (ContinuousAt.comp (g := riemannZeta)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith))).continuousAt hline.continuousAt).continuousWithinAt)
        fun σ hσ => ?_
      by_cases hh : σ = 1 / 2
      · subst hh; simpa [sline] using hζu
      · exact riemannZeta_ne_zero_off_half hRH (by simp; linarith [hσ.1]) (by simpa using hh) (by simp; linarith)
    have hχ : ContinuousOn (fun σ : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 4) (3 / 4)) :=
      fun σ _ => (ContinuousAt.comp (g := chiFE) (chiFE_analyticAt (by simp; linarith)).continuousAt hline.continuousAt).continuousWithinAt
    exact hinv.sub ((continuousOn_const.mul (hχ.pow 2)).mul hinv)
  obtain ⟨C_u, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hfac_cont
  set C_u' : ℝ := max 0 C_u
  have hcont : ∀ᶠ η_s in 𝓝[>] (0 : ℝ), Continuous (fun t => parityHorNeck θ₀ Δ a b r t η_s u) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η_s hη
    unfold parityHorNeck
    refine continuous_const.mul (intervalIntegral.continuous_of_dominated_interval (bound := fun _ => C_u' * M_K) ?_ ?_
      intervalIntegrable_const (Eventually.of_forall fun σ _ => by
        unfold parityCPIntegrand; exact continuous_const.mul (continuous_shortIntervalMellinKernel_t hr h2r _)))
    · intro t
      exact ((continuousOn_parityCP_hor_zeroFree hRH hr h2r (by linarith) hζu (1 / 4) (3 / 4)).mono (by
        rw [Set.uIoc_of_le (by linarith [hη.1])]; intro σ hσ; exact ⟨by linarith [hσ.1, hη.2], by linarith [hσ.2, hη.2]⟩)).aestronglyMeasurable
        measurableSet_uIoc
    · intro t
      refine Eventually.of_forall fun σ hσ => ?_
      rw [Set.uIoc_of_le (by linarith [hη.1])] at hσ
      have hσI : σ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [hσ.1, hη.2], by linarith [hσ.2, hη.2]⟩
      unfold parityCPIntegrand; rw [norm_mul]
      exact mul_le_mul ((hCu σ hσI).trans (le_max_right _ _))
        (norm_shortIntervalMellinKernel_cpRect_le hΔ hr h2r (by simpa using hσI.1) (by simpa using hσI.2)) (norm_nonneg _) (le_max_left _ _)
  refine ⟨?_, hcont⟩
  have hlim : Tendsto (fun η_s : ℝ => T_U_star * ((1 / Real.pi) * C_u' * M_K * η_s) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun η_s : ℝ => η_s) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((hid.const_mul ((1 / Real.pi) * C_u' * M_K)).pow 2).const_mul T_U_star
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => intervalIntegral.integral_nonneg hTU fun _ _ => sq_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num), hcont] with η_s hη hct
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T_U_star, ‖parityHorNeck θ₀ Δ a b r t η_s u‖ ^ 2 ≤ ((1 / Real.pi) * C_u' * M_K * η_s) ^ 2 := fun t _ => by
    unfold parityHorNeck
    rw [norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 2 - η_s) (b := 1 / 2 + η_s) (C := C_u' * M_K)
      (f := fun σ : ℝ => parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) fun σ hσ => by
        rw [Set.uIoc_of_le (by linarith [hη.1])] at hσ
        have hσI : σ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [hσ.1, hη.2], by linarith [hσ.2, hη.2]⟩
        unfold parityCPIntegrand; rw [norm_mul]
        exact mul_le_mul ((hCu σ hσI).trans (le_max_right _ _))
          (norm_shortIntervalMellinKernel_cpRect_le hΔ hr h2r (by simpa using hσI.1) (by simpa using hσI.2)) (norm_nonneg _) (le_max_left _ _)
    have hlen : |(1 / 2 + η_s) - (1 / 2 - η_s)| = 2 * η_s := by
      rw [show (1 / 2 + η_s) - (1 / 2 - η_s) = 2 * η_s by ring, abs_of_pos (by linarith [hη.1])]
    rw [hlen] at hbd
    have h1 : 1 / (2 * Real.pi) * ‖∫ σ in (1 / 2 - η_s)..(1 / 2 + η_s), parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        (1 / Real.pi) * C_u' * M_K * η_s := by
      calc _ ≤ 1 / (2 * Real.pi) * (C_u' * M_K * (2 * η_s)) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = (1 / Real.pi) * C_u' * M_K * η_s := by field_simp [Real.pi_ne_zero]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hm := intervalIntegral.integral_mono_on hTU ((hct.norm.pow 2).intervalIntegrable 0 T_U_star)
    (intervalIntegrable_const (μ := volume)) hpt
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm

set_option maxHeartbeats 400000 in
/-- **Good-Slab & Box-Neck Residual `L²` Annihilation (`η_s → 0⁺`):**
Under `RiemannHypothesis` and `PerforatedConfig 0 (fun _ => θ₀) T₁ T₂ boxes` (`12 ≤ T₁`),
`∫_0^{T_U^*} ‖parityPerfResidual θ₀ Δ a b r t η_s T₁ T₂ boxes‖² dt → 0` as `η_s → 0⁺`! -/
theorem perforated_parity_residual_l2_tendsto_zero (hRH : RiemannHypothesis)
    {θ₀ Δ a b r T_U_star : ℝ} (hΔ : 0 ≤ Δ) (hr : 0 < r) (h2r : 2 * r ≤ b - a) (hTU : 0 ≤ T_U_star) :
    ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ),
      12 ≤ T₁ → PerforatedConfig 0 (fun _ => θ₀) T₁ T₂ boxes →
      Tendsto (fun η_s : ℝ => ∫ t in (0 : ℝ)..T_U_star,
        ‖parityPerfResidual θ₀ Δ a b r t η_s T₁ T₂ boxes‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ η_s in 𝓝[>] (0 : ℝ), Continuous (fun t => parityPerfResidual θ₀ Δ a b r t η_s T₁ T₂ boxes) := by
  have hab : a ≤ b := by linarith
  set M_K : ℝ := (Real.exp ((3 / 4) * Δ) * Δ) * (Real.exp ((3 / 4) * max |a| |b|) * (b - a))
  have hmicro : ∀ (v w : ℝ), 12 ≤ v → v ≤ w → SimpleZerosOn v w → PhaseInterpolantOn v w 0 (fun _ => θ₀) →
      Tendsto (fun η_s : ℝ => ∫ t in (0 : ℝ)..T_U_star, ‖parityMicroStrip θ₀ Δ a b r t η_s v w‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ η_s in 𝓝[>] (0 : ℝ), Continuous (fun t => parityMicroStrip θ₀ Δ a b r t η_s v w) := by
    intro v w hv12 hvw hsimp hP
    obtain ⟨M_f, hMf, hbd_f⟩ := parityCP_factor_uniform_bound hRH hv12 hvw hsimp hP
    have hcont : ∀ᶠ η_s in 𝓝[>] (0 : ℝ), Continuous (fun t => parityMicroStrip θ₀ Δ a b r t η_s v w) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η_s hη
      unfold parityMicroStrip
      refine continuous_const.mul (intervalIntegral.continuous_of_dominated_interval (bound := fun _ => 2 * (M_f * M_K)) ?_ ?_
        intervalIntegrable_const (Eventually.of_forall fun u _ => by
          unfold parityCPIntegrand
          exact (continuous_const.mul (continuous_shortIntervalMellinKernel_t hr h2r _)).sub
            (continuous_const.mul (continuous_shortIntervalMellinKernel_t hr h2r _))))
      · intro t
        have hc : ∀ (σ : ℝ), σ ≠ 1 / 2 → ContinuousOn (fun u : ℝ => parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc v w) :=
          fun σ hne u hu => (parityCPIntegrand_holomorphic_off_half hRH hr h2r (by simpa using hne) (by simp; linarith [hu.1])).continuousAt.comp_continuousWithinAt
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt
        exact (((hc (1 / 2 + η_s) (by linarith [hη.1])).sub (hc (1 / 2 - η_s) (by linarith [hη.1]))).mono
          (by rw [Set.uIoc_of_le hvw]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
      · intro t
        refine Eventually.of_forall fun u hu => ?_
        rw [Set.uIoc_of_le hvw] at hu
        have hb1 : ‖parityCPIntegrand θ₀ Δ a b r t (((1 / 2 + η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M_f * M_K := by
          unfold parityCPIntegrand; rw [norm_mul]
          exact mul_le_mul (hbd_f _ ⟨⟨by simp; linarith [hη.1], by simp; linarith [hη.2]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1]))
            (norm_shortIntervalMellinKernel_cpRect_le hΔ hr h2r (by simp; linarith [hη.1]) (by simp; linarith [hη.2])) (norm_nonneg _) hMf
        have hb2 : ‖parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M_f * M_K := by
          unfold parityCPIntegrand; rw [norm_mul]
          exact mul_le_mul (hbd_f _ ⟨⟨by simp; linarith [hη.2], by simp; linarith [hη.1]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1]))
            (norm_shortIntervalMellinKernel_cpRect_le hΔ hr h2r (by simp; linarith [hη.2]) (by simp; linarith [hη.1])) (norm_nonneg _) hMf
        exact (norm_sub_le _ _).trans (by linarith)
    refine ⟨?_, hcont⟩
    have hpt_tend : ∀ t : ℝ, Tendsto (fun η_s : ℝ => parityMicroStrip θ₀ Δ a b r t η_s v w) (𝓝[>] 0) (𝓝 0) := fun t => by
      unfold parityMicroStrip
      rw [show (0 : ℂ) = (1 / (2 * Real.pi) : ℂ) * ∫ _u in Set.Ioc v w, (0 : ℂ) by simp]
      refine Tendsto.const_mul _ ?_
      simp_rw [intervalIntegral.integral_of_le hvw]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * (M_f * M_K)) ?_ ?_
        (integrableOn_const (by simp [Real.volume_Ioc])) ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η_s hη
        have hc : ∀ (σ : ℝ), σ ≠ 1 / 2 → ContinuousOn (fun u : ℝ => parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc v w) :=
          fun σ hne u hu => (parityCPIntegrand_holomorphic_off_half hRH hr h2r (by simpa using hne) (by simp; linarith [hu.1])).continuousAt.comp_continuousWithinAt
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt
        exact (((hc (1 / 2 + η_s) (by linarith [hη.1])).sub (hc (1 / 2 - η_s) (by linarith [hη.1]))).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η_s hη
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hb1 : ‖parityCPIntegrand θ₀ Δ a b r t (((1 / 2 + η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M_f * M_K := by
          unfold parityCPIntegrand; rw [norm_mul]
          exact mul_le_mul (hbd_f _ ⟨⟨by simp; linarith [hη.1], by simp; linarith [hη.2]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1]))
            (norm_shortIntervalMellinKernel_cpRect_le hΔ hr h2r (by simp; linarith [hη.1]) (by simp; linarith [hη.2])) (norm_nonneg _) hMf
        have hb2 : ‖parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M_f * M_K := by
          unfold parityCPIntegrand; rw [norm_mul]
          exact mul_le_mul (hbd_f _ ⟨⟨by simp; linarith [hη.2], by simp; linarith [hη.1]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1]))
            (norm_shortIntervalMellinKernel_cpRect_le hΔ hr h2r (by simp; linarith [hη.2]) (by simp; linarith [hη.1])) (norm_nonneg _) hMf
        exact (norm_sub_le _ _).trans (by linarith)
      · have hfin : volume (critZerosIn v w) = 0 := (critZerosIn_finite v w).measure_zero volume
        have hcompl : ∀ᵐ u ∂(volume.restrict (Set.Ioc v w)), u ∉ critZerosIn v w := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [compl_mem_ae_iff.mpr hfin] with u hu _; exact hu
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hcompl] with u hu hnot
        have hζu : riemannZeta (sline u) ≠ 0 := fun hζ => hnot ⟨hu.1.le, hu.2, hζ⟩
        have hc_σ : ContinuousAt (fun σ : ℝ => parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) (1 / 2) :=
          (continuousOn_parityCP_hor_zeroFree hRH hr h2r (by linarith [hu.1]) hζu (1 / 4) (3 / 4)).continuousAt
            (Icc_mem_nhds (by norm_num) (by norm_num))
        have hid0 : Tendsto (fun η_s : ℝ => η_s) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        have hp : Tendsto (fun η_s : ℝ => (1 / 2 : ℝ) + η_s) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hid0
        have hm : Tendsto (fun η_s : ℝ => (1 / 2 : ℝ) - η_s) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hid0
        simpa using (hc_σ.tendsto.comp hp).sub (hc_σ.tendsto.comp hm)
    simp_rw [intervalIntegral.integral_of_le hTU]
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _t in Set.Ioc (0 : ℝ) T_U_star, (0 : ℝ)) by simp]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => ((1 / (2 * Real.pi)) * (2 * (M_f * M_K) * (w - v))) ^ 2) ?_ ?_
      (integrableOn_const (by simp [Real.volume_Ioc])) ?_
    · filter_upwards [hcont] with η_s hct; exact (hct.norm.pow 2).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with η_s hη
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      unfold parityMicroStrip
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := w) (C := 2 * (M_f * M_K))
        (f := fun u : ℝ => parityCPIntegrand θ₀ Δ a b r t (((1 / 2 + η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
          parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I)) fun u hu => by
          rw [Set.uIoc_of_le hvw] at hu
          have hb1 : ‖parityCPIntegrand θ₀ Δ a b r t (((1 / 2 + η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M_f * M_K := by
            unfold parityCPIntegrand; rw [norm_mul]
            exact mul_le_mul (hbd_f _ ⟨⟨by simp; linarith [hη.1], by simp; linarith [hη.2]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1]))
              (norm_shortIntervalMellinKernel_cpRect_le hΔ hr h2r (by simp; linarith [hη.1]) (by simp; linarith [hη.2])) (norm_nonneg _) hMf
          have hb2 : ‖parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M_f * M_K := by
            unfold parityCPIntegrand; rw [norm_mul]
            exact mul_le_mul (hbd_f _ ⟨⟨by simp; linarith [hη.2], by simp; linarith [hη.1]⟩, by simp [hu.1.le, hu.2]⟩ (by simp; linarith [hη.1]))
              (norm_shortIntervalMellinKernel_cpRect_le hΔ hr h2r (by simp; linarith [hη.2]) (by simp; linarith [hη.1])) (norm_nonneg _) hMf
          exact (norm_sub_le _ _).trans (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr hvw)] at hbd
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hbd (by positivity)) 2
    · filter_upwards with t; simpa using (hpt_tend t).norm.pow 2
  have hmain : ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ),
      12 ≤ T₁ → PerforatedConfig 0 (fun _ => θ₀) T₁ T₂ boxes →
      Tendsto (fun η_s : ℝ => ∫ t in (0 : ℝ)..T_U_star, ‖parityPerfResidual θ₀ Δ a b r t η_s T₁ T₂ boxes‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ η_s in 𝓝[>] (0 : ℝ), Continuous (fun t => parityPerfResidual θ₀ Δ a b r t η_s T₁ T₂ boxes) := by
    intro boxes; induction boxes with
    | nil =>
      intro T₁ T₂ h12 hcfg; obtain ⟨hT, hsimp, hP⟩ := hcfg
      exact hmicro T₁ T₂ h12 hT hsimp hP
    | cons B rest ih =>
      intro T₁ T₂ h12 hcfg
      obtain ⟨hT₁B, hBv, hsimp, hP, _, hrest⟩ := hcfg
      obtain ⟨ht_m, hc_m⟩ := hmicro T₁ B.u_lo h12 hT₁B hsimp hP
      obtain ⟨ht_hi, hc_hi⟩ := parity_hor_neck_l2_tendsto_zero hRH hΔ hr h2r hTU (h12.trans (hT₁B.trans hBv.2.2.1.le)) hBv.2.2.2.2
      obtain ⟨ht_lo, hc_lo⟩ := parity_hor_neck_l2_tendsto_zero hRH hΔ hr h2r hTU (h12.trans hT₁B) hBv.2.2.2.1
      obtain ⟨ht_r, hc_r⟩ := ih B.u_hi T₂ (h12.trans (hT₁B.trans hBv.2.2.1.le)) hrest
      have hc_all : ∀ᶠ η_s in 𝓝[>] (0 : ℝ), Continuous (fun t => parityPerfResidual θ₀ Δ a b r t η_s T₁ T₂ (B :: rest)) := by
        filter_upwards [hc_m, hc_hi, hc_lo, hc_r] with η_s h1 h2 h3 h4
        exact ((h1.sub h2).add h3).add h4
      refine ⟨?_, hc_all⟩
      have hsum4 : Tendsto (fun η_s : ℝ =>
          4 * (∫ t in (0 : ℝ)..T_U_star, ‖parityMicroStrip θ₀ Δ a b r t η_s T₁ B.u_lo‖ ^ 2) +
          4 * (∫ t in (0 : ℝ)..T_U_star, ‖parityHorNeck θ₀ Δ a b r t η_s B.u_hi‖ ^ 2) +
          4 * (∫ t in (0 : ℝ)..T_U_star, ‖parityHorNeck θ₀ Δ a b r t η_s B.u_lo‖ ^ 2) +
          4 * (∫ t in (0 : ℝ)..T_U_star, ‖parityPerfResidual θ₀ Δ a b r t η_s B.u_hi T₂ rest‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((ht_m.const_mul 4).add (ht_hi.const_mul 4)).add (ht_lo.const_mul 4)).add (ht_r.const_mul 4)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum4
        (Eventually.of_forall fun _ => intervalIntegral.integral_nonneg hTU fun _ _ => sq_nonneg _) ?_
      filter_upwards [hc_m, hc_hi, hc_lo, hc_r, hc_all] with η_s h1 h2 h3 h4 hall
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T_U_star,
          ‖parityPerfResidual θ₀ Δ a b r t η_s T₁ T₂ (B :: rest)‖ ^ 2 ≤
            4 * ‖parityMicroStrip θ₀ Δ a b r t η_s T₁ B.u_lo‖ ^ 2 +
            4 * ‖parityHorNeck θ₀ Δ a b r t η_s B.u_hi‖ ^ 2 +
            4 * ‖parityHorNeck θ₀ Δ a b r t η_s B.u_lo‖ ^ 2 +
            4 * ‖parityPerfResidual θ₀ Δ a b r t η_s B.u_hi T₂ rest‖ ^ 2 := fun t _ => by
        rw [parityPerfResidual]
        have htri : ‖parityMicroStrip θ₀ Δ a b r t η_s T₁ B.u_lo - parityHorNeck θ₀ Δ a b r t η_s B.u_hi +
            parityHorNeck θ₀ Δ a b r t η_s B.u_lo + parityPerfResidual θ₀ Δ a b r t η_s B.u_hi T₂ rest‖ ≤
            ‖parityMicroStrip θ₀ Δ a b r t η_s T₁ B.u_lo‖ + ‖parityHorNeck θ₀ Δ a b r t η_s B.u_hi‖ +
            ‖parityHorNeck θ₀ Δ a b r t η_s B.u_lo‖ + ‖parityPerfResidual θ₀ Δ a b r t η_s B.u_hi T₂ rest‖ := by
          have := norm_add_le (parityMicroStrip θ₀ Δ a b r t η_s T₁ B.u_lo - parityHorNeck θ₀ Δ a b r t η_s B.u_hi +
            parityHorNeck θ₀ Δ a b r t η_s B.u_lo) (parityPerfResidual θ₀ Δ a b r t η_s B.u_hi T₂ rest)
          have := norm_add_le (parityMicroStrip θ₀ Δ a b r t η_s T₁ B.u_lo - parityHorNeck θ₀ Δ a b r t η_s B.u_hi)
            (parityHorNeck θ₀ Δ a b r t η_s B.u_lo)
          have := norm_sub_le (parityMicroStrip θ₀ Δ a b r t η_s T₁ B.u_lo) (parityHorNeck θ₀ Δ a b r t η_s B.u_hi)
          linarith
        have hsq4 : ∀ w x y z : ℝ, (w + x + y + z) ^ 2 ≤ 4 * w ^ 2 + 4 * x ^ 2 + 4 * y ^ 2 + 4 * z ^ 2 := fun w x y z => by
          nlinarith [sq_nonneg (w - x), sq_nonneg (w - y), sq_nonneg (w - z),
            sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq4 _ _ _ _)
      have hi1 := ((h1.norm.pow 2).intervalIntegrable (μ := volume) 0 T_U_star).const_mul 4
      have hi2 := ((h2.norm.pow 2).intervalIntegrable (μ := volume) 0 T_U_star).const_mul 4
      have hi3 := ((h3.norm.pow 2).intervalIntegrable (μ := volume) 0 T_U_star).const_mul 4
      have hi4 := ((h4.norm.pow 2).intervalIntegrable (μ := volume) 0 T_U_star).const_mul 4
      have hm := intervalIntegral.integral_mono_on hTU ((hall.norm.pow 2).intervalIntegrable (μ := volume) 0 T_U_star)
        (((hi1.add hi2).add hi3).add hi4) hpt
      rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
          intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
      exact hm
  exact hmain

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: under `RiemannHypothesis`, `parity_hor_neck_l2_tendsto_zero` holds at any zero-free height. -/
example (hRH : RiemannHypothesis) {u : ℝ} (hu12 : 12 ≤ u) (hζu : riemannZeta (sline u) ≠ 0) :
    Tendsto (fun η_s : ℝ => ∫ t in (0 : ℝ)..10,
      ‖parityHorNeck 0 (1 / 10) 0 1 (1 / 4) t η_s u‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
  (parity_hor_neck_l2_tendsto_zero hRH (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu12 hζu).1

end ZeroHardGapAH.ParityPerron
