/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.BumpMellinKernel
import ZeroHardGapAH.ParityPerron.ExactPlancherelAndChi
import ZeroHardGapAH.ParityPerron.ShortSumAndUVTail
import ZeroHardGapAH.PureAHBase.P3A_KernelAndMoebius
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Exact Mellin/Perron Identity on `Re(s) = 5/4`

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `integrable_shortIntervalMellinKernel_macroBump`: exact `L¹(ℝ)` integrability of
   `u ↦ shortIntervalMellinKernel Δ a b (macroBump a b r) t (σ + i u)` via 3-fold IBP.
2. `fourier_macroBump_mobiusMultSum_eq_mellin`: exact Mellin/Perron identity on `Re(s) = 5/4`
   (zero Perron truncation error!) via `inv_riemannZeta_eq_tsum_moebius` and Mathlib's
   `Continuous.fourier_fourierInv_eq`:
   `∫ y in a..b, φ(y) S_Δ(y) e^{-i t y} = (1 / (2π)) ∫ u : ℝ, ζ(5/4 + i u)⁻¹ K_{Δ,a,b,φ}(t; 5/4 + i u)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate FourierTransform RealInnerProductSpace Topology
open Complex MeasureTheory Real Set Filter
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-- Exact integrability of `u ↦ shortIntervalMellinKernel Δ a b (macroBump a b r) t (σ + i u)` over `ℝ`. -/
lemma integrable_shortIntervalMellinKernel_macroBump {Δ a b r t σ : ℝ}
    (hΔ : 0 ≤ Δ) (hr : 0 < r) (h2r : 2 * r ≤ b - a) :
    Integrable (fun u : ℝ =>
      shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)) volume := by
  have hab : a ≤ b := by linarith
  have hcont : Continuous (fun u : ℝ =>
      shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
    have hdiff := differentiable_shortIntervalMellinKernel (Δ := Δ) (a := a) (b := b) (M_φ := 1)
      hab zero_le_one (continuous_macroBump hr h2r).aestronglyMeasurable
      (fun y _ => by
        have h := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r
        rw [abs_of_nonneg h.1]; exact h.2) t
    exact hdiff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  set M_exp : ℝ := max (Real.exp (σ * a)) (Real.exp (σ * b))
  set C_E : ℝ := max 1 (Real.exp (σ * Δ)) * Δ
  set C_0 : ℝ := C_E * (M_exp * (b - a))
  set C_3 : ℝ := C_E * ((120 / r ^ 2) * M_exp)
  set C_tot : ℝ := max C_0 C_3 * 2
  have hdom_int : Integrable (fun u : ℝ => C_tot / (1 + (u - t) ^ 2)) volume := by
    have h1 : Integrable (fun v : ℝ => (1 + v ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have h2 : Integrable (fun u : ℝ => (1 + (u - t) ^ 2)⁻¹) volume := h1.comp_sub_right t
    simpa [div_eq_mul_inv] using h2.const_mul C_tot
  refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  have hE : ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ C_E := by
    simpa [C_E] using norm_shortIntervalDiffFactor_le_length hΔ ((σ : ℂ) + (u : ℂ) * Complex.I)
  rw [shortIntervalMellinKernel, norm_mul]
  by_cases hut : |u - t| ≤ 1
  · have hΦ : ‖bumpMellinTransform a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        M_exp * (b - a) := by
      unfold bumpMellinTransform
      calc ‖∫ y in a..b, (macroBump a b r y : ℂ) *
              Complex.exp ((((σ : ℂ) + (u : ℂ) * Complex.I) - (t : ℂ) * Complex.I) * (y : ℂ))‖
          ≤ M_exp * |b - a| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
            rw [Set.uIoc_of_le hab] at hy
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
                show ((((σ : ℂ) + (u : ℂ) * Complex.I) - (t : ℂ) * Complex.I) * (y : ℂ)).re = σ * y by simp]
            have hmb := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r
            have hexp : Real.exp (σ * y) ≤ M_exp := by
              by_cases hσ : 0 ≤ σ
              · exact (Real.exp_le_exp.mpr (by nlinarith [hy.2])).trans (le_max_right _ _)
              · exact (Real.exp_le_exp.mpr (by nlinarith [hy.1])).trans (le_max_left _ _)
            rw [abs_of_nonneg hmb.1]
            calc macroBump a b r y * Real.exp (σ * y)
                ≤ 1 * M_exp := mul_le_mul hmb.2 hexp (Real.exp_pos _).le zero_le_one
              _ = M_exp := one_mul _
        _ = M_exp * (b - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    have hprod : ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ *
        ‖bumpMellinTransform a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ C_0 :=
      mul_le_mul hE hΦ (norm_nonneg _) (by dsimp [C_E]; positivity)
    have hden : 1 + (u - t) ^ 2 ≤ 2 := by
      have : (u - t) ^ 2 ≤ 1 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hut 2).trans (by norm_num)
      linarith
    have hpos_den : 0 < 1 + (u - t) ^ 2 := by positivity
    calc _ ≤ C_0 := hprod
      _ ≤ max C_0 C_3 := le_max_left _ _
      _ ≤ max C_0 C_3 * 2 / (1 + (u - t) ^ 2) := by
          rw [le_div_iff₀ hpos_den]
          have : 0 ≤ max C_0 C_3 := le_trans (by dsimp [C_0, C_E, M_exp]; positivity) (le_max_left _ _)
          nlinarith
  · push Not at hut
    have hne : (((σ : ℂ) + (u : ℂ) * Complex.I)).im ≠ t := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]
      intro h; rw [h, sub_self, abs_zero] at hut; linarith
    have hΦ := norm_bumpMellinTransform_macroBump_ibp3_le (a := a) (b := b) (r := r) (t := t) hr h2r hne
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hΦ
    have h12 : 1 + (u - t) ^ 2 ≤ 2 * |u - t| ^ 3 := by
      have hsq : (u - t) ^ 2 = |u - t| ^ 2 := (sq_abs _).symm
      rw [hsq]
      have h1 : 1 ≤ |u - t| ^ 3 := one_le_pow₀ hut.le
      have h2 : |u - t| ^ 2 ≤ |u - t| ^ 3 := by nlinarith [sq_nonneg |u - t|]
      linarith
    have hprod : ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ *
        ‖bumpMellinTransform a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        C_3 / |u - t| ^ 3 := by
      calc _ ≤ C_E * ((120 / r ^ 2) * M_exp / |u - t| ^ 3) :=
            mul_le_mul hE hΦ (norm_nonneg _) (by dsimp [C_E]; positivity)
        _ = C_3 / |u - t| ^ 3 := by dsimp [C_3]; ring
    calc _ ≤ C_3 / |u - t| ^ 3 := hprod
      _ ≤ max C_0 C_3 / |u - t| ^ 3 := div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ C_tot / (1 + (u - t) ^ 2) := by
          dsimp only [C_tot]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ max C_0 C_3 := le_trans (by dsimp [C_0, C_E, M_exp]; positivity) (le_max_left _ _)
          nlinarith

/-- Single-term Mellin inversion for `n ≥ 1` on `Re(s) = 5/4` via Mathlib's `Continuous.fourier_fourierInv_eq`. -/
private lemma single_term_mellin_inversion {Δ a b r t : ℝ} (hΔ : 0 < Δ) (hr : 0 < r)
    (h2r : 2 * r ≤ b - a) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (2 * Real.pi) : ℂ) *
        ∫ u : ℝ, (n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) =
      ∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)),
        (macroBump a b r y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) := by
  have hab : a ≤ b := by linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  let φ : ℝ → ℝ := macroBump a b r
  have hφ_cont : Continuous φ := continuous_macroBump hr h2r
  let g : ℝ → ℂ := fun z => ∫ w in (0 : ℝ)..Δ, (φ (z - w) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * ((z - w : ℝ) : ℂ)))
  let f : ℝ → ℂ := fun z => Complex.exp (((5 / 4 : ℝ) : ℂ) * (z : ℂ)) * g z
  have hg_cont : Continuous g := by
    have hcont2 : Continuous (fun p : ℝ × ℝ => (φ (p.1 - p.2) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)))) := by
      have hsub : Continuous (fun p : ℝ × ℝ => p.1 - p.2) := continuous_fst.sub continuous_snd
      exact (Complex.continuous_ofReal.comp (hφ_cont.comp hsub)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hsub)).neg)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 Δ
  have hf_cont : Continuous f :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul hg_cont
  have hf_supp : ∀ z : ℝ, z ∉ Set.Icc a (b + Δ) → f z = 0 := by
    intro z hz
    have hg0 : g z = 0 := by
      dsimp only [g]
      rw [intervalIntegral.integral_of_le hΔ.le]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
      have hout : z - w ≤ a ∨ b ≤ z - w := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hz
        rcases hz with h1 | h2
        · exact Or.inl (by linarith [hw.1])
        · exact Or.inr (by linarith [hw.2])
      rw [show φ (z - w) = 0 from macroBump_eq_zero_of_not_mem hout hr h2r, Complex.ofReal_zero, zero_mul]
    simp [f, hg0]
  have hf_int : Integrable f volume := by
    have hfeq : f = (Set.Icc a (b + Δ)).indicator f := by
      ext z; by_cases hz : z ∈ Set.Icc a (b + Δ)
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, hf_supp z hz]
    rw [hfeq]
    exact hf_cont.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hfinv_eq : ∀ ξ : ℝ,
      (𝓕⁻ f) ξ = shortIntervalMellinKernel Δ a b φ t ((5 / 4 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
    intro ξ
    set s : ℂ := (5 / 4 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    rw [Real.fourierInv_eq']
    have h1 : ∀ z : ℝ, Complex.exp (↑(2 * Real.pi * ⟪z, ξ⟫) * Complex.I) • f z =
        ∫ w in (0 : ℝ)..Δ, Complex.exp (s * (z : ℂ)) * ((φ (z - w) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * ((z - w : ℝ) : ℂ)))) := by
      intro z
      dsimp only [f, g]
      rw [smul_eq_mul, ← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ => ?_
      have hexp : Complex.exp (↑(2 * Real.pi * ⟪z, ξ⟫) * Complex.I) * Complex.exp (((5 / 4 : ℝ) : ℂ) * (z : ℂ)) =
          Complex.exp (s * (z : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [s]; simp [RCLike.inner_apply]; ring
      rw [← mul_assoc, hexp, mul_assoc]
    simp_rw [h1]
    have hIcc : ∫ z : ℝ, (∫ w in (0 : ℝ)..Δ, Complex.exp (s * (z : ℂ)) *
          ((φ (z - w) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * ((z - w : ℝ) : ℂ))))) =
        ∫ z in Set.Icc a (b + Δ), ∫ w in Set.Ioc (0 : ℝ) Δ, Complex.exp (s * (z : ℂ)) *
          ((φ (z - w) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * ((z - w : ℝ) : ℂ)))) := by
      simp_rw [intervalIntegral.integral_of_le hΔ.le]
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro z hz
      have h0 : ∀ w ∈ Set.Ioc (0 : ℝ) Δ,
          Complex.exp (s * (z : ℂ)) * ((φ (z - w) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * ((z - w : ℝ) : ℂ)))) = 0 := by
        intro w hw
        have hout : z - w ≤ a ∨ b ≤ z - w := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hz
          rcases hz with h1 | h2
          · exact Or.inl (by linarith [hw.1])
          · exact Or.inr (by linarith [hw.2])
        rw [show φ (z - w) = 0 from macroBump_eq_zero_of_not_mem hout hr h2r, Complex.ofReal_zero, zero_mul, mul_zero]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero h0
    rw [hIcc]
    let H : ℝ × ℝ → ℂ := fun p => Complex.exp (s * (p.1 : ℂ)) *
      ((φ (p.1 - p.2) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * ((p.1 - p.2 : ℝ) : ℂ))))
    have hH_cont : Continuous H := by
      dsimp only [H]
      have hsub : Continuous (fun p : ℝ × ℝ => p.1 - p.2) := continuous_fst.sub continuous_snd
      exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
        ((Complex.continuous_ofReal.comp (hφ_cont.comp hsub)).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hsub)).neg))
    have hH_int : Integrable H ((volume.restrict (Set.Icc a (b + Δ))).prod (volume.restrict (Set.Ioc 0 Δ))) := by
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a) (b := b + Δ)).prod (isCompact_Icc (a := (0 : ℝ)) (b := Δ))).exists_bound_of_continuousOn hH_cont.continuousOn
      have hfin1 : volume (Set.Icc a (b + Δ)) < ⊤ := by simp [Real.volume_Icc]
      have hconst : Integrable (fun _ : ℝ × ℝ => M * (1 : ℝ))
          ((volume.restrict (Set.Icc a (b + Δ))).prod (volume.restrict (Set.Ioc 0 Δ))) :=
        (integrableOn_const (hs := hfin1.ne) (C := M)).mul_prod
          (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
      refine hconst.mono' hH_cont.aestronglyMeasurable ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)] with p hp
      simpa only [mul_one] using hM p ⟨hp.1, Set.Ioc_subset_Icc_self hp.2⟩
    rw [MeasureTheory.integral_integral_swap hH_int]
    have hinner : ∀ w ∈ Set.Ioc (0 : ℝ) Δ,
        ∫ z in Set.Icc a (b + Δ), H (z, w) =
          Complex.exp (s * (w : ℂ)) * bumpMellinTransform a b φ t s := by
      intro w hw
      have hfull : ∫ z in Set.Icc a (b + Δ), H (z, w) = ∫ z : ℝ, H (z, w) := by
        refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        have hout : z - w ≤ a ∨ b ≤ z - w := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hz
          rcases hz with h1 | h2
          · exact Or.inl (by linarith [hw.1])
          · exact Or.inr (by linarith [hw.2])
        simp [H, show φ (z - w) = 0 from macroBump_eq_zero_of_not_mem hout hr h2r]
      rw [hfull, ← MeasureTheory.integral_add_right_eq_self (fun z => H (z, w)) w]
      have hred : ∫ y : ℝ, H (y + w, w) = ∫ y in Set.Ioc a b, H (y + w, w) := by
        refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
        have hout : y ≤ a ∨ b ≤ y := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
          rcases hy with h1 | h2; exact Or.inl h1; exact Or.inr h2.le
        simp [H, show φ y = 0 from macroBump_eq_zero_of_not_mem hout hr h2r]
      rw [hred, ← intervalIntegral.integral_of_le hab, bumpMellinTransform, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      dsimp only [H]; simp only [add_sub_cancel_right]
      have hexp : Complex.exp (s * ((y + w : ℝ) : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
          Complex.exp (s * (w : ℂ)) * Complex.exp ((s - (t : ℂ) * Complex.I) * (y : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (φ y : ℂ) * hexp
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner,
        MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le hΔ.le]
    rfl
  have hfinv_int : Integrable (𝓕⁻ f) volume := by
    have h54 : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; rfl
    have h1 := integrable_shortIntervalMellinKernel_macroBump (Δ := Δ) (a := a) (b := b) (r := r) (t := t)
      (σ := 5 / 4) hΔ.le hr h2r
    simp_rw [h54] at h1
    have h2 := h1.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)
    exact h2.congr (Eventually.of_forall fun ξ => (hfinv_eq ξ).symm)
  have hf_fourier_int : Integrable (𝓕 f) volume := by
    have hneg : ∀ ξ : ℝ, (𝓕 f) ξ = (𝓕⁻ f) (-ξ) := fun ξ => by
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    exact (hfinv_int.comp_neg).congr (Eventually.of_forall fun ξ => (hneg ξ).symm)
  have hinv := hf_int.fourier_fourierInv_eq hf_fourier_int (v := Real.log (n : ℝ)) hf_cont.continuousAt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlogn : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  have hlhs_sub : (1 / (2 * Real.pi) : ℂ) *
        ∫ u : ℝ, (n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
          shortIntervalMellinKernel Δ a b φ t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) =
      Complex.exp (-(((5 / 4 : ℝ) : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ))) * (𝓕 (𝓕⁻ f) (Real.log (n : ℝ))) := by
    rw [Real.fourier_eq']
    let K_fn : ℝ → ℂ := fun u => Complex.exp (-(Complex.I * (u : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ))) *
      shortIntervalMellinKernel Δ a b φ t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)
    have hsub := MeasureTheory.Measure.integral_comp_mul_left K_fn (2 * Real.pi)
    rw [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), Complex.real_smul] at hsub
    have h1 : ∀ ξ : ℝ, Complex.exp (↑(-2 * Real.pi * ⟪ξ, Real.log (n : ℝ)⟫) * Complex.I) • (𝓕⁻ f) ξ =
        K_fn (2 * Real.pi * ξ) := fun ξ => by
      rw [hfinv_eq ξ, smul_eq_mul]; dsimp only [K_fn]
      congr 2; simp [RCLike.inner_apply]; ring
    simp_rw [h1]
    rw [hsub]
    have h2 : ∀ u : ℝ, (n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
          shortIntervalMellinKernel Δ a b φ t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) =
        Complex.exp (-(((5 / 4 : ℝ) : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ))) * K_fn u := fun u => by
      dsimp only [K_fn]
      rw [Complex.cpow_def_of_ne_zero hne, hlogn, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [h2]
    rw [MeasureTheory.integral_const_mul, one_div, Complex.ofReal_inv]
    push_cast; ring
  rw [hlhs_sub, hinv]
  dsimp only [f, g]
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (f := fun y : ℝ => (φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))
    (Real.log (n : ℝ)) (a := 0) (b := Δ)
  simpa only [sub_zero] using hcomp

/-- **Exact Mellin/Perron Representation on `Re(s) = 5/4` (`fourier_macroBump_mobiusMultSum_eq_mellin`):**
Zero Perron truncation error! -/
theorem fourier_macroBump_mobiusMultSum_eq_mellin {Δ a b r t : ℝ} (hΔ : 0 < Δ) (hr : 0 < r)
    (h2r : 2 * r ≤ b - a) (ha : 0 ≤ a) :
    ∫ y in a..b, (macroBump a b r y : ℂ) * (mobiusMultSum Δ y : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ u : ℝ, (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) := by
  have hab : a ≤ b := by linarith
  let φ : ℝ → ℝ := macroBump a b r
  let K : ℝ → ℂ := fun u => shortIntervalMellinKernel Δ a b φ t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)
  have hK_int : Integrable K volume := by
    have h54 : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; rfl
    simpa only [K, h54] using
      integrable_shortIntervalMellinKernel_macroBump (Δ := Δ) (a := a) (b := b) (r := r) (t := t) (σ := 5 / 4) hΔ.le hr h2r
  have htsum_pt : ∀ u : ℝ, (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ * K u =
      ∑' n : ℕ, (ArithmeticFunction.moebius n : ℂ) * ((n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) * K u) := by
    intro u
    rw [inv_riemannZeta_eq_tsum_moebius (by simp; norm_num), ← tsum_mul_right]
    congr 1; ext n; ring
  have hterm_int : ∀ n : ℕ, Integrable (fun u : ℝ =>
      (ArithmeticFunction.moebius n : ℂ) * ((n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) * K u)) volume := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hcont_pow : Continuous (fun u : ℝ => (n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I))) := by
        have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
        have hrew : (fun u : ℝ => (n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I))) =
            fun u : ℝ => Complex.exp (Complex.log (n : ℂ) * (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I))) := by
          ext u; rw [Complex.cpow_def_of_ne_zero hne]
        rw [hrew]; fun_prop
      refine (hK_int.norm.const_mul ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹).mono'
        (aestronglyMeasurable_const.mul (hcont_pow.aestronglyMeasurable.mul hK_int.aestronglyMeasurable))
        (Eventually.of_forall fun u => ?_)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          show (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)).re = -(5 / 4 : ℝ) by simp,
          Real.rpow_neg hn_pos.le]
      calc ‖(ArithmeticFunction.moebius n : ℂ)‖ * (((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ‖K u‖)
          ≤ 1 * (((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ‖K u‖) :=
            mul_le_mul_of_nonneg_right (norm_moebius_le_one n) (by positivity)
        _ = ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ‖K u‖ := one_mul _
  have hsum_norm : Summable (fun n : ℕ => ∫ u : ℝ,
      ‖(ArithmeticFunction.moebius n : ℂ) * ((n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) * K u)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (summable_nat_rpow_inv_five_fourths.mul_right (∫ u : ℝ, ‖K u‖))
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      calc ∫ u : ℝ, ‖(ArithmeticFunction.moebius n : ℂ) * ((n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) * K u)‖
          ≤ ∫ u : ℝ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ‖K u‖ := by
            refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (hK_int.norm.const_mul _) (Eventually.of_forall fun u => ?_)
            dsimp only
            rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
                show (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)).re = -(5 / 4 : ℝ) by simp,
                Real.rpow_neg hn_pos.le]
            calc ‖(ArithmeticFunction.moebius n : ℂ)‖ * (((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ‖K u‖)
                ≤ 1 * (((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ‖K u‖) :=
                  mul_le_mul_of_nonneg_right (norm_moebius_le_one n) (by positivity)
              _ = ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ‖K u‖ := one_mul _
        _ = ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ∫ u : ℝ, ‖K u‖ := MeasureTheory.integral_const_mul _ _
  have hswap : ∫ u : ℝ, (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ * K u =
      ∑' n : ℕ, ∫ u : ℝ, (ArithmeticFunction.moebius n : ℂ) * ((n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) * K u) := by
    simp_rw [htsum_pt]
    exact MeasureTheory.integral_tsum (fun n => (hterm_int n).aestronglyMeasurable)
      (by
        have hlt : ∑' n : ℕ, ∫⁻ u : ℝ, ‖(ArithmeticFunction.moebius n : ℂ) *
            ((n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) * K u)‖ₑ < ⊤ := by
          have hconv : ∀ n : ℕ, ∫⁻ u : ℝ, ‖(ArithmeticFunction.moebius n : ℂ) *
              ((n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) * K u)‖ₑ =
              ENNReal.ofReal (∫ u : ℝ, ‖(ArithmeticFunction.moebius n : ℂ) *
                ((n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) * K u)‖) := fun n => by
            rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm (hterm_int n)]
          simp_rw [hconv]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hsum_norm]
          exact ENNReal.ofReal_lt_top
        exact hlt.ne)
  rw [hswap, ← tsum_mul_left]
  have hterm_eq : ∀ n : ℕ,
      (1 / (2 * Real.pi) : ℂ) *
          ∫ u : ℝ, (ArithmeticFunction.moebius n : ℂ) * ((n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) * K u) =
        if n ∈ Finset.Ioc (Nat.floor (Real.exp a)) (Nat.floor (Real.exp (b + Δ))) then
          (ArithmeticFunction.moebius n : ℂ) *
            ∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)),
              (φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))
        else 0 := by
    intro n
    rw [MeasureTheory.integral_const_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : (0 : ℕ) ∉ Finset.Ioc (Nat.floor (Real.exp a)) (Nat.floor (Real.exp (b + Δ))) := by
        simp [Finset.mem_Ioc]
      rw [ite_eq_right h0]; simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hinv := single_term_mellin_inversion (t := t) hΔ hr h2r hn1
      have hlhs : (1 / (2 * Real.pi) : ℂ) * ((ArithmeticFunction.moebius n : ℂ) *
            ∫ u : ℝ, (n : ℂ) ^ (-((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) * K u) =
          (ArithmeticFunction.moebius n : ℂ) *
            ∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)),
              (φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) := by
        rw [← mul_left_comm, hinv]
      rw [hlhs]
      by_cases hmem : n ∈ Finset.Ioc (Nat.floor (Real.exp a)) (Nat.floor (Real.exp (b + Δ)))
      · rw [ite_eq_left hmem]
      · rw [ite_eq_right hmem]
        have hint0 : ∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)),
              (φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) = 0 := by
          rw [intervalIntegral.integral_of_le (by linarith : Real.log (n : ℝ) - Δ ≤ Real.log (n : ℝ))]
          refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
          simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hmem
          have hout : y ≤ a ∨ b ≤ y := by
            rcases hmem with hle | hgt
            · refine Or.inl ?_
              have hn_le : (n : ℝ) ≤ Real.exp a :=
                (by exact_mod_cast hle : (n : ℝ) ≤ (Nat.floor (Real.exp a) : ℝ)).trans (Nat.floor_le (Real.exp_pos _).le)
              have hlog := Real.log_le_log (by exact_mod_cast hn1) hn_le
              rw [Real.log_exp] at hlog; linarith [hy.2]
            · refine Or.inr ?_
              have hn_gt : Real.exp (b + Δ) < (n : ℝ) := by
                have h1 : Real.exp (b + Δ) < (Nat.floor (Real.exp (b + Δ)) : ℝ) + 1 := Nat.lt_floor_add_one _
                have h2 : (Nat.floor (Real.exp (b + Δ)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
                linarith
              have hlog := Real.log_lt_log (Real.exp_pos _) hn_gt
              rw [Real.log_exp] at hlog; linarith [hy.1]
          rw [show φ y = 0 from macroBump_eq_zero_of_not_mem hout hr h2r, Complex.ofReal_zero, zero_mul]
        rw [hint0, mul_zero]
  simp_rw [hterm_eq]
  set S_n : Finset ℕ := Finset.Ioc (Nat.floor (Real.exp a)) (Nat.floor (Real.exp (b + Δ)))
  rw [tsum_eq_sum (s := S_n) (fun n hnot => ite_eq_right hnot)]
  have hsum_ite : ∑ n ∈ S_n, (if n ∈ S_n then (ArithmeticFunction.moebius n : ℂ) *
        ∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)),
          (φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) else 0) =
      ∑ n ∈ S_n, (ArithmeticFunction.moebius n : ℂ) *
        ∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)),
          (φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) :=
    Finset.sum_congr rfl fun n hn => ite_eq_left hn
  rw [hsum_ite]
  have hterm_ind : ∀ n ∈ S_n,
      (ArithmeticFunction.moebius n : ℂ) *
          ∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)),
            (φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
        ∫ y in a..b,
          (if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
            then (ArithmeticFunction.moebius n : ℂ) else 0) *
          ((φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) := by
    intro n hn
    have hn_pos : 1 ≤ n := by
      have h1 : 1 ≤ Nat.floor (Real.exp a) := Nat.le_floor (Real.one_le_exp ha)
      have := (Finset.mem_Ioc.mp hn).1; omega
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    rw [intervalIntegral.integral_of_le (by linarith : Real.log (n : ℝ) - Δ ≤ Real.log (n : ℝ)),
        intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae ?_
    have hne_pts : ∀ᵐ y : ℝ ∂volume, y ≠ Real.log (n : ℝ) - Δ ∧ y ≠ Real.log (n : ℝ) := by
      have h1 : ∀ᵐ y : ℝ ∂volume, y ∉ ({Real.log (n : ℝ) - Δ, Real.log (n : ℝ)} : Set ℝ) := by
        rw [ae_iff]; simp only [not_not]
        exact ((Set.finite_singleton _).insert _).measure_zero volume
      exact h1.mono fun y hy => by simpa [not_or] using hy
    filter_upwards [hne_pts] with y ⟨hy1, hy2⟩
    by_cases hy_ab : y ∈ Set.Ioc a b
    · have hiff : (Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))) ↔
          y ∈ Set.Ioc (Real.log (n : ℝ) - Δ) (Real.log (n : ℝ)) := by
        have hlt_iff : Nat.floor (Real.exp y) < n ↔ y < Real.log (n : ℝ) := by
          rw [Nat.floor_lt (Real.exp_pos _).le, ← Real.log_lt_log_iff (Real.exp_pos _) hnr_pos, Real.log_exp]
        have hle_iff : n ≤ Nat.floor (Real.exp (y + Δ)) ↔ Real.log (n : ℝ) - Δ ≤ y := by
          rw [Nat.le_floor_iff (Real.exp_pos _).le, ← Real.log_le_log_iff hnr_pos (Real.exp_pos _), Real.log_exp]
          constructor <;> intro h <;> linarith
        rw [hlt_iff, hle_iff]; simp only [Set.mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne h2 hy1.symm, h1.le⟩
        · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne h2 hy2, h1.le⟩
      by_cases hmem : y ∈ Set.Ioc (Real.log (n : ℝ) - Δ) (Real.log (n : ℝ))
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy_ab, ite_eq_left (hiff.mpr hmem)]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hy_ab,
            ite_eq_right (fun h => hmem (hiff.mp h)), zero_mul]
    · rw [Set.indicator_of_notMem hy_ab]
      have hout : y ≤ a ∨ b ≤ y := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy_ab
        rcases hy_ab with h1 | h2; exact Or.inl h1; exact Or.inr h2.le
      have hφ0 : φ y = 0 := macroBump_eq_zero_of_not_mem hout hr h2r
      by_cases hmem : y ∈ Set.Ioc (Real.log (n : ℝ) - Δ) (Real.log (n : ℝ))
      · simp [hmem, hφ0]
      · simp [hmem]
  rw [Finset.sum_congr rfl hterm_ind]
  have hint_n : ∀ n ∈ S_n, IntervalIntegrable (fun y : ℝ =>
      (if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
        then (ArithmeticFunction.moebius n : ℂ) else 0) *
      ((φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))) volume a b := by
    intro n _
    have hm : Measurable (fun y : ℝ => if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
        then (ArithmeticFunction.moebius n : ℂ) else 0) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_lt (Nat.measurable_floor.comp Real.continuous_exp.measurable) measurable_const).inter
        (measurableSet_le measurable_const (Nat.measurable_floor.comp (Real.continuous_exp.comp (continuous_id.add continuous_const)).measurable))
    have hc : Continuous (fun y : ℝ => (φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) :=
      (Complex.continuous_ofReal.comp (continuous_macroBump hr h2r)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg)
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := 1))
      (hm.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show -(Complex.I * (t : ℂ) * (y : ℂ)) = (-(t * y) : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hmb := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r
    have h1 : ‖if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
        then (ArithmeticFunction.moebius n : ℂ) else 0‖ ≤ 1 := by
      split_ifs; exact norm_moebius_le_one n; simp
    rw [abs_of_nonneg hmb.1]
    exact (mul_le_mul h1 hmb.2 hmb.1 zero_le_one).trans (by norm_num)
  have hsum_int : ∀ (S : Finset ℕ), (∀ n ∈ S, IntervalIntegrable (fun y : ℝ =>
        (if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
          then (ArithmeticFunction.moebius n : ℂ) else 0) *
        ((φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))) volume a b) →
      IntervalIntegrable (fun y : ℝ => ∑ n ∈ S,
        (if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
          then (ArithmeticFunction.moebius n : ℂ) else 0) *
        ((φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))) volume a b ∧
      (∑ n ∈ S, ∫ y in a..b,
        (if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
          then (ArithmeticFunction.moebius n : ℂ) else 0) *
        ((φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))) =
      ∫ y in a..b, ∑ n ∈ S,
        (if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
          then (ArithmeticFunction.moebius n : ℂ) else 0) *
        ((φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [intervalIntegrable_const]
    | @insert m s hms ih =>
      intro h
      obtain ⟨hs_int, hs_eq⟩ := ih (fun n hn => h n (Finset.mem_insert_of_mem hn))
      have hm_int := h m (Finset.mem_insert_self m s)
      have hrw : (fun y : ℝ => ∑ n ∈ insert m s,
            (if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
              then (ArithmeticFunction.moebius n : ℂ) else 0) *
            ((φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))) =
          fun y => (if Nat.floor (Real.exp y) < m ∧ m ≤ Nat.floor (Real.exp (y + Δ))
              then (ArithmeticFunction.moebius m : ℂ) else 0) *
            ((φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) +
            ∑ n ∈ s, (if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
              then (ArithmeticFunction.moebius n : ℂ) else 0) *
            ((φ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) := by
        ext y; exact Finset.sum_insert hms
      refine ⟨by rw [hrw]; exact hm_int.add hs_int, ?_⟩
      rw [Finset.sum_insert hms, hs_eq, ← intervalIntegral.integral_add hm_int hs_int, ← hrw]
  rw [(hsum_int S_n hint_n).2]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [Set.uIcc_of_le hab] at hy
  rw [← Finset.sum_mul, mul_assoc, mul_left_comm (macroBump a b r y : ℂ)]
  have hsum_eq : (mobiusMultSum Δ y : ℂ) =
      ∑ n ∈ S_n, if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
        then (ArithmeticFunction.moebius n : ℂ) else 0 := by
    unfold mobiusMultSum; push_cast
    have hsub : Finset.Ioc (Nat.floor (Real.exp y)) (Nat.floor (Real.exp (y + Δ))) ⊆ S_n := by
      intro n hn; simp only [S_n, Finset.mem_Ioc] at hn ⊢
      exact ⟨lt_of_le_of_lt (Nat.floor_mono (Real.exp_le_exp.mpr hy.1)) hn.1,
             hn.2.trans (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [hy.2])))⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => by rw [ite_eq_left (Finset.mem_Ioc.mp hn)]
    · intro n _ hnot; rw [ite_eq_right (by simpa [Finset.mem_Ioc] using hnot)]
  rw [hsum_eq]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `fourier_macroBump_mobiusMultSum_eq_mellin` on `[0, 1]` with `r = 1/4, Δ = 1/10, t = 20`. -/
example :
    ∫ y in (0 : ℝ)..1, (macroBump 0 1 (1 / 4) y : ℂ) * (mobiusMultSum (1 / 10) y : ℂ) *
        Complex.exp (-(Complex.I * (20 : ℂ) * (y : ℂ))) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ u : ℝ, (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          shortIntervalMellinKernel (1 / 10) 0 1 (macroBump 0 1 (1 / 4)) 20 ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) :=
  fourier_macroBump_mobiusMultSum_eq_mellin (by norm_num) (by norm_num) (by norm_num) le_rfl

end ZeroHardGapAH.ParityPerron
