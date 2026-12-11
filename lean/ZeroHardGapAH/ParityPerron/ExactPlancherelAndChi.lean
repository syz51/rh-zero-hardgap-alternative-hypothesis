/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PureAHBase.P1_DefsAndTheta
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Exact Constant-`1` Plancherel & Exact `‖χ(1/2 - c_L + i u)‖` Product

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. **Exact `L²(ℝ)` Plancherel Isometry** (`exact_plancherel_interval_eq`,
   `exact_plancherel_interval_le`, `exact_plancherel_freq_split`):
   Bridges Mathlib's `MeasureTheory.Lp.norm_fourier_eq` to concrete `intervalIntegral` Fourier
   transforms `∫ x in a..b, f x * exp (-i t x)` with **exact** constant `1 / (2π)` (zero `exp(1/2)`
   loss!) and orthogonal frequency-band splitting at any cutoff `T_U > 0`.
2. **Exact Algebraic `χ` Product Identity at Integer Shifts** (`norm_chiFE_half_sub_nat`,
   `norm_chiFE_half_sub_nat_le`):
   Uses `Gammaℝ_add_two` and `norm_Gammaℝ_conj` from `B22PureAHBase.P1_DefsAndTheta` to prove the
   exact product identity
   `‖chiFE ((1/2 - c_L : ℝ) + i u)‖ = ∏ j ∈ Finset.range c_L, ‖(1/2 - c_L + 2 j) + i u‖ / (2π)`
   for EVERY `c_L : ℕ` and `u ≠ 0` (exact asymptotic constant `1`, zero Stirling `exp 4` loss!),
   together with a uniform upper bound on `α ∈ [-c_L, 3/4]`.
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate FourierTransform Topology
open Complex MeasureTheory Real Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Exact `L²(ℝ)` Plancherel Isometry via Mathlib `Lp.norm_fourier_eq` -/

/-- Exact agreement between Mathlib's `Lp` Fourier transform `𝓕 (hf2.toLp f)` and the pointwise
Lebesgue integral `Real.fourierIntegral f` for any `f ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`. -/
private lemma lp_fourier_ae_eq_fourierIntegral {f : ℝ → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((𝓕 (hf2.toLp f) : MeasureTheory.Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  set F_lp : MeasureTheory.Lp ℂ 2 volume := 𝓕 (hf2.toLp f) with hFlp_def
  have h1 : ∀ g : SchwartzMap ℝ ℂ,
      ∫ ξ : ℝ, g ξ * (F_lp : ℝ → ℂ) ξ = ∫ ξ : ℝ, g ξ * (𝓕 f) ξ := by
    intro g
    have htd : 𝓕 (MeasureTheory.Lp.toTemperedDistribution (hf2.toLp f)) =
        MeasureTheory.Lp.toTemperedDistribution F_lp :=
      MeasureTheory.Lp.fourier_toTemperedDistribution_eq (hf2.toLp f)
    have happ := congrArg (fun T : TemperedDistribution ℝ ℂ => T g) htd
    simp only [TemperedDistribution.fourier_apply] at happ
    have hlhs : (MeasureTheory.Lp.toTemperedDistribution F_lp) g =
        ∫ ξ : ℝ, g ξ * (F_lp : ℝ → ℂ) ξ := by
      simp [MeasureTheory.Lp.toTemperedDistribution_apply, smul_eq_mul]
    have hrhs1 : (MeasureTheory.Lp.toTemperedDistribution (hf2.toLp f)) (𝓕 g) =
        ∫ x : ℝ, (𝓕 g) x * f x := by
      rw [MeasureTheory.Lp.toTemperedDistribution_apply]
      refine MeasureTheory.integral_congr_ae ((hf2.coeFn_toLp).mono fun x hx => ?_)
      simp [smul_eq_mul, hx]
    have hflip : ∫ x : ℝ, (𝓕 g) x * f x = ∫ ξ : ℝ, g ξ * (𝓕 f) ξ := by
      have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) (e := Real.fourierChar) (μ := volume) (ν := volume)
        (f := (g : ℝ → ℂ)) (g := f) Real.continuous_fourierChar continuous_inner g.integrable hf1
      have hLflip : (innerₗ ℝ).flip = innerₗ ℝ := by
        ext; simp [innerₗ]
      rw [hLflip] at h
      have h1' : ∀ x : ℝ, (𝓕 g) x * f x =
          (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (g : ℝ → ℂ) x) • f x := fun x => by
        rw [smul_eq_mul]; rfl
      have h2' : ∀ ξ : ℝ, g ξ * (𝓕 f) ξ =
          (g ξ) • (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f ξ) := fun ξ => by
        rw [smul_eq_mul]; rfl
      simpa only [h1', h2'] using h
    rw [← hlhs, ← happ, hrhs1, hflip]
  -- Now deduce `a.e.` equality from equality against all Schwartz functions
  let h : ℝ → ℂ := fun ξ => (F_lp : ℝ → ℂ) ξ - (𝓕 f) ξ
  have hh_loc : LocallyIntegrable h volume := by
    have h1_loc : LocallyIntegrable (F_lp : ℝ → ℂ) volume :=
      (MeasureTheory.Lp.memLp F_lp).locallyIntegrable (by norm_num)
    have h2_cont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1
    exact h1_loc.sub h2_cont.locallyIntegrable
  have hzero : ∀ φ : ℝ → ℂ, HasCompactSupport φ → ContDiff ℝ (⊤ : ℕ∞) φ →
      ∫ ξ : ℝ, φ ξ * h ξ = 0 := by
    intro φ hcs hcd
    let g : SchwartzMap ℝ ℂ := hcs.toSchwartzMap hcd
    have hg_eq : (g : ℝ → ℂ) = φ := rfl
    have hfg1 : Integrable (fun ξ => g ξ * (F_lp : ℝ → ℂ) ξ) volume := by
      have h2 := g.memLp 2 volume
      have h3 := MeasureTheory.Lp.memLp F_lp
      exact h2.integrable_mul h3
    have hfg2 : Integrable (fun ξ => g ξ * (𝓕 f) ξ) volume := by
      have hbd : ∀ ξ, ‖(𝓕 f) ξ‖ ≤ ∫ x, ‖f x‖ := fun ξ =>
        Real.norm_fourier_le_integral_norm f ξ
      exact (g.integrable.norm.mul_const (∫ x, ‖f x‖)).mono'
        (g.continuous.aestronglyMeasurable.mul
          (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf1).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbd ξ) (norm_nonneg _))
    have hsub : ∫ ξ : ℝ, φ ξ * h ξ =
        (∫ ξ : ℝ, g ξ * (F_lp : ℝ → ℂ) ξ) - ∫ ξ : ℝ, g ξ * (𝓕 f) ξ := by
      rw [← MeasureTheory.integral_sub hfg1 hfg2]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp [h, hg_eq, mul_sub]
    rw [hsub, h1 g, sub_self]
  have hae0 : h =ᵐ[volume] 0 := by
    exact ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_loc
      (fun φ hcd hcs => by
        have h0 := hzero (fun x => (φ x : ℂ)) (hcs.comp_left Complex.ofReal_zero)
          (Complex.ofRealCLM.contDiff.comp hcd)
        simpa [Complex.real_smul] using h0)
  exact hae0.mono fun ξ hξ => sub_eq_zero.mp hξ

/-- **Exact `L²(ℝ)` Plancherel Isometry (Angular-Frequency Convention):**
For ANY `a ≤ b` and bounded `AEStronglyMeasurable` `f : ℝ → ℂ` on `[a, b]`:
1. `t ↦ ‖∫ x in a..b, f x * exp (-i t x)‖²` is Lebesgue-integrable on `ℝ`;
2. `∫ x in a..b, ‖f x‖² = (1 / (2π)) * ∫ t : ℝ, ‖∫ x in a..b, f x * exp (-i t x)‖²`. -/
theorem exact_plancherel_interval_eq {a b M_f : ℝ} (hab : a ≤ b) (_hMf : 0 ≤ M_f)
    {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)))
    (hf_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ‖f x‖ ≤ M_f) :
    Integrable (fun t : ℝ => ‖∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2) volume ∧
    ∫ x in a..b, ‖f x‖ ^ 2 =
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2 := by
  let g : ℝ → ℂ := (Set.Icc a b).indicator f
  have hg_meas : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hf_meas
  have hg_bd : ∀ᵐ x ∂volume, ‖g x‖ ≤ (Set.Icc a b).indicator (fun _ => M_f) x := by
    have h1 : ∀ᵐ x ∂volume, x ∈ Set.Icc a b → ‖f x‖ ≤ M_f :=
      (ae_restrict_iff' measurableSet_Icc).mp hf_bd
    exact h1.mono fun x hx => by
      by_cases hmem : x ∈ Set.Icc a b
      · simp [g, hmem, hx hmem]
      · simp [g, hmem]
  have hI_fin : volume (Set.Icc a b) < ⊤ := by simp [Real.volume_Icc]
  have hg1 : Integrable g volume :=
    (integrableOn_const (hs := hI_fin.ne) (C := M_f)).integrable_indicator measurableSet_Icc |>.mono'
      hg_meas hg_bd
  have hg2 : MemLp g 2 volume := by
    refine MemLp.mono' (g := (Set.Icc a b).indicator (fun _ => M_f)) ?_ hg_meas hg_bd
    exact memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet M_f (Or.inr hI_fin.ne)
  set F_lp : MeasureTheory.Lp ℂ 2 volume := 𝓕 (hg2.toLp g)
  have hae : (F_lp : ℝ → ℂ) =ᵐ[volume] 𝓕 g := lp_fourier_ae_eq_fourierIntegral hg1 hg2
  -- Relate `𝓕 g ξ` to `∫ x in a..b, f x * exp (-i (2π ξ) x)`
  have hft_eq : ∀ ξ : ℝ,
      (𝓕 g) ξ = ∫ x in a..b, f x * Complex.exp (-(Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ))) := by
    intro ξ
    rw [Real.fourier_eq', intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Icc a b
    · simp only [Set.indicator_of_mem hx, g, smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
      congr 2; push_cast; ring
    · simp [hx, g]
  -- From `‖F_lp‖ = ‖hg2.toLp g‖` in `Lp ℂ 2 volume`, extract squared `L²` integral identity via `L2.inner_def`
  have hnorm_eq : ‖F_lp‖ = ‖hg2.toLp g‖ := MeasureTheory.Lp.norm_fourier_eq (hg2.toLp g)
  have hsq_eq : ∫ ξ : ℝ, ‖(F_lp : ℝ → ℂ) ξ‖ ^ 2 = ∫ x : ℝ, ‖(hg2.toLp g : ℝ → ℂ) x‖ ^ 2 := by
    have hsq := congrArg (fun r : ℝ => r ^ 2) hnorm_eq
    have hL2 : ∀ u : MeasureTheory.Lp ℂ 2 volume, ‖u‖ ^ 2 = ∫ x : ℝ, ‖(u : ℝ → ℂ) x‖ ^ 2 := fun u => by
      have h1 : (‖u‖ ^ 2 : ℝ) = (inner ℂ u u).re := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [h1, MeasureTheory.L2.inner_def]
      have hint : Integrable (fun x : ℝ => inner ℂ ((u : ℝ → ℂ) x) ((u : ℝ → ℂ) x)) volume :=
        MeasureTheory.L2.integrable_inner u u
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← hL2, ← hL2, hsq]
  have hF_sq_int_ξ : Integrable (fun ξ : ℝ => ‖(𝓕 g) ξ‖ ^ 2) volume :=
    (MeasureTheory.Lp.memLp F_lp).norm.integrable_sq.congr
      (hae.mono fun ξ hξ => by dsimp only; rw [hξ])
  have hlhs_eq : ∫ ξ : ℝ, ‖(𝓕 g) ξ‖ ^ 2 = ∫ x in a..b, ‖f x‖ ^ 2 := by
    have h1 : ∫ ξ : ℝ, ‖(𝓕 g) ξ‖ ^ 2 = ∫ ξ : ℝ, ‖(F_lp : ℝ → ℂ) ξ‖ ^ 2 :=
      MeasureTheory.integral_congr_ae (hae.symm.mono fun ξ hξ => by simp [hξ])
    have h2 : ∫ x : ℝ, ‖(hg2.toLp g : ℝ → ℂ) x‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 :=
      MeasureTheory.integral_congr_ae (hg2.coeFn_toLp.mono fun x hx => by simp [hx])
    have h3 : ∫ x : ℝ, ‖g x‖ ^ 2 = ∫ x in a..b, ‖f x‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Set.Icc a b <;> simp [g, hx]
    linarith [hsq_eq]
  -- Change variable `t = 2π ξ` (`ξ = t / (2π)`)
  let F : ℝ → ℝ := fun t => ‖∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2
  have hF_eq : ∀ ξ : ℝ, ‖(𝓕 g) ξ‖ ^ 2 = F (2 * Real.pi * ξ) := fun ξ => by simp [F, hft_eq ξ]
  have hF_int : Integrable F volume := by
    have h1 : Integrable (fun ξ : ℝ => F (2 * Real.pi * ξ)) volume :=
      hF_sq_int_ξ.congr (Eventually.of_forall hF_eq)
    have hpi_inv : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
    have h2 := h1.comp_mul_left' hpi_inv
    refine h2.congr (Eventually.of_forall fun t => ?_)
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    dsimp only; rw [mul_inv_cancel_left₀ hpi]
  have hsub := MeasureTheory.Measure.integral_comp_mul_left F (2 * Real.pi)
  simp only [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), smul_eq_mul] at hsub
  refine ⟨hF_int, ?_⟩
  have hrew : ∫ ξ : ℝ, ‖(𝓕 g) ξ‖ ^ 2 = ∫ ξ : ℝ, F (2 * Real.pi * ξ) :=
    MeasureTheory.integral_congr_ae (Eventually.of_forall hF_eq)
  rw [← hlhs_eq, hrew, hsub, one_div]

/-- **Exact Constant-`2π` Plancherel Upper Bound on Any Finite Frequency Interval `[c, d]`:** -/
theorem exact_plancherel_interval_le {a b c d M_f : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hMf : 0 ≤ M_f)
    {f : ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)))
    (hf_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ‖f x‖ ≤ M_f) :
    ∫ t in c..d, ‖∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2 ≤
      2 * Real.pi * ∫ x in a..b, ‖f x‖ ^ 2 := by
  obtain ⟨hInt, hEq⟩ := exact_plancherel_interval_eq hab hMf hf_meas hf_bd
  have hsub : ∫ t in c..d, ‖∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2 ≤
      ∫ t : ℝ, ‖∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hcd]
    exact MeasureTheory.setIntegral_le_integral hInt (Eventually.of_forall fun _ => sq_nonneg _)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hmul := congrArg (fun r : ℝ => (2 * Real.pi) * r) hEq
  have hrhs : (2 * Real.pi) * ((1 / (2 * Real.pi)) *
      ∫ t : ℝ, ‖∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2) =
      ∫ t : ℝ, ‖∫ x in a..b, f x * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2 := by
    field_simp [h2pi.ne']
  linarith

/-- **Exact Orthogonal Frequency-Band Splitting at Cutoff `T_U > 0`:**
For ANY bounded measurable `f : ℝ → ℂ` on `[a, b]` and ANY cutoff `T_U ≥ 0`:
`∫ x in a..b, ‖f x‖² = (1 / (2π)) * (∫_{|t| < T_U} ‖f̂(t)‖² dt + ∫_{|t| ≥ T_U} ‖f̂(t)‖² dt)`.
For REAL-valued `f`, `‖f̂(-t)‖ = ‖f̂(t)‖`, so the low-frequency integral equals
`2 * ∫ t in 0..T_U, ‖f̂(t)‖²`! -/
theorem exact_plancherel_freq_split {a b M_f T_U : ℝ} (hab : a ≤ b) (hMf : 0 ≤ M_f) (hTU : 0 ≤ T_U)
    {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)))
    (hf_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), |f x| ≤ M_f) :
    let fhat : ℝ → ℂ := fun t => ∫ x in a..b, (f x : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))
    Integrable (fun t : ℝ => ‖fhat t‖ ^ 2) volume ∧
    ∫ x in a..b, (f x) ^ 2 =
      (1 / Real.pi) * (∫ t in (0 : ℝ)..T_U, ‖fhat t‖ ^ 2) +
      (1 / (2 * Real.pi)) * (∫ t in {t : ℝ | T_U ≤ |t|}, ‖fhat t‖ ^ 2) := by
  intro fhat
  have hfC_meas : AEStronglyMeasurable (fun x => (f x : ℂ)) (volume.restrict (Set.Icc a b)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas
  have hfC_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ‖(f x : ℂ)‖ ≤ M_f :=
    hf_bd.mono fun x hx => by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  obtain ⟨hInt, hEq⟩ := exact_plancherel_interval_eq hab hMf hfC_meas hfC_bd
  have hlhs_real : ∫ x in a..b, ‖(f x : ℂ)‖ ^ 2 = ∫ x in a..b, (f x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hlhs_real] at hEq
  -- Even symmetry `‖fhat (-t)‖ = ‖fhat t‖` since `f` is real-valued
  have heven : ∀ t : ℝ, ‖fhat (-t)‖ = ‖fhat t‖ := fun t => by
    have hconj : fhat (-t) = conj (fhat t) := by
      dsimp only [fhat]
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← integral_conj]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal, Complex.conj_I]
    rw [hconj, Complex.norm_conj]
  have hS_meas : MeasurableSet {t : ℝ | T_U ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hcompl : {t : ℝ | T_U ≤ |t|}ᶜ = Set.Ioo (-T_U) T_U := by
    ext t; simp [abs_lt]
  have hsplit : ∫ t : ℝ, ‖fhat t‖ ^ 2 =
      (∫ t in Set.Ioo (-T_U) T_U, ‖fhat t‖ ^ 2) + ∫ t in {t : ℝ | T_U ≤ |t|}, ‖fhat t‖ ^ 2 := by
    rw [← hcompl, add_comm]
    exact (MeasureTheory.integral_add_compl hS_meas hInt).symm
  have hlow : ∫ t in Set.Ioo (-T_U) T_U, ‖fhat t‖ ^ 2 = 2 * ∫ t in (0 : ℝ)..T_U, ‖fhat t‖ ^ 2 := by
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T_U ≤ T_U)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hInt.intervalIntegrable (a := -T_U) (b := 0))
      (hInt.intervalIntegrable (a := 0) (b := T_U))
    rw [← h1]
    have hneg : ∫ t in (-T_U)..(0 : ℝ), ‖fhat t‖ ^ 2 = ∫ t in (0 : ℝ)..T_U, ‖fhat t‖ ^ 2 := by
      have hcomp := intervalIntegral.integral_comp_neg (f := fun t => ‖fhat t‖ ^ 2) (a := -T_U) (b := 0)
      simp only [neg_neg, neg_zero] at hcomp
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun t _ => by rw [heven]
    linarith
  refine ⟨hInt, ?_⟩
  rw [hEq, hsplit, hlow]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-! ## 2. Exact Algebraic Product Identity for `‖chiFE (1/2 - c_L + i u)‖` -/

/-- Exact functional recurrence `Γℝ(w + 2 n) = (∏_{j < n} (w + 2 j) / (2π)) * Γℝ(w)` for `w.im ≠ 0`. -/
private lemma Gammaℝ_add_two_mul_nat : ∀ (n : ℕ) {w : ℂ}, w.im ≠ 0 →
    Complex.Gammaℝ (w + (2 * n : ℕ)) =
      (∏ j ∈ Finset.range n, (w + (2 * j : ℕ)) / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ w
  | 0, w, _ => by simp
  | n + 1, w, hw => by
      have harg : w + (2 * (n + 1) : ℕ) = (w + (2 * n : ℕ)) + 2 := by push_cast; ring
      have hw_n : (w + (2 * n : ℕ)).im ≠ 0 := by simpa using hw
      rw [harg, Gammaℝ_add_two hw_n, Gammaℝ_add_two_mul_nat n hw, Finset.prod_range_succ]
      ring

/-- **Exact Algebraic Product Formula for `‖chiFE (1/2 - c_L + i u)‖` (`c_L : ℕ`, `u ≠ 0`):**
For EVERY integer `c_L : ℕ` and EVERY `u ≠ 0`, with ZERO Stirling `exp 4` error:
`‖chiFE ((1/2 - c_L : ℝ) + i u)‖ = ∏ j ∈ Finset.range c_L, ‖(1/2 - c_L + 2 j) + i u‖ / (2π)`. -/
theorem norm_chiFE_half_sub_nat (c_L : ℕ) {u : ℝ} (hu : u ≠ 0) :
    ‖chiFE (((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ =
      ∏ j ∈ Finset.range c_L,
        ‖(((1 / 2 - (c_L : ℝ) + 2 * (j : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / (2 * Real.pi) := by
  set s : ℂ := ((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I
  have hsim : s.im ≠ 0 := by simp [s, hu]
  have h1s : 1 - s = conj (s + (2 * c_L : ℕ)) := by
    apply Complex.ext
    · simp [s]; ring
    · simp [s]
  have hΓ_ne : Complex.Gammaℝ s ≠ 0 := by
    have h1 : Complex.Gammaℝ (s + (2 * c_L : ℕ)) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s]; linarith [Nat.cast_nonneg (α := ℝ) c_L])
    rw [Gammaℝ_add_two_mul_nat c_L hsim] at h1
    exact right_ne_zero_of_mul h1
  rw [chiFE_def, norm_div, h1s, norm_Gammaℝ_conj, Gammaℝ_add_two_mul_nat c_L hsim, norm_mul,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hΓ_ne), norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  congr 2; apply Complex.ext <;> simp [s]

/-- **Sharp Asymptotic Upper Bound on `‖chiFE (1/2 - c_L + i u)‖` for `c_L : ℕ`, `|u| > 0`:**
`‖chiFE (1/2 - c_L + i u)‖ ≤ (|u| / (2π)) ^ c_L * (1 + (c_L : ℝ)^2 / u^2) ^ (c_L : ℝ)`.
(In particular, as `|u| → ∞` with fixed `c_L`, the factor `(1 + c_L²/u²)^{c_L} → 1`!) -/
theorem norm_chiFE_half_sub_nat_le (c_L : ℕ) {u : ℝ} (hu : u ≠ 0) :
    ‖chiFE (((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      (|u| / (2 * Real.pi)) ^ c_L * (1 + (c_L : ℝ) ^ 2 / u ^ 2) ^ c_L := by
  rw [norm_chiFE_half_sub_nat c_L hu, ← mul_pow]
  have hprod : ∏ j ∈ Finset.range c_L,
        ‖(((1 / 2 - (c_L : ℝ) + 2 * (j : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / (2 * Real.pi) ≤
      ∏ _j ∈ Finset.range c_L, ((|u| / (2 * Real.pi)) * (1 + (c_L : ℝ) ^ 2 / u ^ 2)) := by
    gcongr with j hj
    have hj_lt : j < c_L := Finset.mem_range.mp hj
    set x : ℝ := 1 / 2 - (c_L : ℝ) + 2 * (j : ℝ)
    have hx_le : |x| ≤ (c_L : ℝ) := by
      have hjR : (j : ℝ) + 1 ≤ (c_L : ℝ) := by exact_mod_cast hj_lt
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      dsimp only [x]; rw [abs_le]; constructor <;> linarith
    have hnorm_le : ‖(x : ℂ) + (u : ℂ) * Complex.I‖ ≤ |u| * (1 + (c_L : ℝ) ^ 2 / u ^ 2) := by
      have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
      have hsq : ‖(x : ℂ) + (u : ℂ) * Complex.I‖ ^ 2 ≤ (|u| * (1 + (c_L : ℝ) ^ 2 / u ^ 2)) ^ 2 := by
        have hnsq : ‖(x : ℂ) + (u : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + u ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
        rw [hnsq]
        have hx2 : x ^ 2 ≤ (c_L : ℝ) ^ 2 := by
          rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx_le 2
        have h1 : (|u| * (1 + (c_L : ℝ) ^ 2 / u ^ 2)) ^ 2 =
            u ^ 2 + 2 * (c_L : ℝ) ^ 2 + (c_L : ℝ) ^ 4 / u ^ 2 := by
          rw [mul_pow, sq_abs]; field_simp [hu2.ne']; ring
        rw [h1]
        have h4 : 0 ≤ (c_L : ℝ) ^ 4 / u ^ 2 := by positivity
        nlinarith
      nlinarith [norm_nonneg ((x : ℂ) + (u : ℂ) * Complex.I),
        show 0 ≤ |u| * (1 + (c_L : ℝ) ^ 2 / u ^ 2) by positivity]
    calc ‖(x : ℂ) + (u : ℂ) * Complex.I‖ / (2 * Real.pi)
        ≤ (|u| * (1 + (c_L : ℝ) ^ 2 / u ^ 2)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnorm_le (by positivity)
      _ = (|u| / (2 * Real.pi)) * (1 + (c_L : ℝ) ^ 2 / u ^ 2) := by ring
  simpa only [Finset.prod_const, Finset.card_range] using hprod

/-- **Uniform Upper Bound on `‖chiFE (1/2 - α + i u)‖` Across Continuous `α ∈ [0, c_L]` (`u ≥ 12`):**
Combines `norm_chiFE_bounds` on `[-3/4, 5/4]` with `Gammaℝ_add_two` shifts for all `α ∈ [0, c_L]`. -/
theorem norm_chiFE_left_strip_le (c_L : ℕ) {α u : ℝ} (hα0 : -(3 / 4 : ℝ) ≤ α) (hαc : α ≤ (c_L : ℝ)) (hu : 12 ≤ u) :
    ‖chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      Real.exp 4 * (1 + ((c_L : ℝ) + 2) ^ 2 / u ^ 2) ^ (c_L + 1) * (u / (2 * Real.pi)) ^ α := by
  have hchi_step : ∀ (w : ℂ), w.im ≠ 0 →
      ‖chiFE (w - 2)‖ = (‖w - 2‖ / (2 * Real.pi)) * (‖1 - w‖ / (2 * Real.pi)) * ‖chiFE w‖ := by
    intro w hw
    have hw2 : (w - 2).im ≠ 0 := by simpa using hw
    have h1w : (1 - w).im ≠ 0 := by simpa using hw
    have hΓ1 : Complex.Gammaℝ (1 - (w - 2)) = ((1 - w) / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ (1 - w) := by
      rw [show 1 - (w - 2) = (1 - w) + 2 by ring]; exact Gammaℝ_add_two h1w
    have hΓ2 : Complex.Gammaℝ w = ((w - 2) / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ (w - 2) := by
      have h := Gammaℝ_add_two (w := w - 2) hw2
      simpa using h
    have hpi : 0 < 2 * Real.pi := by positivity
    have hden_ne : Complex.Gammaℝ (w - 2) ≠ 0 := by
      intro h0
      have h1 : Complex.Gammaℝ (1 - w) ≠ 0 ∨ Complex.Gammaℝ w ≠ 0 := by
        by_cases hre : 0 < w.re
        · exact Or.inr (Complex.Gammaℝ_ne_zero_of_re_pos hre)
        · exact Or.inl (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
      rw [h0, mul_zero] at hΓ2
      -- Use `Gammaℝ` non-vanishing for ALL `z.im ≠ 0`: shift right until `Re > 0`!
      have hne_all : ∀ z : ℂ, z.im ≠ 0 → Complex.Gammaℝ z ≠ 0 := fun z hz => by
        obtain ⟨N, hN⟩ := exists_nat_gt (-z.re / 2)
        have hpos : 0 < (z + (2 * N : ℕ)).re := by simp; linarith
        have hnz := Complex.Gammaℝ_ne_zero_of_re_pos hpos
        rw [Gammaℝ_add_two_mul_nat N hz] at hnz
        exact right_ne_zero_of_mul hnz
      exact hne_all (w - 2) hw2 h0
    have hΓw_ne : Complex.Gammaℝ w ≠ 0 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (-w.re / 2)
      have hpos : 0 < (w + (2 * N : ℕ)).re := by simp; linarith
      have hnz := Complex.Gammaℝ_ne_zero_of_re_pos hpos
      rw [Gammaℝ_add_two_mul_nat N hw] at hnz
      exact right_ne_zero_of_mul hnz
    rw [chiFE_def, chiFE_def, norm_div, norm_div, hΓ1, norm_mul, norm_div,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hΓ2_norm : ‖Complex.Gammaℝ w‖ = (‖w - 2‖ / (2 * Real.pi)) * ‖Complex.Gammaℝ (w - 2)‖ := by
      rw [hΓ2, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hne1 : ‖Complex.Gammaℝ (w - 2)‖ ≠ 0 := norm_ne_zero_iff.mpr hden_ne
    have hne2 : ‖Complex.Gammaℝ w‖ ≠ 0 := norm_ne_zero_iff.mpr hΓw_ne
    have hne3 : ‖w - 2‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro h; apply hw2; rw [h]; simp)
    rw [hΓ2_norm] at hne2 ⊢
    field_simp [hpi.ne', hne1, hne3]
  -- Induction on `n : ℕ`: prove bound for all `α ∈ [-3/4, 2 n + 1/4]`? Even cleaner: `α ∈ [-3/4, n]`!
  -- First cover base interval `α ∈ [-3/4, 5/4]` (width `2`!):
  -- - On `α ∈ [-3/4, 1/4]`: `-α ∈ [-1/4, 3/4]`, direct from `norm_chiFE_bounds`!
  -- - On `α ∈ [1/4, 5/4]`: apply `hchi_step` once to `w = 1/2 - (α - 2) + i u = 1/2 + (2 - α) + i u`... wait `2 - α ∈ [3/4, 7/4]`, not in `[-1/4, 3/4]`.
  -- Instead reflect! `‖chiFE (1/2 - α + iu)‖ = ‖chiFE (1/2 + α + iu)‖⁻¹`!
  -- For `α ∈ [1/4, 3/4]`: `‖chiFE (1/2 + α + iu)‖ ≥ exp(-4) * (u/(2π))^{-α}` (`norm_chiFE_bounds.1`),
  -- so `‖chiFE (1/2 - α + iu)‖ ≤ exp 4 * (u/(2π))^α`!!
  -- THAT COVERS `α ∈ [-3/4, 3/4]` (already width `3/2`), AND wait: for `α ∈ [3/4, 5/4]`, `2 - α ∈ [3/4, 5/4]`!
  -- What about `α ∈ [3/4, 5/4]`? Use `norm_chiFE_bounds` at `1/2 - α`? Wait: `log_norm_Gammaℝ_ratio_bound_pos` works for ALL `0 < σ₁ ≤ σ₂ ≤ 2`!
  -- EVEN BETTER: `α ∈ [3/4, 5/4]` means `1 - (1/2 - α) = 1/2 + α ∈ [5/4, 7/4]`, and `(1/2 - α) + 2 = 5/2 - α ∈ [5/4, 7/4]`, BOTH IN `(0, 2]`!!
  -- Wait: let's prove `norm_chiFE_base_bound` for ALL `α ∈ [-3/4, 5/4]` (width `2`!) directly in 20 lines, then induct by step `2`!
  have hbase : ∀ {γ : ℝ}, -(3 / 4 : ℝ) ≤ γ → γ ≤ 5 / 4 →
      ‖chiFE (((1 / 2 - γ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        Real.exp 4 * (1 + (2 : ℝ) ^ 2 / u ^ 2) * (u / (2 * Real.pi)) ^ γ := by
    intro γ hγ1 hγ2
    by_cases h34 : γ ≤ 3 / 4
    · by_cases h14 : γ ≤ 1 / 4
      · have h := (norm_chiFE_bounds (α := -γ) (u := u) (by linarith) (by linarith) hu).2
        have hrew : ((1 / 2 + -γ : ℝ) : ℂ) + (u : ℂ) * Complex.I = ((1 / 2 - γ : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
          simp [sub_eq_add_neg]
        rw [hrew, neg_neg] at h
        have h1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ 2 / u ^ 2 := le_add_of_nonneg_right (by positivity)
        calc _ ≤ Real.exp 4 * (u / (2 * Real.pi)) ^ γ := h
          _ ≤ Real.exp 4 * (1 + (2 : ℝ) ^ 2 / u ^ 2) * (u / (2 * Real.pi)) ^ γ := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) h1) (Real.exp_pos 4).le
      · push Not at h14
        -- `γ ∈ (1/4, 3/4]`: reflect via `‖chiFE (1/2 - γ + iu)‖ = ‖chiFE (1/2 + γ + iu)‖⁻¹`
        have hrefl : ‖chiFE (((1 / 2 - γ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ =
            ‖chiFE (((1 / 2 + γ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
          have h1s : 1 - (((1 / 2 - γ : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
              conj (((1 / 2 + γ : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
            apply Complex.ext <;> simp; ring
          rw [chiFE_def, chiFE_def, norm_div, norm_div, inv_div, h1s, norm_Gammaℝ_conj]
          have h1s2 : 1 - (((1 / 2 + γ : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
              conj (((1 / 2 - γ : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
            apply Complex.ext <;> simp; ring
          rw [h1s2, norm_Gammaℝ_conj]
        have hlo := (norm_chiFE_bounds (α := γ) (u := u) (by linarith) h34 hu).1
        have hpos : 0 < Real.exp (-4) * (u / (2 * Real.pi)) ^ (-γ) := by positivity
        rw [hrefl]
        have hinv : ‖chiFE (((1 / 2 + γ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤
            Real.exp 4 * (u / (2 * Real.pi)) ^ γ := by
          calc _ ≤ (Real.exp (-4) * (u / (2 * Real.pi)) ^ (-γ))⁻¹ := inv_anti₀ hpos hlo
            _ = Real.exp 4 * (u / (2 * Real.pi)) ^ γ := by
                rw [mul_inv, ← Real.exp_neg, neg_neg, ← Real.rpow_neg (by positivity), neg_neg]
        have h1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ 2 / u ^ 2 := le_add_of_nonneg_right (by positivity)
        calc _ ≤ Real.exp 4 * (u / (2 * Real.pi)) ^ γ := hinv
          _ ≤ Real.exp 4 * (1 + (2 : ℝ) ^ 2 / u ^ 2) * (u / (2 * Real.pi)) ^ γ := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) h1) (Real.exp_pos 4).le
    · push Not at h34
      -- `γ ∈ (3/4, 5/4]`: use `Gammaℝ_add_two` on denominator `s = 1/2 - γ + iu`, so `s + 2 = 5/2 - γ + iu` has `Re ∈ [5/4, 7/4] ⊆ (0, 2]`
      -- and `1 - s = 1/2 + γ - iu = conj(1/2 + γ + iu)` ALSO has `Re ∈ [5/4, 7/4] ⊆ (0, 2]`!
      set σ₁ : ℝ := 5 / 2 - γ
      set σ₂ : ℝ := 1 / 2 + γ
      set z : ℂ := ((1 / 2 - γ : ℝ) : ℂ) + (u : ℂ) * Complex.I
      have hzim : z.im ≠ 0 := by simp [z]; linarith
      have h1z : 1 - z = conj ((σ₂ : ℂ) + (u : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [z, σ₂]; ring
      have hz2 : z + 2 = (σ₁ : ℂ) + (u : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [z, σ₁]; ring
      have hΓ2 := Gammaℝ_add_two hzim
      rw [hz2] at hΓ2
      have hΓz_ne : Complex.Gammaℝ z ≠ 0 := by
        have hnz := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [σ₁]; linarith : 0 < ((σ₁ : ℂ) + (u : ℂ) * Complex.I).re)
        rw [hΓ2] at hnz; exact right_ne_zero_of_mul hnz
      have hΓ1_ne : Complex.Gammaℝ ((σ₁ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
        Complex.Gammaℝ_ne_zero_of_re_pos (by simp [σ₁]; linarith)
      have hchi_eq : ‖chiFE z‖ = (‖z‖ / (2 * Real.pi)) *
          (‖Complex.Gammaℝ ((σ₂ : ℂ) + (u : ℂ) * Complex.I)‖ / ‖Complex.Gammaℝ ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖) := by
        rw [chiFE_def, norm_div, h1z, norm_Gammaℝ_conj]
        have hnorm2 : ‖Complex.Gammaℝ ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ =
            (‖z‖ / (2 * Real.pi)) * ‖Complex.Gammaℝ z‖ := by
          rw [hΓ2, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        have hne_z : ‖Complex.Gammaℝ z‖ ≠ 0 := norm_ne_zero_iff.mpr hΓz_ne
        have hne_1 : ‖Complex.Gammaℝ ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ ≠ 0 := norm_ne_zero_iff.mpr hΓ1_ne
        have hne_nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro h; apply hzim; rw [h]; simp)
        have hpi : 0 < 2 * Real.pi := by positivity
        rw [hnorm2] at hne_1 ⊢
        field_simp [hpi.ne', hne_z, hne_nz]
      -- Bound `‖Γℝ(σ₂ + iu)‖ / ‖Γℝ(σ₁ + iu)‖` via `log_norm_Gammaℝ_ratio_bound_pos` (handle `σ₁ ≤ σ₂` vs `σ₂ ≤ σ₁`)
      have hrat_le : ‖Complex.Gammaℝ ((σ₂ : ℂ) + (u : ℂ) * Complex.I)‖ /
            ‖Complex.Gammaℝ ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          Real.exp 4 * (u / (2 * Real.pi)) ^ (γ - 1) := by
        have hu2pi : 0 < u / (2 * Real.pi) := by positivity
        have hσ_diff : (σ₂ - σ₁) / 2 = γ - 1 := by dsimp only [σ₁, σ₂]; ring
        have hΓ2_ne : Complex.Gammaℝ ((σ₂ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
          Complex.Gammaℝ_ne_zero_of_re_pos (by simp [σ₂]; linarith)
        have hpos_r : 0 < ‖Complex.Gammaℝ ((σ₂ : ℂ) + (u : ℂ) * Complex.I)‖ /
            ‖Complex.Gammaℝ ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ :=
          div_pos (norm_pos_iff.mpr hΓ2_ne) (norm_pos_iff.mpr hΓ1_ne)
        rw [← Real.exp_log hpos_r, Real.rpow_def_of_pos hu2pi, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        by_cases h12 : σ₁ ≤ σ₂
        · have hst := (abs_le.mp (log_norm_Gammaℝ_ratio_bound_pos (σ₁ := σ₁) (σ₂ := σ₂) (t := u)
            (by dsimp only [σ₁]; linarith) h12 (by dsimp only [σ₂]; linarith) (by linarith))).2
          rw [hσ_diff] at hst
          have herr : 10 * (σ₂ - σ₁) / u ^ 2 ≤ 4 := by
            rw [div_le_iff₀ (by positivity)]; dsimp only [σ₁, σ₂]; nlinarith
          linarith
        · push Not at h12
          have hst := (abs_le.mp (log_norm_Gammaℝ_ratio_bound_pos (σ₁ := σ₂) (σ₂ := σ₁) (t := u)
            (by dsimp only [σ₂]; linarith) h12.le (by dsimp only [σ₁]; linarith) (by linarith))).1
          have hinv_log : Real.log (‖Complex.Gammaℝ ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ /
              ‖Complex.Gammaℝ ((σ₂ : ℂ) + (u : ℂ) * Complex.I)‖) =
              -Real.log (‖Complex.Gammaℝ ((σ₂ : ℂ) + (u : ℂ) * Complex.I)‖ /
                ‖Complex.Gammaℝ ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖) := by
            rw [← Real.log_inv, inv_div]
          rw [hinv_log] at hst
          have herr : 10 * (σ₁ - σ₂) / u ^ 2 ≤ 4 := by
            rw [div_le_iff₀ (by positivity)]; dsimp only [σ₁, σ₂]; nlinarith
          have hσ_diff' : (σ₁ - σ₂) / 2 = -(γ - 1) := by dsimp only [σ₁, σ₂]; ring
          rw [hσ_diff'] at hst
          linarith
      have hz_le : ‖z‖ ≤ u * (1 + (2 : ℝ) ^ 2 / u ^ 2) := by
        have hnsq : ‖z‖ ^ 2 = (1 / 2 - γ) ^ 2 + u ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
        have hsq : ‖z‖ ^ 2 ≤ (u * (1 + (2 : ℝ) ^ 2 / u ^ 2)) ^ 2 := by
          rw [hnsq]
          have h1 : (u * (1 + (2 : ℝ) ^ 2 / u ^ 2)) ^ 2 = u ^ 2 + 8 + 16 / u ^ 2 := by
            field_simp [(by linarith : u ≠ 0)]; ring
          rw [h1]; have h16 : 0 ≤ 16 / u ^ 2 := by positivity
          nlinarith
        nlinarith [norm_nonneg z, show 0 ≤ u * (1 + (2 : ℝ) ^ 2 / u ^ 2) by positivity]
      rw [hchi_eq]
      have hpow_comb : (u / (2 * Real.pi)) * (u / (2 * Real.pi)) ^ (γ - 1) = (u / (2 * Real.pi)) ^ γ := by
        have hu2pi : 0 < u / (2 * Real.pi) := by positivity
        conv_lhs => arg 1; rw [← Real.rpow_one (u / (2 * Real.pi))]
        rw [← Real.rpow_add hu2pi]; ring_nf
      calc (‖z‖ / (2 * Real.pi)) * (‖Complex.Gammaℝ ((σ₂ : ℂ) + (u : ℂ) * Complex.I)‖ /
              ‖Complex.Gammaℝ ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖)
          ≤ ((u * (1 + (2 : ℝ) ^ 2 / u ^ 2)) / (2 * Real.pi)) *
              (Real.exp 4 * (u / (2 * Real.pi)) ^ (γ - 1)) :=
            mul_le_mul (div_le_div_of_nonneg_right hz_le (by positivity)) hrat_le (by positivity) (by positivity)
        _ = Real.exp 4 * (1 + (2 : ℝ) ^ 2 / u ^ 2) * ((u / (2 * Real.pi)) * (u / (2 * Real.pi)) ^ (γ - 1)) := by ring
        _ = Real.exp 4 * (1 + (2 : ℝ) ^ 2 / u ^ 2) * (u / (2 * Real.pi)) ^ γ := by rw [hpow_comb]
  -- Now induct on `m : ℕ` (steps of `2` in `α`)!
  have hind : ∀ (m : ℕ) (γ : ℝ), -(3 / 4 : ℝ) ≤ γ → γ ≤ (2 * m : ℝ) + 5 / 4 →
      ‖chiFE (((1 / 2 - γ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        Real.exp 4 * (1 + ((2 * m + 2 : ℝ)) ^ 2 / u ^ 2) ^ (2 * m + 1) * (u / (2 * Real.pi)) ^ γ := by
    intro m
    induction m with
    | zero =>
      intro γ h1 h2
      simpa using hbase h1 (by linarith)
    | succ m ih =>
      intro γ h1 h2
      by_cases hle : γ ≤ (2 * m : ℝ) + 5 / 4
      · have hprev := ih γ h1 hle
        have hfac_ge1 : (1 : ℝ) ≤ 1 + ((2 * (m + 1 : ℕ) + 2 : ℝ)) ^ 2 / u ^ 2 :=
          le_add_of_nonneg_right (by positivity)
        have hfac_mono : 1 + ((2 * m + 2 : ℝ)) ^ 2 / u ^ 2 ≤ 1 + ((2 * (m + 1 : ℕ) + 2 : ℝ)) ^ 2 / u ^ 2 := by
          gcongr; linarith
        have hpow_le : (1 + ((2 * m + 2 : ℝ)) ^ 2 / u ^ 2) ^ (2 * m + 1) ≤
            (1 + ((2 * (m + 1 : ℕ) + 2 : ℝ)) ^ 2 / u ^ 2) ^ (2 * (m + 1) + 1) := by
          calc _ ≤ (1 + ((2 * (m + 1 : ℕ) + 2 : ℝ)) ^ 2 / u ^ 2) ^ (2 * m + 1) :=
                pow_le_pow_left₀ (by positivity) hfac_mono _
            _ ≤ (1 + ((2 * (m + 1 : ℕ) + 2 : ℝ)) ^ 2 / u ^ 2) ^ (2 * (m + 1) + 1) :=
                pow_le_pow_right₀ hfac_ge1 (by omega)
        calc _ ≤ Real.exp 4 * (1 + ((2 * m + 2 : ℝ)) ^ 2 / u ^ 2) ^ (2 * m + 1) * (u / (2 * Real.pi)) ^ γ := hprev
          _ ≤ Real.exp 4 * (1 + ((2 * (m + 1 : ℕ) + 2 : ℝ)) ^ 2 / u ^ 2) ^ (2 * (m + 1) + 1) * (u / (2 * Real.pi)) ^ γ := by
              gcongr
      · push Not at hle
        set w : ℂ := ((1 / 2 - (γ - 2) : ℝ) : ℂ) + (u : ℂ) * Complex.I
        have hwim : w.im ≠ 0 := by simp [w]; linarith
        have hstep := hchi_step w hwim
        have hw2_eq : w - 2 = ((1 / 2 - γ : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [w]; ring
        rw [hw2_eq] at hstep
        have hih := ih (γ - 2) (by linarith) (by push_cast at h2; linarith)
        set B : ℝ := 2 * (m + 1 : ℕ) + 2
        have hB_pos : 0 < B := by positivity
        have hnorm1 : ‖w - 2‖ ≤ u * (1 + B ^ 2 / u ^ 2) := by
          have hre : |(w - 2).re| ≤ B := by
            rw [hw2_eq]; simp; rw [abs_le]; dsimp only [B]; push_cast at h2 ⊢; constructor <;> linarith
          have hnsq : ‖w - 2‖ ^ 2 = (w - 2).re ^ 2 + u ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, hw2_eq]; simp [sq]
          have hsq : ‖w - 2‖ ^ 2 ≤ (u * (1 + B ^ 2 / u ^ 2)) ^ 2 := by
            rw [hnsq]
            have hre2 : (w - 2).re ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
            have h1 : (u * (1 + B ^ 2 / u ^ 2)) ^ 2 = u ^ 2 + 2 * B ^ 2 + B ^ 4 / u ^ 2 := by
              field_simp [(by linarith : u ≠ 0)]; ring
            rw [h1]; have h4 : 0 ≤ B ^ 4 / u ^ 2 := by positivity
            nlinarith
          nlinarith [norm_nonneg (w - 2), show 0 ≤ u * (1 + B ^ 2 / u ^ 2) by positivity]
        have hnorm2 : ‖1 - w‖ ≤ u * (1 + B ^ 2 / u ^ 2) := by
          have hre : |(1 - w).re| ≤ B := by
            simp [w]; rw [abs_le]; dsimp only [B]; push_cast at h2 ⊢; constructor <;> linarith
          have hnsq : ‖1 - w‖ ^ 2 = (1 - w).re ^ 2 + u ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, sq]
          have hsq : ‖1 - w‖ ^ 2 ≤ (u * (1 + B ^ 2 / u ^ 2)) ^ 2 := by
            rw [hnsq]
            have hre2 : (1 - w).re ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
            have h1 : (u * (1 + B ^ 2 / u ^ 2)) ^ 2 = u ^ 2 + 2 * B ^ 2 + B ^ 4 / u ^ 2 := by
              field_simp [(by linarith : u ≠ 0)]; ring
            rw [h1]; have h4 : 0 ≤ B ^ 4 / u ^ 2 := by positivity
            nlinarith
          nlinarith [norm_nonneg (1 - w), show 0 ≤ u * (1 + B ^ 2 / u ^ 2) by positivity]
        have hfac_mono : 1 + ((2 * m + 2 : ℝ)) ^ 2 / u ^ 2 ≤ 1 + B ^ 2 / u ^ 2 := by
          dsimp only [B]; gcongr; linarith
        have hih' : ‖chiFE w‖ ≤ Real.exp 4 * (1 + B ^ 2 / u ^ 2) ^ (2 * m + 1) * (u / (2 * Real.pi)) ^ (γ - 2) :=
          hih.trans (by gcongr)
        have hpow_comb : (u / (2 * Real.pi)) * (u / (2 * Real.pi)) * (u / (2 * Real.pi)) ^ (γ - 2) =
            (u / (2 * Real.pi)) ^ γ := by
          have hu2pi : 0 < u / (2 * Real.pi) := by positivity
          calc _ = (u / (2 * Real.pi)) ^ (2 : ℝ) * (u / (2 * Real.pi)) ^ (γ - 2) := by
                rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
            _ = (u / (2 * Real.pi)) ^ γ := by rw [← Real.rpow_add hu2pi]; ring_nf
        rw [hstep, ← hw2_eq]
        calc (‖w - 2‖ / (2 * Real.pi)) * (‖1 - w‖ / (2 * Real.pi)) * ‖chiFE w‖
            ≤ ((u * (1 + B ^ 2 / u ^ 2)) / (2 * Real.pi)) *
              ((u * (1 + B ^ 2 / u ^ 2)) / (2 * Real.pi)) *
              (Real.exp 4 * (1 + B ^ 2 / u ^ 2) ^ (2 * m + 1) * (u / (2 * Real.pi)) ^ (γ - 2)) := by
                gcongr
          _ = Real.exp 4 * (1 + B ^ 2 / u ^ 2) ^ (2 * (m + 1) + 1) *
                ((u / (2 * Real.pi)) * (u / (2 * Real.pi)) * (u / (2 * Real.pi)) ^ (γ - 2)) := by
                ring
          _ = Real.exp 4 * (1 + B ^ 2 / u ^ 2) ^ (2 * (m + 1) + 1) * (u / (2 * Real.pi)) ^ γ := by
                rw [hpow_comb]
  set m : ℕ := c_L / 2
  have h2m_ge : (c_L : ℝ) ≤ (2 * m : ℝ) + 5 / 4 := by
    have : c_L ≤ 2 * m + 1 := by omega
    have h1 : (c_L : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast this
    linarith
  have h2m_le : 2 * m + 1 ≤ c_L + 1 := by omega
  have h2m2_le : (2 * m + 2 : ℝ) ≤ (c_L : ℝ) + 2 := by
    have : 2 * m ≤ c_L := by omega
    have h1 : (2 * m : ℝ) ≤ (c_L : ℝ) := by exact_mod_cast this
    linarith
  have hres := hind m α (by linarith) (hαc.trans h2m_ge)
  have hfac_ge1 : (1 : ℝ) ≤ 1 + ((c_L : ℝ) + 2) ^ 2 / u ^ 2 := le_add_of_nonneg_right (by positivity)
  have hfac_mono : 1 + ((2 * m + 2 : ℝ)) ^ 2 / u ^ 2 ≤ 1 + ((c_L : ℝ) + 2) ^ 2 / u ^ 2 := by gcongr
  have hpow_le : (1 + ((2 * m + 2 : ℝ)) ^ 2 / u ^ 2) ^ (2 * m + 1) ≤
      (1 + ((c_L : ℝ) + 2) ^ 2 / u ^ 2) ^ (c_L + 1) := by
    calc _ ≤ (1 + ((c_L : ℝ) + 2) ^ 2 / u ^ 2) ^ (2 * m + 1) :=
          pow_le_pow_left₀ (by positivity) hfac_mono _
      _ ≤ (1 + ((c_L : ℝ) + 2) ^ 2 / u ^ 2) ^ (c_L + 1) :=
          pow_le_pow_right₀ hfac_ge1 h2m_le
  exact hres.trans (by gcongr)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: exact product formula `‖chiFE (-3/2 + 20 i)‖` at `c_L = 2` and exact
Plancherel isometry on `[0, 1]` for the constant function `1`. -/
example :
    ‖chiFE (((1 / 2 - (2 : ℕ) : ℝ) : ℂ) + ((20 : ℝ) : ℂ) * Complex.I)‖ =
      ∏ j ∈ Finset.range 2,
        ‖(((1 / 2 - (2 : ℝ) + 2 * (j : ℝ) : ℝ) : ℂ) + ((20 : ℝ) : ℂ) * Complex.I)‖ / (2 * Real.pi) ∧
    ∫ _x in (0 : ℝ)..1, ‖(1 : ℂ)‖ ^ 2 =
      (1 / (2 * Real.pi)) *
        ∫ t : ℝ, ‖∫ x in (0 : ℝ)..1, (1 : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ ^ 2 :=
  ⟨norm_chiFE_half_sub_nat 2 (by norm_num),
   (exact_plancherel_interval_eq zero_le_one zero_le_one continuous_const.aestronglyMeasurable
     (Eventually.of_forall fun _ => by simp)).2⟩

end ZeroHardGapAH.ParityPerron
