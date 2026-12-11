/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import ZeroHardGapAH.Core.ParitySealCore.ParityZeroGapAndLipschitzSeal

set_option autoImplicit false

/-!
# Genuine `MeasureTheory` `W^{1,1}` Fourier–Cauchy–Pompeiu Identity (`companion` Thm. 2(2)(c))

Pure-Mathlib (`Bucket B = 0`, zero proxies) proof of the universal `W^{1,1}` Fourier–Cauchy–Pompeiu
identity and weighted `L²` energy lower bound on any strip `[0, c_L] × [a, b]`:
1. `norm_fourierNegCoeff_le_avgL2Norm`: genuine `MeasureTheory` Cauchy–Schwarz inequality
   `‖fourierNegCoeff a b Ω g‖ ≤ avgL2Norm a b g`.
2. `fourierNegCoeff_I_mul_deriv_u`: genuine `MeasureTheory` integration by parts in `u` for
   periodic functions on `[a, b]`:
   `∫_a^b (i g'(u)) exp(i Ω u) du = Ω ∫_a^b g(u) exp(i Ω u) du`.
3. `w11_fourier_cauchy_pompeiu_identity`: for ANY `W^{1,1}` strip extension `F(α, u)` of
   `f(u)` with boundary error `e_b(u) = F(0, u) - f(u)` and Wirtinger operator
   `2 ∂̄_s F = -∂_α F + i ∂_u F` in left-strip coordinates `s = 1/2 - α + i u`,
   `f̂(-Ω) = -ê_b(-Ω) + exp(-Ω c_L) F̂(c_L, -Ω) + ∫_0^{c_L} exp(-Ω α) (2 ∂̄_s F)^(-Ω) dα`.
4. `w11_fourier_cp_energy_lower_bound`: combining the identity with
   `F152ZeroHardGapParityStackR.universal_fourier_cp_lipschitz_seal`
   (`sup_{α ≥ 0} α^{1/2} exp(-κ α) = (2 e κ)^{-1/2}`) yields the exact universal lower bound
   `√ω ‖f̂(-2ω)‖ ≤ √ω ‖e_b‖_2 + √ω exp(-2ω c_L) ‖F(c_L, ·)‖_2 + √(2/e) E_{∂̄}(F, ω, c_L)`.
-/

namespace ZeroHardGapAH.ParityLipschitz

open scoped BigOperators
open Real Complex MeasureTheory Set
open ZeroHardGapAH.Core.ParitySealCore

/-! ## Section 1: Fourier Coefficient, Average `L²` Norm, & Cauchy–Schwarz -/

/-- Average `(-Ω)`-th Fourier mode on `[a, b]`:
`f̂(-Ω) = (1 / (b - a)) ∫_a^b g(u) exp(i Ω u) du`. -/
noncomputable def fourierNegCoeff (a b Ω : ℝ) (g : ℝ → ℂ) : ℂ :=
  ((1 / (b - a) : ℝ) : ℂ) * ∫ u in a..b, g u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))

/-- Normalized `L²` norm on `[a, b]`: `‖g‖_{L²_avg} = √((1 / (b - a)) ∫_a^b ‖g(u)‖² du)`. -/
noncomputable def avgL2Norm (a b : ℝ) (g : ℝ → ℂ) : ℝ :=
  Real.sqrt ((1 / (b - a)) * ∫ u in a..b, ‖g u‖ ^ 2)

/-- Weighted `∂̄`-energy functional
`E_{∂̄}(a, b, ω, c_L, dbarF) = ∫_0^{c_L} α^{-1/2} exp(-ω α) ‖dbarF(α, ·)‖_{L²_avg} dα`. -/
noncomputable def dbarEnergy (a b ω c_L : ℝ) (dbarF : ℝ → ℝ → ℂ) : ℝ :=
  ∫ α in (0 : ℝ)..c_L, (Real.sqrt α)⁻¹ * Real.exp (-(ω * α)) * avgL2Norm a b (dbarF α)

lemma norm_exp_I_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Elementary `MeasureTheory` Cauchy–Schwarz on `[a, b]`:
`(∫_a^b h(u) du)² ≤ (b - a) * ∫_a^b h(u)² du` for `a < b` and integrable `h, h²`. -/
lemma intervalIntegral_sq_le_mul_integral_sq {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume a b)
    (hh2 : IntervalIntegrable (fun u => h u ^ 2) volume a b) :
    (∫ u in a..b, h u) ^ 2 ≤ (b - a) * ∫ u in a..b, h u ^ 2 := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  let c : ℝ := (∫ u in a..b, h u) / (b - a)
  have hnn : 0 ≤ ∫ u in a..b, (h u - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hexp : ∀ u : ℝ, (h u - c) ^ 2 = h u ^ 2 + (-(2 * c) * h u + c ^ 2) := fun u => by ring
  have h1 : IntervalIntegrable (fun u => -(2 * c) * h u) volume a b := hh.const_mul _
  have h2 : IntervalIntegrable (fun _ => c ^ 2) volume a b := intervalIntegrable_const
  have heval : ∫ u in a..b, (h u - c) ^ 2 =
      (∫ u in a..b, h u ^ 2) - (2 * c) * (∫ u in a..b, h u) + c ^ 2 * (b - a) := by
    simp_rw [hexp]
    rw [intervalIntegral.integral_add hh2 (h1.add h2),
        intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [heval] at hnn
  have hc_mul : c * (b - a) = ∫ u in a..b, h u := div_mul_cancel₀ _ hlen.ne'
  have hident : ((∫ u in a..b, h u ^ 2) - 2 * c * (∫ u in a..b, h u) + c ^ 2 * (b - a)) * (b - a) =
      (b - a) * (∫ u in a..b, h u ^ 2) - (∫ u in a..b, h u) ^ 2 := by
    have : c ^ 2 * (b - a) * (b - a) = (c * (b - a)) ^ 2 := by ring
    calc ((∫ u in a..b, h u ^ 2) - 2 * c * (∫ u in a..b, h u) + c ^ 2 * (b - a)) * (b - a)
        = (b - a) * (∫ u in a..b, h u ^ 2) - 2 * (c * (b - a)) * (∫ u in a..b, h u) +
            (c * (b - a)) ^ 2 := by ring
      _ = (b - a) * (∫ u in a..b, h u ^ 2) - (∫ u in a..b, h u) ^ 2 := by rw [hc_mul]; ring
  have hmul := mul_nonneg hnn hlen.le
  rw [hident] at hmul
  linarith

/-- **Fourier Mode Bounded by Normalized `L²` Norm:**
For `a < b`, `‖fourierNegCoeff a b Ω g‖ ≤ avgL2Norm a b g`. -/
theorem norm_fourierNegCoeff_le_avgL2Norm {a b Ω : ℝ} (hab : a < b) {g : ℝ → ℂ}
    (hg_norm : IntervalIntegrable (fun u => ‖g u‖) volume a b)
    (hg2 : IntervalIntegrable (fun u => ‖g u‖ ^ 2) volume a b) :
    ‖fourierNegCoeff a b Ω g‖ ≤ avgL2Norm a b g := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  unfold fourierNegCoeff avgL2Norm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_norm : ‖∫ u in a..b, g u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))‖ ≤
      ∫ u in a..b, ‖g u‖ := by
    calc ‖∫ u in a..b, g u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))‖
        ≤ ∫ u in a..b, ‖g u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab.le
      _ = ∫ u in a..b, ‖g u‖ := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [norm_mul, show Complex.I * (Ω : ℂ) * (u : ℂ) = Complex.I * ((Ω * u : ℝ) : ℂ) by
            push_cast; ring, norm_exp_I_real, mul_one]
  have hcs := intervalIntegral_sq_le_mul_integral_sq hab hg_norm hg2
  have hnn_int : 0 ≤ ∫ u in a..b, ‖g u‖ := intervalIntegral.integral_nonneg hab.le (fun _ _ => norm_nonneg _)
  have hsq_le : ((1 / (b - a)) * ∫ u in a..b, ‖g u‖) ^ 2 ≤ (1 / (b - a)) * ∫ u in a..b, ‖g u‖ ^ 2 := by
    have hrew : ((1 / (b - a)) * ∫ u in a..b, ‖g u‖) ^ 2 = (∫ u in a..b, ‖g u‖) ^ 2 / (b - a) ^ 2 := by
      rw [mul_pow, one_div, inv_pow, div_eq_mul_inv, mul_comm]
    have hrew2 : (1 / (b - a)) * ∫ u in a..b, ‖g u‖ ^ 2 =
        ((b - a) * ∫ u in a..b, ‖g u‖ ^ 2) / (b - a) ^ 2 := by
      have hne : b - a ≠ 0 := hlen.ne'
      field_simp [hne]
    rw [hrew, hrew2]
    exact div_le_div_of_nonneg_right hcs (by positivity)
  have hrt_le : (1 / (b - a)) * ∫ u in a..b, ‖g u‖ ≤
      Real.sqrt ((1 / (b - a)) * ∫ u in a..b, ‖g u‖ ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / (b - a)) * ∫ u in a..b, ‖g u‖)]
    exact Real.sqrt_le_sqrt hsq_le
  calc (1 / (b - a)) * ‖∫ u in a..b, g u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))‖
      ≤ (1 / (b - a)) * ∫ u in a..b, ‖g u‖ := mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ ≤ Real.sqrt ((1 / (b - a)) * ∫ u in a..b, ‖g u‖ ^ 2) := hrt_le

/-! ## Section 2: Genuine `MeasureTheory` `W^{1,1}` (AC + a.e. Derivative) IBP & Fourier–CP Identity -/

/-- **Genuine `W^{1,1}` Complex FTC (`AbsolutelyContinuousOnInterval` + a.e. `HasDerivAt`):**
For ANY complex-valued absolutely continuous (`W^{1,1}`) function `f : ℝ → ℂ` on `uIcc a b` with
integrable a.e. derivative `f'`, `∫ x in a..b, f' x = f b - f a`. -/
theorem ac_complex_integral_eq_sub {f f' : ℝ → ℂ} {a b : ℝ}
    (hac : AbsolutelyContinuousOnInterval f a b)
    (hae : ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt f (f' x) x)
    (hf'_int : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, f' x = f b - f a := by
  have hre_lip : LipschitzWith 1 (fun z : ℂ => z.re) :=
    LipschitzWith.of_dist_le_mul fun z w => by
      simpa [Real.dist_eq, Complex.dist_eq, ← Complex.sub_re] using Complex.abs_re_le_norm (z - w)
  have him_lip : LipschitzWith 1 (fun z : ℂ => z.im) :=
    LipschitzWith.of_dist_le_mul fun z w => by
      simpa [Real.dist_eq, Complex.dist_eq, ← Complex.sub_im] using Complex.abs_im_le_norm (z - w)
  have hac_re : AbsolutelyContinuousOnInterval (fun x => (f x).re) a b :=
    hre_lip.comp_absolutelyContinuousOnInterval hac
  have hac_im : AbsolutelyContinuousOnInterval (fun x => (f x).im) a b :=
    him_lip.comp_absolutelyContinuousOnInterval hac
  have hre_eq : ∫ x in a..b, (f' x).re = (f b).re - (f a).re := by
    rw [← hac_re.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with x hx hxmem
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hx (Set.uIoc_subset_uIcc hxmem))).deriv.symm
  have him_eq : ∫ x in a..b, (f' x).im = (f b).im - (f a).im := by
    rw [← hac_im.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with x hx hxmem
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hx (Set.uIoc_subset_uIcc hxmem))).deriv.symm
  apply Complex.ext
  · rw [Complex.sub_re, ← hre_eq]
    exact (Complex.reCLM.intervalIntegral_comp_comm hf'_int).symm
  · rw [Complex.sub_im, ← him_eq]
    exact (Complex.imCLM.intervalIntegral_comp_comm hf'_int).symm

/-- Helper: every `C¹` complex function on `uIcc a b` with continuous derivative is
`AbsolutelyContinuousOnInterval`. -/
lemma ac_complex_of_hasDerivAt_continuous {h h' : ℝ → ℂ} {a b : ℝ}
    (hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt h (h' x) x)
    (hh'_cont : ContinuousOn h' (Set.uIcc a b)) :
    AbsolutelyContinuousOnInterval h a b := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hh'_cont
  let K : NNReal := ⟨max C 0, le_max_right C 0⟩
  have hlip : LipschitzOnWith K h (Set.uIcc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hsub : Set.uIcc y x ⊆ Set.uIcc a b := Set.uIcc_subset_uIcc hy hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (hsub ht))
      ((hh'_cont.mono hsub).intervalIntegrable)
    rw [dist_eq_norm, ← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (K : ℝ))
      (fun t ht => (hC t (hsub (Set.uIoc_subset_uIcc ht))).trans (le_max_left C 0))
    simpa [Real.dist_eq] using hle
  exact hlip.absolutelyContinuousOnInterval

/-- **Genuine `MeasureTheory` `W^{1,1}` Integration by Parts in `u`:**
For any periodic absolutely continuous (`W^{1,1}`) function `g` with a.e. derivative `g'` on
`uIcc a b` (`g b * exp(i Ω b) = g a * exp(i Ω a)`),
`∫_a^b (i g'(u)) exp(i Ω u) du = Ω ∫_a^b g(u) exp(i Ω u) du`. -/
theorem fourierNegCoeff_I_mul_deriv_u {a b Ω : ℝ} {g g' : ℝ → ℂ}
    (hg_ac : AbsolutelyContinuousOnInterval g a b)
    (hderiv : ∀ᵐ u, u ∈ Set.uIcc a b → HasDerivAt g (g' u) u)
    (hg_int : IntervalIntegrable g volume a b)
    (hg'_int : IntervalIntegrable g' volume a b)
    (hper : g b * Complex.exp (Complex.I * (Ω : ℂ) * (b : ℂ)) =
            g a * Complex.exp (Complex.I * (Ω : ℂ) * (a : ℂ))) :
    (∫ u in a..b, (Complex.I * g' u) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))) =
      (Ω : ℂ) * ∫ u in a..b, g u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) := by
  have hexp_deriv : ∀ u : ℝ,
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (Ω : ℂ) * (x : ℂ)))
        ((Complex.I * (Ω : ℂ)) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (Ω : ℂ) * (x : ℂ)) (Complex.I * (Ω : ℂ)) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (Ω : ℂ))
    simpa [mul_comm] using h1.cexp
  have hexp_ac : AbsolutelyContinuousOnInterval
      (fun x : ℝ => Complex.exp (Complex.I * (Ω : ℂ) * (x : ℂ))) a b :=
    ac_complex_of_hasDerivAt_continuous (fun u _ => hexp_deriv u)
      ((by fun_prop : Continuous fun u : ℝ =>
        (Complex.I * (Ω : ℂ)) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))).continuousOn)
  have hprod_ac : AbsolutelyContinuousOnInterval
      (fun x : ℝ => Complex.I * g x * Complex.exp (Complex.I * (Ω : ℂ) * (x : ℂ))) a b := by
    have hIg : AbsolutelyContinuousOnInterval (fun x : ℝ => Complex.I * g x) a b :=
      (((LipschitzWith.const Complex.I).lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval).fun_smul hg_ac
    exact hIg.fun_smul hexp_ac
  have hprod_deriv : ∀ᵐ u, u ∈ Set.uIcc a b →
      HasDerivAt (fun x : ℝ => Complex.I * g x * Complex.exp (Complex.I * (Ω : ℂ) * (x : ℂ)))
        ((Complex.I * g' u) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) -
          (Ω : ℂ) * (g u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)))) u := by
    filter_upwards [hderiv] with u hdu hu
    have h1 := ((hdu hu).const_mul Complex.I).mul (hexp_deriv u)
    convert h1 using 1
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (Complex.I * g' u) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) -
          (Ω : ℂ) * (g u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)))
        = (Complex.I * g' u) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) +
            (Complex.I * Complex.I) * ((Ω : ℂ) * g u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))) := by
          rw [hI2]; ring
      _ = Complex.I * g' u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) +
            Complex.I * g u * (Complex.I * (Ω : ℂ) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))) := by
          ring
  have hcont_exp : Continuous (fun u : ℝ => Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))) := by fun_prop
  have hint1 : IntervalIntegrable
      (fun u : ℝ => (Complex.I * g' u) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))) volume a b := by
    have h := (hg'_int.const_mul Complex.I).mul_continuousOn hcont_exp.continuousOn
    simpa using h
  have hint2 : IntervalIntegrable
      (fun u : ℝ => (Ω : ℂ) * (g u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)))) volume a b := by
    have h := (hg_int.mul_continuousOn hcont_exp.continuousOn).const_mul (Ω : ℂ)
    simpa using h
  have hftc := ac_complex_integral_eq_sub hprod_ac hprod_deriv (hint1.sub hint2)
  have hzero : Complex.I * g b * Complex.exp (Complex.I * (Ω : ℂ) * (b : ℂ)) -
      Complex.I * g a * Complex.exp (Complex.I * (Ω : ℂ) * (a : ℂ)) = 0 := by
    have h1 : Complex.I * g b * Complex.exp (Complex.I * (Ω : ℂ) * (b : ℂ)) =
        Complex.I * (g b * Complex.exp (Complex.I * (Ω : ℂ) * (b : ℂ))) := by ring
    have h2 : Complex.I * g a * Complex.exp (Complex.I * (Ω : ℂ) * (a : ℂ)) =
        Complex.I * (g a * Complex.exp (Complex.I * (Ω : ℂ) * (a : ℂ))) := by ring
    rw [h1, h2, hper, sub_self]
  rw [hzero, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  exact sub_eq_zero.mp hftc

/-- **Genuine `MeasureTheory` `W^{1,1}` Fourier–Cauchy–Pompeiu Identity (`companion` Thm. 2(2)(c)):**
Let `a < b`, `0 ≤ c_L`, `Ω ∈ ℝ`, and let `F : ℝ → ℝ → ℂ` be a `W^{1,1}` strip extension on
`[0, c_L] × [a, b]` with partial derivatives `F_α, F_u`, periodic in `u` along `[0, c_L]`, and
boundary error `e_b u = F 0 u - f u`. With left-strip Wirtinger operator
`twoDbarF α u := -F_α α u + i F_u α u` (`s = 1/2 - α + i u`), we have the exact identity:
`f̂(-Ω) = -ê_b(-Ω) + exp(-Ω c_L) F̂(c_L, -Ω) + ∫_0^{c_L} exp(-Ω α) (twoDbarF α)^(-Ω) dα`. -/
theorem w11_fourier_cauchy_pompeiu_identity {a b c_L Ω : ℝ} (hab : a < b) (hcL : 0 ≤ c_L)
    {f : ℝ → ℂ} {F F_α F_u : ℝ → ℝ → ℂ}
    (hf_int : IntervalIntegrable f volume a b)
    (hF0_int : IntervalIntegrable (F 0) volume a b)
    (hFcL_int : IntervalIntegrable (F c_L) volume a b)
    (hF_u_int : ∀ α ∈ Set.Icc (0 : ℝ) c_L, IntervalIntegrable (F α) volume a b)
    (hFu_int : ∀ α ∈ Set.Icc (0 : ℝ) c_L, IntervalIntegrable (F_u α) volume a b)
    (hFα_int_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L, IntervalIntegrable (F_α α) volume a b)
    (hac_α : ∀ u ∈ Set.uIcc a b, AbsolutelyContinuousOnInterval (fun t => F t u) 0 c_L)
    (hderiv_α : ∀ u ∈ Set.uIcc a b, ∀ᵐ α, α ∈ Set.uIcc (0 : ℝ) c_L →
      HasDerivAt (fun t => F t u) (F_α α u) α)
    (hac_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L, AbsolutelyContinuousOnInterval (F α) a b)
    (hderiv_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L, ∀ᵐ u, u ∈ Set.uIcc a b →
      HasDerivAt (fun v => F α v) (F_u α u) u)
    (hper : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      F α b * Complex.exp (Complex.I * (Ω : ℂ) * (b : ℂ)) =
        F α a * Complex.exp (Complex.I * (Ω : ℂ) * (a : ℂ)))
    (hprod_int : IntegrableOn
      (fun p : ℝ × ℝ =>
        ((Real.exp (-(Ω * p.1)) : ℝ) : ℂ) * (-F_α p.1 p.2 + (Ω : ℂ) * F p.1 p.2) *
          Complex.exp (Complex.I * (Ω : ℂ) * (p.2 : ℂ)))
      (Set.Ioc (0 : ℝ) c_L ×ˢ Set.Ioc a b) (volume.prod volume))
    (hslice_α_int : ∀ u ∈ Set.Ioc a b,
      IntervalIntegrable
        (fun α : ℝ => ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * (-F_α α u + (Ω : ℂ) * F α u))
        volume 0 c_L) :
    let e_b : ℝ → ℂ := fun u => F 0 u - f u
    let twoDbarF : ℝ → ℝ → ℂ := fun α u => -F_α α u + Complex.I * F_u α u
    fourierNegCoeff a b Ω f =
      -fourierNegCoeff a b Ω e_b +
        ((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (F c_L) +
        ∫ α in (0 : ℝ)..c_L, ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (twoDbarF α) := by
  intro e_b twoDbarF
  have hcont_exp : Continuous (fun u : ℝ => Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))) := by fun_prop
  -- Step 1: Boundary split `fourierNegCoeff a b Ω (F 0) = fourierNegCoeff a b Ω f + fourierNegCoeff a b Ω e_b`
  have hbdy : fourierNegCoeff a b Ω (F 0) = fourierNegCoeff a b Ω f + fourierNegCoeff a b Ω e_b := by
    unfold fourierNegCoeff
    have hpt : ∀ u : ℝ, F 0 u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) =
        f u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) +
        e_b u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) := fun u => by dsimp [e_b]; ring
    simp_rw [hpt]
    have h1 := hf_int.mul_continuousOn hcont_exp.continuousOn
    have h2 := (hF0_int.sub hf_int).mul_continuousOn hcont_exp.continuousOn
    rw [intervalIntegral.integral_add h1 h2, mul_add]
  -- Step 2: For each `α ∈ [0, c_L]`, integrate by parts in `u` to replace `i F_u` by `Ω F`
  have hslice_eq : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (twoDbarF α) =
      ((1 / (b - a) : ℝ) : ℂ) *
        ∫ u in a..b, ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * (-F_α α u + (Ω : ℂ) * F α u) *
          Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) := by
    intro α hα
    unfold fourierNegCoeff
    have hsplit_u : ∀ u : ℝ, twoDbarF α u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) =
        (-F_α α u) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) +
        (Complex.I * F_u α u) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) := fun u => by
      dsimp [twoDbarF]; ring
    simp_rw [hsplit_u]
    have hint_a : IntervalIntegrable
        (fun u : ℝ => (-F_α α u) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))) volume a b := by
      simpa using (hFα_int_u α hα).neg.mul_continuousOn hcont_exp.continuousOn
    have hint_u : IntervalIntegrable
        (fun u : ℝ => (Complex.I * F_u α u) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))) volume a b := by
      simpa using ((hFu_int α hα).const_mul Complex.I).mul_continuousOn hcont_exp.continuousOn
    have hint_F : IntervalIntegrable
        (fun u : ℝ => (Ω : ℂ) * (F α u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)))) volume a b := by
      simpa using ((hF_u_int α hα).mul_continuousOn hcont_exp.continuousOn).const_mul (Ω : ℂ)
    rw [intervalIntegral.integral_add hint_a hint_u,
        fourierNegCoeff_I_mul_deriv_u (hac_u α hα) (hderiv_u α hα) (hF_u_int α hα) (hFu_int α hα) (hper α hα),
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hint_a hint_F]
    have hmul_in :
        ((Real.exp (-(Ω * α)) : ℝ) : ℂ) *
          (((1 / (b - a) : ℝ) : ℂ) *
            ∫ u in a..b, ((-F_α α u) * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) +
              (Ω : ℂ) * (F α u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))))) =
        ((1 / (b - a) : ℝ) : ℂ) *
          ∫ u in a..b, ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * (-F_α α u + (Ω : ℂ) * F α u) *
            Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) := by
      rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => by ring
    exact hmul_in
  -- Step 3: Swap integrals via Fubini on `(0, c_L] × (a, b]` and apply FTC in `α` pointwise in `u`
  have hmain_int :
      ∫ α in (0 : ℝ)..c_L, ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (twoDbarF α) =
      fourierNegCoeff a b Ω (F 0) -
        ((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (F c_L) := by
    have hcongr : ∫ α in (0 : ℝ)..c_L, ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (twoDbarF α) =
        ((1 / (b - a) : ℝ) : ℂ) *
          ∫ α in (0 : ℝ)..c_L, ∫ u in a..b,
            ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * (-F_α α u + (Ω : ℂ) * F α u) *
              Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le hcL] at hα
      exact hslice_eq α hα
    rw [hcongr]
    -- Convert interval integrals to `Set.Ioc` integrals and invoke `MeasureTheory.integral_integral_swap`
    have hfubini :
        ∫ α in (0 : ℝ)..c_L, ∫ u in a..b,
            ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * (-F_α α u + (Ω : ℂ) * F α u) *
              Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) =
        ∫ u in a..b, ∫ α in (0 : ℝ)..c_L,
            ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * (-F_α α u + (Ω : ℂ) * F α u) *
              Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) := by
      simp_rw [intervalIntegral.integral_of_le hcL, intervalIntegral.integral_of_le hab.le]
      have hprod_rest : Integrable
          (Function.uncurry fun α u : ℝ =>
            ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * (-F_α α u + (Ω : ℂ) * F α u) *
              Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)))
          ((volume.restrict (Set.Ioc (0 : ℝ) c_L)).prod (volume.restrict (Set.Ioc a b))) := by
        rw [Measure.prod_restrict]
        exact hprod_int
      exact MeasureTheory.integral_integral_swap hprod_rest
    rw [hfubini]
    -- Evaluate the inner `α`-integral by FTC pointwise for each `u ∈ Ioc a b`
    have hftc_u : ∀ u ∈ Set.Ioc a b,
        ∫ α in (0 : ℝ)..c_L,
          ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * (-F_α α u + (Ω : ℂ) * F α u) *
            Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) =
        (F 0 u - ((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * F c_L u) *
          Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) := by
      intro u hu
      rw [intervalIntegral.integral_mul_const]
      congr 1
      have hu_uIcc : u ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab.le]; exact ⟨hu.1.le, hu.2⟩
      have hexp_C_deriv : ∀ α : ℝ,
          HasDerivAt (fun t : ℝ => ((Real.exp (-(Ω * t)) : ℝ) : ℂ))
            ((-(Ω : ℂ)) * ((Real.exp (-(Ω * α)) : ℝ) : ℂ)) α := by
        intro α
        have h1 : HasDerivAt (fun t : ℝ => -((Ω : ℂ) * (t : ℂ))) (-(Ω : ℂ)) α := by
          simpa [neg_mul] using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul (-(Ω : ℂ))
        have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-((Ω : ℂ) * (t : ℂ))))
            (Complex.exp (-((Ω : ℂ) * (α : ℂ))) * (-(Ω : ℂ))) α := h1.cexp
        have hfun : (fun t : ℝ => ((Real.exp (-(Ω * t)) : ℝ) : ℂ)) =
            (fun t : ℝ => Complex.exp (-((Ω : ℂ) * (t : ℂ)))) := by
          ext t; rw [Complex.ofReal_exp]; push_cast; rfl
        rw [hfun]
        convert h2 using 1
        rw [Complex.ofReal_exp]; push_cast; ring
      have hexp_ac : AbsolutelyContinuousOnInterval
          (fun t : ℝ => ((Real.exp (-(Ω * t)) : ℝ) : ℂ)) 0 c_L :=
        ac_complex_of_hasDerivAt_continuous (fun α _ => hexp_C_deriv α)
          ((by fun_prop : Continuous fun α : ℝ =>
            (-(Ω : ℂ)) * ((Real.exp (-(Ω * α)) : ℝ) : ℂ)).continuousOn)
      have hneg_ac : AbsolutelyContinuousOnInterval
          (fun t : ℝ => -(((Real.exp (-(Ω * t)) : ℝ) : ℂ) * F t u)) 0 c_L :=
        (hexp_ac.fun_smul (hac_α u hu_uIcc)).neg
      have hderiv_neg : ∀ᵐ α, α ∈ Set.uIcc (0 : ℝ) c_L →
          HasDerivAt (fun t : ℝ => -(((Real.exp (-(Ω * t)) : ℝ) : ℂ) * F t u))
            (((Real.exp (-(Ω * α)) : ℝ) : ℂ) * (-F_α α u + (Ω : ℂ) * F α u)) α := by
        filter_upwards [hderiv_α u hu_uIcc] with α hdα hα
        have hmul := ((hexp_C_deriv α).mul (hdα hα)).neg
        convert hmul using 1
        ring
      rw [ac_complex_integral_eq_sub hneg_ac hderiv_neg (hslice_α_int u hu)]
      simp; ring
    have hcongr_u :
        ∫ u in a..b, ∫ α in (0 : ℝ)..c_L,
            ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * (-F_α α u + (Ω : ℂ) * F α u) *
              Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) =
        ∫ u in a..b, (F 0 u - ((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * F c_L u) *
            Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hftc_u
    rw [hcongr_u]
    have hpt_sub : ∀ u : ℝ,
        (F 0 u - ((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * F c_L u) *
          Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) =
        F 0 u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ)) -
        ((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * (F c_L u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))) :=
      fun u => by ring
    simp_rw [hpt_sub]
    have hi1 := hF0_int.mul_continuousOn hcont_exp.continuousOn
    have hi2 := (hFcL_int.mul_continuousOn hcont_exp.continuousOn).const_mul ((Real.exp (-(Ω * c_L)) : ℝ) : ℂ)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    unfold fourierNegCoeff
    ring
  rw [hmain_int, hbdy]
  ring

/-- **Universal `W^{1,1}` Fourier–CP Energy Lower Bound (`companion` Thm. 2(2)(c)):**
Combining `w11_fourier_cauchy_pompeiu_identity`, `norm_fourierNegCoeff_le_avgL2Norm`, and
`universal_fourier_cp_lipschitz_seal` yields, for any `0 < ω < Ω` and `0 ≤ c_L`:
1. General `Ω > ω`:
   `‖f̂(-Ω)‖ ≤ ‖e_b‖_2 + exp(-Ω c_L) ‖F(c_L)‖_2 + (2 / √(2 e (Ω - ω))) E_{∂̄}(F, ω, c_L)`.
2. At `Ω = 2ω` (multiplying by `√ω`):
   `√ω ‖f̂(-2ω)‖ ≤ √ω ‖e_b‖_2 + √ω exp(-2ω c_L) ‖F(c_L)‖_2 + √(2 / e) E_{∂̄}(F, ω, c_L)`. -/
theorem w11_fourier_cp_energy_lower_bound {a b c_L ω Ω : ℝ} (hab : a < b) (hcL : 0 ≤ c_L)
    (hΩ : ω < Ω)
    {f : ℝ → ℂ} {F F_α F_u : ℝ → ℝ → ℂ}
    (hf_int : IntervalIntegrable f volume a b)
    (hF0_int : IntervalIntegrable (F 0) volume a b)
    (hFcL_int : IntervalIntegrable (F c_L) volume a b)
    (heb_norm : IntervalIntegrable (fun u => ‖F 0 u - f u‖) volume a b)
    (heb2 : IntervalIntegrable (fun u => ‖F 0 u - f u‖ ^ 2) volume a b)
    (hFcL_norm : IntervalIntegrable (fun u => ‖F c_L u‖) volume a b)
    (hFcL2 : IntervalIntegrable (fun u => ‖F c_L u‖ ^ 2) volume a b)
    (hF_u_int : ∀ α ∈ Set.Icc (0 : ℝ) c_L, IntervalIntegrable (F α) volume a b)
    (hFu_int : ∀ α ∈ Set.Icc (0 : ℝ) c_L, IntervalIntegrable (F_u α) volume a b)
    (hFα_int_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L, IntervalIntegrable (F_α α) volume a b)
    (hdbar_norm : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (fun u => ‖-F_α α u + Complex.I * F_u α u‖) volume a b)
    (hdbar2 : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (fun u => ‖-F_α α u + Complex.I * F_u α u‖ ^ 2) volume a b)
    (hac_α : ∀ u ∈ Set.uIcc a b, AbsolutelyContinuousOnInterval (fun t => F t u) 0 c_L)
    (hderiv_α : ∀ u ∈ Set.uIcc a b, ∀ᵐ α, α ∈ Set.uIcc (0 : ℝ) c_L →
      HasDerivAt (fun t => F t u) (F_α α u) α)
    (hac_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L, AbsolutelyContinuousOnInterval (F α) a b)
    (hderiv_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L, ∀ᵐ u, u ∈ Set.uIcc a b →
      HasDerivAt (fun v => F α v) (F_u α u) u)
    (hper : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      F α b * Complex.exp (Complex.I * (Ω : ℂ) * (b : ℂ)) =
        F α a * Complex.exp (Complex.I * (Ω : ℂ) * (a : ℂ)))
    (hprod_int : IntegrableOn
      (fun p : ℝ × ℝ =>
        ((Real.exp (-(Ω * p.1)) : ℝ) : ℂ) * (-F_α p.1 p.2 + (Ω : ℂ) * F p.1 p.2) *
          Complex.exp (Complex.I * (Ω : ℂ) * (p.2 : ℂ)))
      (Set.Ioc (0 : ℝ) c_L ×ˢ Set.Ioc a b) (volume.prod volume))
    (hslice_α_int : ∀ u ∈ Set.Ioc a b,
      IntervalIntegrable
        (fun α : ℝ => ((Real.exp (-(Ω * α)) : ℝ) : ℂ) * (-F_α α u + (Ω : ℂ) * F α u))
        volume 0 c_L)
    (hbulk_int : IntervalIntegrable
      (fun α : ℝ => ‖((Real.exp (-(Ω * α)) : ℝ) : ℂ) *
        fourierNegCoeff a b Ω (fun u => -F_α α u + Complex.I * F_u α u)‖) volume 0 c_L)
    (hE_int : IntervalIntegrable
      (fun α : ℝ => (Real.sqrt α)⁻¹ * Real.exp (-(ω * α)) *
        avgL2Norm a b (fun u => (1 / 2 : ℂ) * (-F_α α u + Complex.I * F_u α u))) volume 0 c_L) :
    let e_b : ℝ → ℂ := fun u => F 0 u - f u
    let dbarF : ℝ → ℝ → ℂ := fun α u => (1 / 2 : ℂ) * (-F_α α u + Complex.I * F_u α u)
    ‖fourierNegCoeff a b Ω f‖ ≤
      avgL2Norm a b e_b +
        Real.exp (-(Ω * c_L)) * avgL2Norm a b (F c_L) +
        (2 / Real.sqrt (2 * Real.exp 1 * (Ω - ω))) * dbarEnergy a b ω c_L dbarF := by
  intro e_b dbarF
  have hid := w11_fourier_cauchy_pompeiu_identity hab hcL hf_int hF0_int hFcL_int
    hF_u_int hFu_int hFα_int_u hac_α hderiv_α hac_u hderiv_u hper hprod_int hslice_α_int
  have h1 : ‖-fourierNegCoeff a b Ω e_b‖ ≤ avgL2Norm a b e_b := by
    rw [norm_neg]; exact norm_fourierNegCoeff_le_avgL2Norm hab heb_norm heb2
  have h2 : ‖((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (F c_L)‖ ≤
      Real.exp (-(Ω * c_L)) * avgL2Norm a b (F c_L) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_fourierNegCoeff_le_avgL2Norm hab hFcL_norm hFcL2)
      (Real.exp_pos _).le
  have h3 : ‖∫ α in (0 : ℝ)..c_L, ((Real.exp (-(Ω * α)) : ℝ) : ℂ) *
        fourierNegCoeff a b Ω (fun u => -F_α α u + Complex.I * F_u α u)‖ ≤
      (2 / Real.sqrt (2 * Real.exp 1 * (Ω - ω))) * dbarEnergy a b ω c_L dbarF := by
    have hκ : 0 < Ω - ω := sub_pos.mpr hΩ
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hcL (f := fun α : ℝ =>
      ((Real.exp (-(Ω * α)) : ℝ) : ℂ) *
        fourierNegCoeff a b Ω (fun u => -F_α α u + Complex.I * F_u α u))
    have hpt : ∀ α ∈ Set.Ioc (0 : ℝ) c_L,
        ‖((Real.exp (-(Ω * α)) : ℝ) : ℂ) *
          fourierNegCoeff a b Ω (fun u => -F_α α u + Complex.I * F_u α u)‖ ≤
        (2 / Real.sqrt (2 * Real.exp 1 * (Ω - ω))) *
          ((Real.sqrt α)⁻¹ * Real.exp (-(ω * α)) * avgL2Norm a b (dbarF α)) := by
      intro α hα
      have hα_pos : 0 < α := hα.1
      have hα_cc : α ∈ Set.Icc (0 : ℝ) c_L := ⟨hα.1.le, hα.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hcs := norm_fourierNegCoeff_le_avgL2Norm (Ω := Ω) hab (hdbar_norm α hα_cc) (hdbar2 α hα_cc)
      have htwo_norm : avgL2Norm a b (fun u => -F_α α u + Complex.I * F_u α u) =
          2 * avgL2Norm a b (dbarF α) := by
        unfold avgL2Norm dbarF
        have hpt2 : ∀ u : ℝ, ‖-F_α α u + Complex.I * F_u α u‖ ^ 2 =
            4 * ‖(1 / 2 : ℂ) * (-F_α α u + Complex.I * F_u α u)‖ ^ 2 := by
          intro u; rw [norm_mul]; norm_num; ring
        simp_rw [hpt2]
        rw [intervalIntegral.integral_const_mul,
            show (1 / (b - a)) * (4 * ∫ u in a..b, ‖(1 / 2 : ℂ) * (-F_α α u + Complex.I * F_u α u)‖ ^ 2) =
              4 * ((1 / (b - a)) * ∫ u in a..b, ‖(1 / 2 : ℂ) * (-F_α α u + Complex.I * F_u α u)‖ ^ 2) by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      have hsup := (universal_fourier_cp_lipschitz_seal α (Ω - ω) hα_pos.le hκ).1
      have hrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
      have hexp_split : Real.exp (-(Ω * α)) =
          (Real.sqrt α * Real.exp (-((Ω - ω) * α))) * ((Real.sqrt α)⁻¹ * Real.exp (-(ω * α))) := by
        have h1 : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 := mul_inv_cancel₀ hrt_pos.ne'
        have h2 : Real.exp (-((Ω - ω) * α)) * Real.exp (-(ω * α)) = Real.exp (-(Ω * α)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-(Ω * α))
            = 1 * Real.exp (-(Ω * α)) := (one_mul _).symm
          _ = (Real.sqrt α * (Real.sqrt α)⁻¹) * (Real.exp (-((Ω - ω) * α)) * Real.exp (-(ω * α))) := by
                rw [h1, h2]
          _ = (Real.sqrt α * Real.exp (-((Ω - ω) * α))) * ((Real.sqrt α)⁻¹ * Real.exp (-(ω * α))) := by ring
      have hnn_dbar : 0 ≤ avgL2Norm a b (dbarF α) := Real.sqrt_nonneg _
      calc Real.exp (-(Ω * α)) * ‖fourierNegCoeff a b Ω (fun u => -F_α α u + Complex.I * F_u α u)‖
          ≤ Real.exp (-(Ω * α)) * (2 * avgL2Norm a b (dbarF α)) := by
            rw [← htwo_norm]; exact mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
        _ = (Real.sqrt α * Real.exp (-((Ω - ω) * α))) *
              (2 * ((Real.sqrt α)⁻¹ * Real.exp (-(ω * α)) * avgL2Norm a b (dbarF α))) := by
            rw [hexp_split]; ring
        _ ≤ (1 / Real.sqrt (2 * Real.exp 1 * (Ω - ω))) *
              (2 * ((Real.sqrt α)⁻¹ * Real.exp (-(ω * α)) * avgL2Norm a b (dbarF α))) :=
            mul_le_mul_of_nonneg_right hsup (by positivity)
        _ = (2 / Real.sqrt (2 * Real.exp 1 * (Ω - ω))) *
              ((Real.sqrt α)⁻¹ * Real.exp (-(ω * α)) * avgL2Norm a b (dbarF α)) := by ring
    have hmono : ∫ α in (0 : ℝ)..c_L, ‖((Real.exp (-(Ω * α)) : ℝ) : ℂ) *
          fourierNegCoeff a b Ω (fun u => -F_α α u + Complex.I * F_u α u)‖ ≤
        (2 / Real.sqrt (2 * Real.exp 1 * (Ω - ω))) * dbarEnergy a b ω c_L dbarF := by
      unfold dbarEnergy
      rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le hcL, intervalIntegral.integral_of_le hcL]
      exact MeasureTheory.setIntegral_mono_on
        (hbulk_int.1) ((hE_int.const_mul _).1) measurableSet_Ioc hpt
    exact le_trans hnorm_le hmono
  calc ‖fourierNegCoeff a b Ω f‖
      = ‖(-fourierNegCoeff a b Ω e_b +
          ((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (F c_L)) +
          ∫ α in (0 : ℝ)..c_L, ((Real.exp (-(Ω * α)) : ℝ) : ℂ) *
            fourierNegCoeff a b Ω (fun u => -F_α α u + Complex.I * F_u α u)‖ := by rw [hid]
    _ ≤ ‖-fourierNegCoeff a b Ω e_b +
          ((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (F c_L)‖ +
        ‖∫ α in (0 : ℝ)..c_L, ((Real.exp (-(Ω * α)) : ℝ) : ℂ) *
          fourierNegCoeff a b Ω (fun u => -F_α α u + Complex.I * F_u α u)‖ := norm_add_le _ _
    _ ≤ ‖-fourierNegCoeff a b Ω e_b‖ +
        ‖((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (F c_L)‖ +
        ‖∫ α in (0 : ℝ)..c_L, ((Real.exp (-(Ω * α)) : ℝ) : ℂ) *
          fourierNegCoeff a b Ω (fun u => -F_α α u + Complex.I * F_u α u)‖ := by
        linarith [norm_add_le (-fourierNegCoeff a b Ω e_b)
          (((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (F c_L))]
    _ ≤ avgL2Norm a b e_b + Real.exp (-(Ω * c_L)) * avgL2Norm a b (F c_L) +
        (2 / Real.sqrt (2 * Real.exp 1 * (Ω - ω))) * dbarEnergy a b ω c_L dbarF := by linarith

/-- Exact constant specialization at `Ω = 2 ω`: `√ω * (2 / √(2 e (2ω - ω))) = √(2 / e)`. -/
lemma sqrt_omega_dbar_coeff_eq {ω : ℝ} (hω : 0 < ω) :
    Real.sqrt ω * (2 / Real.sqrt (2 * Real.exp 1 * (2 * ω - ω))) =
      Real.sqrt (2 / Real.exp 1) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hsub : 2 * ω - ω = ω := by ring
  rw [hsub]
  have hpos1 : 0 ≤ Real.sqrt ω * (2 / Real.sqrt (2 * Real.exp 1 * ω)) := by positivity
  have hpos2 : 0 ≤ Real.sqrt (2 / Real.exp 1) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt ω * (2 / Real.sqrt (2 * Real.exp 1 * ω))) ^ 2 =
      (Real.sqrt (2 / Real.exp 1)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hω.le, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hω.ne', he.ne']
  nlinarith

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness instantiating `w11_fourier_cauchy_pompeiu_identity` and
`w11_fourier_cp_energy_lower_bound` on the concrete strip extension `F(α, u) = 1`, `f(u) = 1`
over `[0, 1] × [0, 2π]` at `ω = 1, Ω = 2`. -/
example :
    (fourierNegCoeff 0 (2 * Real.pi) 2 (fun _ => (1 : ℂ)) =
      -fourierNegCoeff 0 (2 * Real.pi) 2 (fun _ => (1 : ℂ) - 1) +
        ((Real.exp (-(2 * 1)) : ℝ) : ℂ) * fourierNegCoeff 0 (2 * Real.pi) 2 (fun _ => (1 : ℂ)) +
        ∫ α in (0 : ℝ)..(1 : ℝ), ((Real.exp (-(2 * α)) : ℝ) : ℂ) *
          fourierNegCoeff 0 (2 * Real.pi) 2 (fun _ => -(0 : ℂ) + Complex.I * 0))
    ∧ ‖fourierNegCoeff 0 (2 * Real.pi) 2 (fun _ => (1 : ℂ))‖ ≤
        avgL2Norm 0 (2 * Real.pi) (fun _ => (1 : ℂ) - 1) +
          Real.exp (-(2 * 1)) * avgL2Norm 0 (2 * Real.pi) (fun _ => (1 : ℂ)) +
          (2 / Real.sqrt (2 * Real.exp 1 * (2 - 1))) *
            dbarEnergy 0 (2 * Real.pi) 1 1 (fun _ _ => (1 / 2 : ℂ) * (-(0 : ℂ) + Complex.I * 0)) := by
  have hac_c : ∀ a b : ℝ, AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℂ)) a b :=
    fun a b => ((LipschitzWith.const (1 : ℂ)).lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval
  have hper : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (1 : ℂ) * Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
        (1 : ℂ) * Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) := fun _ _ => by
    have h1 : Complex.I * ((2 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I]; simp
  have hprod : IntegrableOn
      (fun p : ℝ × ℝ =>
        ((Real.exp (-(2 * p.1)) : ℝ) : ℂ) * (-(0 : ℂ) + ((2 : ℝ) : ℂ) * 1) *
          Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * (p.2 : ℂ)))
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc 0 (2 * Real.pi)) (volume.prod volume) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ((Real.exp (-(2 * p.1)) : ℝ) : ℂ) * (-(0 : ℂ) + ((2 : ℝ) : ℂ) * 1) *
          Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * (p.2 : ℂ))) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hslice : ∀ u ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      IntervalIntegrable
        (fun α : ℝ => ((Real.exp (-(2 * α)) : ℝ) : ℂ) * (-(0 : ℂ) + ((2 : ℝ) : ℂ) * 1)) volume 0 1 :=
    fun _ _ => (by fun_prop : Continuous fun α : ℝ =>
      ((Real.exp (-(2 * α)) : ℝ) : ℂ) * (-(0 : ℂ) + ((2 : ℝ) : ℂ) * 1)).intervalIntegrable _ _
  have hbulk : IntervalIntegrable
      (fun α : ℝ => ‖((Real.exp (-(2 * α)) : ℝ) : ℂ) *
        fourierNegCoeff 0 (2 * Real.pi) 2 (fun _ => -(0 : ℂ) + Complex.I * 0)‖) volume 0 1 :=
    (by fun_prop : Continuous fun α : ℝ => ‖((Real.exp (-(2 * α)) : ℝ) : ℂ) *
      fourierNegCoeff 0 (2 * Real.pi) 2 (fun _ => -(0 : ℂ) + Complex.I * 0)‖).intervalIntegrable _ _
  have hE : IntervalIntegrable
      (fun α : ℝ => (Real.sqrt α)⁻¹ * Real.exp (-(1 * α)) *
        avgL2Norm 0 (2 * Real.pi) (fun _ => (1 / 2 : ℂ) * (-(0 : ℂ) + Complex.I * 0))) volume 0 1 := by
    have hz : avgL2Norm 0 (2 * Real.pi) (fun _ => (1 / 2 : ℂ) * (-(0 : ℂ) + Complex.I * 0)) = 0 := by
      unfold avgL2Norm; simp
    simp_rw [hz, mul_zero]; exact intervalIntegrable_const
  have hid := w11_fourier_cauchy_pompeiu_identity (a := 0) (b := 2 * Real.pi) (c_L := 1) (Ω := 2)
      (f := fun _ => (1 : ℂ)) (F := fun _ _ => (1 : ℂ))
      (F_α := fun _ _ => (0 : ℂ)) (F_u := fun _ _ => (0 : ℂ))
      (by positivity) zero_le_one
      intervalIntegrable_const intervalIntegrable_const intervalIntegrable_const
      (fun _ _ => intervalIntegrable_const) (fun _ _ => intervalIntegrable_const)
      (fun _ _ => intervalIntegrable_const)
      (fun _ _ => hac_c 0 1) (fun _ _ => Filter.Eventually.of_forall fun _ _ => hasDerivAt_const _ _)
      (fun _ _ => hac_c 0 (2 * Real.pi)) (fun _ _ => Filter.Eventually.of_forall fun _ _ => hasDerivAt_const _ _)
      hper hprod hslice
  have hlb := w11_fourier_cp_energy_lower_bound (a := 0) (b := 2 * Real.pi) (c_L := 1) (ω := 1) (Ω := 2)
      (f := fun _ => (1 : ℂ)) (F := fun _ _ => (1 : ℂ))
      (F_α := fun _ _ => (0 : ℂ)) (F_u := fun _ _ => (0 : ℂ))
      (by positivity) zero_le_one (by norm_num : (1 : ℝ) < 2)
      intervalIntegrable_const intervalIntegrable_const intervalIntegrable_const
      intervalIntegrable_const intervalIntegrable_const intervalIntegrable_const intervalIntegrable_const
      (fun _ _ => intervalIntegrable_const) (fun _ _ => intervalIntegrable_const)
      (fun _ _ => intervalIntegrable_const) (fun _ _ => intervalIntegrable_const)
      (fun _ _ => intervalIntegrable_const)
      (fun _ _ => hac_c 0 1) (fun _ _ => Filter.Eventually.of_forall fun _ _ => hasDerivAt_const _ _)
      (fun _ _ => hac_c 0 (2 * Real.pi)) (fun _ _ => Filter.Eventually.of_forall fun _ _ => hasDerivAt_const _ _)
      hper hprod hslice hbulk hE
  exact ⟨hid, hlb⟩

end ZeroHardGapAH.ParityLipschitz
