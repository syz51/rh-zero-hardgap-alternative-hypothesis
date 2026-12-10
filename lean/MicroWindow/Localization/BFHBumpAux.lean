/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# companion Localization — BFH §5 Bump Auxiliary Helpers, Definitions & Global Growth

Pure-Mathlib analytic helpers and explicit polynomial bump definitions supporting `BFHBump.lean`
(`this-series`, Wave 2A-1):
1. `integral_exp_neg_mul_sq_Ioi_le` & `integral_exp_neg_mul_sq_compl_Icc_le`: Gaussian tail bounds.
2. `gaussian_fourier_inversion`: exact real Fourier inversion of the Gaussian kernel.
3. `pow_div_exp_le_factorial` & `norm_cexp_sub_taylor_le`: factorial & complex Taylor bounds.
4. Explicit polynomial bump `bfhBumpPoly Δ X : Polynomial ℝ` and `bfhBumpSq Δ X = (bfhBumpPoly Δ X) ^ 2`.
5. `bfhBumpPoly_natDegree_le`, `bfhBumpSq_natDegree_le`, `bfhBumpPoly_coeff_bound`,
   `bfhBumpPoly_global_bound`, and `bfhBumpPoly_deriv_global_bound`.
-/

set_option autoImplicit false

open scoped BigOperators Nat
open Complex Real Finset MeasureTheory Set Polynomial

namespace MicroWindow.Localization

noncomputable section

/-! ## 1. Elementary Gaussian Tail, Fourier Inversion & Complex Taylor Helpers -/

/-- Elementary Gaussian upper tail bound: for `a > 0` and `R > 0`,
`∫ x in Ioi R, exp (-a * x ^ 2) ≤ (1 / (2 * a * R)) * exp (-a * R ^ 2)`. -/
lemma integral_exp_neg_mul_sq_Ioi_le {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∫ x in Ioi R, Real.exp (-a * x ^ 2) ≤ (1 / (2 * a * R)) * Real.exp (-a * R ^ 2) := by
  have hint_g : IntegrableOn (fun x : ℝ => Real.exp (-a * x ^ 2)) (Ioi R) volume :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  have hderiv : ∀ x ∈ Ici R, HasDerivAt (fun t : ℝ => -(1 / (2 * a * R)) * Real.exp (-a * t ^ 2))
      ((x / R) * Real.exp (-a * x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      convert hsq.const_mul (-a) using 1; ring
    convert (h1.exp).const_mul (-(1 / (2 * a * R))) using 1
    field_simp [ha.ne', hR.ne']
  have hlim : Filter.Tendsto (fun t : ℝ => -(1 / (2 * a * R)) * Real.exp (-a * t ^ 2))
      Filter.atTop (nhds 0) := by
    have hsq_tend : Filter.Tendsto (fun t : ℝ => -a * t ^ 2) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) (Filter.tendsto_pow_atTop (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp hsq_tend).const_mul (-(1 / (2 * a * R)))
  have hdom_int : IntegrableOn (fun x : ℝ => (x / R) * Real.exp (-a * x ^ 2)) (Ioi R) volume := by
    have h1 : Integrable (fun x : ℝ => x * Real.exp (-a * x ^ 2)) volume :=
      integrable_mul_exp_neg_mul_sq ha
    have h2 : Integrable (fun x : ℝ => (1 / R) * (x * Real.exp (-a * x ^ 2))) volume :=
      h1.const_mul (1 / R)
    convert h2.integrableOn using 1
    ext x; ring
  have hftc : ∫ x in Ioi R, (x / R) * Real.exp (-a * x ^ 2) =
      0 - (-(1 / (2 * a * R)) * Real.exp (-a * R ^ 2)) :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hdom_int hlim
  have hmono : ∫ x in Ioi R, Real.exp (-a * x ^ 2) ≤
      ∫ x in Ioi R, (x / R) * Real.exp (-a * x ^ 2) := by
    refine setIntegral_mono_on hint_g hdom_int measurableSet_Ioi fun x hx => ?_
    have hxR : R < x := hx
    have h1 : 1 ≤ x / R := (one_le_div hR).mpr hxR.le
    calc Real.exp (-a * x ^ 2) = 1 * Real.exp (-a * x ^ 2) := (one_mul _).symm
      _ ≤ (x / R) * Real.exp (-a * x ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  linarith

/-- Symmetric Gaussian tail bound on `(-R, R)ᶜ`. -/
lemma integral_exp_neg_mul_sq_compl_Icc_le {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∫ x in (Icc (-R) R)ᶜ, Real.exp (-a * x ^ 2) ≤
      (1 / (a * R)) * Real.exp (-a * R ^ 2) := by
  have hsplit : (Icc (-R) R)ᶜ = Iio (-R) ∪ Ioi R := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hdisj : Disjoint (Iio (-R)) (Ioi R) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; simp only [Set.mem_Iio, Set.mem_Ioi] at hx1 hx2; linarith
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (integrable_exp_neg_mul_sq ha).integrableOn (integrable_exp_neg_mul_sq ha).integrableOn]
  have hneg : ∫ x in Iio (-R), Real.exp (-a * x ^ 2) = ∫ x in Ioi R, Real.exp (-a * x ^ 2) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self (fun x : ℝ => (Ioi R).indicator (fun t => Real.exp (-a * t ^ 2)) x)]
    congr 1; ext x
    by_cases hx : x < -R
    · have hx' : R < -x := by linarith
      simp [Set.mem_Iio, Set.mem_Ioi, hx, hx']
    · have hx' : ¬(R < -x) := by linarith
      simp [Set.mem_Iio, Set.mem_Ioi, hx, hx']
  rw [hneg]
  have h1 := integral_exp_neg_mul_sq_Ioi_le ha hR
  have h2 : 2 * (1 / (2 * a * R) * Real.exp (-a * R ^ 2)) = (1 / (a * R)) * Real.exp (-a * R ^ 2) := by
    field_simp [ha.ne', hR.ne']
  linarith

/-- Complex exponential Fourier transform of the real Gaussian:
`(1 / (2π)) * (∫ ξ : ℝ, exp(-σ² ξ² / 2) * exp(I ξ w)).re = (1 / (√(2π) σ)) * exp(-w² / (2 σ²))`. -/
lemma gaussian_fourier_inversion {σ : ℝ} (hσ : 0 < σ) (w : ℝ) :
    (1 / (2 * Real.pi)) *
      (∫ ξ : ℝ, ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (w : ℂ))).re =
      (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-w ^ 2 / (2 * σ ^ 2)) := by
  set b : ℂ := ((σ ^ 2 / 2 : ℝ) : ℂ)
  have hb_re : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have hneg_b : (-b).re < 0 := by simpa using hb_re
  have hfun : (fun ξ : ℝ => ((Real.exp (-σ ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (w : ℂ))) =
      fun ξ : ℝ => Complex.exp (-b * (ξ : ℂ) ^ 2 + (Complex.I * (w : ℂ)) * (ξ : ℂ) + 0) := by
    ext ξ
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp only [b]; push_cast; ring
  rw [hfun, integral_cexp_quadratic hneg_b]
  have hpi_div : (Real.pi : ℂ) / -(-b) = (((2 * Real.pi / σ ^ 2 : ℝ) : ℂ)) := by
    simp only [neg_neg, b]; push_cast; field_simp [hσ.ne']
  have hsqrt_pos : 0 < 2 * Real.pi / σ ^ 2 := by positivity
  have hcpow : ((Real.pi : ℂ) / -(-b)) ^ ((1 : ℂ) / 2) =
      ((Real.sqrt (2 * Real.pi) / σ : ℝ) : ℂ) := by
    rw [hpi_div, show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow hsqrt_pos.le]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
  have hexp_arg : 0 - (Complex.I * (w : ℂ)) ^ 2 / (4 * -b) =
      ((-w ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) := by
    simp only [zero_sub, b]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [mul_pow, hI2]
    push_cast
    field_simp [hσ.ne']
    ring
  rw [hcpow, hexp_arg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hsq_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [Real.pi_ne_zero, hσ.ne', hsq_ne]
  nlinarith [hsq2pi]

/-- Elementary factorial lower bound: for all `k : ℕ`, `((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ)`. -/
lemma pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hsum : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) :=
      Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    have hexp_k : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp_k] at hsum
    have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hek_pos : (0 : ℝ) < (Real.exp 1) ^ k := pow_pos (Real.exp_pos 1) k
    rw [div_pow, div_le_iff₀ hek_pos]
    rw [div_le_iff₀ hfac_pos] at hsum
    linarith

/-- Complex exponential Taylor remainder bound via `Complex.exp_bound'`:
if `‖w‖ ≤ A` and `2 * A ≤ (d + 1 : ℝ)`, then
`‖cexp w - ∑ n ∈ range (d + 1), w ^ n / n !‖ ≤ 2 * A ^ (d + 1) / (d + 1) !`. -/
lemma norm_cexp_sub_taylor_le {w : ℂ} {A : ℝ} {d : ℕ}
    (_hA : 0 ≤ A) (hw : ‖w‖ ≤ A) (h2A : 2 * A ≤ (d + 1 : ℝ)) :
    ‖Complex.exp w - ∑ n ∈ Finset.range (d + 1), w ^ n / (n ! : ℂ)‖ ≤
      2 * A ^ (d + 1) / ((d + 1)! : ℝ) := by
  have hden : (0 : ℝ) < ((d + 1).succ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hx : ‖w‖ / ((d + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden (by norm_num)]
    have hle : (d + 1 : ℝ) ≤ ((d + 1).succ : ℝ) := by exact_mod_cast Nat.le_succ (d + 1)
    linarith
  have h1 := Complex.exp_bound' (x := w) (n := d + 1) hx
  have hpow : ‖w‖ ^ (d + 1) ≤ A ^ (d + 1) := pow_le_pow_left₀ (norm_nonneg w) hw _
  have hfac : (0 : ℝ) < ((d + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : ‖w‖ ^ (d + 1) / ((d + 1)! : ℝ) * 2 ≤ A ^ (d + 1) / ((d + 1)! : ℝ) * 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hfac.le) (by norm_num)
  linarith [h1.trans h2,
    show A ^ (d + 1) / ((d + 1)! : ℝ) * 2 = 2 * A ^ (d + 1) / ((d + 1)! : ℝ) by ring]

/-! ## 2. Explicit Construction of the BFH §5 Polynomial Bump `D_{Δ, 2X}` -/

/-- Gaussian smoothing width `σ = 1 / (4 Δ⁵)`. -/
def bfhSigma (Δ : ℝ) : ℝ := 1 / (4 * Δ ^ 5)

/-- Half-margin `h = 1 / (2 Δ⁴)` widening `[0, Δ⁻¹]` to `[-h, Δ⁻¹ + h]`. -/
def bfhHalfMargin (Δ : ℝ) : ℝ := 1 / (2 * Δ ^ 4)

/-- Frequency truncation radius `R = 8 Δ⁶`. -/
def bfhFreqCut (Δ : ℝ) : ℝ := 8 * Δ ^ 6

/-- Normalization factor `c₀ = 1 + exp(-Δ² / 2)` ensuring `1 ≤ D(z)² ≤ 1 + 5 exp(-Δ² / 2)`. -/
def bfhNorm (Δ : ℝ) : ℝ := 1 + Real.exp (-Δ ^ 2 / 2)

/-- Truncation degree `d = ⌊200 X Δ⁸⌋₊` (satisfies `d ≤ 200 X Δ¹²` for `Δ ≥ 10`, `X ≥ 1`). -/
def bfhDeg (Δ X : ℝ) : ℕ := ⌊200 * X * Δ ^ 8⌋₊

/-- Exact `n`-th Taylor coefficient of the frequency-truncated Gaussian bump `D_{Δ, 2X}`. -/
def bfhBumpCoeff (Δ : ℝ) (n : ℕ) : ℝ :=
  (bfhNorm Δ / (2 * Real.pi)) *
    (∫ ξ in (-bfhFreqCut Δ)..(bfhFreqCut Δ),
      ((Real.exp (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
        ((Complex.I * (ξ : ℂ)) ^ n / (n ! : ℂ)) *
        (∫ y in (-bfhHalfMargin Δ)..(Δ⁻¹ + bfhHalfMargin Δ),
          Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)))).re

/-- **BFH §5 Polynomial Indicator Bump `D_{Δ, 2X} : Polynomial ℝ`:**
Explicit real polynomial of degree `≤ ⌊200 X Δ⁸⌋₊ ≤ 200 X Δ¹²` approximating
`1_{[0, Δ⁻¹]}` on `[-2X, 2X]`. -/
def bfhBumpPoly (Δ X : ℝ) : Polynomial ℝ :=
  ∑ n ∈ Finset.range (bfhDeg Δ X + 1),
    Polynomial.C (bfhBumpCoeff Δ n) * Polynomial.X ^ n

/-- Squared BFH §5 bump `P_{Δ, 2X}(z) = (D_{Δ, 2X}(z))²`. -/
def bfhBumpSq (Δ X : ℝ) : Polynomial ℝ :=
  (bfhBumpPoly Δ X) ^ 2

/-- Smooth Gaussian-convolved indicator `g_Δ(z) = ∫_{-h}^{Δ⁻¹+h} K_σ(z - y) dy`. -/
def bfhGaussConv (Δ z : ℝ) : ℝ :=
  ∫ y in (-bfhHalfMargin Δ)..(Δ⁻¹ + bfhHalfMargin Δ),
    (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
      Real.exp (-(z - y) ^ 2 / (2 * (bfhSigma Δ) ^ 2))

/-! ## 3. Degree, Coefficients & Global Exponential Growth of `D` and `D'` -/

lemma bfhBumpPoly_coeff (Δ X : ℝ) (n : ℕ) :
    (bfhBumpPoly Δ X).coeff n =
      if n ≤ bfhDeg Δ X then bfhBumpCoeff Δ n else 0 := by
  unfold bfhBumpPoly
  have hsum : (∑ x ∈ Finset.range (bfhDeg Δ X + 1),
      Polynomial.C (bfhBumpCoeff Δ x) * Polynomial.X ^ x).coeff n =
      ∑ x ∈ Finset.range (bfhDeg Δ X + 1),
        (Polynomial.C (bfhBumpCoeff Δ x) * Polynomial.X ^ x).coeff n := by
    exact map_sum (Polynomial.lcoeff ℝ n) _ _
  rw [hsum]
  have hterm : ∀ k ∈ Finset.range (bfhDeg Δ X + 1),
      (Polynomial.C (bfhBumpCoeff Δ k) * Polynomial.X ^ k).coeff n =
        if k = n then bfhBumpCoeff Δ n else 0 := fun k _ => by
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn, Ne.symm hkn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

lemma bfhBumpPoly_natDegree_le_bfhDeg (Δ X : ℝ) :
    (bfhBumpPoly Δ X).natDegree ≤ bfhDeg Δ X := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [bfhBumpPoly_coeff]
  simp [show ¬(n ≤ bfhDeg Δ X) by omega]

lemma bfhBumpPoly_natDegree_le {Δ X : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) :
    ((bfhBumpPoly Δ X).natDegree : ℝ) ≤ 200 * X * Δ ^ 12 := by
  have h1 : ((bfhBumpPoly Δ X).natDegree : ℝ) ≤ (bfhDeg Δ X : ℝ) := by
    exact_mod_cast bfhBumpPoly_natDegree_le_bfhDeg Δ X
  have h2 : (bfhDeg Δ X : ℝ) ≤ 200 * X * Δ ^ 8 := Nat.floor_le (by positivity)
  have hpow : Δ ^ 8 ≤ Δ ^ 12 := pow_le_pow_right₀ (by linarith) (by omega)
  nlinarith [h1, h2, hpow]

lemma bfhBumpSq_natDegree_le {Δ X : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) :
    ((bfhBumpSq Δ X).natDegree : ℝ) ≤ 400 * X * Δ ^ 12 := by
  have hdeg : (bfhBumpSq Δ X).natDegree ≤ 2 * (bfhBumpPoly Δ X).natDegree := by
    unfold bfhBumpSq
    rw [sq]
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  have h1 : ((bfhBumpSq Δ X).natDegree : ℝ) ≤ 2 * ((bfhBumpPoly Δ X).natDegree : ℝ) := by
    exact_mod_cast hdeg
  linarith [bfhBumpPoly_natDegree_le hΔ hX]

lemma bfhBumpCoeff_abs_le {Δ : ℝ} (hΔ : 10 ≤ Δ) (n : ℕ) :
    |bfhBumpCoeff Δ n| ≤ 2 * Δ ^ 16 * (2 * Real.pi * Δ ^ 8) ^ n / (n ! : ℝ) := by
  have hΔpos : 0 < Δ := by linarith
  set R := bfhFreqCut Δ
  set h := bfhHalfMargin Δ
  have hR_pos : 0 < R := by dsimp only [R, bfhFreqCut]; positivity
  have hh_pos : 0 < h := by dsimp only [h, bfhHalfMargin]; positivity
  have hlen_y : (Δ⁻¹ + h) - (-h) ≤ 2 := by
    dsimp only [h, bfhHalfMargin]
    have h1 : Δ⁻¹ ≤ 1 / 10 := by
      rw [inv_le_comm₀ hΔpos (by norm_num)]; linarith
    have h2 : 1 / (2 * Δ ^ 4) ≤ 1 / 20000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (10 : ℝ) ^ 4 ≤ Δ ^ 4 := pow_le_pow_left₀ (by norm_num) hΔ 4
      nlinarith
    linarith
  have hinner_norm : ∀ ξ : ℝ,
      ‖∫ y in (-h)..(Δ⁻¹ + h), Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ))‖ ≤ 2 := fun ξ => by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := -h)
      (b := Δ⁻¹ + h) (f := fun y : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)))
      fun y _ => by
        rw [show -Complex.I * (ξ : ℂ) * (y : ℂ) = ((-(ξ * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    have habs : |(Δ⁻¹ + h) - (-h)| = (Δ⁻¹ + h) - (-h) :=
      abs_of_nonneg (by linarith [hh_pos, inv_pos.mpr hΔpos])
    rw [habs] at hbd
    linarith
  set J : ℂ := ∫ ξ in (-R)..R,
      ((Real.exp (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
        ((Complex.I * (ξ : ℂ)) ^ n / (n ! : ℂ)) *
        (∫ y in (-h)..(Δ⁻¹ + h), Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)))
  have houter_norm : ‖J‖ ≤ (2 * R ^ n / (n ! : ℝ)) * (2 * R) := by
    dsimp only [J]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * R ^ n / (n ! : ℝ)) (a := -R) (b := R)
      (f := fun ξ : ℝ => ((Real.exp (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
        ((Complex.I * (ξ : ℂ)) ^ n / (n ! : ℂ)) *
        (∫ y in (-h)..(Δ⁻¹ + h), Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)))) fun ξ hξ => by
        rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hξ
        have hξ_abs : |ξ| ≤ R := abs_le.mpr ⟨le_of_lt hξ.1, hξ.2⟩
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast]
        have hexp_le1 : Real.exp (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ (bfhSigma Δ) ^ 2 * ξ ^ 2 / 2 := by positivity
            linarith)
        have hpow_le : |ξ| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg ξ) hξ_abs n
        have h1 : Real.exp (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2) * (|ξ| ^ n / (n ! : ℝ)) ≤
            1 * (R ^ n / (n ! : ℝ)) :=
          mul_le_mul hexp_le1 (div_le_div_of_nonneg_right hpow_le (by positivity))
            (by positivity) zero_le_one
        have h2 := hinner_norm ξ
        have h3 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        linarith [h3, show 1 * (R ^ n / (n ! : ℝ)) * 2 = 2 * R ^ n / (n ! : ℝ) by ring]
    have habs : |R - -R| = 2 * R := by rw [show R - -R = 2 * R by ring, abs_of_pos (by linarith)]
    rw [habs] at hbd
    exact hbd
  have hc0_pos : 0 < bfhNorm Δ := by unfold bfhNorm; positivity
  have hc0_le2 : bfhNorm Δ ≤ 2 := by
    unfold bfhNorm
    have : Real.exp (-Δ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hpi_gt3 : (3 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
  have hR_le : R ≤ 2 * Real.pi * Δ ^ 8 := by
    dsimp only [R, bfhFreqCut]
    have hΔ2 : (100 : ℝ) ≤ Δ ^ 2 := by nlinarith
    have h8 : Δ ^ 8 = Δ ^ 6 * Δ ^ 2 := by ring
    rw [h8]
    have hpos6 : 0 < Δ ^ 6 := pow_pos hΔpos 6
    have h1 : 8 * Δ ^ 6 ≤ 6 * (Δ ^ 6 * Δ ^ 2) := by nlinarith
    have h2 : 6 * (Δ ^ 6 * Δ ^ 2) ≤ 2 * Real.pi * (Δ ^ 6 * Δ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hcoef_le : (bfhNorm Δ / (2 * Real.pi)) * (4 * R) ≤ 2 * Δ ^ 16 := by
    dsimp only [R, bfhFreqCut]
    have hdiv : bfhNorm Δ / (2 * Real.pi) ≤ 2 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h1 := mul_le_mul_of_nonneg_right hdiv (by positivity : 0 ≤ 4 * (8 * Δ ^ 6))
    have hpow10 : (100 : ℝ) * Δ ^ 6 ≤ Δ ^ 16 := by
      have h10 : (100 : ℝ) ≤ Δ ^ 10 := by
        calc (100 : ℝ) ≤ (10 : ℝ) ^ 10 := by norm_num
          _ ≤ Δ ^ 10 := pow_le_pow_left₀ (by norm_num) hΔ 10
      have h16 : Δ ^ 16 = Δ ^ 10 * Δ ^ 6 := by ring
      rw [h16]; nlinarith [pow_pos hΔpos 6]
    have hpos6 : 0 ≤ Δ ^ 6 := pow_nonneg hΔpos.le 6
    linarith [h1, hpow10, hpos6]
  have hcoeff_eq : bfhBumpCoeff Δ n = (bfhNorm Δ / (2 * Real.pi)) * J.re := rfl
  rw [hcoeff_eq, abs_mul, abs_of_pos (div_pos hc0_pos (by positivity))]
  have hre_le : |J.re| ≤ (2 * R ^ n / (n ! : ℝ)) * (2 * R) :=
    (Complex.abs_re_le_norm J).trans houter_norm
  have hpow_n : R ^ n ≤ (2 * Real.pi * Δ ^ 8) ^ n := pow_le_pow_left₀ hR_pos.le hR_le n
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc bfhNorm Δ / (2 * Real.pi) * |J.re|
      ≤ bfhNorm Δ / (2 * Real.pi) * ((2 * R ^ n / (n ! : ℝ)) * (2 * R)) :=
        mul_le_mul_of_nonneg_left hre_le (by positivity)
    _ = ((bfhNorm Δ / (2 * Real.pi)) * (4 * R)) * (R ^ n / (n ! : ℝ)) := by ring
    _ ≤ (2 * Δ ^ 16) * ((2 * Real.pi * Δ ^ 8) ^ n / (n ! : ℝ)) :=
        mul_le_mul hcoef_le (div_le_div_of_nonneg_right hpow_n hfac_pos.le)
          (by positivity) (by positivity)
    _ = 2 * Δ ^ 16 * (2 * Real.pi * Δ ^ 8) ^ n / (n ! : ℝ) := by ring

/-- **BFH (5.4) Coefficient Bound:** for ALL `n : ℕ`,
`|(bfhBumpPoly Δ X).coeff n| ≤ 2 Δ¹⁶ (2π Δ⁸)ⁿ / n!`. -/
theorem bfhBumpPoly_coeff_bound {Δ X : ℝ} (hΔ : 10 ≤ Δ) (n : ℕ) :
    |(bfhBumpPoly Δ X).coeff n| ≤ 2 * Δ ^ 16 * (2 * Real.pi * Δ ^ 8) ^ n / (n ! : ℝ) := by
  rw [bfhBumpPoly_coeff]
  split_ifs
  · exact bfhBumpCoeff_abs_le hΔ n
  · rw [abs_zero]; positivity

lemma bfhBumpPoly_eval_eq_sum (Δ X z : ℝ) :
    (bfhBumpPoly Δ X).eval z =
      ∑ n ∈ Finset.range (bfhDeg Δ X + 1), bfhBumpCoeff Δ n * z ^ n := by
  unfold bfhBumpPoly
  rw [← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun n _ => by simp

/-- **BFH (5.4) Global Growth of `D_{Δ, 2X}`:** for ALL `z ∈ ℝ`,
`|(bfhBumpPoly Δ X).eval z| ≤ 2 Δ¹⁶ exp(2π Δ⁸ |z|)`. -/
theorem bfhBumpPoly_global_bound {Δ X : ℝ} (hΔ : 10 ≤ Δ) (z : ℝ) :
    |(bfhBumpPoly Δ X).eval z| ≤ 2 * Δ ^ 16 * Real.exp (2 * Real.pi * Δ ^ 8 * |z|) := by
  rw [bfhBumpPoly_eval_eq_sum]
  calc |∑ n ∈ Finset.range (bfhDeg Δ X + 1), bfhBumpCoeff Δ n * z ^ n|
      ≤ ∑ n ∈ Finset.range (bfhDeg Δ X + 1), |bfhBumpCoeff Δ n * z ^ n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (bfhDeg Δ X + 1),
          (2 * Δ ^ 16) * ((2 * Real.pi * Δ ^ 8 * |z|) ^ n / (n ! : ℝ)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_mul, abs_pow, mul_pow]
        have h1 := mul_le_mul_of_nonneg_right (bfhBumpCoeff_abs_le hΔ n) (pow_nonneg (abs_nonneg z) n)
        linarith [show 2 * Δ ^ 16 * (2 * Real.pi * Δ ^ 8) ^ n / (n ! : ℝ) * |z| ^ n =
            2 * Δ ^ 16 * ((2 * Real.pi * Δ ^ 8) ^ n * |z| ^ n / (n ! : ℝ)) by ring]
    _ = 2 * Δ ^ 16 * ∑ n ∈ Finset.range (bfhDeg Δ X + 1),
          (2 * Real.pi * Δ ^ 8 * |z|) ^ n / (n ! : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ 2 * Δ ^ 16 * Real.exp (2 * Real.pi * Δ ^ 8 * |z|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.sum_le_exp_of_nonneg (by positivity) _

/-- **BFH (5.4) Global Growth of `D'_{Δ, 2X}`:** for ALL `z ∈ ℝ`,
`|(Polynomial.derivative (bfhBumpPoly Δ X)).eval z| ≤ 4π Δ²⁴ exp(2π Δ⁸ |z|)`. -/
theorem bfhBumpPoly_deriv_global_bound {Δ X : ℝ} (hΔ : 10 ≤ Δ) (z : ℝ) :
    |(Polynomial.derivative (bfhBumpPoly Δ X)).eval z| ≤
      4 * Real.pi * Δ ^ 24 * Real.exp (2 * Real.pi * Δ ^ 8 * |z|) := by
  have heval : (Polynomial.derivative (bfhBumpPoly Δ X)).eval z =
      ∑ m ∈ Finset.range (bfhDeg Δ X),
        ((m + 1 : ℕ) : ℝ) * bfhBumpCoeff Δ (m + 1) * z ^ m := by
    unfold bfhBumpPoly
    rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    have hterm : ∀ n : ℕ,
        (Polynomial.evalRingHom z) (Polynomial.derivative (Polynomial.C (bfhBumpCoeff Δ n) * Polynomial.X ^ n)) =
          if n = 0 then 0 else (n : ℝ) * bfhBumpCoeff Δ n * z ^ (n - 1) := fun n => by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
          Polynomial.derivative_C_mul_X_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
    rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_range_succ']
    simp
  rw [heval]
  calc |∑ m ∈ Finset.range (bfhDeg Δ X), ((m + 1 : ℕ) : ℝ) * bfhBumpCoeff Δ (m + 1) * z ^ m|
      ≤ ∑ m ∈ Finset.range (bfhDeg Δ X), |((m + 1 : ℕ) : ℝ) * bfhBumpCoeff Δ (m + 1) * z ^ m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (bfhDeg Δ X),
          (4 * Real.pi * Δ ^ 24) * ((2 * Real.pi * Δ ^ 8 * |z|) ^ m / (m ! : ℝ)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
        have h1 := bfhBumpCoeff_abs_le hΔ (m + 1)
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        have hfac : (((m + 1)! : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have h2 : ((m + 1 : ℕ) : ℝ) * |bfhBumpCoeff Δ (m + 1)| ≤
            4 * Real.pi * Δ ^ 24 * (2 * Real.pi * Δ ^ 8) ^ m / (m ! : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left h1 hm1.le
          rw [hfac, pow_succ (2 * Real.pi * Δ ^ 8) m] at hmul
          have hcancel : ((m + 1 : ℕ) : ℝ) *
                (2 * Δ ^ 16 * ((2 * Real.pi * Δ ^ 8) ^ m * (2 * Real.pi * Δ ^ 8)) /
                  (((m + 1 : ℕ) : ℝ) * (m ! : ℝ))) =
              4 * Real.pi * Δ ^ 24 * (2 * Real.pi * Δ ^ 8) ^ m / (m ! : ℝ) := by
            field_simp [hm1.ne']; ring
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (abs_nonneg z) m)
        rw [mul_pow]
        linarith [show 4 * Real.pi * Δ ^ 24 * (2 * Real.pi * Δ ^ 8) ^ m / (m ! : ℝ) * |z| ^ m =
            4 * Real.pi * Δ ^ 24 * ((2 * Real.pi * Δ ^ 8) ^ m * |z| ^ m / (m ! : ℝ)) by ring]
    _ = 4 * Real.pi * Δ ^ 24 * ∑ m ∈ Finset.range (bfhDeg Δ X),
          (2 * Real.pi * Δ ^ 8 * |z|) ^ m / (m ! : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ 4 * Real.pi * Δ ^ 24 * Real.exp (2 * Real.pi * Δ ^ 8 * |z|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.sum_le_exp_of_nonneg (by positivity) _

/-! ## 4. Fourier Representation of `bfhGaussConv` -/

/-- Interval Fourier transform of the widened indicator `[-h, Δ⁻¹ + h]`. -/
def bfhWindowFourier (Δ ξ : ℝ) : ℂ :=
  ∫ y in (-bfhHalfMargin Δ)..(Δ⁻¹ + bfhHalfMargin Δ),
    Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ))

lemma bfhWindowFourier_norm_le {Δ : ℝ} (hΔ : 10 ≤ Δ) (ξ : ℝ) :
    ‖bfhWindowFourier Δ ξ‖ ≤ 2 := by
  have hΔpos : 0 < Δ := by linarith
  have hh_pos : 0 < bfhHalfMargin Δ := by unfold bfhHalfMargin; positivity
  have hlen_y : (Δ⁻¹ + bfhHalfMargin Δ) - (-bfhHalfMargin Δ) ≤ 2 := by
    unfold bfhHalfMargin
    have h1 : Δ⁻¹ ≤ 1 / 10 := by rw [inv_le_comm₀ hΔpos (by norm_num)]; linarith
    have h2 : 1 / (2 * Δ ^ 4) ≤ 1 / 20000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (10 : ℝ) ^ 4 ≤ Δ ^ 4 := pow_le_pow_left₀ (by norm_num) hΔ 4
      nlinarith
    linarith
  unfold bfhWindowFourier
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (a := -bfhHalfMargin Δ) (b := Δ⁻¹ + bfhHalfMargin Δ)
    (f := fun y : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)))
    fun y _ => by
      rw [show -Complex.I * (ξ : ℂ) * (y : ℂ) = ((-(ξ * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  have habs : |(Δ⁻¹ + bfhHalfMargin Δ) - (-bfhHalfMargin Δ)| =
      (Δ⁻¹ + bfhHalfMargin Δ) - (-bfhHalfMargin Δ) :=
    abs_of_nonneg (by linarith [hh_pos, inv_pos.mpr hΔpos])
  rw [habs] at hbd; linarith

lemma continuous_bfhWindowFourier (Δ : ℝ) : Continuous (bfhWindowFourier Δ) := by
  unfold bfhWindowFourier
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp continuous_snd))

/-- Full frequency-space integrand for `bfhGaussConv Δ z`. -/
def bfhFullIntegrand (Δ z ξ : ℝ) : ℂ :=
  ((Real.exp (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (ξ : ℂ) * (z : ℂ)) * bfhWindowFourier Δ ξ

lemma integrable_bfhFullIntegrand {Δ : ℝ} (hΔ : 10 ≤ Δ) (z : ℝ) :
    Integrable (bfhFullIntegrand Δ z) volume := by
  have hσ : 0 < bfhSigma Δ := by unfold bfhSigma; positivity
  have hcont : Continuous (bfhFullIntegrand Δ z) := by
    unfold bfhFullIntegrand
    exact ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp
        (((continuous_const.mul (continuous_id.pow 2)).div_const 2)))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).mul
      (continuous_bfhWindowFourier Δ)
  have hdom : Integrable (fun ξ : ℝ => 2 * Real.exp (-((bfhSigma Δ) ^ 2 / 2) * ξ ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul 2
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  unfold bfhFullIntegrand
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show Complex.I * (ξ : ℂ) * (z : ℂ) = (((ξ * z : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 := mul_le_mul_of_nonneg_left (bfhWindowFourier_norm_le hΔ ξ)
    (Real.exp_pos (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2)).le
  have heq : -(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2 = -((bfhSigma Δ) ^ 2 / 2) * ξ ^ 2 := by ring
  rw [heq] at h2 ⊢; linarith

lemma bfhGaussConv_eq_fourier {Δ : ℝ} (hΔ : 10 ≤ Δ) (z : ℝ) :
    bfhGaussConv Δ z =
      (1 / (2 * Real.pi)) * (∫ ξ : ℝ, bfhFullIntegrand Δ z ξ).re := by
  have hΔpos : 0 < Δ := by linarith
  have hσ : 0 < bfhSigma Δ := by unfold bfhSigma; positivity
  have hh_pos : 0 < bfhHalfMargin Δ := by unfold bfhHalfMargin; positivity
  set a := -bfhHalfMargin Δ
  set b := Δ⁻¹ + bfhHalfMargin Δ
  have hab : a ≤ b := by dsimp only [a, b]; linarith [inv_pos.mpr hΔpos]
  have hintegrand : Integrable
      (Function.uncurry fun (ξ : ℝ) (y : ℝ) =>
        ((Real.exp (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * ((z - y : ℝ) : ℂ)))
      (volume.prod (volume.restrict (Ioc a b))) := by
    have hcont : Continuous (fun p : ℝ × ℝ =>
        ((Real.exp (-(bfhSigma Δ) ^ 2 * p.1 ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (p.1 : ℂ) * ((z - p.2 : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (((continuous_const.mul (continuous_fst.pow 2)).div_const 2)))).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd))))
    have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-(bfhSigma Δ) ^ 2 * p.1 ^ 2 / 2) * (1 : ℝ))
        (volume.prod (volume.restrict (Ioc a b))) := by
      have h1 : Integrable (fun ξ : ℝ => Real.exp (-((bfhSigma Δ) ^ 2 / 2) * ξ ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by positivity)
      have h1' : Integrable (fun ξ : ℝ => Real.exp (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2)) volume := by
        convert h1 using 1; ext ξ; congr 1; ring
      exact h1'.mul_prod (integrableOn_const (by simp))
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨ξ, y⟩ => ?_)
    simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_one]
    rw [show Complex.I * (ξ : ℂ) * ((z - y : ℝ) : ℂ) = (((ξ * (z - y) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hswap := MeasureTheory.integral_integral_swap hintegrand
  have hre_pull :
      (∫ y in Ioc a b, ∫ ξ : ℝ,
        ((Real.exp (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * ((z - y : ℝ) : ℂ))).re =
      ∫ y in Ioc a b, (∫ ξ : ℝ,
        ((Real.exp (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * ((z - y : ℝ) : ℂ))).re :=
    (Complex.reCLM.integral_comp_comm hintegrand.integral_prod_right).symm
  unfold bfhGaussConv
  rw [intervalIntegral.integral_of_le hab]
  have hpt_y : ∀ y : ℝ,
      (1 / (Real.sqrt (2 * Real.pi) * bfhSigma Δ)) *
        Real.exp (-(z - y) ^ 2 / (2 * (bfhSigma Δ) ^ 2)) =
      (1 / (2 * Real.pi)) *
        (∫ ξ : ℝ, ((Real.exp (-(bfhSigma Δ) ^ 2 * ξ ^ 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * ((z - y : ℝ) : ℂ))).re := fun y =>
    (gaussian_fourier_inversion hσ (z - y)).symm
  simp_rw [hpt_y]
  rw [MeasureTheory.integral_const_mul, ← hre_pull, ← hswap]
  congr 2
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  unfold bfhFullIntegrand bfhWindowFourier
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  conv_rhs => rw [mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: at `Δ = 10, X = 1`, `deg D_{10, 2} ≤ 200 * 10¹²` and
`|D_{10, 2}(0)| ≤ 2 * 10¹⁶`. -/
example :
    ((bfhBumpPoly 10 1).natDegree : ℝ) ≤ 200 * 1 * 10 ^ 12 ∧
    |(bfhBumpPoly 10 1).eval 0| ≤ 2 * (10 : ℝ) ^ 16 := by
  refine ⟨bfhBumpPoly_natDegree_le (by norm_num) (by norm_num), ?_⟩
  simpa using bfhBumpPoly_global_bound (Δ := 10) (X := 1) (by norm_num) 0

end MicroWindow.Localization
