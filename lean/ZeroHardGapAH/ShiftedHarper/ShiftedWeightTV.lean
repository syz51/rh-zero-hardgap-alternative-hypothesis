/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart4A
import Mathlib.Tactic

/-!
# Shifted-Harper Two-Point Coefficients & Uniform `w_λ²` Total Variation (`ShiftedWeightTV`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `pairPrimeCoeff` & `pairPrimeSqCoeff`: shifted two-point prime and prime-square coefficients
   `c_p(Δ) = (1/2)(1 + p^{-i Δ}) ccPrimeCoeff x α p`, obeying exact real-part averaging
   (`pairPrimeCoeff_re_avg_eq`, `pairPrimeSqCoeff_re_avg_eq`), `‖c_p(Δ)‖² = (1 + cos(Δ log p))/2 * ‖c_p‖²`,
   and unitarity bounds `‖pairPrimeCoeff‖ ≤ ‖ccPrimeCoeff‖`, `‖pairPrimeSqCoeff‖ ≤ ‖ccPrimeSqCoeff‖`.
2. `w_lambda_sq_total_variation_le`: uniform bounded total variation `≤ 24` of `u ↦ w_λ(u)²` on `(0, 1]`
   for ALL `λ ≥ lambda_unit = 2 log φ`, proved via a 4-monotone-factor decomposition with zero
   termwise differentiation.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-! ## 1. Shifted Two-Point Prime & Prime-Square Coefficients -/

/-- Shifted two-point prime coefficient `c_p(Δ) = (1/2)(1 + p^{-i Δ}) * ccPrimeCoeff x α p`. -/
def pairPrimeCoeff (x α Δ : ℝ) (p : ℕ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (1 + (p : ℂ) ^ (-(Complex.I * (Δ : ℂ)))) * ccPrimeCoeff x α p

/-- Shifted two-point prime-square coefficient `c_{p²}(Δ) = (1/2)(1 + (p²)^{-i Δ}) * ccPrimeSqCoeff x α p`. -/
def pairPrimeSqCoeff (x α Δ : ℝ) (p : ℕ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (1 + ((p ^ 2 : ℕ) : ℂ) ^ (-(Complex.I * (Δ : ℂ)))) * ccPrimeSqCoeff x α p

private lemma cpow_neg_I_mul_eq_exp {n : ℕ} (hn : 1 ≤ n) (Δ : ℝ) :
    (n : ℂ) ^ (-(Complex.I * (Δ : ℂ))) = Complex.exp ((-(Δ * Real.log (n : ℝ)) : ℝ) * Complex.I) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  congr 1; push_cast; ring

private lemma norm_one_add_cpow_neg_I_sq {n : ℕ} (hn : 1 ≤ n) (Δ : ℝ) :
    ‖(1 : ℂ) + (n : ℂ) ^ (-(Complex.I * (Δ : ℂ)))‖ ^ 2 = 2 + 2 * Real.cos (Δ * Real.log (n : ℝ)) := by
  rw [cpow_neg_I_mul_eq_exp hn Δ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((1 : ℂ) + Complex.exp ((-(Δ * Real.log (n : ℝ)) : ℝ) * Complex.I)).re =
      1 + Real.cos (Δ * Real.log (n : ℝ)) := by
    rw [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : ((1 : ℂ) + Complex.exp ((-(Δ * Real.log (n : ℝ)) : ℝ) * Complex.I)).im =
      -Real.sin (Δ * Real.log (n : ℝ)) := by
    rw [Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, zero_add]
  rw [hre, him]
  have hsc := Real.sin_sq_add_cos_sq (Δ * Real.log (n : ℝ))
  nlinarith

/-- Exact modulus-squared identity: `‖pairPrimeCoeff x α Δ p‖² = ((1 + cos(Δ log p)) / 2) ‖ccPrimeCoeff x α p‖²`. -/
lemma norm_pairPrimeCoeff_sq {x α Δ : ℝ} {p : ℕ} (hp : 1 ≤ p) :
    ‖pairPrimeCoeff x α Δ p‖ ^ 2 =
      ((1 + Real.cos (Δ * Real.log (p : ℝ))) / 2) * ‖ccPrimeCoeff x α p‖ ^ 2 := by
  unfold pairPrimeCoeff
  rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_one_add_cpow_neg_I_sq hp Δ]
  ring

/-- Pointwise unitarity bound `‖pairPrimeCoeff x α Δ p‖ ≤ ‖ccPrimeCoeff x α p‖`. -/
lemma norm_pairPrimeCoeff_le_cc {x α Δ : ℝ} {p : ℕ} (hp : 1 ≤ p) :
    ‖pairPrimeCoeff x α Δ p‖ ≤ ‖ccPrimeCoeff x α p‖ := by
  have hsq : ‖pairPrimeCoeff x α Δ p‖ ^ 2 ≤ ‖ccPrimeCoeff x α p‖ ^ 2 := by
    rw [norm_pairPrimeCoeff_sq hp]
    have hcos : (1 + Real.cos (Δ * Real.log (p : ℝ))) / 2 ≤ 1 := by
      linarith [Real.cos_le_one (Δ * Real.log (p : ℝ))]
    nlinarith [sq_nonneg ‖ccPrimeCoeff x α p‖]
  nlinarith [norm_nonneg (pairPrimeCoeff x α Δ p), norm_nonneg (ccPrimeCoeff x α p)]

/-- Pointwise unitarity bound `‖pairPrimeSqCoeff x α Δ p‖ ≤ ‖ccPrimeSqCoeff x α p‖`. -/
lemma norm_pairPrimeSqCoeff_le_cc {x α Δ : ℝ} {p : ℕ} (hp : 1 ≤ p) :
    ‖pairPrimeSqCoeff x α Δ p‖ ≤ ‖ccPrimeSqCoeff x α p‖ := by
  unfold pairPrimeSqCoeff
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  have h1 : ‖(1 : ℂ) + ((p ^ 2 : ℕ) : ℂ) ^ (-(Complex.I * (Δ : ℂ)))‖ ≤ 2 := by
    have hsq := norm_one_add_cpow_neg_I_sq hp2 Δ
    have hle : 2 + 2 * Real.cos (Δ * Real.log ((p ^ 2 : ℕ) : ℝ)) ≤ 4 := by
      linarith [Real.cos_le_one (Δ * Real.log ((p ^ 2 : ℕ) : ℝ))]
    nlinarith [norm_nonneg ((1 : ℂ) + ((p ^ 2 : ℕ) : ℂ) ^ (-(Complex.I * (Δ : ℂ))))]
  calc ‖((1 / 2 : ℝ) : ℂ) * (1 + ((p ^ 2 : ℕ) : ℂ) ^ (-(Complex.I * (Δ : ℂ)))) * ccPrimeSqCoeff x α p‖
      = (1 / 2 : ℝ) * ‖(1 : ℂ) + ((p ^ 2 : ℕ) : ℂ) ^ (-(Complex.I * (Δ : ℂ)))‖ * ‖ccPrimeSqCoeff x α p‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * 2 * ‖ccPrimeSqCoeff x α p‖ := by gcongr
    _ = ‖ccPrimeSqCoeff x α p‖ := by ring

/-- Exact real-part averaging identity for shifted two-point prime Dirichlet terms. -/
lemma pairPrimeCoeff_re_avg_eq {x α Δ : ℝ} {p : ℕ} (hp : 1 ≤ p) (s : ℂ) :
    (pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)).re =
      (1 / 2 : ℝ) * ((ccPrimeCoeff x α p * (p : ℂ) ^ (-s)).re +
        (ccPrimeCoeff x α p * (p : ℂ) ^ (-(s + (Δ : ℂ) * Complex.I))).re) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (p : ℂ) ^ (-(s + (Δ : ℂ) * Complex.I)) =
      (p : ℂ) ^ (-(Complex.I * (Δ : ℂ))) * (p : ℂ) ^ (-s) := by
    rw [show -(s + (Δ : ℂ) * Complex.I) = -(Complex.I * (Δ : ℂ)) + (-s) by ring,
      Complex.cpow_add _ _ hp0]
  have hid : pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s) =
      ((1 / 2 : ℝ) : ℂ) * (ccPrimeCoeff x α p * (p : ℂ) ^ (-s) +
        ccPrimeCoeff x α p * (p : ℂ) ^ (-(s + (Δ : ℂ) * Complex.I))) := by
    unfold pairPrimeCoeff; rw [hpow]; ring
  rw [hid, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]

/-- Exact real-part averaging identity for shifted two-point prime-square Dirichlet terms. -/
lemma pairPrimeSqCoeff_re_avg_eq {x α Δ : ℝ} {p : ℕ} (hp : 1 ≤ p) (s : ℂ) :
    (pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)).re =
      (1 / 2 : ℝ) * ((ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)).re +
        (ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-(s + (Δ : ℂ) * Complex.I))).re) := by
  have hp0 : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
  have hpow : ((p ^ 2 : ℕ) : ℂ) ^ (-(s + (Δ : ℂ) * Complex.I)) =
      ((p ^ 2 : ℕ) : ℂ) ^ (-(Complex.I * (Δ : ℂ))) * ((p ^ 2 : ℕ) : ℂ) ^ (-s) := by
    rw [show -(s + (Δ : ℂ) * Complex.I) = -(Complex.I * (Δ : ℂ)) + (-s) by ring,
      Complex.cpow_add _ _ hp0]
  have hid : pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s) =
      ((1 / 2 : ℝ) : ℂ) * (ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-s) +
        ccPrimeSqCoeff x α p * ((p ^ 2 : ℕ) : ℂ) ^ (-(s + (Δ : ℂ) * Complex.I))) := by
    unfold pairPrimeSqCoeff; rw [hpow]; ring
  rw [hid, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]

/-! ## 2. Uniform Bounded Total Variation of `w_λ(u)²` for `λ ≥ lambda_unit` -/

private lemma exp_neg_lambda_unit_le_half : Real.exp (-lambda_unit) ≤ 1 / 2 := by
  unfold lambda_unit
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ2 : (2 : ℝ) ≤ Real.goldenRatio ^ 2 := by
    have h5 : (1 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    rw [Real.goldenRatio_sq]; unfold Real.goldenRatio; linarith
  rw [Real.exp_neg, show 2 * Real.log Real.goldenRatio = Real.log (Real.goldenRatio ^ 2) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (pow_pos hφ 2), inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hφ2

private lemma summable_geom_mul_succ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) * r ^ j) := by
  have h1 := summable_geometric_of_lt_one hr0 hr1
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hr0]; exact hr1)).summable
  simpa [add_mul, one_mul] using h2.add h1

private lemma tsum_geom_mul_succ_le_four {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∑' j : ℕ, ((j : ℝ) + 1) * r ^ j ≤ 4 := by
  have hr1 : r < 1 := by linarith
  have h1 : ∑' j : ℕ, r ^ j = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have hhs := hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hr0]; exact hr1)
  have h2 : ∑' j : ℕ, (j : ℝ) * r ^ j = r / (1 - r) ^ 2 := hhs.tsum_eq
  have heq : ∑' j : ℕ, ((j : ℝ) + 1) * r ^ j =
      (∑' j : ℕ, (j : ℝ) * r ^ j) + ∑' j : ℕ, r ^ j := by
    rw [← hhs.summable.tsum_add (summable_geometric_of_lt_one hr0 hr1)]
    exact tsum_congr fun j => by ring
  rw [heq, h1, h2]
  have hpos : 0 < 1 - r := by linarith
  have hid : r / (1 - r) ^ 2 + (1 - r)⁻¹ = 1 / (1 - r) ^ 2 := by field_simp [hpos.ne']; ring
  rw [hid, div_le_iff₀ (sq_pos_of_pos hpos)]
  nlinarith

private lemma tsum_geom_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∑' j : ℕ, r ^ j ≤ 2 := by
  rw [tsum_geometric_of_lt_one hr0 (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
  linarith

private def wLamA (lam u : ℝ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) * Real.exp (-(lam * (j : ℝ))) * (u / (u + (j : ℝ)))

private def wLamB (lam u : ℝ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) * Real.exp (-(lam * (j : ℝ))) * (u / ((j : ℝ) + 2 - u))

private lemma w_lambda_decomp_AB {lam u : ℝ} (hlam : lambda_unit ≤ lam) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    w_lambda lam u = Real.exp (-(lam * u)) * wLamA lam u -
      Real.exp (lam * u - 2 * lam) * wLamB lam u := by
  have hr0 : 0 ≤ Real.exp (-lam) := (Real.exp_pos _).le
  have hr : Real.exp (-lam) ≤ 1 / 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_lambda_unit_le_half
  have hsum_dom := summable_geom_mul_succ hr0 (by linarith)
  have hsumA : Summable (fun j : ℕ => ((j : ℝ) + 1) * Real.exp (-(lam * (j : ℝ))) * (u / (u + (j : ℝ)))) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hsum_dom
    have hpow : Real.exp (-(lam * (j : ℝ))) = (Real.exp (-lam)) ^ j := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  have hsumB : Summable (fun j : ℕ => ((j : ℝ) + 1) * Real.exp (-(lam * (j : ℝ))) * (u / ((j : ℝ) + 2 - u))) := by
    refine Summable.of_nonneg_of_le (fun j => by
      have hden : 0 < (j : ℝ) + 2 - u := by linarith [Nat.cast_nonneg (α := ℝ) j]
      positivity) (fun j => ?_) hsum_dom
    have hpow : Real.exp (-(lam * (j : ℝ))) = (Real.exp (-lam)) ^ j := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    have hden : 0 < (j : ℝ) + 2 - u := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  have hsumB_scaled := hsumB.mul_left (Real.exp (-(2 * lam * (1 - u))))
  have htsum_eq : u * ∑' j : ℕ, w_lambda_term lam u j =
      wLamA lam u - Real.exp (-(2 * lam * (1 - u))) * wLamB lam u := by
    unfold wLamA wLamB
    rw [← tsum_mul_left, ← tsum_mul_left, ← hsumA.tsum_sub hsumB_scaled]
    refine tsum_congr fun j => ?_
    unfold w_lambda_term; ring
  unfold w_lambda
  rw [show u * Real.exp (-(lam * u)) * ∑' j : ℕ, w_lambda_term lam u j =
      Real.exp (-(lam * u)) * (u * ∑' j : ℕ, w_lambda_term lam u j) by ring, htsum_eq, mul_sub,
    ← mul_assoc, ← Real.exp_add]
  congr 2; congr 1; ring

private lemma wLamA_bounds_and_mono {lam : ℝ} (hlam : lambda_unit ≤ lam) :
    (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ wLamA lam u ∧ wLamA lam u ≤ 4) ∧
    (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 → wLamA lam u ≤ wLamA lam v) := by
  have hr0 : 0 ≤ Real.exp (-lam) := (Real.exp_pos _).le
  have hr : Real.exp (-lam) ≤ 1 / 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_lambda_unit_le_half
  have hsum_dom := summable_geom_mul_succ hr0 (by linarith)
  have hsum : ∀ u : ℝ, 0 < u → u ≤ 1 →
      Summable (fun j : ℕ => ((j : ℝ) + 1) * Real.exp (-(lam * (j : ℝ))) * (u / (u + (j : ℝ)))) := by
    intro u hu0 hu1
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hsum_dom
    have hpow : Real.exp (-(lam * (j : ℝ))) = (Real.exp (-lam)) ^ j := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  refine ⟨fun u hu => ⟨tsum_nonneg fun j => by have := hu.1; positivity, ?_⟩, fun u v hu0 huv hv1 => ?_⟩
  · refine (Summable.tsum_le_tsum (fun j => ?_) (hsum u hu.1 hu.2) hsum_dom).trans
      (tsum_geom_mul_succ_le_four hr0 hr)
    have hpow : Real.exp (-(lam * (j : ℝ))) = (Real.exp (-lam)) ^ j := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by have := hu.1; positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  · refine Summable.tsum_le_tsum (fun j => ?_) (hsum u hu0 (huv.trans hv1)) (hsum v (lt_of_lt_of_le hu0 huv) hv1)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by have := lt_of_lt_of_le hu0 huv; positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

private lemma wLamB_bounds_and_mono {lam : ℝ} (hlam : lambda_unit ≤ lam) :
    (∀ u ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ wLamB lam u ∧ wLamB lam u ≤ 2) ∧
    (∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 → wLamB lam u ≤ wLamB lam v) := by
  have hr0 : 0 ≤ Real.exp (-lam) := (Real.exp_pos _).le
  have hr : Real.exp (-lam) ≤ 1 / 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_lambda_unit_le_half
  have hsum_g := summable_geometric_of_lt_one hr0 (by linarith)
  have hterm_le : ∀ (u : ℝ) (j : ℕ), 0 < u → u ≤ 1 →
      ((j : ℝ) + 1) * Real.exp (-(lam * (j : ℝ))) * (u / ((j : ℝ) + 2 - u)) ≤ (Real.exp (-lam)) ^ j := by
    intro u j hu0 hu1
    have hpow : Real.exp (-(lam * (j : ℝ))) = (Real.exp (-lam)) ^ j := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    have hden : 0 < (j : ℝ) + 2 - u := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h1 : ((j : ℝ) + 1) * (u / ((j : ℝ) + 2 - u)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hden]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    calc ((j : ℝ) + 1) * (Real.exp (-lam)) ^ j * (u / ((j : ℝ) + 2 - u))
        = (Real.exp (-lam)) ^ j * (((j : ℝ) + 1) * (u / ((j : ℝ) + 2 - u))) := by ring
      _ ≤ (Real.exp (-lam)) ^ j * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.exp (-lam)) ^ j := mul_one _
  have hsum : ∀ u : ℝ, 0 < u → u ≤ 1 →
      Summable (fun j : ℕ => ((j : ℝ) + 1) * Real.exp (-(lam * (j : ℝ))) * (u / ((j : ℝ) + 2 - u))) := by
    intro u hu0 hu1
    exact Summable.of_nonneg_of_le (fun j => by
      have hden : 0 < (j : ℝ) + 2 - u := by linarith [Nat.cast_nonneg (α := ℝ) j]
      positivity) (fun j => hterm_le u j hu0 hu1) hsum_g
  refine ⟨fun u hu => ⟨tsum_nonneg fun j => by
      have hden : 0 < (j : ℝ) + 2 - u := by linarith [hu.2, Nat.cast_nonneg (α := ℝ) j]
      have := hu.1; positivity, ?_⟩, fun u v hu0 huv hv1 => ?_⟩
  · exact (Summable.tsum_le_tsum (fun j => hterm_le u j hu.1 hu.2) (hsum u hu.1 hu.2) hsum_g).trans
      (tsum_geom_le_two hr0 hr)
  · refine Summable.tsum_le_tsum (fun j => ?_) (hsum u hu0 (huv.trans hv1)) (hsum v (lt_of_lt_of_le hu0 huv) hv1)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdu : 0 < (j : ℝ) + 2 - u := by linarith [huv.trans hv1, Nat.cast_nonneg (α := ℝ) j]
    have hdv : 0 < (j : ℝ) + 2 - v := by linarith [hv1, Nat.cast_nonneg (α := ℝ) j]
    rw [div_le_div_iff₀ hdu hdv]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

private lemma sum_abs_diff_prod_le {N : ℕ} {f g : ℕ → ℝ} {Mf Mg : ℝ}
    (hf_nn : ∀ i ≤ N, 0 ≤ f i) (hf_ub : ∀ i ≤ N, f i ≤ Mf)
    (hg_nn : ∀ i ≤ N, 0 ≤ g i) (hg_ub : ∀ i ≤ N, g i ≤ Mg)
    (hf_mon : (∀ i < N, f i ≤ f (i + 1)) ∨ (∀ i < N, f (i + 1) ≤ f i))
    (hg_mon : ∀ i < N, g i ≤ g (i + 1)) :
    ∑ i ∈ Finset.range N, |f (i + 1) * g (i + 1) - f i * g i| ≤ 2 * Mf * Mg := by
  have hstep : ∀ i ∈ Finset.range N,
      |f (i + 1) * g (i + 1) - f i * g i| ≤
        Mg * |f (i + 1) - f i| + Mf * |g (i + 1) - g i| := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hid : f (i + 1) * g (i + 1) - f i * g i =
        g (i + 1) * (f (i + 1) - f i) + f i * (g (i + 1) - g i) := by ring
    rw [hid]
    calc |g (i + 1) * (f (i + 1) - f i) + f i * (g (i + 1) - g i)|
        ≤ |g (i + 1) * (f (i + 1) - f i)| + |f i * (g (i + 1) - g i)| := abs_add_le _ _
      _ = g (i + 1) * |f (i + 1) - f i| + f i * |g (i + 1) - g i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hg_nn _ (by omega)), abs_of_nonneg (hf_nn _ (by omega))]
      _ ≤ Mg * |f (i + 1) - f i| + Mf * |g (i + 1) - g i| :=
          add_le_add (mul_le_mul_of_nonneg_right (hg_ub _ (by omega)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hf_ub _ (by omega)) (abs_nonneg _))
  have hsum_f : ∑ i ∈ Finset.range N, |f (i + 1) - f i| ≤ Mf := by
    rcases hf_mon with hinc | hdec
    · calc ∑ i ∈ Finset.range N, |f (i + 1) - f i|
          = ∑ i ∈ Finset.range N, (f (i + 1) - f i) :=
            Finset.sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (hinc i (Finset.mem_range.mp hi)))
        _ = f N - f 0 := Finset.sum_range_sub f N
        _ ≤ Mf := by linarith [hf_ub N le_rfl, hf_nn 0 (Nat.zero_le N)]
    · calc ∑ i ∈ Finset.range N, |f (i + 1) - f i|
          = ∑ i ∈ Finset.range N, (f i - f (i + 1)) :=
            Finset.sum_congr rfl fun i hi => by
              rw [abs_of_nonpos (sub_nonpos.mpr (hdec i (Finset.mem_range.mp hi)))]; ring
        _ = f 0 - f N := Finset.sum_range_sub' f N
        _ ≤ Mf := by linarith [hf_ub 0 (Nat.zero_le N), hf_nn N le_rfl]
  have hsum_g : ∑ i ∈ Finset.range N, |g (i + 1) - g i| ≤ Mg := by
    calc ∑ i ∈ Finset.range N, |g (i + 1) - g i|
        = ∑ i ∈ Finset.range N, (g (i + 1) - g i) :=
          Finset.sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (hg_mon i (Finset.mem_range.mp hi)))
      _ = g N - g 0 := Finset.sum_range_sub g N
      _ ≤ Mg := by linarith [hg_ub N le_rfl, hg_nn 0 (Nat.zero_le N)]
  have hMf : 0 ≤ Mf := (hf_nn 0 (Nat.zero_le N)).trans (hf_ub 0 (Nat.zero_le N))
  have hMg : 0 ≤ Mg := (hg_nn 0 (Nat.zero_le N)).trans (hg_ub 0 (Nat.zero_le N))
  calc ∑ i ∈ Finset.range N, |f (i + 1) * g (i + 1) - f i * g i|
      ≤ ∑ i ∈ Finset.range N, (Mg * |f (i + 1) - f i| + Mf * |g (i + 1) - g i|) := Finset.sum_le_sum hstep
    _ = Mg * (∑ i ∈ Finset.range N, |f (i + 1) - f i|) + Mf * (∑ i ∈ Finset.range N, |g (i + 1) - g i|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ Mg * Mf + Mf * Mg := add_le_add (mul_le_mul_of_nonneg_left hsum_f hMg) (mul_le_mul_of_nonneg_left hsum_g hMf)
    _ = 2 * Mf * Mg := by ring

/-- **Uniform Bounded Total Variation of `w_λ(u)²` (`w_lambda_sq_total_variation_le`):**
For EVERY `λ ≥ lambda_unit = 2 log φ` and EVERY monotone sequence `u : ℕ → ℝ` in `(0, 1]`:
`∑_{i < N} |w_λ(u_{i+1})² - w_λ(u_i)²| ≤ 24`. -/
theorem w_lambda_sq_total_variation_le {lam : ℝ} (hlam : lambda_unit ≤ lam) {N : ℕ} {u : ℕ → ℝ}
    (hu0 : ∀ i ≤ N, 0 < u i) (hu1 : ∀ i ≤ N, u i ≤ 1) (humono : ∀ i < N, u i ≤ u (i + 1)) :
    ∑ i ∈ Finset.range N, |w_lambda lam (u (i + 1)) ^ 2 - w_lambda lam (u i) ^ 2| ≤ 24 := by
  have hlam0 : 0 < lam := lt_of_lt_of_le lambda_unit_pos hlam
  obtain ⟨hA_bd, hA_mon⟩ := wLamA_bounds_and_mono hlam
  obtain ⟨hB_bd, hB_mon⟩ := wLamB_bounds_and_mono hlam
  let f₁ : ℕ → ℝ := fun i => Real.exp (-(lam * u i))
  let g₁ : ℕ → ℝ := fun i => wLamA lam (u i)
  let f₂ : ℕ → ℝ := fun i => Real.exp (lam * u i - 2 * lam)
  let g₂ : ℕ → ℝ := fun i => wLamB lam (u i)
  have htv1 : ∑ i ∈ Finset.range N, |f₁ (i + 1) * g₁ (i + 1) - f₁ i * g₁ i| ≤ 2 * 1 * 4 :=
    sum_abs_diff_prod_le (fun _ _ => (Real.exp_pos _).le)
      (fun i hi => Real.exp_le_one_iff.mpr (by nlinarith [hu0 i hi]))
      (fun i hi => (hA_bd (u i) ⟨hu0 i hi, hu1 i hi⟩).1)
      (fun i hi => (hA_bd (u i) ⟨hu0 i hi, hu1 i hi⟩).2)
      (Or.inr fun i hi => Real.exp_le_exp.mpr (by nlinarith [humono i hi]))
      (fun i hi => hA_mon (u i) (u (i + 1)) (hu0 i (by omega)) (humono i hi) (hu1 (i + 1) (by omega)))
  have htv2 : ∑ i ∈ Finset.range N, |f₂ (i + 1) * g₂ (i + 1) - f₂ i * g₂ i| ≤ 2 * 1 * 2 :=
    sum_abs_diff_prod_le (fun _ _ => (Real.exp_pos _).le)
      (fun i hi => Real.exp_le_one_iff.mpr (by nlinarith [hu1 i hi]))
      (fun i hi => (hB_bd (u i) ⟨hu0 i hi, hu1 i hi⟩).1)
      (fun i hi => (hB_bd (u i) ⟨hu0 i hi, hu1 i hi⟩).2)
      (Or.inl fun i hi => Real.exp_le_exp.mpr (by nlinarith [humono i hi]))
      (fun i hi => hB_mon (u i) (u (i + 1)) (hu0 i (by omega)) (humono i hi) (hu1 (i + 1) (by omega)))
  have hstep : ∀ i ∈ Finset.range N,
      |w_lambda lam (u (i + 1)) ^ 2 - w_lambda lam (u i) ^ 2| ≤
        2 * (|f₁ (i + 1) * g₁ (i + 1) - f₁ i * g₁ i| + |f₂ (i + 1) * g₂ (i + 1) - f₂ i * g₂ i|) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hw_nn1 : 0 ≤ w_lambda lam (u (i + 1)) := w_lambda_nonneg hlam0 (hu0 (i + 1) (by omega)) (hu1 (i + 1) (by omega))
    have hw_le1 : w_lambda lam (u (i + 1)) ≤ 1 := w_lambda_le_one_of_ge_lambda_unit hlam (hu0 (i + 1) (by omega)) (hu1 (i + 1) (by omega))
    have hw_nn0 : 0 ≤ w_lambda lam (u i) := w_lambda_nonneg hlam0 (hu0 i (by omega)) (hu1 i (by omega))
    have hw_le0 : w_lambda lam (u i) ≤ 1 := w_lambda_le_one_of_ge_lambda_unit hlam (hu0 i (by omega)) (hu1 i (by omega))
    have hsq : |w_lambda lam (u (i + 1)) ^ 2 - w_lambda lam (u i) ^ 2| ≤
        2 * |w_lambda lam (u (i + 1)) - w_lambda lam (u i)| := by
      rw [show w_lambda lam (u (i + 1)) ^ 2 - w_lambda lam (u i) ^ 2 =
          (w_lambda lam (u (i + 1)) + w_lambda lam (u i)) * (w_lambda lam (u (i + 1)) - w_lambda lam (u i)) by ring,
        abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hdiff : |w_lambda lam (u (i + 1)) - w_lambda lam (u i)| ≤
        |f₁ (i + 1) * g₁ (i + 1) - f₁ i * g₁ i| + |f₂ (i + 1) * g₂ (i + 1) - f₂ i * g₂ i| := by
      rw [w_lambda_decomp_AB hlam (hu0 (i + 1) (by omega)) (hu1 (i + 1) (by omega)),
        w_lambda_decomp_AB hlam (hu0 i (by omega)) (hu1 i (by omega))]
      have hid : f₁ (i + 1) * g₁ (i + 1) - f₂ (i + 1) * g₂ (i + 1) - (f₁ i * g₁ i - f₂ i * g₂ i) =
          (f₁ (i + 1) * g₁ (i + 1) - f₁ i * g₁ i) + (-(f₂ (i + 1) * g₂ (i + 1) - f₂ i * g₂ i)) := by ring
      change |f₁ (i + 1) * g₁ (i + 1) - f₂ (i + 1) * g₂ (i + 1) - (f₁ i * g₁ i - f₂ i * g₂ i)| ≤ _
      rw [hid]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  calc ∑ i ∈ Finset.range N, |w_lambda lam (u (i + 1)) ^ 2 - w_lambda lam (u i) ^ 2|
      ≤ ∑ i ∈ Finset.range N, (2 * (|f₁ (i + 1) * g₁ (i + 1) - f₁ i * g₁ i| +
          |f₂ (i + 1) * g₂ (i + 1) - f₂ i * g₂ i|)) := Finset.sum_le_sum hstep
    _ = 2 * ((∑ i ∈ Finset.range N, |f₁ (i + 1) * g₁ (i + 1) - f₁ i * g₁ i|) +
          ∑ i ∈ Finset.range N, |f₂ (i + 1) * g₂ (i + 1) - f₂ i * g₂ i|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (8 + 4) := by linarith
    _ = 24 := by norm_num

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: exact `pairPrimeCoeff` norm-squared identity at `p = 2, Δ = 0` and
bounded total variation of `w_lambda lambda_unit ^ 2` on a 3-point grid. -/
example :
    ‖pairPrimeCoeff 10 0 0 2‖ ^ 2 = ‖ccPrimeCoeff 10 0 2‖ ^ 2 ∧
    ∑ i ∈ Finset.range 2,
      |w_lambda lambda_unit (((i + 1 : ℕ) + 1 : ℝ) / 4) ^ 2 -
        w_lambda lambda_unit (((i : ℕ) + 1 : ℝ) / 4) ^ 2| ≤ 24 := by
  refine ⟨by rw [norm_pairPrimeCoeff_sq (by norm_num)]; norm_num, ?_⟩
  refine w_lambda_sq_total_variation_le le_rfl (N := 2) (u := fun i => ((i : ℝ) + 1) / 4)
    (fun i _ => by positivity)
    (fun i hi => by
      have : (i : ℝ) ≤ 2 := by exact_mod_cast hi
      linarith)
    (fun i _ => by push_cast; linarith)

end ZeroHardGapAH.ShiftedHarper
