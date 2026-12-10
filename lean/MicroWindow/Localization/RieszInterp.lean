/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# companion Localization — Riesz Trigonometric Interpolation Formula (`RieszInterp`)

100% pure-Mathlib finite-algebraic proof of the Riesz interpolation formula supporting
`BernsteinDeriv.lean` (`this-series`, Wave 2A-1):
1. `rieszNode d k = (2k + 1) π / (2d)`.
2. `riesz_interp_exp`: for `1 ≤ d` and `-d ≤ m ≤ d`:
   `(1 / (4d)) * ∑_{k=0}^{2d-1} ((-1)^k / sin²(α_k / 2)) * e^{i m α_k} = i m`.
3. `riesz_weight_sum`: `(1 / (4d)) * ∑_{k=0}^{2d-1} (1 / sin²(α_k / 2)) = d` (`m = d` corollary).
-/

set_option autoImplicit false

open scoped BigOperators
open Complex Real Finset

namespace MicroWindow.Localization

noncomputable section

/-- Riesz nodes `α_k = (2k + 1) π / (2d)` for `k = 0, ..., 2d - 1`. -/
def rieszNode (d k : ℕ) : ℝ :=
  ((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ))

private lemma sin_half_rieszNode_ne_zero {d k : ℕ} (hd : 1 ≤ d) (hk : k < 2 * d) :
    Real.sin (rieszNode d k / 2) ≠ 0 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < rieszNode d k / 2 := by
    unfold rieszNode; positivity
  have hlt : rieszNode d k / 2 < Real.pi := by
    unfold rieszNode
    rw [div_div, div_lt_iff₀ (by positivity)]
    have hk_le : ((2 * k + 1 : ℕ) : ℝ) < 4 * (d : ℝ) := by
      have : 2 * k + 1 < 4 * d := by omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'

private lemma cexp_I_mul_sub_one_norm (ϕ : ℝ) :
    ‖Complex.exp (Complex.I * (ϕ : ℂ)) - 1‖ = 2 * |Real.sin (ϕ / 2)| := by
  have hfac : Complex.exp (Complex.I * (ϕ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((ϕ / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((ϕ / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((ϕ / 2 : ℝ) : ℂ))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have : Complex.I * ((ϕ / 2 : ℝ) : ℂ) + -Complex.I * ((ϕ / 2 : ℝ) : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
  have hsin : Complex.exp (Complex.I * ((ϕ / 2 : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((ϕ / 2 : ℝ) : ℂ)) =
      2 * Complex.I * ((Real.sin (ϕ / 2) : ℝ) : ℂ) := by
    have h1 : Complex.exp (Complex.I * ((ϕ / 2 : ℝ) : ℂ)) =
        ((Real.cos (ϕ / 2) : ℝ) : ℂ) + ((Real.sin (ϕ / 2) : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h2 : Complex.exp (-Complex.I * ((ϕ / 2 : ℝ) : ℂ)) =
        ((Real.cos (ϕ / 2) : ℝ) : ℂ) - ((Real.sin (ϕ / 2) : ℝ) : ℂ) * Complex.I := by
      rw [show -Complex.I * ((ϕ / 2 : ℝ) : ℂ) = ((-(ϕ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [h1, h2]; ring
  rw [hfac, hsin, norm_mul,
    show Complex.I * ((ϕ / 2 : ℝ) : ℂ) = ((ϕ / 2 : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma inv_sin_sq_eq_fejer_double_sum {d k : ℕ} (hd : 1 ≤ d) (hk : k < 2 * d) :
    ((1 / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (2 * d), ∑ s ∈ Finset.range (2 * d),
        Complex.exp (Complex.I * (((r : ℤ) - (s : ℤ) : ℤ) : ℂ) * (rieszNode d k : ℂ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set α := rieszNode d k
  set z : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hsin_ne : Real.sin (α / 2) ≠ 0 := sin_half_rieszNode_ne_zero hd hk
  have hz_ne1 : z ≠ 1 := by
    intro h
    have h0 := cexp_I_mul_sub_one_norm α
    rw [show Complex.exp (Complex.I * (α : ℂ)) = z from rfl, h, sub_self, norm_zero] at h0
    have : |Real.sin (α / 2)| = 0 := by linarith
    exact hsin_ne (abs_eq_zero.mp this)
  have hgeom : (∑ r ∈ Finset.range (2 * d), z ^ r) * (z - 1) = z ^ (2 * d) - 1 :=
    geom_sum_mul z (2 * d)
  have hsum_eq : ∑ r ∈ Finset.range (2 * d), z ^ r = (z ^ (2 * d) - 1) / (z - 1) :=
    eq_div_of_mul_eq (sub_ne_zero.mpr hz_ne1) hgeom
  have hz2d : z ^ (2 * d) = -1 := by
    dsimp only [z, α, rieszNode]
    rw [← Complex.exp_nat_mul]
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : ((2 * d : ℕ) : ℂ) * (Complex.I * ((((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ)) =
        (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I) := by
      push_cast; field_simp [hdC]
    rw [harg, show (((2 * k + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I) =
        ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
      Complex.exp_pi_mul_I]
  have hnorm_sq : ‖∑ r ∈ Finset.range (2 * d), z ^ r‖ ^ 2 = 1 / (Real.sin (α / 2)) ^ 2 := by
    rw [hsum_eq, hz2d, norm_div]
    have hnum : ‖(-1 : ℂ) - 1‖ = 2 := by
      rw [show (-1 : ℂ) - 1 = (-2 : ℂ) by ring, norm_neg, Complex.norm_ofNat]
    rw [hnum, cexp_I_mul_sub_one_norm α, div_pow, mul_pow, sq_abs]
    field_simp [hsin_ne]
  have hexp : ((‖∑ r ∈ Finset.range (2 * d), z ^ r‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ Finset.range (2 * d), ∑ s ∈ Finset.range (2 * d),
        Complex.exp (Complex.I * (((r : ℤ) - (s : ℤ) : ℤ) : ℂ) * (α : ℂ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_pow]
    have hzr : z ^ r = Complex.exp (Complex.I * ((r : ℤ) : ℂ) * (α : ℂ)) := by
      dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hzs : starRingEnd ℂ z ^ s = Complex.exp (-Complex.I * ((s : ℤ) : ℂ) * (α : ℂ)) := by
      dsimp only [z]
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hzr, hzs, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← hnorm_sq, hexp]

private lemma sum_riesz_orthog {d : ℕ} (hd : 1 ≤ d) (N : ℤ) :
    ∑ k ∈ Finset.range (2 * d), Complex.exp (Complex.I * (N : ℂ) * (rieszNode d k : ℂ)) =
      if (2 * (d : ℤ)) ∣ N then
        ((2 * d : ℕ) : ℂ) * Complex.exp (Complex.I * (N : ℂ) * (Real.pi : ℂ) / (2 * (d : ℂ)))
      else 0 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ω : ℂ := Complex.exp (Complex.I * (N : ℂ) * (Real.pi : ℂ) / (d : ℂ))
  have hterm : ∀ k : ℕ,
      Complex.exp (Complex.I * (N : ℂ) * (rieszNode d k : ℂ)) =
        Complex.exp (Complex.I * (N : ℂ) * (Real.pi : ℂ) / (2 * (d : ℂ))) * ω ^ k := fun k => by
    dsimp only [ω, rieszNode]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hdC]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hdvd : (2 * (d : ℤ)) ∣ N
  · obtain ⟨q, hq⟩ := hdvd
    simp only [show (2 * (d : ℤ)) ∣ N from ⟨q, hq⟩, ↓reduceIte]
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have harg : Complex.I * (N : ℂ) * (Real.pi : ℂ) / (d : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hq]; push_cast; field_simp [hdC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hω1]; simp [mul_comm]
  · simp only [hdvd, ↓reduceIte]
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      apply hdvd
      refine ⟨q, ?_⟩
      have h1' : (N : ℂ) = ((2 * (d : ℤ) * q : ℤ) : ℂ) := by
        have hmul := congrArg (fun x : ℂ => x * (d : ℂ)) hq
        have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hden : Complex.I * (Real.pi : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hpiC
        have heq : (N : ℂ) * (Complex.I * (Real.pi : ℂ)) =
            ((2 * (d : ℤ) * q : ℤ) : ℂ) * (Complex.I * (Real.pi : ℂ)) := by
          have hsimp : Complex.I * (N : ℂ) * (Real.pi : ℂ) / (d : ℂ) * (d : ℂ) =
              Complex.I * (N : ℂ) * (Real.pi : ℂ) := div_mul_cancel₀ _ hdC
          rw [hsimp] at hmul
          push_cast; linear_combination hmul
        exact mul_right_cancel₀ hden heq
      exact_mod_cast h1'
    have hω2d : ω ^ (2 * d) = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : ((2 * d : ℕ) : ℂ) * (Complex.I * (N : ℂ) * (Real.pi : ℂ) / (d : ℂ)) =
          (N : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hdC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (∑ k ∈ Finset.range (2 * d), ω ^ k) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hω2d, sub_self]
    have hzero : ∑ k ∈ Finset.range (2 * d), ω ^ k = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne1)
    rw [hzero, mul_zero]

/-- **Riesz Trigonometric Interpolation Formula on `e^{i m θ}`:**
For `1 ≤ d` and `-d ≤ m ≤ d`:
`(1 / (4d)) * ∑_{k=0}^{2d-1} ((-1)^k / sin²(α_k / 2)) * e^{i m α_k} = i m`. -/
theorem riesz_interp_exp {d : ℕ} (hd : 1 ≤ d) {m : ℤ} (hml : -(d : ℤ) ≤ m) (hmu : m ≤ (d : ℤ)) :
    (1 / (4 * (d : ℂ))) *
      ∑ k ∈ Finset.range (2 * d),
        ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (rieszNode d k : ℂ))) =
      Complex.I * (m : ℂ) := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsign : ∀ k : ℕ, (((-1 : ℝ) ^ k : ℝ) : ℂ) =
      -Complex.I * Complex.exp (Complex.I * (d : ℂ) * (rieszNode d k : ℂ)) := fun k => by
    unfold rieszNode
    have harg : Complex.I * (d : ℂ) * ((((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * (d : ℝ)) : ℝ) : ℂ) =
        ((k : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) + (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; field_simp [hdC]
    rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    push_cast
    linear_combination ((-1 : ℂ) ^ k) * Complex.I_sq
  have hrew : ∑ k ∈ Finset.range (2 * d),
        ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (rieszNode d k : ℂ))) =
      -Complex.I * ∑ r ∈ Finset.range (2 * d), ∑ s ∈ Finset.range (2 * d),
        ∑ k ∈ Finset.range (2 * d),
          Complex.exp (Complex.I * (((r : ℤ) - (s : ℤ) + (d : ℤ) + m : ℤ) : ℂ) * (rieszNode d k : ℂ)) := by
    have hstep1 : ∀ k ∈ Finset.range (2 * d),
        ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (rieszNode d k : ℂ))) =
        ∑ r ∈ Finset.range (2 * d), ∑ s ∈ Finset.range (2 * d),
          -Complex.I * Complex.exp (Complex.I * (((r : ℤ) - (s : ℤ) + (d : ℤ) + m : ℤ) : ℂ) *
            (rieszNode d k : ℂ)) := fun k hk => by
      have hk_lt : k < 2 * d := Finset.mem_range.mp hk
      rw [show (((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) =
          (((-1 : ℝ) ^ k : ℝ) : ℂ) * ((1 / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) by
            push_cast; ring,
        inv_sin_sq_eq_fejer_double_sum hd hk_lt, hsign k, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hexp : Complex.exp (Complex.I * (d : ℂ) * (rieszNode d k : ℂ)) *
            Complex.exp (Complex.I * (((r : ℤ) - (s : ℤ) : ℤ) : ℂ) * (rieszNode d k : ℂ)) *
            Complex.exp (Complex.I * (m : ℂ) * (rieszNode d k : ℂ)) =
          Complex.exp (Complex.I * (((r : ℤ) - (s : ℤ) + (d : ℤ) + m : ℤ) : ℂ) * (rieszNode d k : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -Complex.I * hexp
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
  rw [hrew]
  have hinner : ∀ r ∈ Finset.range (2 * d), ∀ s ∈ Finset.range (2 * d),
      ∑ k ∈ Finset.range (2 * d),
        Complex.exp (Complex.I * (((r : ℤ) - (s : ℤ) + (d : ℤ) + m : ℤ) : ℂ) * (rieszNode d k : ℂ)) =
      (if (s : ℤ) = (r : ℤ) + (d : ℤ) + m then ((2 * d : ℕ) : ℂ) else 0) +
      (if (r : ℤ) = (s : ℤ) + (d : ℤ) - m then -((2 * d : ℕ) : ℂ) else 0) := fun r hr s hs => by
    have hr_lt : r < 2 * d := Finset.mem_range.mp hr
    have hs_lt : s < 2 * d := Finset.mem_range.mp hs
    rw [sum_riesz_orthog hd]
    set N : ℤ := (r : ℤ) - (s : ℤ) + (d : ℤ) + m
    have hN_lo : -(2 * (d : ℤ)) < N := by omega
    have hN_hi : N < 4 * (d : ℤ) := by omega
    by_cases hN0 : N = 0
    · have hs_eq : (s : ℤ) = (r : ℤ) + (d : ℤ) + m := by omega
      have hr_ne : (r : ℤ) ≠ (s : ℤ) + (d : ℤ) - m := by omega
      have hne' : ¬((r : ℤ) = (r : ℤ) + (d : ℤ) + m + (d : ℤ) - m) := by omega
      simp only [hN0, dvd_zero, ↓reduceIte, Int.cast_zero, mul_zero, zero_mul, zero_div,
        Complex.exp_zero, mul_one, hs_eq, hne', add_zero]
    · by_cases hN2d : N = 2 * (d : ℤ)
      · have hs_ne : (s : ℤ) ≠ (r : ℤ) + (d : ℤ) + m := by omega
        have hr_eq : (r : ℤ) = (s : ℤ) + (d : ℤ) - m := by omega
        have hdvd : (2 * (d : ℤ)) ∣ N := ⟨1, by omega⟩
        have harg : Complex.I * (N : ℂ) * (Real.pi : ℂ) / (2 * (d : ℂ)) = (Real.pi : ℂ) * Complex.I := by
          rw [hN2d]; push_cast; field_simp [hdC]
        rw [ite_eq_left_iff.mpr fun h => absurd hdvd h,
          ite_eq_right_iff.mpr fun h => absurd h hs_ne,
          ite_eq_left_iff.mpr fun h => absurd hr_eq h, zero_add, harg, Complex.exp_pi_mul_I]
        ring
      · have hndvd : ¬((2 * (d : ℤ)) ∣ N) := by
          rintro ⟨q, hq⟩
          have hq_lo : -1 < q := by nlinarith
          have hq_hi : q < 2 := by nlinarith
          have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have hs_ne : (s : ℤ) ≠ (r : ℤ) + (d : ℤ) + m := by omega
        have hr_ne : (r : ℤ) ≠ (s : ℤ) + (d : ℤ) - m := by omega
        simp [hndvd, hs_ne, hr_ne]
  have hdouble :
      ∑ r ∈ Finset.range (2 * d), ∑ s ∈ Finset.range (2 * d),
        ∑ k ∈ Finset.range (2 * d),
          Complex.exp (Complex.I * (((r : ℤ) - (s : ℤ) + (d : ℤ) + m : ℤ) : ℂ) * (rieszNode d k : ℂ)) =
      -4 * (d : ℂ) * (m : ℂ) := by
    rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => hinner r hr s hs]
    simp_rw [Finset.sum_add_distrib]
    have hcount1 : ∑ r ∈ Finset.range (2 * d), ∑ s ∈ Finset.range (2 * d),
          (if (s : ℤ) = (r : ℤ) + (d : ℤ) + m then ((2 * d : ℕ) : ℂ) else 0) =
        ((2 * d : ℕ) : ℂ) * ((d : ℂ) - (m : ℂ)) := by
      have hdm : 0 ≤ (d : ℤ) - m := by omega
      have hrow : ∀ r ∈ Finset.range (2 * d),
          ∑ s ∈ Finset.range (2 * d),
            (if (s : ℤ) = (r : ℤ) + (d : ℤ) + m then ((2 * d : ℕ) : ℂ) else 0) =
          if r < ((d : ℤ) - m).toNat then ((2 * d : ℕ) : ℂ) else 0 := fun r hr => by
        by_cases hlt : r < ((d : ℤ) - m).toNat
        · simp only [hlt, ↓reduceIte]
          set s₀ : ℕ := (r + ((d : ℤ) + m).toNat)
          have hs₀_lt : s₀ < 2 * d := by omega
          rw [Finset.sum_eq_single s₀]
          · have : (s₀ : ℤ) = (r : ℤ) + (d : ℤ) + m := by omega
            simp [this]
          · intro s _ hsne
            have : (s : ℤ) ≠ (r : ℤ) + (d : ℤ) + m := by omega
            simp [this]
          · intro h; exact absurd (Finset.mem_range.mpr hs₀_lt) h
        · simp only [hlt, ↓reduceIte]
          refine Finset.sum_eq_zero fun s hs => ?_
          have hs_lt : s < 2 * d := Finset.mem_range.mp hs
          have : (s : ℤ) ≠ (r : ℤ) + (d : ℤ) + m := by omega
          simp [this]
      rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.range (2 * d)).filter (fun r => r < ((d : ℤ) - m).toNat) =
          Finset.range ((d : ℤ) - m).toNat := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
      have hcast : ((((d : ℤ) - m).toNat : ℕ) : ℂ) = (d : ℂ) - (m : ℂ) := by
        have : ((((d : ℤ) - m).toNat : ℕ) : ℤ) = (d : ℤ) - m := Int.toNat_of_nonneg hdm
        exact_mod_cast this
      rw [hcast, mul_comm]
    have hcount2 : ∑ r ∈ Finset.range (2 * d), ∑ s ∈ Finset.range (2 * d),
          (if (r : ℤ) = (s : ℤ) + (d : ℤ) - m then -((2 * d : ℕ) : ℂ) else 0) =
        -((2 * d : ℕ) : ℂ) * ((d : ℂ) + (m : ℂ)) := by
      rw [Finset.sum_comm]
      have hdm : 0 ≤ (d : ℤ) + m := by omega
      have hrow : ∀ s ∈ Finset.range (2 * d),
          ∑ r ∈ Finset.range (2 * d),
            (if (r : ℤ) = (s : ℤ) + (d : ℤ) - m then -((2 * d : ℕ) : ℂ) else 0) =
          if s < ((d : ℤ) + m).toNat then -((2 * d : ℕ) : ℂ) else 0 := fun s hs => by
        by_cases hlt : s < ((d : ℤ) + m).toNat
        · simp only [hlt, ↓reduceIte]
          set r₀ : ℕ := (s + ((d : ℤ) - m).toNat)
          have hr₀_lt : r₀ < 2 * d := by omega
          rw [Finset.sum_eq_single r₀]
          · have : (r₀ : ℤ) = (s : ℤ) + (d : ℤ) - m := by omega
            simp [this]
          · intro r _ hrne
            have : (r : ℤ) ≠ (s : ℤ) + (d : ℤ) - m := by omega
            simp [this]
          · intro h; exact absurd (Finset.mem_range.mpr hr₀_lt) h
        · simp only [hlt, ↓reduceIte]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_lt : r < 2 * d := Finset.mem_range.mp hr
          have : (r : ℤ) ≠ (s : ℤ) + (d : ℤ) - m := by omega
          simp [this]
      rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.range (2 * d)).filter (fun s => s < ((d : ℤ) + m).toNat) =
          Finset.range ((d : ℤ) + m).toNat := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
      have hcast : ((((d : ℤ) + m).toNat : ℕ) : ℂ) = (d : ℂ) + (m : ℂ) := by
        have : ((((d : ℤ) + m).toNat : ℕ) : ℤ) = (d : ℤ) + m := Int.toNat_of_nonneg hdm
        exact_mod_cast this
      rw [hcast]; ring
    rw [hcount1, hcount2]; push_cast; ring
  rw [hdouble]
  field_simp [hdC]

/-- **Riesz Weight Sum Identity:**
`(1 / (4d)) * ∑_{k=0}^{2d-1} (1 / sin²(α_k / 2)) = d` (instant corollary of `riesz_interp_exp` at `m = d`!). -/
theorem riesz_weight_sum {d : ℕ} (hd : 1 ≤ d) :
    (1 / (4 * (d : ℝ))) *
      ∑ k ∈ Finset.range (2 * d), (1 / (Real.sin (rieszNode d k / 2)) ^ 2) = (d : ℝ) := by
  have h := riesz_interp_exp hd (m := (d : ℤ)) (by omega) le_rfl
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k : ℕ,
      ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((d : ℤ) : ℂ) * (rieszNode d k : ℂ))) =
      Complex.I * ((1 / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) := fun k => by
    have harg : Complex.I * ((d : ℤ) : ℂ) * (rieszNode d k : ℂ) =
        ((k : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) + (Real.pi / 2 : ℂ) * Complex.I := by
      unfold rieszNode; push_cast; field_simp [hdC]
    rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    have hpow : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by rw [← mul_pow]; norm_num
    set s : ℂ := ((Real.sin (rieszNode d k / 2) : ℝ) : ℂ)
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
    change (((-1 : ℂ) ^ k) / s ^ 2) * (((-1 : ℂ) ^ k) * Complex.I) = Complex.I * (1 / s ^ 2)
    linear_combination (Complex.I / s ^ 2) * hpow
  simp_rw [hterm, ← Finset.mul_sum] at h
  have hcancel : Complex.I * (((1 / (4 * (d : ℝ))) *
      ∑ k ∈ Finset.range (2 * d), (1 / (Real.sin (rieszNode d k / 2)) ^ 2) : ℝ) : ℂ) =
      Complex.I * ((d : ℝ) : ℂ) := by
    push_cast at h ⊢
    linear_combination h
  exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hcancel)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Riesz weight sum at `d = 2` equals `2`. -/
example :
    (1 / (4 * (2 : ℝ))) *
      ∑ k ∈ Finset.range (2 * 2), (1 / (Real.sin (rieszNode 2 k / 2)) ^ 2) = 2 :=
  riesz_weight_sum (d := 2) (by norm_num)

end MicroWindow.Localization
