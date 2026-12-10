/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Localization.Main
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# companion Large-Λ — Prime-Block (`p` & `p²`) Rational Dirichlet-Polynomial Bridge (`BlockRatPoly`)

100% pure-Mathlib (`Bucket B = 0`) bridge extending `F141Localization` from linear prime sums
`primeRealSum S v` to combined prime + prime-square sums `primeBlockSum S v w` (`p^{-it}` and
`p^{-2it}` together):
1. `primeBlockShiftCoeff`, `primeBlockSum_sub_eq_ratPoly`, `steinhausPrimeBlockSum_sub_eq_ratPoly`,
   `prod_Q_mul_blockBumps_eq_ratPoly`: exact `(B², B²)` rational Dirichlet-polynomial bridge
   (feeding `BlockSteinhaus` and `BlockBumpAndShift`).
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate Classical
open Complex Real Finset MeasureTheory Set Polynomial
open MicroWindow.RationalMVT
open MicroWindow.Localization

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 1. Rational Dirichlet-Polynomial Bridge for `primeBlockSum S v w` -/

/-- Reduced-rational coefficients of `primeBlockSum S v w t - u` of size `(B^2, B^2)`. -/
def primeBlockShiftCoeff (S : Finset ℕ) (v w : ℕ → ℂ) (u : ℝ) (r : ℕ × ℕ) : ℂ :=
  (if r = (1, 1) then (-(u : ℂ)) else 0) +
  (if r.2 = 1 ∧ r.1 ∈ S then (1 / 2 : ℂ) * v r.1 else 0) +
  (if r.1 = 1 ∧ r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (v r.2) else 0) +
  (if r.2 = 1 ∧ ∃ p ∈ S, r.1 = p ^ 2 then (1 / 2 : ℂ) * w r.1.sqrt else 0) +
  (if r.1 = 1 ∧ ∃ p ∈ S, r.2 = p ^ 2 then (1 / 2 : ℂ) * starRingEnd ℂ (w r.2.sqrt) else 0)

private lemma cpow_inv_eq_conj' {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ((ratVal (1, n) : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      starRingEnd ℂ ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n : (0 : ℝ) < (1 : ℝ) / (n : ℝ) := div_pos one_pos hnR
  unfold ratVal; simp only [Nat.cast_one]
  rw [ratVal_cpow_neg_mul_I_eq_exp h1n t,
    show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
    ratVal_cpow_neg_mul_I_eq_exp hnR t, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, neg_neg,
    Real.log_div one_ne_zero hnR.ne', Real.log_one, zero_sub]
  congr 1; push_cast; ring

private lemma steinhausRat_prime_pow' (M : ℕ) {p : ℕ} (hp : p ∈ primesUpTo M) (k : ℕ)
    (ω : SteinhausSpace M) :
    steinhausRat M (p ^ k, 1) ω = fourier (k : ℤ) (ω ⟨p, hp⟩) ∧
    steinhausRat M (1, p ^ k) ω = starRingEnd ℂ (fourier (k : ℤ) (ω ⟨p, hp⟩)) := by
  have hp_pr : Nat.Prime p := (mem_primesUpTo.mp hp).2
  constructor
  · unfold steinhausRat
    rw [Finset.prod_eq_single ⟨p, hp⟩]
    · simp [ratPrimeExp, hp_pr.factorization_pow]
    · intro q _ hq
      have hne : q.1 ≠ p := fun h => hq (Subtype.ext h)
      simp [ratPrimeExp, hp_pr.factorization_pow, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · unfold steinhausRat
    rw [Finset.prod_eq_single ⟨p, hp⟩, ← fourier_neg]
    · simp [ratPrimeExp, hp_pr.factorization_pow]
    · intro q _ hq
      have hne : q.1 ≠ p := fun h => hq (Subtype.ext h)
      simp [ratPrimeExp, hp_pr.factorization_pow, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact deterministic bridge: `primeBlockSum S v w t - u = ratPoly (B^2) (B^2) ... t`. -/
theorem primeBlockSum_sub_eq_ratPoly {B : ℕ} (hB : 1 ≤ B) {S : Finset ℕ}
    (hS : S ⊆ primesUpTo B) (v w : ℕ → ℂ) (u t : ℝ) :
    ((primeBlockSum S v w t - u : ℝ) : ℂ) =
      ratPoly (B ^ 2) (B ^ 2) (primeBlockShiftCoeff S v w u) t := by
  have hB2 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B hB
  unfold primeBlockSum ratPoly primeBlockShiftCoeff
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2), (if r = (1, 1) then (-(u : ℂ)) else 0) *
      ((ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I))) = -(u : ℂ) := by
    rw [Finset.sum_eq_single (1, 1)]
    · simp [ratVal]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (one_one_mem_ratSet hB2 hB2) h
  have h2 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2), (if r.2 = 1 ∧ r.1 ∈ S then (1 / 2 : ℂ) * v r.1 else 0) *
      ((ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      ∑ p ∈ S, (1 / 2 : ℂ) * (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))) := by
    simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2.2
    · intro r₁ hr₁ r₂ hr₂ heq
      exact Prod.ext heq (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1])
    · intro p hp
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS hp)
      have hpB2 : p ≤ B ^ 2 := hpB.trans (by nlinarith)
      exact ⟨(p, 1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨hp_pr.one_lt.le, hpB2⟩, ⟨le_rfl, hB2⟩, Nat.coprime_one_right p⟩, rfl, hp⟩, rfl⟩
    · intro r hr
      have hr2 : r.2 = 1 := (Finset.mem_filter.mp hr).2.1
      have hval : ratVal r = (r.1 : ℝ) := by unfold ratVal; rw [hr2]; simp
      rw [hval]; push_cast; ring
  have h3 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2), (if r.1 = 1 ∧ r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (v r.2) else 0) *
      ((ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      ∑ p ∈ S, (1 / 2 : ℂ) * starRingEnd ℂ (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))) := by
    simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => r.2) ?_ ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2.2
    · intro r₁ hr₁ r₂ hr₂ heq
      exact Prod.ext (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1]) heq
    · intro p hp
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS hp)
      have hpB2 : p ≤ B ^ 2 := hpB.trans (by nlinarith)
      exact ⟨(1, p), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨le_rfl, hB2⟩, ⟨hp_pr.one_lt.le, hpB2⟩, Nat.coprime_one_left p⟩, rfl, hp⟩, rfl⟩
    · intro r hr
      have hr1 : r.1 = 1 := (Finset.mem_filter.mp hr).2.1
      have hr2pos : 0 < r.2 := (mem_primesUpTo.mp (hS (Finset.mem_filter.mp hr).2.2)).2.pos
      have hpair : r = (1, r.2) := Prod.ext hr1 rfl
      conv_lhs => rw [hpair]
      rw [cpow_inv_eq_conj' hr2pos t, map_mul]; ring
  have h4 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2),
      (if r.2 = 1 ∧ ∃ p ∈ S, r.1 = p ^ 2 then (1 / 2 : ℂ) * w r.1.sqrt else 0) *
      ((ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      ∑ p ∈ S, (1 / 2 : ℂ) * (w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I))) := by
    simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => r.1.sqrt) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨p, hpS, hreq⟩ := (Finset.mem_filter.mp hr).2.2
      rwa [hreq, sq, Nat.sqrt_eq]
    · intro r₁ hr₁ r₂ hr₂ heq
      obtain ⟨p₁, _, hreq₁⟩ := (Finset.mem_filter.mp hr₁).2.2
      obtain ⟨p₂, _, hreq₂⟩ := (Finset.mem_filter.mp hr₂).2.2
      rw [hreq₁, sq, Nat.sqrt_eq, hreq₂, sq, Nat.sqrt_eq] at heq
      exact Prod.ext (by rw [hreq₁, hreq₂, heq])
        (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1])
    · intro p hp
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS hp)
      exact ⟨(p ^ 2, 1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨Nat.one_le_pow 2 p hp_pr.one_lt.le, Nat.pow_le_pow_left hpB 2⟩,
         ⟨le_rfl, hB2⟩, Nat.coprime_one_right _⟩, rfl, p, hp, rfl⟩, by rw [sq, Nat.sqrt_eq]⟩
    · intro r hr
      have hr2 : r.2 = 1 := (Finset.mem_filter.mp hr).2.1
      obtain ⟨p, _, hreq⟩ := (Finset.mem_filter.mp hr).2.2
      have hsq : r.1.sqrt = p := by rw [hreq, sq, Nat.sqrt_eq]
      have hval : ratVal r = ((p ^ 2 : ℕ) : ℝ) := by unfold ratVal; rw [hr2, hreq]; simp
      rw [hsq, hval]; push_cast; ring
  have h5 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2),
      (if r.1 = 1 ∧ ∃ p ∈ S, r.2 = p ^ 2 then (1 / 2 : ℂ) * starRingEnd ℂ (w r.2.sqrt) else 0) *
      ((ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      ∑ p ∈ S, (1 / 2 : ℂ) * starRingEnd ℂ (w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I))) := by
    simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => r.2.sqrt) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨p, hpS, hreq⟩ := (Finset.mem_filter.mp hr).2.2
      rwa [hreq, sq, Nat.sqrt_eq]
    · intro r₁ hr₁ r₂ hr₂ heq
      obtain ⟨p₁, _, hreq₁⟩ := (Finset.mem_filter.mp hr₁).2.2
      obtain ⟨p₂, _, hreq₂⟩ := (Finset.mem_filter.mp hr₂).2.2
      rw [hreq₁, sq, Nat.sqrt_eq, hreq₂, sq, Nat.sqrt_eq] at heq
      exact Prod.ext (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1])
        (by rw [hreq₁, hreq₂, heq])
    · intro p hp
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS hp)
      exact ⟨(1, p ^ 2), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨le_rfl, hB2⟩, ⟨Nat.one_le_pow 2 p hp_pr.one_lt.le, Nat.pow_le_pow_left hpB 2⟩,
         Nat.coprime_one_left _⟩, rfl, p, hp, rfl⟩, by rw [sq, Nat.sqrt_eq]⟩
    · intro r hr
      have hr1 : r.1 = 1 := (Finset.mem_filter.mp hr).2.1
      obtain ⟨p, hpS, hreq⟩ := (Finset.mem_filter.mp hr).2.2
      have hsq : r.2.sqrt = p := by rw [hreq, sq, Nat.sqrt_eq]
      have hppos : 0 < p ^ 2 := pow_pos (mem_primesUpTo.mp (hS hpS)).2.pos 2
      have hpair : r = (1, p ^ 2) := Prod.ext hr1 hreq
      rw [hsq]
      conv_lhs => rw [hpair]
      rw [cpow_inv_eq_conj' hppos t, map_mul]; ring
  rw [h1, h2, h3, h4, h5]
  have hre : ((∑ p ∈ S, v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) +
      ∑ p ∈ S, w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I))).re : ℂ) =
      ∑ p ∈ S, ((1 / 2 : ℂ) * (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))) +
        (1 / 2 : ℂ) * starRingEnd ℂ (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))) +
        (1 / 2 : ℂ) * (w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I))) +
        (1 / 2 : ℂ) * starRingEnd ℂ (w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)))) := by
    rw [← Finset.sum_add_distrib, Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hc1 := Complex.add_conj (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)))
    have hc2 := Complex.add_conj (w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)))
    simp only [Complex.add_re, Complex.ofReal_add]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hc1 hc2
    linear_combination (1 / 2 : ℂ) * hc1.symm + (1 / 2 : ℂ) * hc2.symm
  rw [Complex.ofReal_sub, hre, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- Exact Steinhaus bridge: `steinhausPrimeBlockSum M S hSM v w ω - u = steinhausRatPoly M (B^2) (B^2) ... ω`. -/
theorem steinhausPrimeBlockSum_sub_eq_ratPoly {M B : ℕ} (hB : 1 ≤ B) (hBM : B ≤ M)
    {S : Finset ℕ} (hS : S ⊆ primesUpTo B) (v w : ℕ → ℂ) (u : ℝ) (ω : SteinhausSpace M) :
    have hSM : S ⊆ primesUpTo M := fun _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS hp)).1.trans hBM, (mem_primesUpTo.mp (hS hp)).2⟩
    ((steinhausPrimeBlockSum M S hSM v w ω - u : ℝ) : ℂ) =
      steinhausRatPoly M (B ^ 2) (B ^ 2) (primeBlockShiftCoeff S v w u) ω := by
  intro hSM
  have hB2 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B hB
  unfold steinhausPrimeBlockSum steinhausRatPoly primeBlockShiftCoeff
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2), (if r = (1, 1) then (-(u : ℂ)) else 0) *
      steinhausRat M r ω) = -(u : ℂ) := by
    rw [Finset.sum_eq_single (1, 1)]
    · simp [steinhausRat_one_one]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (one_one_mem_ratSet hB2 hB2) h
  have h2 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2), (if r.2 = 1 ∧ r.1 ∈ S then (1 / 2 : ℂ) * v r.1 else 0) *
      steinhausRat M r ω) =
      ∑ p ∈ S.attach, (1 / 2 : ℂ) * (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩)) := by
    simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro r₁ hr₁ r₂ hr₂ heq
      exact Prod.ext (congrArg Subtype.val heq)
        (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1])
    · intro p _
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS p.2)
      have hpB2 : p.1 ≤ B ^ 2 := hpB.trans (by nlinarith)
      exact ⟨(p.1, 1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨hp_pr.one_lt.le, hpB2⟩, ⟨le_rfl, hB2⟩, Nat.coprime_one_right p.1⟩, rfl, p.2⟩, rfl⟩
    · intro r hr
      have hr2 : r.2 = 1 := (Finset.mem_filter.mp hr).2.1
      have hrp : r.1 ∈ S := (Finset.mem_filter.mp hr).2.2
      have hpair : r = (r.1 ^ 1, 1) := Prod.ext (by simp) hr2
      rw [show steinhausRat M r ω = steinhausRat M (r.1 ^ 1, 1) ω by rw [← hpair],
        (steinhausRat_prime_pow' M (hSM hrp) 1 ω).1]
      simp only [Nat.cast_one]; exact mul_assoc _ _ _
  have h3 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2),
      (if r.1 = 1 ∧ r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (v r.2) else 0) *
        steinhausRat M r ω) =
      ∑ p ∈ S.attach, (1 / 2 : ℂ) * starRingEnd ℂ (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩)) := by
    simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r hr => ⟨r.2, (Finset.mem_filter.mp hr).2.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro r₁ hr₁ r₂ hr₂ heq
      exact Prod.ext (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1])
        (congrArg Subtype.val heq)
    · intro p _
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS p.2)
      have hpB2 : p.1 ≤ B ^ 2 := hpB.trans (by nlinarith)
      exact ⟨(1, p.1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨le_rfl, hB2⟩, ⟨hp_pr.one_lt.le, hpB2⟩, Nat.coprime_one_left p.1⟩, rfl, p.2⟩, rfl⟩
    · intro r hr
      have hr1 : r.1 = 1 := (Finset.mem_filter.mp hr).2.1
      have hrp : r.2 ∈ S := (Finset.mem_filter.mp hr).2.2
      have hpair : r = (1, r.2 ^ 1) := Prod.ext hr1 (by simp)
      rw [show steinhausRat M r ω = steinhausRat M (1, r.2 ^ 1) ω by rw [← hpair],
        (steinhausRat_prime_pow' M (hSM hrp) 1 ω).2, map_mul]
      simp only [Nat.cast_one]; exact mul_assoc _ _ _
  have h4 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2),
      (if r.2 = 1 ∧ ∃ p ∈ S, r.1 = p ^ 2 then (1 / 2 : ℂ) * w r.1.sqrt else 0) *
        steinhausRat M r ω) =
      ∑ p ∈ S.attach, (1 / 2 : ℂ) * (w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩)) := by
    simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r hr =>
      ⟨r.1.sqrt, by obtain ⟨p, hpS, hreq⟩ := (Finset.mem_filter.mp hr).2.2; rwa [hreq, sq, Nat.sqrt_eq]⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro r₁ hr₁ r₂ hr₂ heq
      obtain ⟨p₁, _, hreq₁⟩ := (Finset.mem_filter.mp hr₁).2.2
      obtain ⟨p₂, _, hreq₂⟩ := (Finset.mem_filter.mp hr₂).2.2
      have hfst : r₁.1.sqrt = r₂.1.sqrt := congrArg Subtype.val heq
      rw [hreq₁, sq, Nat.sqrt_eq, hreq₂, sq, Nat.sqrt_eq] at hfst
      exact Prod.ext (by rw [hreq₁, hreq₂, hfst])
        (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1])
    · intro p _
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS p.2)
      exact ⟨(p.1 ^ 2, 1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨Nat.one_le_pow 2 p.1 hp_pr.one_lt.le, Nat.pow_le_pow_left hpB 2⟩,
         ⟨le_rfl, hB2⟩, Nat.coprime_one_right _⟩, rfl, p.1, p.2, rfl⟩,
        Subtype.ext (by change (p.1 ^ 2).sqrt = p.1; rw [sq, Nat.sqrt_eq])⟩
    · intro r hr
      have hr2 : r.2 = 1 := (Finset.mem_filter.mp hr).2.1
      obtain ⟨p, hpS, hreq⟩ := (Finset.mem_filter.mp hr).2.2
      have hsq : r.1.sqrt = p := by rw [hreq, sq, Nat.sqrt_eq]
      have hpair : r = (p ^ 2, 1) := Prod.ext hreq hr2
      have hcoef : (1 / 2 : ℂ) * w r.1.sqrt * steinhausRat M r ω =
          (1 / 2 : ℂ) * w p * steinhausRat M (p ^ 2, 1) ω := by rw [hsq, hpair]
      rw [hcoef, (steinhausRat_prime_pow' M (hSM hpS) 2 ω).1]
      have hqeq : (⟨p, hSM hpS⟩ : {q : ℕ // q ∈ primesUpTo M}) =
          ⟨r.1.sqrt, hSM (by obtain ⟨p', hpS', hreq'⟩ := (Finset.mem_filter.mp hr).2.2; rwa [hreq', sq, Nat.sqrt_eq])⟩ :=
        Subtype.ext hsq.symm
      have hw : w p = w r.1.sqrt := congrArg w hsq.symm
      rw [hqeq, hw]; simp only [Nat.cast_ofNat]; exact mul_assoc _ _ _
  have h5 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2),
      (if r.1 = 1 ∧ ∃ p ∈ S, r.2 = p ^ 2 then (1 / 2 : ℂ) * starRingEnd ℂ (w r.2.sqrt) else 0) *
        steinhausRat M r ω) =
      ∑ p ∈ S.attach, (1 / 2 : ℂ) * starRingEnd ℂ (w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩)) := by
    simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r hr =>
      ⟨r.2.sqrt, by obtain ⟨p, hpS, hreq⟩ := (Finset.mem_filter.mp hr).2.2; rwa [hreq, sq, Nat.sqrt_eq]⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro r₁ hr₁ r₂ hr₂ heq
      obtain ⟨p₁, _, hreq₁⟩ := (Finset.mem_filter.mp hr₁).2.2
      obtain ⟨p₂, _, hreq₂⟩ := (Finset.mem_filter.mp hr₂).2.2
      have hsnd : r₁.2.sqrt = r₂.2.sqrt := congrArg Subtype.val heq
      rw [hreq₁, sq, Nat.sqrt_eq, hreq₂, sq, Nat.sqrt_eq] at hsnd
      exact Prod.ext (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1])
        (by rw [hreq₁, hreq₂, hsnd])
    · intro p _
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS p.2)
      exact ⟨(1, p.1 ^ 2), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨le_rfl, hB2⟩, ⟨Nat.one_le_pow 2 p.1 hp_pr.one_lt.le, Nat.pow_le_pow_left hpB 2⟩,
         Nat.coprime_one_left _⟩, rfl, p.1, p.2, rfl⟩,
        Subtype.ext (by change (p.1 ^ 2).sqrt = p.1; rw [sq, Nat.sqrt_eq])⟩
    · intro r hr
      have hr1 : r.1 = 1 := (Finset.mem_filter.mp hr).2.1
      obtain ⟨p, hpS, hreq⟩ := (Finset.mem_filter.mp hr).2.2
      have hsq : r.2.sqrt = p := by rw [hreq, sq, Nat.sqrt_eq]
      have hpair : r = (1, p ^ 2) := Prod.ext hr1 hreq
      have hcoef : (1 / 2 : ℂ) * starRingEnd ℂ (w r.2.sqrt) * steinhausRat M r ω =
          (1 / 2 : ℂ) * starRingEnd ℂ (w p) * steinhausRat M (1, p ^ 2) ω := by rw [hsq, hpair]
      rw [hcoef, (steinhausRat_prime_pow' M (hSM hpS) 2 ω).2, map_mul]
      have hqeq : (⟨p, hSM hpS⟩ : {q : ℕ // q ∈ primesUpTo M}) =
          ⟨r.2.sqrt, hSM (by obtain ⟨p', hpS', hreq'⟩ := (Finset.mem_filter.mp hr).2.2; rwa [hreq', sq, Nat.sqrt_eq])⟩ :=
        Subtype.ext hsq.symm
      have hw : w p = w r.2.sqrt := congrArg w hsq.symm
      rw [hqeq, hw]; simp only [Nat.cast_ofNat]; exact mul_assoc _ _ _
  rw [h1, h2, h3, h4, h5]
  have hre : ((∑ p ∈ S.attach, v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩) +
      ∑ p ∈ S.attach, w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩)).re : ℂ) =
      ∑ p ∈ S.attach, ((1 / 2 : ℂ) * (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩)) +
        (1 / 2 : ℂ) * starRingEnd ℂ (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩)) +
        (1 / 2 : ℂ) * (w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩)) +
        (1 / 2 : ℂ) * starRingEnd ℂ (w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩))) := by
    rw [← Finset.sum_add_distrib, Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hc1 := Complex.add_conj (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩))
    have hc2 := Complex.add_conj (w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩))
    simp only [Complex.add_re, Complex.ofReal_add]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hc1 hc2
    linear_combination (1 / 2 : ℂ) * hc1.symm + (1 / 2 : ℂ) * hc2.symm
  rw [Complex.ofReal_sub, hre, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- Multi-block product bridge `Q(t) * ∏ D_i(primeBlockSum (S i) (v i) (w i) t - u i)` as exact `ratPoly`. -/
theorem prod_Q_mul_blockBumps_eq_ratPoly {ℓ M X_Q : ℕ} (q : ℕ → ℂ)
    (B : Fin ℓ → ℕ) (hB : ∀ i, 1 ≤ B i) (hBM : ∀ i, B i ≤ M)
    (S : Fin ℓ → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo (B i))
    (v w : Fin ℓ → ℕ → ℂ) (u : Fin ℓ → ℝ) (D : Fin ℓ → Polynomial ℝ) :
    let hSM : ∀ i, S i ⊆ primesUpTo M := fun i _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i),
        (mem_primesUpTo.mp (hS i hp)).2⟩
    let N_prod : ℕ := ∏ i : Fin ℓ, ((B i) ^ 2) ^ (D i).natDegree
    ∃ c_H : ℕ × ℕ → ℂ,
      (∀ t : ℝ,
        (∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) *
          (∏ i : Fin ℓ, (((D i).eval (primeBlockSum (S i) (v i) (w i) t - u i) : ℝ) : ℂ)) =
        ratPoly (X_Q * N_prod) N_prod c_H t) ∧
      (∀ ω : SteinhausSpace M,
        steinhausDirichletPoly M X_Q q ω *
          (∏ i : Fin ℓ, (((D i).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) : ℝ) : ℂ)) =
        steinhausRatPoly M (X_Q * N_prod) N_prod c_H ω) := by
  intro hSM N_prod
  let N : Fin ℓ → ℕ := fun i => ((B i) ^ 2) ^ (D i).natDegree
  have hB2 : ∀ i, 1 ≤ (B i) ^ 2 := fun i => Nat.one_le_pow 2 (B i) (hB i)
  have hN : ∀ i, 1 ≤ N i := fun i => Nat.one_le_pow _ _ (hB2 i)
  let c_blk : Fin ℓ → (ℕ × ℕ → ℂ) := fun i =>
    ratPolyEvalCoeff (D i) ((B i) ^ 2) (primeBlockShiftCoeff (S i) (v i) (w i) (u i))
  obtain ⟨C_prod, hdet_prod, hst_prod⟩ := fin_prod_ratPoly (M := M) N hN c_blk
  refine ⟨ratPolyMulCoeff X_Q 1 N_prod N_prod (dirichletToRatCoeff q) C_prod, fun t => ?_, fun ω => ?_⟩
  · have hblk : ∀ i : Fin ℓ, (((D i).eval (primeBlockSum (S i) (v i) (w i) t - u i) : ℝ) : ℂ) =
        ratPoly (N i) (N i) (c_blk i) t := fun i => by
      rw [← eval_map_ofReal, primeBlockSum_sub_eq_ratPoly (hB i) (hS i) (v i) (w i) (u i) t]
      exact ratPoly_eval_poly (D i) (hB2 i) _ t
    simp_rw [hblk, hdet_prod t, dirichletPoly_eq_ratPoly]
    rw [ratPoly_mul_ratPoly, one_mul]
  · have hblk : ∀ i : Fin ℓ,
        (((D i).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) : ℝ) : ℂ) =
        steinhausRatPoly M (N i) (N i) (c_blk i) ω := fun i => by
      rw [← eval_map_ofReal, steinhausPrimeBlockSum_sub_eq_ratPoly (hB i) (hBM i) (hS i) (v i) (w i) (u i) ω]
      exact steinhausRatPoly_eval_poly M (D i) (hB2 i) _ ω
    simp_rw [hblk, hst_prod ω]; unfold steinhausDirichletPoly
    rw [steinhausRatPoly_mul, one_mul]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `primeBlockSum_sub_eq_ratPoly` at `B = 2, S = {2}, v = 1, w = 1, u = 0, t = 0`. -/
example : ((primeBlockSum {2} (fun _ => 1) (fun _ => 1) 0 - 0 : ℝ) : ℂ) =
    ratPoly (2 ^ 2) (2 ^ 2) (primeBlockShiftCoeff {2} (fun _ => 1) (fun _ => 1) 0) 0 :=
  primeBlockSum_sub_eq_ratPoly (B := 2) (by norm_num)
    (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
    (fun _ => 1) (fun _ => 1) 0 0

end MicroWindow.LargeLambda
