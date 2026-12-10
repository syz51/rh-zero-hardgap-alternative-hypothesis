/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Localization.SteinhausFactorization
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — `primeBlockSum` Rational Dirichlet-Polynomial & Steinhaus Bridges

100% pure-Mathlib extension of `F141Localization.BFHBumpDirichlet` to full prime + prime-square
block sums `primeBlockSum S v w t = Re(∑_{p ∈ S} (v_p p^{-it} + w_p p^{-2it}))`
(`this-series`, Wave 2A-2):
1. `primeBlockShiftCoeff`, `primeBlockSum_sub_eq_ratPoly`, `steinhausPrimeBlockSum_sub_eq_ratPoly`:
   exact deterministic and Steinhaus `ratPoly (B ^ 2) (B ^ 2)` representations.
2. `poly_eval_primeBlockSum_eq_ratPoly`: evaluating `D : Polynomial ℝ` on `primeBlockSum S v w t - u`
   gives `ratPoly (B ^ (2 * D.natDegree)) (B ^ (2 * D.natDegree))` with identical Steinhaus model.
3. `prod_Q_mul_blockBumps_eq_ratPoly`: `Q(t) * ∏_i D_i(Y_i(t) - u_i)` as `ratPoly (X_Q * N_prod) N_prod`.
4. `prod_Fpow_mul_blockBumps_eq_ratPoly`: `F(t)^q * ∏_i D_i(Y_i(t) - u_i)` as
   `ratPoly (B_F ^ (2 * q) * N_prod) (B_F ^ (2 * q) * N_prod)` for Prop. 3.3.
5. `steinhausPrimeBlockSum_depends_on`, `continuous_steinhausPrimeBlockSum`,
   `continuous_primeBlockSum`, and `fourier_two_add_half`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Polynomial
open MicroWindow.RationalMVT
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 1. `primeBlockSum` as a `ratPoly (B ^ 2) (B ^ 2)` -/

/-- Reduced-rational coefficients of `primeBlockSum S v w t - u` of size `(B ^ 2, B ^ 2)`. -/
def primeBlockShiftCoeff (S : Finset ℕ) (v w : ℕ → ℂ) (u : ℝ) (r : ℕ × ℕ) : ℂ :=
  (if r = (1, 1) then (-(u : ℂ)) else 0) +
  (if r.2 = 1 ∧ r.1 ∈ S then (1 / 2 : ℂ) * v r.1 else 0) +
  (if r.1 = 1 ∧ r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (v r.2) else 0) +
  (if r.2 = 1 ∧ (Nat.sqrt r.1) ^ 2 = r.1 ∧ Nat.sqrt r.1 ∈ S then (1 / 2 : ℂ) * w (Nat.sqrt r.1) else 0) +
  (if r.1 = 1 ∧ (Nat.sqrt r.2) ^ 2 = r.2 ∧ Nat.sqrt r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (w (Nat.sqrt r.2)) else 0)

private lemma cpow_inv_eq_conj' {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ((ratVal (1, n) : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      starRingEnd ℂ ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n : (0 : ℝ) < (1 : ℝ) / (n : ℝ) := div_pos one_pos hnR
  unfold ratVal
  simp only [Nat.cast_one]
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

/-- Exact deterministic bridge: `primeBlockSum S v w t - u` equals
`ratPoly (B ^ 2) (B ^ 2) (primeBlockShiftCoeff S v w u) t`. -/
theorem primeBlockSum_sub_eq_ratPoly {B : ℕ} (hB : 1 ≤ B) {S : Finset ℕ}
    (hS : S ⊆ primesUpTo B) (v w : ℕ → ℂ) (u t : ℝ) :
    ((primeBlockSum S v w t - u : ℝ) : ℂ) = ratPoly (B ^ 2) (B ^ 2) (primeBlockShiftCoeff S v w u) t := by
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hB_le_B2 : B ≤ B ^ 2 := by nlinarith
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
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2.2
    · intro r₁ hr₁ r₂ hr₂ heq
      exact Prod.ext heq (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1])
    · intro p hp
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS hp)
      refine ⟨(p, 1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨hp_pr.one_lt.le, hpB.trans hB_le_B2⟩, ⟨le_rfl, hB2⟩, Nat.coprime_one_right p⟩, rfl, hp⟩, rfl⟩
    · intro r hr
      have hr2 : r.2 = 1 := (Finset.mem_filter.mp hr).2.1
      have hval : ratVal r = (r.1 : ℝ) := by unfold ratVal; rw [hr2]; simp
      rw [hval]; push_cast; ring
  have h3 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2), (if r.1 = 1 ∧ r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (v r.2) else 0) *
      ((ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      ∑ p ∈ S, (1 / 2 : ℂ) * starRingEnd ℂ (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))) := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => r.2) ?_ ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2.2
    · intro r₁ hr₁ r₂ hr₂ heq
      exact Prod.ext (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1]) heq
    · intro p hp
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS hp)
      refine ⟨(1, p), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨le_rfl, hB2⟩, ⟨hp_pr.one_lt.le, hpB.trans hB_le_B2⟩, Nat.coprime_one_left p⟩, rfl, hp⟩, rfl⟩
    · intro r hr
      have hr1 : r.1 = 1 := (Finset.mem_filter.mp hr).2.1
      have hr2pos : 0 < r.2 := (mem_primesUpTo.mp (hS (Finset.mem_filter.mp hr).2.2)).2.pos
      have hpair : r = (1, r.2) := Prod.ext hr1 rfl
      conv_lhs => rw [hpair]
      rw [cpow_inv_eq_conj' hr2pos t, map_mul]; ring
  have h4 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2),
      (if r.2 = 1 ∧ (Nat.sqrt r.1) ^ 2 = r.1 ∧ Nat.sqrt r.1 ∈ S then (1 / 2 : ℂ) * w (Nat.sqrt r.1) else 0) *
        ((ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      ∑ p ∈ S, (1 / 2 : ℂ) * (w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I))) := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => Nat.sqrt r.1) ?_ ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2.2.2
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      exact Prod.ext (by rw [← h1.2.1, ← h2.2.1, heq]) (by rw [h1.1, h2.1])
    · intro p hp
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS hp)
      have hsq : Nat.sqrt (p ^ 2) = p := by rw [sq, Nat.sqrt_eq]
      refine ⟨(p ^ 2, 1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨Nat.one_le_pow 2 p hp_pr.pos, Nat.pow_le_pow_left hpB 2⟩, ⟨le_rfl, hB2⟩,
          Nat.coprime_one_right _⟩, rfl, by rw [hsq], by rw [hsq]; exact hp⟩, hsq⟩
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      have hval : ratVal r = (((Nat.sqrt r.1) ^ 2 : ℕ) : ℝ) := by
        unfold ratVal; rw [h.1, h.2.1]; simp
      rw [hval]; push_cast; ring
  have h5 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2),
      (if r.1 = 1 ∧ (Nat.sqrt r.2) ^ 2 = r.2 ∧ Nat.sqrt r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (w (Nat.sqrt r.2)) else 0) *
        ((ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      ∑ p ∈ S, (1 / 2 : ℂ) * starRingEnd ℂ (w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I))) := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => Nat.sqrt r.2) ?_ ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.mp hr).2.2.2
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      exact Prod.ext (by rw [h1.1, h2.1]) (by rw [← h1.2.1, ← h2.2.1, heq])
    · intro p hp
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS hp)
      have hsq : Nat.sqrt (p ^ 2) = p := by rw [sq, Nat.sqrt_eq]
      refine ⟨(1, p ^ 2), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨le_rfl, hB2⟩, ⟨Nat.one_le_pow 2 p hp_pr.pos, Nat.pow_le_pow_left hpB 2⟩,
          Nat.coprime_one_left _⟩, rfl, by rw [hsq], by rw [hsq]; exact hp⟩, hsq⟩
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      have hp_pos : 0 < (Nat.sqrt r.2) ^ 2 :=
        Nat.pow_pos (mem_primesUpTo.mp (hS h.2.2)).2.pos
      have hpair : r = (1, (Nat.sqrt r.2) ^ 2) := Prod.ext h.1 h.2.1.symm
      have hsq : Nat.sqrt ((Nat.sqrt r.2) ^ 2) = Nat.sqrt r.2 := by rw [sq, Nat.sqrt_eq]
      conv_lhs => rw [hpair]
      rw [hsq, cpow_inv_eq_conj' hp_pos t, map_mul]; ring
  rw [h1, h2, h3, h4, h5]
  have hre : ((∑ p ∈ S, (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) +
        w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)))).re : ℂ) =
      (∑ p ∈ S, (1 / 2 : ℂ) * (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)))) +
      (∑ p ∈ S, (1 / 2 : ℂ) * starRingEnd ℂ (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)))) +
      (∑ p ∈ S, (1 / 2 : ℂ) * (w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)))) +
      (∑ p ∈ S, (1 / 2 : ℂ) * starRingEnd ℂ (w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)))) := by
    rw [Complex.re_sum, Complex.ofReal_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hc1 := Complex.add_conj (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)))
    have hc2 := Complex.add_conj (w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)))
    rw [Complex.add_re]; push_cast at hc1 hc2 ⊢
    linear_combination (1 / 2 : ℂ) * hc1.symm + (1 / 2 : ℂ) * hc2.symm
  rw [Complex.ofReal_sub, ← Finset.sum_add_distrib, hre]; ring

/-- Exact Steinhaus bridge: `steinhausPrimeBlockSum M S hSM v w ω - u` equals
`steinhausRatPoly M (B ^ 2) (B ^ 2) (primeBlockShiftCoeff S v w u) ω`. -/
theorem steinhausPrimeBlockSum_sub_eq_ratPoly {M B : ℕ} (hB : 1 ≤ B) (hBM : B ≤ M)
    {S : Finset ℕ} (hS : S ⊆ primesUpTo B) (v w : ℕ → ℂ) (u : ℝ) (ω : SteinhausSpace M) :
    have hSM : S ⊆ primesUpTo M := fun _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS hp)).1.trans hBM, (mem_primesUpTo.mp (hS hp)).2⟩
    ((steinhausPrimeBlockSum M S hSM v w ω - u : ℝ) : ℂ) =
      steinhausRatPoly M (B ^ 2) (B ^ 2) (primeBlockShiftCoeff S v w u) ω := by
  intro hSM
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hB_le_B2 : B ≤ B ^ 2 := by nlinarith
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
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro r₁ hr₁ r₂ hr₂ heq
      exact Prod.ext (congrArg Subtype.val heq) (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1])
    · intro p _
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS p.2)
      refine ⟨(p.1, 1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨hp_pr.one_lt.le, hpB.trans hB_le_B2⟩, ⟨le_rfl, hB2⟩, Nat.coprime_one_right p.1⟩, rfl, p.2⟩, rfl⟩
    · intro r hr
      have hr2 : r.2 = 1 := (Finset.mem_filter.mp hr).2.1
      have hrp : r.1 ∈ S := (Finset.mem_filter.mp hr).2.2
      have hpair : r = (r.1 ^ 1, 1) := Prod.ext (by simp) hr2
      conv_lhs => rw [hpair]
      rw [(steinhausRat_prime_pow' M (hSM hrp) 1 ω).1]; simp only [Nat.cast_one]; ring_nf
  have h3 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2),
      (if r.1 = 1 ∧ r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (v r.2) else 0) * steinhausRat M r ω) =
      ∑ p ∈ S.attach, (1 / 2 : ℂ) * starRingEnd ℂ (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩)) := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r hr => ⟨r.2, (Finset.mem_filter.mp hr).2.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro r₁ hr₁ r₂ hr₂ heq
      exact Prod.ext (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1]) (congrArg Subtype.val heq)
    · intro p _
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS p.2)
      refine ⟨(1, p.1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨le_rfl, hB2⟩, ⟨hp_pr.one_lt.le, hpB.trans hB_le_B2⟩, Nat.coprime_one_left p.1⟩, rfl, p.2⟩, rfl⟩
    · intro r hr
      have hr1 : r.1 = 1 := (Finset.mem_filter.mp hr).2.1
      have hrp : r.2 ∈ S := (Finset.mem_filter.mp hr).2.2
      have hpair : r = (1, r.2 ^ 1) := Prod.ext hr1 (by simp)
      conv_lhs => rw [hpair]
      rw [(steinhausRat_prime_pow' M (hSM hrp) 1 ω).2, map_mul]; simp only [Nat.cast_one]; ring_nf
  have h4 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2),
      (if r.2 = 1 ∧ (Nat.sqrt r.1) ^ 2 = r.1 ∧ Nat.sqrt r.1 ∈ S then (1 / 2 : ℂ) * w (Nat.sqrt r.1) else 0) *
        steinhausRat M r ω) =
      ∑ p ∈ S.attach, (1 / 2 : ℂ) * (w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩)) := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r hr => ⟨Nat.sqrt r.1, (Finset.mem_filter.mp hr).2.2.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      have hsq : Nat.sqrt r₁.1 = Nat.sqrt r₂.1 := congrArg Subtype.val heq
      exact Prod.ext (by rw [← h1.2.1, ← h2.2.1, hsq]) (by rw [h1.1, h2.1])
    · intro p _
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS p.2)
      have hsq : Nat.sqrt (p.1 ^ 2) = p.1 := by rw [sq, Nat.sqrt_eq]
      refine ⟨(p.1 ^ 2, 1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨Nat.one_le_pow 2 p.1 hp_pr.pos, Nat.pow_le_pow_left hpB 2⟩, ⟨le_rfl, hB2⟩,
          Nat.coprime_one_right _⟩, rfl, by rw [hsq], by rw [hsq]; exact p.2⟩, Subtype.ext hsq⟩
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      have hpair : r = ((Nat.sqrt r.1) ^ 2, 1) := Prod.ext h.2.1.symm h.1
      have hsq : Nat.sqrt ((Nat.sqrt r.1) ^ 2) = Nat.sqrt r.1 := by rw [sq, Nat.sqrt_eq]
      conv_lhs => rw [hpair]
      rw [hsq, (steinhausRat_prime_pow' M (hSM h.2.2) 2 ω).1]; simp only [Nat.cast_ofNat]; ring
  have h5 : (∑ r ∈ ratSet (B ^ 2) (B ^ 2),
      (if r.1 = 1 ∧ (Nat.sqrt r.2) ^ 2 = r.2 ∧ Nat.sqrt r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (w (Nat.sqrt r.2)) else 0) *
        steinhausRat M r ω) =
      ∑ p ∈ S.attach, (1 / 2 : ℂ) * starRingEnd ℂ (w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩)) := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r hr => ⟨Nat.sqrt r.2, (Finset.mem_filter.mp hr).2.2.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp hr₁).2
      have h2 := (Finset.mem_filter.mp hr₂).2
      have hsq : Nat.sqrt r₁.2 = Nat.sqrt r₂.2 := congrArg Subtype.val heq
      exact Prod.ext (by rw [h1.1, h2.1]) (by rw [← h1.2.1, ← h2.2.1, hsq])
    · intro p _
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS p.2)
      have hsq : Nat.sqrt (p.1 ^ 2) = p.1 := by rw [sq, Nat.sqrt_eq]
      refine ⟨(1, p.1 ^ 2), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨le_rfl, hB2⟩, ⟨Nat.one_le_pow 2 p.1 hp_pr.pos, Nat.pow_le_pow_left hpB 2⟩,
          Nat.coprime_one_left _⟩, rfl, by rw [hsq], by rw [hsq]; exact p.2⟩, Subtype.ext hsq⟩
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      have hpair : r = (1, (Nat.sqrt r.2) ^ 2) := Prod.ext h.1 h.2.1.symm
      have hsq : Nat.sqrt ((Nat.sqrt r.2) ^ 2) = Nat.sqrt r.2 := by rw [sq, Nat.sqrt_eq]
      conv_lhs => rw [hpair]
      rw [hsq, (steinhausRat_prime_pow' M (hSM h.2.2) 2 ω).2, map_mul]; simp only [Nat.cast_ofNat]; ring
  rw [h1, h2, h3, h4, h5]
  have hre : ((∑ p ∈ S.attach, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩) +
        w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩))).re : ℂ) =
      (∑ p ∈ S.attach, (1 / 2 : ℂ) * (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩))) +
      (∑ p ∈ S.attach, (1 / 2 : ℂ) * starRingEnd ℂ (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩))) +
      (∑ p ∈ S.attach, (1 / 2 : ℂ) * (w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩))) +
      (∑ p ∈ S.attach, (1 / 2 : ℂ) * starRingEnd ℂ (w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩))) := by
    rw [Complex.re_sum, Complex.ofReal_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hc1 := Complex.add_conj (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩))
    have hc2 := Complex.add_conj (w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hSM p.2⟩))
    rw [Complex.add_re]; push_cast at hc1 hc2 ⊢
    linear_combination (1 / 2 : ℂ) * hc1.symm + (1 / 2 : ℂ) * hc2.symm
  rw [Complex.ofReal_sub, ← Finset.sum_add_distrib, hre]; ring

/-! ## 2. Polynomial Evaluation & Multi-Block Product Bridges -/

/-- **Single-Block Polynomial Bump Bridge for `primeBlockSum`:**
Evaluating `D : Polynomial ℝ` on `primeBlockSum S v w t - u` produces an exact
`ratPoly (B ^ (2 * D.natDegree)) (B ^ (2 * D.natDegree))` with identical Steinhaus model! -/
theorem poly_eval_primeBlockSum_eq_ratPoly {M B : ℕ} (hB : 1 ≤ B) (hBM : B ≤ M)
    {S : Finset ℕ} (hS : S ⊆ primesUpTo B) (v w : ℕ → ℂ) (u : ℝ) (D : Polynomial ℝ) :
    have hSM : S ⊆ primesUpTo M := fun _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS hp)).1.trans hBM, (mem_primesUpTo.mp (hS hp)).2⟩
    let c := ratPolyEvalCoeff D (B ^ 2) (primeBlockShiftCoeff S v w u)
    (∀ t : ℝ, ((D.eval (primeBlockSum S v w t - u) : ℝ) : ℂ) =
        ratPoly (B ^ (2 * D.natDegree)) (B ^ (2 * D.natDegree)) c t) ∧
    (∀ ω : SteinhausSpace M, ((D.eval (steinhausPrimeBlockSum M S hSM v w ω - u) : ℝ) : ℂ) =
        steinhausRatPoly M (B ^ (2 * D.natDegree)) (B ^ (2 * D.natDegree)) c ω) := by
  intro hSM c
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hpow : (B ^ 2) ^ D.natDegree = B ^ (2 * D.natDegree) := by rw [← pow_mul]
  refine ⟨fun t => ?_, fun ω => ?_⟩
  · rw [← eval_map_ofReal, primeBlockSum_sub_eq_ratPoly hB hS v w u t, ← hpow]
    exact ratPoly_eval_poly D hB2 (primeBlockShiftCoeff S v w u) t
  · rw [← eval_map_ofReal, steinhausPrimeBlockSum_sub_eq_ratPoly hB hBM hS v w u ω, ← hpow]
    exact steinhausRatPoly_eval_poly M D hB2 (primeBlockShiftCoeff S v w u) ω

/-- **Master Multi-Block Product Bridge for Prop. 3.2 (`Q(t) * ∏ D_i(Y_i(t) - u_i)`):**
Exact `ratPoly (X_Q * N_prod) N_prod` with `N_prod = ∏ (B i) ^ (2 * (D i).natDegree)` and
identical Steinhaus model! -/
theorem prod_Q_mul_blockBumps_eq_ratPoly {ℓ M X_Q : ℕ} (q : ℕ → ℂ)
    (B : Fin ℓ → ℕ) (hB : ∀ i, 1 ≤ B i) (hBM : ∀ i, B i ≤ M)
    (S : Fin ℓ → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo (B i))
    (v w : Fin ℓ → ℕ → ℂ) (u : Fin ℓ → ℝ) (D : Fin ℓ → Polynomial ℝ) :
    let hSM : ∀ i, S i ⊆ primesUpTo M := fun i _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i),
        (mem_primesUpTo.mp (hS i hp)).2⟩
    let N_prod : ℕ := ∏ i : Fin ℓ, (B i) ^ (2 * (D i).natDegree)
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
  let N : Fin ℓ → ℕ := fun i => (B i) ^ (2 * (D i).natDegree)
  have hN : ∀ i, 1 ≤ N i := fun i => Nat.one_le_pow _ _ (hB i)
  let c_blk : Fin ℓ → (ℕ × ℕ → ℂ) := fun i =>
    ratPolyEvalCoeff (D i) ((B i) ^ 2) (primeBlockShiftCoeff (S i) (v i) (w i) (u i))
  obtain ⟨C_prod, hdet_prod, hst_prod⟩ := fin_prod_ratPoly (M := M) N hN c_blk
  refine ⟨ratPolyMulCoeff X_Q 1 N_prod N_prod (dirichletToRatCoeff q) C_prod, fun t => ?_, fun ω => ?_⟩
  · have hblk : ∀ i : Fin ℓ, (((D i).eval (primeBlockSum (S i) (v i) (w i) t - u i) : ℝ) : ℂ) =
        ratPoly (N i) (N i) (c_blk i) t := fun i =>
      (poly_eval_primeBlockSum_eq_ratPoly (hB i) (hBM i) (hS i) (v i) (w i) (u i) (D i)).1 t
    simp_rw [hblk, hdet_prod t, dirichletPoly_eq_ratPoly]
    rw [ratPoly_mul_ratPoly, one_mul]
  · have hblk : ∀ i : Fin ℓ,
        (((D i).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) : ℝ) : ℂ) =
        steinhausRatPoly M (N i) (N i) (c_blk i) ω := fun i =>
      (poly_eval_primeBlockSum_eq_ratPoly (hB i) (hBM i) (hS i) (v i) (w i) (u i) (D i)).2 ω
    simp_rw [hblk, hst_prod ω]
    unfold steinhausDirichletPoly
    rw [steinhausRatPoly_mul, one_mul]

/-- **Master Multi-Block Product Bridge for Prop. 3.3 (`F(t)^q * ∏ D_i(Y_i(t) - u_i)`):**
Exact `ratPoly (B_F ^ (2 * q) * N_prod) (B_F ^ (2 * q) * N_prod)` with identical Steinhaus model! -/
theorem prod_Fpow_mul_blockBumps_eq_ratPoly {ℓ M B_F q : ℕ} (hBF : 1 ≤ B_F) (hBFM : B_F ≤ M)
    (S_F : Finset ℕ) (hSF : S_F ⊆ primesUpTo B_F) (v_F w_F : ℕ → ℂ)
    (B : Fin ℓ → ℕ) (hB : ∀ i, 1 ≤ B i) (hBM : ∀ i, B i ≤ M)
    (S : Fin ℓ → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo (B i))
    (v w : Fin ℓ → ℕ → ℂ) (u : Fin ℓ → ℝ) (D : Fin ℓ → Polynomial ℝ) :
    let hSFM : S_F ⊆ primesUpTo M := fun _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hSF hp)).1.trans hBFM, (mem_primesUpTo.mp (hSF hp)).2⟩
    let hSM : ∀ i, S i ⊆ primesUpTo M := fun i _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i),
        (mem_primesUpTo.mp (hS i hp)).2⟩
    let N_prod : ℕ := ∏ i : Fin ℓ, (B i) ^ (2 * (D i).natDegree)
    ∃ c_H : ℕ × ℕ → ℂ,
      (∀ t : ℝ,
        (((primeBlockSum S_F v_F w_F t : ℝ) : ℂ) ^ q) *
          (∏ i : Fin ℓ, (((D i).eval (primeBlockSum (S i) (v i) (w i) t - u i) : ℝ) : ℂ)) =
        ratPoly (B_F ^ (2 * q) * N_prod) (B_F ^ (2 * q) * N_prod) c_H t) ∧
      (∀ ω : SteinhausSpace M,
        (((steinhausPrimeBlockSum M S_F hSFM v_F w_F ω : ℝ) : ℂ) ^ q) *
          (∏ i : Fin ℓ, (((D i).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) : ℝ) : ℂ)) =
        steinhausRatPoly M (B_F ^ (2 * q) * N_prod) (B_F ^ (2 * q) * N_prod) c_H ω) := by
  intro hSFM hSM N_prod
  let N : Fin ℓ → ℕ := fun i => (B i) ^ (2 * (D i).natDegree)
  have hN : ∀ i, 1 ≤ N i := fun i => Nat.one_le_pow _ _ (hB i)
  let c_blk : Fin ℓ → (ℕ × ℕ → ℂ) := fun i =>
    ratPolyEvalCoeff (D i) ((B i) ^ 2) (primeBlockShiftCoeff (S i) (v i) (w i) (u i))
  obtain ⟨C_prod, hdet_prod, hst_prod⟩ := fin_prod_ratPoly (M := M) N hN c_blk
  let c_F := ratPolyPowCoeff (B_F ^ 2) (primeBlockShiftCoeff S_F v_F w_F 0) q
  have hBF2 : 1 ≤ B_F ^ 2 := one_le_pow₀ hBF
  have hpowF : (B_F ^ 2) ^ q = B_F ^ (2 * q) := by rw [← pow_mul]
  refine ⟨ratPolyMulCoeff (B_F ^ (2 * q)) (B_F ^ (2 * q)) N_prod N_prod c_F C_prod,
    fun t => ?_, fun ω => ?_⟩
  · have hF : (((primeBlockSum S_F v_F w_F t : ℝ) : ℂ) ^ q) =
        ratPoly (B_F ^ (2 * q)) (B_F ^ (2 * q)) c_F t := by
      have h1 := primeBlockSum_sub_eq_ratPoly hBF hSF v_F w_F 0 t
      rw [sub_zero] at h1
      rw [h1, ratPoly_pow hBF2 _ q t, hpowF]
    have hblk : ∀ i : Fin ℓ, (((D i).eval (primeBlockSum (S i) (v i) (w i) t - u i) : ℝ) : ℂ) =
        ratPoly (N i) (N i) (c_blk i) t := fun i =>
      (poly_eval_primeBlockSum_eq_ratPoly (hB i) (hBM i) (hS i) (v i) (w i) (u i) (D i)).1 t
    simp_rw [hF, hblk, hdet_prod t]
    exact ratPoly_mul_ratPoly _ _ _ _ _ _ t
  · have hF : (((steinhausPrimeBlockSum M S_F hSFM v_F w_F ω : ℝ) : ℂ) ^ q) =
        steinhausRatPoly M (B_F ^ (2 * q)) (B_F ^ (2 * q)) c_F ω := by
      have h1 := steinhausPrimeBlockSum_sub_eq_ratPoly hBF hBFM hSF v_F w_F 0 ω
      dsimp only at h1
      rw [sub_zero] at h1
      rw [h1, steinhausRatPoly_pow M hBF2 _ q ω, hpowF]
    have hblk : ∀ i : Fin ℓ,
        (((D i).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) : ℝ) : ℂ) =
        steinhausRatPoly M (N i) (N i) (c_blk i) ω := fun i =>
      (poly_eval_primeBlockSum_eq_ratPoly (hB i) (hBM i) (hS i) (v i) (w i) (u i) (D i)).2 ω
    simp_rw [hF, hblk, hst_prod ω]
    exact steinhausRatPoly_mul M _ _ _ _ _ _ ω

/-! ## 3. Continuity, Support Dependence & Half-Period Shift Invariance -/

lemma steinhausPrimeBlockSum_depends_on {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) :
    DependsOnPrimes M S (steinhausPrimeBlockSum M S hS v w) := fun ω₁ ω₂ h => by
  unfold steinhausPrimeBlockSum
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h ⟨p.1, hS p.2⟩ p.2]

lemma continuous_steinhausPrimeBlockSum {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) :
    Continuous (steinhausPrimeBlockSum M S hS v w) := by
  have heq : steinhausPrimeBlockSum M S hS v w =
      fun ω => ∑ p ∈ S.attach,
        (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hS p.2⟩) + w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hS p.2⟩)).re := by
    ext ω; unfold steinhausPrimeBlockSum; exact Complex.re_sum _ _
  rw [heq]
  have hgen : ∀ s : Finset {p : ℕ // p ∈ S},
      Continuous (fun ω : SteinhausSpace M =>
        ∑ p ∈ s, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hS p.2⟩) + w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hS p.2⟩)).re) :=
    fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a t _ ih =>
        simp_rw [Finset.sum_cons]
        have hc1 : Continuous (fun ω : SteinhausSpace M =>
            v a.1 * fourier (1 : ℤ) (ω ⟨a.1, hS a.2⟩)) :=
          continuous_const.mul ((fourier (1 : ℤ)).continuous.comp
            (continuous_apply (⟨a.1, hS a.2⟩ : {q : ℕ // q ∈ primesUpTo M})))
        have hc2 : Continuous (fun ω : SteinhausSpace M =>
            w a.1 * fourier (2 : ℤ) (ω ⟨a.1, hS a.2⟩)) :=
          continuous_const.mul ((fourier (2 : ℤ)).continuous.comp
            (continuous_apply (⟨a.1, hS a.2⟩ : {q : ℕ // q ∈ primesUpTo M})))
        exact (Complex.continuous_re.comp (hc1.add hc2)).add ih
  exact hgen S.attach

lemma continuous_primeBlockSum {B : ℕ} (hB : 1 ≤ B) {S : Finset ℕ} (hS : S ⊆ primesUpTo B)
    (v w : ℕ → ℂ) : Continuous (primeBlockSum S v w) := by
  have hrew : primeBlockSum S v w = fun t =>
      (ratPoly (B ^ 2) (B ^ 2) (primeBlockShiftCoeff S v w 0) t).re := by
    ext t
    have h1 := primeBlockSum_sub_eq_ratPoly hB hS v w 0 t
    rw [sub_zero] at h1
    simpa using congrArg Complex.re h1
  rw [hrew]
  exact Complex.continuous_re.comp (continuous_ratPoly (B ^ 2) (B ^ 2) _)

/-- Half-period shift invariance of the second harmonic: `fourier 2 (x + 1/2) = fourier 2 x`. -/
lemma fourier_two_add_half (x : AddCircle (1 : ℝ)) :
    fourier (2 : ℤ) (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = fourier (2 : ℤ) x := by
  have hmul : fourier (2 : ℤ) (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
      fourier (2 : ℤ) x * fourier (2 : ℤ) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_add]
      congr 1; push_cast; ring
  have hhalf : fourier (2 : ℤ) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
    rw [fourier_coe_apply]
    have harg : 2 * ↑Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        2 * ↑Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  rw [hmul, hhalf, mul_one]

/-- Half-period shift negation of the first harmonic: `fourier 1 (x + 1/2) = -fourier 1 x`. -/
lemma fourier_one_add_half' (x : AddCircle (1 : ℝ)) :
    fourier (1 : ℤ) (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = -fourier (1 : ℤ) x := by
  have hmul : fourier (1 : ℤ) (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
      fourier (1 : ℤ) x * fourier (1 : ℤ) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_add]
      congr 1; push_cast; ring
  have hhalf : fourier (1 : ℤ) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = -1 := by
    rw [fourier_coe_apply]
    have harg : 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        ↑Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hmul, hhalf, mul_neg_one]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `primeBlockSum_sub_eq_ratPoly` and `fourier_two_add_half` at `S = {2}, B = 2`. -/
example :
    (∀ t : ℝ, ((primeBlockSum {2} (fun _ => 1) (fun _ => 1) t - 0 : ℝ) : ℂ) =
      ratPoly (2 ^ 2) (2 ^ 2) (primeBlockShiftCoeff {2} (fun _ => 1) (fun _ => 1) 0) t) ∧
    fourier (2 : ℤ) ((0 : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
      fourier (2 : ℤ) (0 : AddCircle (1 : ℝ)) :=
  ⟨fun t => primeBlockSum_sub_eq_ratPoly (B := 2) (by norm_num)
    (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
    (fun _ => 1) (fun _ => 1) 0 t,
   fourier_two_add_half 0⟩

end MicroWindow.SeamAB
