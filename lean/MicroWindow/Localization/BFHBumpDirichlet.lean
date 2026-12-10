/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.RatSteinhaus
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/-!
# companion Localization — Rational Dirichlet-Polynomial & Steinhaus Evaluation Bridges

100% pure-Mathlib bridges turning polynomial bumps of real prime-block sums into exact
reduced rational Dirichlet polynomials `ratPoly` (`F141RationalMVT.RatDefs`) with matching
Steinhaus random models `steinhausRatPoly` (`F141RationalMVT.RatSteinhaus`):
1. `steinhausRatPoly_mul`: exact multiplicativity of `steinhausRatPoly` matching `ratPoly_mul_ratPoly`.
2. `ratPoly_enlarge` & `steinhausRatPoly_enlarge`: monotone size enlargement.
3. `ratPoly_eval_poly` & `steinhausRatPoly_eval_poly`: for any real polynomial `D : Polynomial ℝ`
   and real-valued `ratPoly B B c`, `D(ratPoly B B c t)` is a `ratPoly (B ^ D.natDegree) (B ^ D.natDegree)`
   with identical Steinhaus model `D(steinhausRatPoly M B B c ω)`.
4. `primeRealSum_sub_eq_ratPoly` & `poly_eval_primeRealSum_eq_ratPoly`: real prime sums
   `Re(∑_{p ∈ S} v_p p^{-it}) - u` (size `(B, B)`) and their polynomial evaluations `D(Y(t) - u)`
   as `ratPoly`s with exact Steinhaus compatibility.
5. `fin_prod_ratPoly` & `prod_Q_mul_bumps_eq_ratPoly`: product `Q(t) * ∏_{i : Fin ℓ} D_i(Y_i(t) - u_i)`
   has exact numerator `≤ X_Q * ∏ B_i^{d_i}` and denominator `≤ ∏ B_i^{d_i}` with exact Steinhaus compatibility.
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate
open Complex Real Finset Polynomial
open MicroWindow.RationalMVT

namespace MicroWindow.Localization

noncomputable section

/-! ## 1. Basic `ratPoly` & `steinhausRatPoly` Algebra and Multiplicativity -/

/-- Constant coefficient supported at `(1, 1)`. -/
def ratConstCoeff (a : ℂ) (r : ℕ × ℕ) : ℂ :=
  if r = (1, 1) then a else 0

/-- Padding coefficients from `ratSet X₁ X₂` to a larger `ratSet Y₁ Y₂`. -/
def ratPad (X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) (r : ℕ × ℕ) : ℂ :=
  if r ∈ ratSet X₁ X₂ then c r else 0

lemma one_one_mem_ratSet {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) :
    (1, 1) ∈ ratSet X₁ X₂ :=
  mem_ratSet.mpr ⟨⟨le_rfl, hX₁⟩, ⟨le_rfl, hX₂⟩, Nat.coprime_one_left 1⟩

lemma ratSet_subset_of_le {X₁ X₂ Y₁ Y₂ : ℕ} (h₁ : X₁ ≤ Y₁) (h₂ : X₂ ≤ Y₂) :
    ratSet X₁ X₂ ⊆ ratSet Y₁ Y₂ := by
  intro r hr
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, hcop⟩ := mem_ratSet.mp hr
  exact mem_ratSet.mpr ⟨⟨h1a, h1b.trans h₁⟩, ⟨h2a, h2b.trans h₂⟩, hcop⟩

lemma ratPoly_const {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) (a : ℂ) (t : ℝ) :
    ratPoly X₁ X₂ (ratConstCoeff a) t = a := by
  unfold ratPoly ratConstCoeff
  rw [Finset.sum_eq_single (1, 1)]
  · simp [ratVal]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (one_one_mem_ratSet hX₁ hX₂) h

lemma steinhausRat_one_one (M : ℕ) (ω : SteinhausSpace M) :
    steinhausRat M (1, 1) ω = 1 := by
  unfold steinhausRat ratPrimeExp
  simp

lemma steinhausRatPoly_const {M X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) (a : ℂ)
    (ω : SteinhausSpace M) :
    steinhausRatPoly M X₁ X₂ (ratConstCoeff a) ω = a := by
  unfold steinhausRatPoly ratConstCoeff
  rw [Finset.sum_eq_single (1, 1)]
  · simp [steinhausRat_one_one]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (one_one_mem_ratSet hX₁ hX₂) h

lemma ratPoly_add (X₁ X₂ : ℕ) (c d : ℕ × ℕ → ℂ) (t : ℝ) :
    ratPoly X₁ X₂ c t + ratPoly X₁ X₂ d t = ratPoly X₁ X₂ (fun r => c r + d r) t := by
  unfold ratPoly; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma steinhausRatPoly_add (M X₁ X₂ : ℕ) (c d : ℕ × ℕ → ℂ) (ω : SteinhausSpace M) :
    steinhausRatPoly M X₁ X₂ c ω + steinhausRatPoly M X₁ X₂ d ω =
      steinhausRatPoly M X₁ X₂ (fun r => c r + d r) ω := by
  unfold steinhausRatPoly; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ratPoly_smul (X₁ X₂ : ℕ) (a : ℂ) (c : ℕ × ℕ → ℂ) (t : ℝ) :
    a * ratPoly X₁ X₂ c t = ratPoly X₁ X₂ (fun r => a * c r) t := by
  unfold ratPoly; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma steinhausRatPoly_smul (M X₁ X₂ : ℕ) (a : ℂ) (c : ℕ × ℕ → ℂ) (ω : SteinhausSpace M) :
    a * steinhausRatPoly M X₁ X₂ c ω = steinhausRatPoly M X₁ X₂ (fun r => a * c r) ω := by
  unfold steinhausRatPoly; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma ratPoly_enlarge {X₁ X₂ Y₁ Y₂ : ℕ} (h₁ : X₁ ≤ Y₁) (h₂ : X₂ ≤ Y₂) (c : ℕ × ℕ → ℂ) (t : ℝ) :
    ratPoly X₁ X₂ c t = ratPoly Y₁ Y₂ (ratPad X₁ X₂ c) t := by
  unfold ratPoly ratPad
  rw [← Finset.sum_subset (ratSet_subset_of_le h₁ h₂)]
  · exact Finset.sum_congr rfl fun r hr => by simp [hr]
  · intro r _ hr; simp [hr]

lemma steinhausRatPoly_enlarge {M X₁ X₂ Y₁ Y₂ : ℕ} (h₁ : X₁ ≤ Y₁) (h₂ : X₂ ≤ Y₂)
    (c : ℕ × ℕ → ℂ) (ω : SteinhausSpace M) :
    steinhausRatPoly M X₁ X₂ c ω = steinhausRatPoly M Y₁ Y₂ (ratPad X₁ X₂ c) ω := by
  unfold steinhausRatPoly ratPad
  rw [← Finset.sum_subset (ratSet_subset_of_le h₁ h₂)]
  · exact Finset.sum_congr rfl fun r hr => by simp [hr]
  · intro r _ hr; simp [hr]

/-- Signed prime exponents are invariant under `ratReduce` and additive under multiplication. -/
lemma ratPrimeExp_ratReduce {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (q : ℕ) :
    ratPrimeExp (ratReduce m n) q = (m.factorization q : ℤ) - (n.factorization q : ℤ) := by
  set g := Nat.gcd m n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hmg : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hng : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hm_div : m / g ≠ 0 := fun h => by rw [h, mul_zero] at hmg; omega
  have hn_div : n / g ≠ 0 := fun h => by rw [h, mul_zero] at hng; omega
  have hfm : m.factorization q = g.factorization q + (m / g).factorization q := by
    conv_lhs => rw [← hmg]
    rw [Nat.factorization_mul hg.ne' hm_div]; rfl
  have hfn : n.factorization q = g.factorization q + (n / g).factorization q := by
    conv_lhs => rw [← hng]
    rw [Nat.factorization_mul hg.ne' hn_div]; rfl
  unfold ratPrimeExp ratReduce
  change ((m / g).factorization q : ℤ) - ((n / g).factorization q : ℤ) =
    (m.factorization q : ℤ) - (n.factorization q : ℤ)
  omega

lemma steinhausRat_ratReduce_mul (M : ℕ) {r₁ r₂ : ℕ × ℕ}
    (hm₁ : 0 < r₁.1) (hn₁ : 0 < r₁.2) (hm₂ : 0 < r₂.1) (hn₂ : 0 < r₂.2)
    (ω : SteinhausSpace M) :
    steinhausRat M (ratReduce (r₁.1 * r₂.1) (r₁.2 * r₂.2)) ω =
      steinhausRat M r₁ ω * steinhausRat M r₂ ω := by
  unfold steinhausRat
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← fourier_add]
  congr 1
  rw [ratPrimeExp_ratReduce (Nat.mul_pos hm₁ hm₂) (Nat.mul_pos hn₁ hn₂),
    Nat.factorization_mul hm₁.ne' hm₂.ne', Nat.factorization_mul hn₁.ne' hn₂.ne']
  simp only [Finsupp.coe_add, Pi.add_apply, ratPrimeExp]
  push_cast; ring

/-- **Steinhaus Multiplicativity Bridge:** `steinhausRatPoly` is strictly multiplicative under
`ratPolyMulCoeff`, matching `ratPoly_mul_ratPoly` identically! -/
theorem steinhausRatPoly_mul (M X₁ X₂ Y₁ Y₂ : ℕ) (c d : ℕ × ℕ → ℂ) (ω : SteinhausSpace M) :
    steinhausRatPoly M X₁ X₂ c ω * steinhausRatPoly M Y₁ Y₂ d ω =
      steinhausRatPoly M (X₁ * Y₁) (X₂ * Y₂) (ratPolyMulCoeff X₁ X₂ Y₁ Y₂ c d) ω := by
  unfold steinhausRatPoly
  rw [Finset.sum_mul]
  have hprod : (∑ r₁ ∈ ratSet X₁ X₂,
        c r₁ * steinhausRat M r₁ ω * ∑ r₂ ∈ ratSet Y₁ Y₂, d r₂ * steinhausRat M r₂ ω) =
      ∑ p ∈ ratSet X₁ X₂ ×ˢ ratSet Y₁ Y₂,
        (c p.1 * d p.2) * steinhausRat M (ratReduce (p.1.1 * p.2.1) (p.1.2 * p.2.2)) ω := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
    rw [steinhausRat_ratReduce_mul M (ratSet_pos_fst hr₁) (ratSet_pos_snd hr₁)
      (ratSet_pos_fst hr₂) (ratSet_pos_snd hr₂) ω]
    ring
  rw [hprod]
  have hmaps : ∀ p ∈ ratSet X₁ X₂ ×ˢ ratSet Y₁ Y₂,
      ratReduce (p.1.1 * p.2.1) (p.1.2 * p.2.2) ∈ ratSet (X₁ * Y₁) (X₂ * Y₂) := by
    intro p hp
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hp
    exact ratReduce_mem_ratSet
      (Nat.mul_pos (ratSet_pos_fst hr₁) (ratSet_pos_fst hr₂))
      (Nat.mul_le_mul (ratSet_le_fst hr₁) (ratSet_le_fst hr₂))
      (Nat.mul_pos (ratSet_pos_snd hr₁) (ratSet_pos_snd hr₂))
      (Nat.mul_le_mul (ratSet_le_snd hr₁) (ratSet_le_snd hr₂))
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := ratSet X₁ X₂ ×ˢ ratSet Y₁ Y₂)
    (t := ratSet (X₁ * Y₁) (X₂ * Y₂))
    (g := fun p : (ℕ × ℕ) × (ℕ × ℕ) => ratReduce (p.1.1 * p.2.1) (p.1.2 * p.2.2))
    (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
      (c p.1 * d p.2) * steinhausRat M (ratReduce (p.1.1 * p.2.1) (p.1.2 * p.2.2)) ω)
    hmaps
  refine hfib.symm.trans (Finset.sum_congr rfl fun r _ => ?_)
  unfold ratPolyMulCoeff
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]

/-! ## 2. Powers & Polynomial Evaluation of `ratPoly` -/

/-- Recursive reduced-rational coefficients for `(ratPoly B B c) ^ k`. -/
def ratPolyPowCoeff (B : ℕ) (c : ℕ × ℕ → ℂ) : ℕ → (ℕ × ℕ → ℂ)
  | 0 => ratConstCoeff 1
  | k + 1 => ratPolyMulCoeff (B ^ k) (B ^ k) B B (ratPolyPowCoeff B c k) c

lemma ratPoly_pow {B : ℕ} (_hB : 1 ≤ B) (c : ℕ × ℕ → ℂ) (k : ℕ) (t : ℝ) :
    (ratPoly B B c t) ^ k = ratPoly (B ^ k) (B ^ k) (ratPolyPowCoeff B c k) t := by
  induction k with
  | zero =>
    simp only [pow_zero, ratPolyPowCoeff]
    exact (ratPoly_const le_rfl le_rfl 1 t).symm
  | succ k ih =>
    rw [pow_succ, ih, ratPoly_mul_ratPoly]
    rfl

lemma steinhausRatPoly_pow (M : ℕ) {B : ℕ} (_hB : 1 ≤ B) (c : ℕ × ℕ → ℂ) (k : ℕ)
    (ω : SteinhausSpace M) :
    (steinhausRatPoly M B B c ω) ^ k =
      steinhausRatPoly M (B ^ k) (B ^ k) (ratPolyPowCoeff B c k) ω := by
  induction k with
  | zero =>
    simp only [pow_zero, ratPolyPowCoeff]
    exact (steinhausRatPoly_const le_rfl le_rfl 1 ω).symm
  | succ k ih =>
    rw [pow_succ, ih, steinhausRatPoly_mul]
    rfl

/-- Reduced-rational coefficients of `D.eval (ratPoly B B c)` of size `(B ^ D.natDegree, B ^ D.natDegree)`. -/
def ratPolyEvalCoeff (D : Polynomial ℝ) (B : ℕ) (c : ℕ × ℕ → ℂ) (r : ℕ × ℕ) : ℂ :=
  ∑ k ∈ Finset.range (D.natDegree + 1),
    ((D.coeff k : ℝ) : ℂ) * ratPad (B ^ k) (B ^ k) (ratPolyPowCoeff B c k) r

/-- **Polynomial Evaluation Bridge (Deterministic):** For any real polynomial `D` and `1 ≤ B`,
`∑_{k=0}^{deg D} (D.coeff k) * (ratPoly B B c t)^k` equals
`ratPoly (B ^ D.natDegree) (B ^ D.natDegree) (ratPolyEvalCoeff D B c) t`. -/
theorem ratPoly_eval_poly (D : Polynomial ℝ) {B : ℕ} (hB : 1 ≤ B) (c : ℕ × ℕ → ℂ) (t : ℝ) :
    (D.map (algebraMap ℝ ℂ)).eval (ratPoly B B c t) =
      ratPoly (B ^ D.natDegree) (B ^ D.natDegree) (ratPolyEvalCoeff D B c) t := by
  have hsum : (D.map (algebraMap ℝ ℂ)).eval (ratPoly B B c t) =
      ∑ k ∈ Finset.range (D.natDegree + 1), ((D.coeff k : ℝ) : ℂ) * (ratPoly B B c t) ^ k := by
    rw [Polynomial.eval_eq_sum_range' (n := D.natDegree + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    exact Finset.sum_congr rfl fun k _ => by simp
  rw [hsum]
  symm
  conv_lhs => unfold ratPoly ratPolyEvalCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ D.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow_le : B ^ k ≤ B ^ D.natDegree := Nat.pow_le_pow_right hB hk_le
  rw [ratPoly_pow hB c k t, ratPoly_enlarge hpow_le hpow_le]
  unfold ratPoly
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Polynomial Evaluation Bridge (Steinhaus):** Identical coefficients give
`(D.map ofReal).eval (steinhausRatPoly M B B c ω) = steinhausRatPoly M (B ^ D.natDegree) (B ^ D.natDegree) ...`. -/
theorem steinhausRatPoly_eval_poly (M : ℕ) (D : Polynomial ℝ) {B : ℕ} (hB : 1 ≤ B)
    (c : ℕ × ℕ → ℂ) (ω : SteinhausSpace M) :
    (D.map (algebraMap ℝ ℂ)).eval (steinhausRatPoly M B B c ω) =
      steinhausRatPoly M (B ^ D.natDegree) (B ^ D.natDegree) (ratPolyEvalCoeff D B c) ω := by
  have hsum : (D.map (algebraMap ℝ ℂ)).eval (steinhausRatPoly M B B c ω) =
      ∑ k ∈ Finset.range (D.natDegree + 1),
        ((D.coeff k : ℝ) : ℂ) * (steinhausRatPoly M B B c ω) ^ k := by
    rw [Polynomial.eval_eq_sum_range' (n := D.natDegree + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    exact Finset.sum_congr rfl fun k _ => by simp
  rw [hsum]
  symm
  conv_lhs => unfold steinhausRatPoly ratPolyEvalCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ D.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow_le : B ^ k ≤ B ^ D.natDegree := Nat.pow_le_pow_right hB hk_le
  rw [steinhausRatPoly_pow M hB c k ω, steinhausRatPoly_enlarge hpow_le hpow_le]
  unfold steinhausRatPoly
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma eval_map_ofReal (D : Polynomial ℝ) (x : ℝ) :
    (D.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((D.eval x : ℝ) : ℂ) := by
  simpa using (Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := D) (x := x)).symm.symm

/-! ## 3. Real Prime-Block Sums `Y(t) = Re(∑_{p ∈ S} (v_p p^{-it} + w_p p^{-2it}))` -/

/-- Real prime-block Dirichlet sum `Y(t) = Re(∑_{p ∈ S} (v_p p^{-it} + w_p p^{-2it}))`. -/
def primeBlockSum (S : Finset ℕ) (v w : ℕ → ℂ) (t : ℝ) : ℝ :=
  (∑ p ∈ S, (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) +
    w p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)))).re

/-- Pure linear prime sum `Re(∑_{p ∈ S} v_p p^{-it})`. -/
def primeRealSum (S : Finset ℕ) (v : ℕ → ℂ) (t : ℝ) : ℝ :=
  primeBlockSum S v (fun _ => 0) t

/-- Steinhaus random model of `primeBlockSum S v w`. -/
def steinhausPrimeBlockSum (M : ℕ) (S : Finset ℕ) (hS : S ⊆ primesUpTo M) (v w : ℕ → ℂ)
    (ω : SteinhausSpace M) : ℝ :=
  (∑ p ∈ S.attach,
    (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hS p.2⟩) +
      w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hS p.2⟩))).re

/-- Steinhaus random model of `primeRealSum S v`. -/
def steinhausPrimeRealSum (M : ℕ) (S : Finset ℕ) (hS : S ⊆ primesUpTo M) (v : ℕ → ℂ)
    (ω : SteinhausSpace M) : ℝ :=
  steinhausPrimeBlockSum M S hS v (fun _ => 0) ω

/-- Reduced-rational coefficients of `primeRealSum S v t - u` of size `(B, B)`. -/
def primeShiftCoeff (S : Finset ℕ) (v : ℕ → ℂ) (u : ℝ) (r : ℕ × ℕ) : ℂ :=
  (if r = (1, 1) then (-(u : ℂ)) else 0) +
  (if r.2 = 1 ∧ r.1 ∈ S then (1 / 2 : ℂ) * v r.1 else 0) +
  (if r.1 = 1 ∧ r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (v r.2) else 0)

private lemma cpow_inv_eq_conj {n : ℕ} (hn : 0 < n) (t : ℝ) :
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

private lemma steinhausRat_prime_pow (M : ℕ) {p : ℕ} (hp : p ∈ primesUpTo M) (k : ℕ)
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

/-- Exact deterministic bridge: `primeRealSum S v t - u` equals `ratPoly B B (primeShiftCoeff S v u) t`. -/
theorem primeRealSum_sub_eq_ratPoly {B : ℕ} (hB : 1 ≤ B) {S : Finset ℕ}
    (hS : S ⊆ primesUpTo B) (v : ℕ → ℂ) (u t : ℝ) :
    ((primeRealSum S v t - u : ℝ) : ℂ) = ratPoly B B (primeShiftCoeff S v u) t := by
  unfold primeRealSum primeBlockSum ratPoly primeShiftCoeff
  simp only [zero_mul, add_zero]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 : (∑ r ∈ ratSet B B, (if r = (1, 1) then (-(u : ℂ)) else 0) *
      ((ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I))) = -(u : ℂ) := by
    rw [Finset.sum_eq_single (1, 1)]
    · simp [ratVal]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (one_one_mem_ratSet hB hB) h
  have h2 : (∑ r ∈ ratSet B B, (if r.2 = 1 ∧ r.1 ∈ S then (1 / 2 : ℂ) * v r.1 else 0) *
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
        ⟨⟨hp_pr.one_lt.le, hpB⟩, ⟨le_rfl, hB⟩, Nat.coprime_one_right p⟩, rfl, hp⟩, rfl⟩
    · intro r hr
      have hr2 : r.2 = 1 := (Finset.mem_filter.mp hr).2.1
      have hval : ratVal r = (r.1 : ℝ) := by unfold ratVal; rw [hr2]; simp
      rw [hval]; push_cast; ring
  have h3 : (∑ r ∈ ratSet B B, (if r.1 = 1 ∧ r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (v r.2) else 0) *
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
        ⟨⟨le_rfl, hB⟩, ⟨hp_pr.one_lt.le, hpB⟩, Nat.coprime_one_left p⟩, rfl, hp⟩, rfl⟩
    · intro r hr
      have hr1 : r.1 = 1 := (Finset.mem_filter.mp hr).2.1
      have hr2pos : 0 < r.2 := (mem_primesUpTo.mp (hS (Finset.mem_filter.mp hr).2.2)).2.pos
      have hpair : r = (1, r.2) := Prod.ext hr1 rfl
      conv_lhs => rw [hpair]
      rw [cpow_inv_eq_conj hr2pos t, map_mul]; ring
  rw [h1, h2, h3, add_assoc, ← Finset.sum_add_distrib]
  have hre : ((∑ p ∈ S, v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))).re : ℂ) =
      ∑ p ∈ S, ((1 / 2 : ℂ) * (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I))) +
        (1 / 2 : ℂ) * starRingEnd ℂ (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)))) := by
    rw [Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hconj := Complex.add_conj (v p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)))
    push_cast at hconj
    linear_combination (1 / 2 : ℂ) * hconj.symm
  rw [Complex.ofReal_sub, hre]; ring

/-- Exact Steinhaus bridge: `steinhausPrimeRealSum M S hS v ω - u` equals
`steinhausRatPoly M B B (primeShiftCoeff S v u) ω`. -/
theorem steinhausPrimeRealSum_sub_eq_ratPoly {M B : ℕ} (hB : 1 ≤ B) (hBM : B ≤ M)
    {S : Finset ℕ} (hS : S ⊆ primesUpTo B) (v : ℕ → ℂ) (u : ℝ) (ω : SteinhausSpace M) :
    have hSM : S ⊆ primesUpTo M := fun _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS hp)).1.trans hBM, (mem_primesUpTo.mp (hS hp)).2⟩
    ((steinhausPrimeRealSum M S hSM v ω - u : ℝ) : ℂ) =
      steinhausRatPoly M B B (primeShiftCoeff S v u) ω := by
  intro hSM
  unfold steinhausPrimeRealSum steinhausPrimeBlockSum steinhausRatPoly primeShiftCoeff
  simp only [zero_mul, add_zero]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 : (∑ r ∈ ratSet B B, (if r = (1, 1) then (-(u : ℂ)) else 0) *
      steinhausRat M r ω) = -(u : ℂ) := by
    rw [Finset.sum_eq_single (1, 1)]
    · simp [steinhausRat_one_one]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (one_one_mem_ratSet hB hB) h
  have h2 : (∑ r ∈ ratSet B B, (if r.2 = 1 ∧ r.1 ∈ S then (1 / 2 : ℂ) * v r.1 else 0) *
      steinhausRat M r ω) =
      ∑ p ∈ S.attach, (1 / 2 : ℂ) * (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩)) := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have hfst : r₁.1 = r₂.1 := congrArg Subtype.val heq
      exact Prod.ext hfst (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1])
    · intro p _
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS p.2)
      refine ⟨(p.1, 1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨hp_pr.one_lt.le, hpB⟩, ⟨le_rfl, hB⟩, Nat.coprime_one_right p.1⟩, rfl, p.2⟩, rfl⟩
    · intro r hr
      have hr2 : r.2 = 1 := (Finset.mem_filter.mp hr).2.1
      have hrp : r.1 ∈ S := (Finset.mem_filter.mp hr).2.2
      have hpair : r = (r.1 ^ 1, 1) := Prod.ext (by simp) hr2
      conv_lhs => rw [hpair]
      rw [(steinhausRat_prime_pow M (hSM hrp) 1 ω).1]
      simp only [Nat.cast_one]; ring
  have h3 : (∑ r ∈ ratSet B B,
      (if r.1 = 1 ∧ r.2 ∈ S then (1 / 2 : ℂ) * starRingEnd ℂ (v r.2) else 0) *
        steinhausRat M r ω) =
      ∑ p ∈ S.attach, (1 / 2 : ℂ) * starRingEnd ℂ (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩)) := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r hr => ⟨r.2, (Finset.mem_filter.mp hr).2.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro r₁ hr₁ r₂ hr₂ heq
      have hsnd : r₁.2 = r₂.2 := congrArg Subtype.val heq
      exact Prod.ext (by rw [(Finset.mem_filter.mp hr₁).2.1, (Finset.mem_filter.mp hr₂).2.1]) hsnd
    · intro p _
      obtain ⟨hpB, hp_pr⟩ := mem_primesUpTo.mp (hS p.2)
      refine ⟨(1, p.1), Finset.mem_filter.mpr ⟨mem_ratSet.mpr
        ⟨⟨le_rfl, hB⟩, ⟨hp_pr.one_lt.le, hpB⟩, Nat.coprime_one_left p.1⟩, rfl, p.2⟩, rfl⟩
    · intro r hr
      have hr1 : r.1 = 1 := (Finset.mem_filter.mp hr).2.1
      have hrp : r.2 ∈ S := (Finset.mem_filter.mp hr).2.2
      have hpair : r = (1, r.2 ^ 1) := Prod.ext hr1 (by simp)
      conv_lhs => rw [hpair]
      rw [(steinhausRat_prime_pow M (hSM hrp) 1 ω).2, map_mul]
      simp only [Nat.cast_one]; ring
  rw [h1, h2, h3, add_assoc, ← Finset.sum_add_distrib]
  have hre : ((∑ p ∈ S.attach, v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩)).re : ℂ) =
      ∑ p ∈ S.attach, ((1 / 2 : ℂ) * (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩)) +
        (1 / 2 : ℂ) * starRingEnd ℂ (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩))) := by
    rw [Complex.re_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hconj := Complex.add_conj (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hSM p.2⟩))
    push_cast at hconj
    linear_combination (1 / 2 : ℂ) * hconj.symm
  rw [Complex.ofReal_sub, hre]; ring

/-- **Single-Block Polynomial Bump Bridge:** Evaluating `D : Polynomial ℝ` on `primeRealSum S v t - u`
produces an exact `ratPoly (B ^ D.natDegree) (B ^ D.natDegree)` with matching Steinhaus model! -/
theorem poly_eval_primeRealSum_eq_ratPoly {M B : ℕ} (hB : 1 ≤ B) (hBM : B ≤ M)
    {S : Finset ℕ} (hS : S ⊆ primesUpTo B) (v : ℕ → ℂ) (u : ℝ) (D : Polynomial ℝ) :
    have hSM : S ⊆ primesUpTo M := fun _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS hp)).1.trans hBM, (mem_primesUpTo.mp (hS hp)).2⟩
    let c := ratPolyEvalCoeff D B (primeShiftCoeff S v u)
    (∀ t : ℝ, ((D.eval (primeRealSum S v t - u) : ℝ) : ℂ) =
        ratPoly (B ^ D.natDegree) (B ^ D.natDegree) c t) ∧
    (∀ ω : SteinhausSpace M, ((D.eval (steinhausPrimeRealSum M S hSM v ω - u) : ℝ) : ℂ) =
        steinhausRatPoly M (B ^ D.natDegree) (B ^ D.natDegree) c ω) := by
  intro hSM c
  refine ⟨fun t => ?_, fun ω => ?_⟩
  · rw [← eval_map_ofReal, primeRealSum_sub_eq_ratPoly hB hS v u t]
    exact ratPoly_eval_poly D hB (primeShiftCoeff S v u) t
  · rw [← eval_map_ofReal, steinhausPrimeRealSum_sub_eq_ratPoly hB hBM hS v u ω]
    exact steinhausRatPoly_eval_poly M D hB (primeShiftCoeff S v u) ω

/-! ## 4. Multi-Block Product `Q(t) * ∏_{i : Fin ℓ} D_i(Y_i(t) - u_i)` Bridge -/

/-- Ordinary Dirichlet polynomial `Q(t) = ∑_{n ∈ Icc 1 X_Q} q n * n^{-it}` as a `ratPoly X_Q 1`. -/
def dirichletToRatCoeff (q : ℕ → ℂ) (r : ℕ × ℕ) : ℂ :=
  if r.2 = 1 then q r.1 else 0

lemma dirichletPoly_eq_ratPoly {X_Q : ℕ} (q : ℕ → ℂ) (t : ℝ) :
    (∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      ratPoly X_Q 1 (dirichletToRatCoeff q) t := by
  unfold ratPoly dirichletToRatCoeff
  refine Finset.sum_bij (fun n _ => (n, 1)) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    exact mem_ratSet.mpr ⟨⟨hn1, hnX⟩, ⟨le_rfl, le_rfl⟩, Nat.coprime_one_right n⟩
  · intro n₁ _ n₂ _ h; exact congrArg Prod.fst h
  · intro r hr
    obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, _⟩ := mem_ratSet.mp hr
    have hr2 : r.2 = 1 := by omega
    exact ⟨r.1, Finset.mem_Icc.mpr ⟨h1a, h1b⟩, Prod.ext rfl hr2.symm⟩
  · intro n _
    simp [ratVal]

/-- Steinhaus random model of an ordinary Dirichlet polynomial `Q`. -/
def steinhausDirichletPoly (M X_Q : ℕ) (q : ℕ → ℂ) (ω : SteinhausSpace M) : ℂ :=
  steinhausRatPoly M X_Q 1 (dirichletToRatCoeff q) ω

/-- **Finite Product of `ratPoly`s with Matching Steinhaus Models:**
For any `ℓ : ℕ`, sizes `N : Fin ℓ → ℕ` (`1 ≤ N i`), and coefficients `c : Fin ℓ → (ℕ × ℕ → ℂ)`,
there exists a single coefficient function `C_prod : ℕ × ℕ → ℂ` such that the product
`∏ i : Fin ℓ, ratPoly (N i) (N i) (c i) t` equals `ratPoly (∏ i, N i) (∏ i, N i) C_prod t`
AND simultaneously for the Steinhaus model! -/
theorem fin_prod_ratPoly {ℓ M : ℕ} (N : Fin ℓ → ℕ) (hN : ∀ i, 1 ≤ N i)
    (c : Fin ℓ → (ℕ × ℕ → ℂ)) :
    ∃ C_prod : ℕ × ℕ → ℂ,
      (∀ t : ℝ, (∏ i : Fin ℓ, ratPoly (N i) (N i) (c i) t) =
          ratPoly (∏ i : Fin ℓ, N i) (∏ i : Fin ℓ, N i) C_prod t) ∧
      (∀ ω : SteinhausSpace M, (∏ i : Fin ℓ, steinhausRatPoly M (N i) (N i) (c i) ω) =
          steinhausRatPoly M (∏ i : Fin ℓ, N i) (∏ i : Fin ℓ, N i) C_prod ω) := by
  induction ℓ with
  | zero =>
    refine ⟨ratConstCoeff 1, fun t => ?_, fun ω => ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact (ratPoly_const le_rfl le_rfl 1 t).symm
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact (steinhausRatPoly_const le_rfl le_rfl 1 ω).symm
  | succ k ih =>
    obtain ⟨C_tail, hdet_tail, hst_tail⟩ :=
      ih (fun i => N i.succ) (fun i => hN i.succ) (fun i => c i.succ)
    refine ⟨ratPolyMulCoeff (N 0) (N 0) (∏ i : Fin k, N i.succ) (∏ i : Fin k, N i.succ) (c 0) C_tail,
      fun t => ?_, fun ω => ?_⟩
    · rw [Fin.prod_univ_succ, hdet_tail t, ratPoly_mul_ratPoly, ← Fin.prod_univ_succ]
    · rw [Fin.prod_univ_succ, hst_tail ω, steinhausRatPoly_mul, ← Fin.prod_univ_succ]

/-- **Master Multi-Block Product Bridge (`Q(t) * ∏_{i=1}^ℓ D_i(Y_i(t) - u_i)`):**
For any ordinary Dirichlet polynomial `Q` of length `X_Q ≥ 1` and `ℓ` prime-block polynomial bumps
`D_i(Y_i(t) - u_i)` on `S_i ⊆ primesUpTo (B_i)` (`1 ≤ B_i ≤ M`), the full product
`H(t) = Q(t) * ∏_{i : Fin ℓ} D_i(Y_i(t) - u_i)` is an exact `ratPoly (X_Q * N_prod) N_prod c_H t`
where `N_prod = ∏ i, (B_i) ^ (D_i).natDegree`, with identical Steinhaus model
`steinhausRatPoly M (X_Q * N_prod) N_prod c_H ω = Q̂(ω) * ∏ i, D_i(Ŷ_i(ω) - u_i)`! -/
theorem prod_Q_mul_bumps_eq_ratPoly {ℓ M X_Q : ℕ} (q : ℕ → ℂ)
    (B : Fin ℓ → ℕ) (hB : ∀ i, 1 ≤ B i) (hBM : ∀ i, B i ≤ M)
    (S : Fin ℓ → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo (B i))
    (v : Fin ℓ → ℕ → ℂ) (u : Fin ℓ → ℝ) (D : Fin ℓ → Polynomial ℝ) :
    let hSM : ∀ i, S i ⊆ primesUpTo M := fun i _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i),
        (mem_primesUpTo.mp (hS i hp)).2⟩
    let N_prod : ℕ := ∏ i : Fin ℓ, (B i) ^ (D i).natDegree
    ∃ c_H : ℕ × ℕ → ℂ,
      (∀ t : ℝ,
        (∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) *
          (∏ i : Fin ℓ, (((D i).eval (primeRealSum (S i) (v i) t - u i) : ℝ) : ℂ)) =
        ratPoly (X_Q * N_prod) N_prod c_H t) ∧
      (∀ ω : SteinhausSpace M,
        steinhausDirichletPoly M X_Q q ω *
          (∏ i : Fin ℓ, (((D i).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) : ℝ) : ℂ)) =
        steinhausRatPoly M (X_Q * N_prod) N_prod c_H ω) := by
  intro hSM N_prod
  let N : Fin ℓ → ℕ := fun i => (B i) ^ (D i).natDegree
  have hN : ∀ i, 1 ≤ N i := fun i => Nat.one_le_pow _ _ (hB i)
  let c_blk : Fin ℓ → (ℕ × ℕ → ℂ) := fun i =>
    ratPolyEvalCoeff (D i) (B i) (primeShiftCoeff (S i) (v i) (u i))
  obtain ⟨C_prod, hdet_prod, hst_prod⟩ := fin_prod_ratPoly (M := M) N hN c_blk
  refine ⟨ratPolyMulCoeff X_Q 1 N_prod N_prod (dirichletToRatCoeff q) C_prod, fun t => ?_, fun ω => ?_⟩
  · have hblk : ∀ i : Fin ℓ, (((D i).eval (primeRealSum (S i) (v i) t - u i) : ℝ) : ℂ) =
        ratPoly (N i) (N i) (c_blk i) t := fun i =>
      (poly_eval_primeRealSum_eq_ratPoly (hB i) (hBM i) (hS i) (v i) (u i) (D i)).1 t
    simp_rw [hblk, hdet_prod t, dirichletPoly_eq_ratPoly]
    rw [ratPoly_mul_ratPoly, one_mul]
  · have hblk : ∀ i : Fin ℓ,
        (((D i).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) : ℝ) : ℂ) =
        steinhausRatPoly M (N i) (N i) (c_blk i) ω := fun i =>
      (poly_eval_primeRealSum_eq_ratPoly (hB i) (hBM i) (hS i) (v i) (u i) (D i)).2 ω
    simp_rw [hblk, hst_prod ω]
    unfold steinhausDirichletPoly
    rw [steinhausRatPoly_mul, one_mul]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: linear polynomial `D(z) = z` evaluated on a prime sum at `p = 2` (`B = 2`)
matches `ratPoly 2 2` and `steinhausRatPoly 2 2 2` identically. -/
example :
    ∃ c : ℕ × ℕ → ℂ,
      (∀ t : ℝ, (((Polynomial.X : Polynomial ℝ).eval (primeRealSum {2} (fun _ => 1) t - 0) : ℝ) : ℂ) =
          ratPoly (2 ^ (Polynomial.X : Polynomial ℝ).natDegree)
            (2 ^ (Polynomial.X : Polynomial ℝ).natDegree) c t) ∧
      (∀ ω : SteinhausSpace 2,
        (((Polynomial.X : Polynomial ℝ).eval (steinhausPrimeRealSum 2 {2}
            (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
            (fun _ => 1) ω - 0) : ℝ) : ℂ) =
          steinhausRatPoly 2 (2 ^ (Polynomial.X : Polynomial ℝ).natDegree)
            (2 ^ (Polynomial.X : Polynomial ℝ).natDegree) c ω) :=
  ⟨_, poly_eval_primeRealSum_eq_ratPoly (M := 2) (B := 2) (by norm_num) le_rfl
    (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
    (fun _ => 1) 0 (Polynomial.X : Polynomial ℝ)⟩

end MicroWindow.Localization
