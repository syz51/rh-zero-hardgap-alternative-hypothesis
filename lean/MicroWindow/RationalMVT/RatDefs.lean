/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# companion Theorem 3 — Reduced Rational Sets, Rational Dirichlet Polynomials & Product Bridges

Pure-Mathlib definitions and algebraic reductions for Theorem 3 of `companion` (`this-series`):
1. `ratSet X₁ X₂`: the finite set of reduced positive rational pairs `(m, n)` with
   `1 ≤ m ≤ X₁`, `1 ≤ n ≤ X₂`, `Nat.Coprime m n`.
2. `ratVal r = m / n`, `ratPoly X₁ X₂ c t = ∑_{r ∈ ratSet X₁ X₂} c r * (ratVal r)^{-i t}`,
   and diagonal energy `ratDiag X₁ X₂ c = ∑_{r ∈ ratSet X₁ X₂} ‖c r‖²`.
3. `dirichletPoly_mul_conj_eq_ratPoly` and `ratPoly_mul_ratPoly`: exact product reductions
   into reduced rational Dirichlet polynomials (bridge for Wave 2 `SeamAB`).
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate
open Complex Real Finset

namespace MicroWindow.RationalMVT

noncomputable section

/-! ## 1. Reduced Rational Set `ratSet` and Value `ratVal` -/

/-- Finite set of reduced positive rational pairs `(m, n)` with `1 ≤ m ≤ X₁`, `1 ≤ n ≤ X₂`,
and `Nat.Coprime m n`. -/
def ratSet (X₁ X₂ : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 X₁) ×ˢ (Finset.Icc 1 X₂)).filter (fun r => Nat.Coprime r.1 r.2)

/-- Positive rational value `m / n` attached to a pair `r = (m, n)`. -/
def ratVal (r : ℕ × ℕ) : ℝ :=
  (r.1 : ℝ) / (r.2 : ℝ)

/-- Rational Dirichlet polynomial `H(t) = ∑_{r ∈ ratSet X₁ X₂} c_r r^{-i t}`. -/
def ratPoly (X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ r ∈ ratSet X₁ X₂, c r * ((ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I))

/-- Diagonal `L²` energy `C₂ = ∑_{r ∈ ratSet X₁ X₂} ‖c_r‖²`. -/
def ratDiag (X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) : ℝ :=
  ∑ r ∈ ratSet X₁ X₂, ‖c r‖ ^ 2

/-- Reduction of a pair `(m, n)` by dividing out `Nat.gcd m n`. -/
def ratReduce (m n : ℕ) : ℕ × ℕ :=
  (m / Nat.gcd m n, n / Nat.gcd m n)

lemma mem_ratSet {X₁ X₂ : ℕ} {r : ℕ × ℕ} :
    r ∈ ratSet X₁ X₂ ↔ (1 ≤ r.1 ∧ r.1 ≤ X₁) ∧ (1 ≤ r.2 ∧ r.2 ≤ X₂) ∧ Nat.Coprime r.1 r.2 := by
  simp only [ratSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_assoc]

lemma ratSet_pos_fst {X₁ X₂ : ℕ} {r : ℕ × ℕ} (hr : r ∈ ratSet X₁ X₂) : 0 < r.1 := by
  have := (mem_ratSet.mp hr).1.1; omega

lemma ratSet_pos_snd {X₁ X₂ : ℕ} {r : ℕ × ℕ} (hr : r ∈ ratSet X₁ X₂) : 0 < r.2 := by
  have := (mem_ratSet.mp hr).2.1.1; omega

lemma ratSet_le_fst {X₁ X₂ : ℕ} {r : ℕ × ℕ} (hr : r ∈ ratSet X₁ X₂) : r.1 ≤ X₁ :=
  (mem_ratSet.mp hr).1.2

lemma ratSet_le_snd {X₁ X₂ : ℕ} {r : ℕ × ℕ} (hr : r ∈ ratSet X₁ X₂) : r.2 ≤ X₂ :=
  (mem_ratSet.mp hr).2.1.2

lemma ratSet_coprime {X₁ X₂ : ℕ} {r : ℕ × ℕ} (hr : r ∈ ratSet X₁ X₂) : Nat.Coprime r.1 r.2 :=
  (mem_ratSet.mp hr).2.2

lemma ratVal_pos {X₁ X₂ : ℕ} {r : ℕ × ℕ} (hr : r ∈ ratSet X₁ X₂) : 0 < ratVal r :=
  div_pos (Nat.cast_pos.mpr (ratSet_pos_fst hr)) (Nat.cast_pos.mpr (ratSet_pos_snd hr))

lemma ratVal_ne_zero {X₁ X₂ : ℕ} {r : ℕ × ℕ} (hr : r ∈ ratSet X₁ X₂) : ratVal r ≠ 0 :=
  (ratVal_pos hr).ne'

lemma ratDiag_nonneg (X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) : 0 ≤ ratDiag X₁ X₂ c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cross-multiplication characterization of `<` for positive pairs. -/
lemma ratVal_lt_iff {r₁ r₂ : ℕ × ℕ} (hn₁ : 0 < r₁.2) (hn₂ : 0 < r₂.2) :
    ratVal r₁ < ratVal r₂ ↔ r₁.1 * r₂.2 < r₂.1 * r₁.2 := by
  unfold ratVal
  have h1 : (0 : ℝ) < (r₁.2 : ℝ) := Nat.cast_pos.mpr hn₁
  have h2 : (0 : ℝ) < (r₂.2 : ℝ) := Nat.cast_pos.mpr hn₂
  rw [div_lt_div_iff₀ h1 h2]
  exact_mod_cast Iff.rfl

/-- Cross-multiplication characterization of `=` for coprime positive pairs. -/
lemma coprime_cross_mul_eq_iff {r₁ r₂ : ℕ × ℕ}
    (hc₁ : Nat.Coprime r₁.1 r₁.2) (hc₂ : Nat.Coprime r₂.1 r₂.2) :
    r₁.1 * r₂.2 = r₂.1 * r₁.2 ↔ r₁ = r₂ := by
  constructor
  · intro h
    have hd1 : r₁.1 ∣ r₂.1 := hc₁.dvd_of_dvd_mul_right ⟨r₂.2, h.symm⟩
    have hd2 : r₂.1 ∣ r₁.1 := hc₂.dvd_of_dvd_mul_right ⟨r₁.2, h⟩
    have hfst : r₁.1 = r₂.1 := Nat.dvd_antisymm hd1 hd2
    have he1 : r₁.2 ∣ r₂.2 := hc₁.symm.dvd_of_dvd_mul_left ⟨r₂.1, by linarith⟩
    have he2 : r₂.2 ∣ r₁.2 := hc₂.symm.dvd_of_dvd_mul_left ⟨r₁.1, by linarith⟩
    have hsnd : r₁.2 = r₂.2 := Nat.dvd_antisymm he1 he2
    exact Prod.ext hfst hsnd
  · rintro rfl; rfl

/-- Distinct elements of `ratSet X₁ X₂` have distinct positive rational values. -/
lemma ratVal_eq_iff {X₁ X₂ : ℕ} {r₁ r₂ : ℕ × ℕ}
    (hr₁ : r₁ ∈ ratSet X₁ X₂) (hr₂ : r₂ ∈ ratSet X₁ X₂) :
    ratVal r₁ = ratVal r₂ ↔ r₁ = r₂ := by
  unfold ratVal
  have h1 : (0 : ℝ) < (r₁.2 : ℝ) := Nat.cast_pos.mpr (ratSet_pos_snd hr₁)
  have h2 : (0 : ℝ) < (r₂.2 : ℝ) := Nat.cast_pos.mpr (ratSet_pos_snd hr₂)
  rw [div_eq_div_iff h1.ne' h2.ne']
  have hnat : ((r₁.1 : ℝ) * (r₂.2 : ℝ) = (r₂.1 : ℝ) * (r₁.2 : ℝ)) ↔ r₁.1 * r₂.2 = r₂.1 * r₁.2 := by
    exact_mod_cast Iff.rfl
  exact hnat.trans (coprime_cross_mul_eq_iff (ratSet_coprime hr₁) (ratSet_coprime hr₂))

lemma ratVal_injOn (X₁ X₂ : ℕ) : Set.InjOn ratVal (ratSet X₁ X₂ : Set (ℕ × ℕ)) :=
  fun _ hr₁ _ hr₂ h => (ratVal_eq_iff hr₁ hr₂).mp h

lemma log_ratVal_injOn (X₁ X₂ : ℕ) :
    Set.InjOn (fun r => Real.log (ratVal r)) (ratSet X₁ X₂ : Set (ℕ × ℕ)) := by
  intro r₁ hr₁ r₂ hr₂ h
  exact ratVal_injOn X₁ X₂ hr₁ hr₂ (Real.log_injOn_pos (ratVal_pos hr₁) (ratVal_pos hr₂) h)

/-! ## 2. Exponential Representation & Continuity of `ratPoly` -/

lemma ratVal_cpow_neg_mul_I_eq_exp {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ((x : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      Complex.exp (-((t * Real.log x : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le]
  congr 1; push_cast; ring

lemma ratPoly_eq_exp_sum (X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) (t : ℝ) :
    ratPoly X₁ X₂ c t =
      ∑ r ∈ ratSet X₁ X₂, c r * Complex.exp (-((t * Real.log (ratVal r) : ℝ) : ℂ) * Complex.I) := by
  unfold ratPoly
  exact Finset.sum_congr rfl fun r hr => by rw [ratVal_cpow_neg_mul_I_eq_exp (ratVal_pos hr) t]

lemma continuous_ratPoly (X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) : Continuous (ratPoly X₁ X₂ c) := by
  have heq : ratPoly X₁ X₂ c = fun t =>
      ∑ r ∈ ratSet X₁ X₂, c r * Complex.exp (-((t * Real.log (ratVal r) : ℝ) : ℂ) * Complex.I) :=
    funext (ratPoly_eq_exp_sum X₁ X₂ c)
  rw [heq]
  have hterm : ∀ r : ℕ × ℕ, Continuous (fun t : ℝ =>
      c r * Complex.exp (-((t * Real.log (ratVal r) : ℝ) : ℂ) * Complex.I)) := fun r =>
    continuous_const.mul (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const))
  induction (ratSet X₁ X₂) using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      exact (hterm a).add ih

/-! ## 3. Rational Reduction `ratReduce` & Product Bridges for Wave 2 -/

lemma ratReduce_mem_ratSet {X₁ X₂ m n : ℕ}
    (hm1 : 1 ≤ m) (hmX : m ≤ X₁) (hn1 : 1 ≤ n) (hnX : n ≤ X₂) :
    ratReduce m n ∈ ratSet X₁ X₂ := by
  set g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n (by omega)
  have hgm : g ∣ m := Nat.gcd_dvd_left m n
  have hgn : g ∣ n := Nat.gcd_dvd_right m n
  have hm_div_pos : 1 ≤ m / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgm) hg_pos
  have hn_div_pos : 1 ≤ n / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg_pos
  rw [mem_ratSet]
  exact ⟨⟨hm_div_pos, (Nat.div_le_self m g).trans hmX⟩,
    ⟨hn_div_pos, (Nat.div_le_self n g).trans hnX⟩,
    Nat.coprime_div_gcd_div_gcd hg_pos⟩

lemma ratVal_ratReduce {m n : ℕ} (hm : 0 < m) (_hn : 0 < n) :
    ratVal (ratReduce m n) = (m : ℝ) / (n : ℝ) := by
  set g := Nat.gcd m n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hgm : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hgn : g * (n / g) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  unfold ratVal ratReduce
  have h1 : (m : ℝ) = (g : ℝ) * ((m / g : ℕ) : ℝ) := by exact_mod_cast hgm.symm
  have h2 : (n : ℝ) = (g : ℝ) * ((n / g : ℕ) : ℝ) := by exact_mod_cast hgn.symm
  rw [h1, h2, mul_div_mul_left _ _ hgR]

lemma ratReduce_eq_iff {m n : ℕ} {r : ℕ × ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime r.1 r.2) :
    ratReduce m n = r ↔ ∃ g : ℕ, 1 ≤ g ∧ m = g * r.1 ∧ n = g * r.2 := by
  constructor
  · intro h
    set g := Nat.gcd m n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm
    have h1 : m / g = r.1 := congrArg Prod.fst h
    have h2 : n / g = r.2 := congrArg Prod.snd h
    refine ⟨g, hg_pos, ?_, ?_⟩
    · rw [← h1, Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]
    · rw [← h2, Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)]
  · rintro ⟨g, hg, rfl, rfl⟩
    have hgcd : Nat.gcd (g * r.1) (g * r.2) = g := by
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    unfold ratReduce
    rw [hgcd, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]

/-- Reduced-rational coefficient of `A(t) * conj(B(t))` obtained by cancelling `g = gcd(m, n)`. -/
def ratProdConjCoeff (X₁ X₂ : ℕ) (a b : ℕ → ℂ) (r : ℕ × ℕ) : ℂ :=
  ∑ g ∈ Finset.Icc 1 (min (X₁ / r.1) (X₂ / r.2)), a (g * r.1) * starRingEnd ℂ (b (g * r.2))

/-- **Product-Conjugate Bridge:** For any two ordinary Dirichlet polynomials of lengths `X₁, X₂`,
`A(t) * conj(B(t))` equals the reduced rational Dirichlet polynomial
`ratPoly X₁ X₂ (ratProdConjCoeff X₁ X₂ a b) t`. -/
theorem dirichletPoly_mul_conj_eq_ratPoly (X₁ X₂ : ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    (∑ m ∈ Finset.Icc 1 X₁, a m * ((m : ℂ) ^ (-(t : ℂ) * Complex.I))) *
      starRingEnd ℂ (∑ n ∈ Finset.Icc 1 X₂, b n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
    ratPoly X₁ X₂ (ratProdConjCoeff X₁ X₂ a b) t := by
  have hterm : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (a m * ((m : ℂ) ^ (-(t : ℂ) * Complex.I))) *
        starRingEnd ℂ (b n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      (a m * starRingEnd ℂ (b n)) *
        ((ratVal (ratReduce m n) : ℂ) ^ (-(t : ℂ) * Complex.I)) := fun m n hm hn => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiv_pos : (0 : ℝ) < (m : ℝ) / (n : ℝ) := div_pos hm_pos hn_pos
    rw [ratVal_ratReduce (by omega) (by omega),
      ratVal_cpow_neg_mul_I_eq_exp hdiv_pos t,
      show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast,
      show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
      ratVal_cpow_neg_mul_I_eq_exp hm_pos t,
      ratVal_cpow_neg_mul_I_eq_exp hn_pos t,
      map_mul, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, neg_neg]
    calc a m * Complex.exp (-(((t * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I)) *
            (starRingEnd ℂ (b n) * Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I))
        = (a m * starRingEnd ℂ (b n)) *
            (Complex.exp (-(((t * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)) := by ring
      _ = (a m * starRingEnd ℂ (b n)) *
            Complex.exp (-(((t * Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add, Real.log_div hm_pos.ne' hn_pos.ne']
          congr 2; push_cast; ring
  rw [map_sum, Finset.sum_mul]
  have hprod : (∑ m ∈ Finset.Icc 1 X₁,
        a m * ((m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          ∑ n ∈ Finset.Icc 1 X₂, starRingEnd ℂ (b n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I)))) =
      ∑ p ∈ Finset.Icc 1 X₁ ×ˢ Finset.Icc 1 X₂,
        (a p.1 * starRingEnd ℂ (b p.2)) *
          ((ratVal (ratReduce p.1 p.2) : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn =>
      hterm m n (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1
  rw [hprod]
  have hmaps : ∀ p ∈ Finset.Icc 1 X₁ ×ˢ Finset.Icc 1 X₂, ratReduce p.1 p.2 ∈ ratSet X₁ X₂ := by
    intro p hp
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp
    exact ratReduce_mem_ratSet (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
      (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold ratPoly ratProdConjCoeff
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_bij (fun p _ => Nat.gcd p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp_prod, hred⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp_prod
    have hm1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hm).1
    have hmX : p.1 ≤ X₁ := (Finset.mem_Icc.mp hm).2
    have hn1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hn).1
    have hnX : p.2 ≤ X₂ := (Finset.mem_Icc.mp hn).2
    set g := Nat.gcd p.1 p.2
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left p.2 (by omega)
    have h1 : p.1 = g * r.1 := by
      have : p.1 / g = r.1 := congrArg Prod.fst hred
      rw [← this, Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)]
    have h2 : p.2 = g * r.2 := by
      have : p.2 / g = r.2 := congrArg Prod.snd hred
      rw [← this, Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)]
    rw [Finset.mem_Icc]
    refine ⟨hg1, le_min ?_ ?_⟩
    · exact (Nat.le_div_iff_mul_le (ratSet_pos_fst hr)).mpr (h1 ▸ hmX)
    · exact (Nat.le_div_iff_mul_le (ratSet_pos_snd hr)).mpr (h2 ▸ hnX)
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨_, hred₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, hred₂⟩ := Finset.mem_filter.mp hp₂
    have h11 : p₁.1 = Nat.gcd p₁.1 p₁.2 * r.1 := by
      have : p₁.1 / Nat.gcd p₁.1 p₁.2 = r.1 := congrArg Prod.fst hred₁
      rw [← this, Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)]
    have h12 : p₁.2 = Nat.gcd p₁.1 p₁.2 * r.2 := by
      have : p₁.2 / Nat.gcd p₁.1 p₁.2 = r.2 := congrArg Prod.snd hred₁
      rw [← this, Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)]
    have h21 : p₂.1 = Nat.gcd p₂.1 p₂.2 * r.1 := by
      have : p₂.1 / Nat.gcd p₂.1 p₂.2 = r.1 := congrArg Prod.fst hred₂
      rw [← this, Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)]
    have h22 : p₂.2 = Nat.gcd p₂.1 p₂.2 * r.2 := by
      have : p₂.2 / Nat.gcd p₂.1 p₂.2 = r.2 := congrArg Prod.snd hred₂
      rw [← this, Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)]
    exact Prod.ext (by rw [h11, h21, heq]) (by rw [h12, h22, heq])
  · intro g hg
    obtain ⟨hg1, hg_le⟩ := Finset.mem_Icc.mp hg
    have hg1' : g * r.1 ≤ X₁ := (Nat.le_div_iff_mul_le (ratSet_pos_fst hr)).mp (le_trans hg_le (min_le_left _ _))
    have hg2' : g * r.2 ≤ X₂ := (Nat.le_div_iff_mul_le (ratSet_pos_snd hr)).mp (le_trans hg_le (min_le_right _ _))
    have hgcd : Nat.gcd (g * r.1) (g * r.2) = g := by
      rw [Nat.gcd_mul_left, (ratSet_coprime hr).gcd_eq_one, mul_one]
    refine ⟨(g * r.1, g * r.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, hgcd⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 (ratSet_pos_fst hr), hg1'⟩
    · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hg1 (ratSet_pos_snd hr), hg2'⟩
    · exact (ratReduce_eq_iff (Nat.mul_pos hg1 (ratSet_pos_fst hr))
        (Nat.mul_pos hg1 (ratSet_pos_snd hr)) (ratSet_coprime hr)).mpr ⟨g, hg1, rfl, rfl⟩
  · intro p hp
    obtain ⟨_, hred⟩ := Finset.mem_filter.mp hp
    have h1 : Nat.gcd p.1 p.2 * r.1 = p.1 := by
      have : p.1 / Nat.gcd p.1 p.2 = r.1 := congrArg Prod.fst hred
      rw [← this, Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)]
    have h2 : Nat.gcd p.1 p.2 * r.2 = p.2 := by
      have : p.2 / Nat.gcd p.1 p.2 = r.2 := congrArg Prod.snd hred
      rw [← this, Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)]
    rw [hred, h1, h2]

/-- Reduced-rational coefficient of the product of two rational Dirichlet polynomials. -/
def ratPolyMulCoeff (X₁ X₂ Y₁ Y₂ : ℕ) (c d : ℕ × ℕ → ℂ) (r : ℕ × ℕ) : ℂ :=
  ∑ p ∈ (ratSet X₁ X₂ ×ˢ ratSet Y₁ Y₂).filter
    (fun p => ratReduce (p.1.1 * p.2.1) (p.1.2 * p.2.2) = r), c p.1 * d p.2

/-- **Rational-Poly Multiplication Bridge:** The product of two rational Dirichlet polynomials
of sizes `(X₁, X₂)` and `(Y₁, Y₂)` reduces to a single rational Dirichlet polynomial of size
`(X₁ * Y₁, X₂ * Y₂)`. -/
theorem ratPoly_mul_ratPoly (X₁ X₂ Y₁ Y₂ : ℕ) (c d : ℕ × ℕ → ℂ) (t : ℝ) :
    ratPoly X₁ X₂ c t * ratPoly Y₁ Y₂ d t =
      ratPoly (X₁ * Y₁) (X₂ * Y₂) (ratPolyMulCoeff X₁ X₂ Y₁ Y₂ c d) t := by
  unfold ratPoly
  rw [Finset.sum_mul]
  have hprod : (∑ r₁ ∈ ratSet X₁ X₂,
        c r₁ * ((ratVal r₁ : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          ∑ r₂ ∈ ratSet Y₁ Y₂, d r₂ * ((ratVal r₂ : ℂ) ^ (-(t : ℂ) * Complex.I))) =
      ∑ p ∈ ratSet X₁ X₂ ×ˢ ratSet Y₁ Y₂,
        (c p.1 * d p.2) *
          ((ratVal (ratReduce (p.1.1 * p.2.1) (p.1.2 * p.2.2)) : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
    have h1 := ratVal_pos hr₁
    have h2 := ratVal_pos hr₂
    have hmul_pos : 0 < ratVal r₁ * ratVal r₂ := mul_pos h1 h2
    have hval_eq : ratVal (ratReduce (r₁.1 * r₂.1) (r₁.2 * r₂.2)) = ratVal r₁ * ratVal r₂ := by
      rw [ratVal_ratReduce (Nat.mul_pos (ratSet_pos_fst hr₁) (ratSet_pos_fst hr₂))
            (Nat.mul_pos (ratSet_pos_snd hr₁) (ratSet_pos_snd hr₂))]
      unfold ratVal; push_cast; ring
    rw [hval_eq, ratVal_cpow_neg_mul_I_eq_exp h1 t, ratVal_cpow_neg_mul_I_eq_exp h2 t,
      ratVal_cpow_neg_mul_I_eq_exp hmul_pos t]
    calc c r₁ * Complex.exp (-((t * Real.log (ratVal r₁) : ℝ) : ℂ) * Complex.I) *
            (d r₂ * Complex.exp (-((t * Real.log (ratVal r₂) : ℝ) : ℂ) * Complex.I))
        = (c r₁ * d r₂) *
            (Complex.exp (-((t * Real.log (ratVal r₁) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((t * Real.log (ratVal r₂) : ℝ) : ℂ) * Complex.I)) := by ring
      _ = (c r₁ * d r₂) *
            Complex.exp (-((t * Real.log (ratVal r₁ * ratVal r₂) : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, Real.log_mul h1.ne' h2.ne']
          congr 2; push_cast; ring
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
      (c p.1 * d p.2) *
        ((ratVal (ratReduce (p.1.1 * p.2.1) (p.1.2 * p.2.2)) : ℂ) ^ (-(t : ℂ) * Complex.I)))
    hmaps
  refine hfib.symm.trans (Finset.sum_congr rfl fun r _ => ?_)
  unfold ratPolyMulCoeff
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `(3, 2) ∈ ratSet 3 2` with `ratVal (3, 2) = 3 / 2` and strictly positive
diagonal energy on `c (1, 1) = 1, c (3, 2) = I`. -/
example : (3, 2) ∈ ratSet 3 2 ∧ ratVal (3, 2) = 3 / 2 ∧
    0 < ratDiag 3 2 (fun r => if r = (1, 1) then 1 else if r = (3, 2) then Complex.I else 0) := by
  have h32 : (3, 2) ∈ ratSet 3 2 :=
    mem_ratSet.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide⟩
  refine ⟨h32, by norm_num [ratVal], ?_⟩
  let c : ℕ × ℕ → ℂ := fun r => if r = (1, 1) then 1 else if r = (3, 2) then Complex.I else 0
  have hle : ‖c (3, 2)‖ ^ 2 ≤ ratDiag 3 2 c :=
    Finset.single_le_sum (f := fun r => ‖c r‖ ^ 2) (fun _ _ => sq_nonneg _) h32
  have h1 : ‖c (3, 2)‖ ^ 2 = 1 := by simp [c]
  linarith

end MicroWindow.RationalMVT
