/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Topology.Instances.Real.Lemmas
import ZeroHardGapAH.ParityLipschitz.MirskySieve

set_option autoImplicit false

/-!
# Mirsky Euler Product `P₂ = ∏_p (1 - 2/p²)` & Quantitative Series Convergence

Pure-Mathlib, 100% `Tao15`-free and `TT25`-free formalization of Mirsky's (1949) Euler product
`P₂ = ∏_p (1 - 2 / p²)` and its quantitative identification with the coprime Möbius double sum:
1. `mirskyPrimeProd_pos`, `mirskyPrimeProd_antitone`, `tendsto_mirskyPrimeProd`,
   `mirskyP2_le_prod_of_primes`.
2. `prod_mirskyFactor_eq_disjoint_sum`: exact expansion of `∏_{p ∈ S} (1 - 2 / p²)` over pairs of
   disjoint subsets `(A, B)` of `S`.
3. `abs_mirskyPrimeProd_sub_doubleSum_le` (`≤ 4 / P`) and
   `abs_mirskyDoubleSum_sub_mirskyP2_le` (`|mirskyDoubleSum Z - mirskyP2| ≤ 4 / Z`).
-/

namespace ZeroHardGapAH.ParityLipschitz

open scoped BigOperators Topology
open Finset Filter

/-- Reusable non-negative union sum bound: `∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x`. -/
lemma sum_union_le_add {α : Type*} [DecidableEq α] (A B : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ A ∩ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + (∑ x ∈ B, f x) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hinter : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg hf
  linarith

/-- Prime factor `1 - 2 / p²` in Mirsky's Euler product. -/
noncomputable def mirskyFactor (p : ℕ) : ℝ := 1 - 2 / ((p : ℝ) ^ 2)

/-- Finite Mirsky Euler product `∏_{p ≤ P, p prime} (1 - 2 / p²)`. -/
noncomputable def mirskyPrimeProd (P : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, mirskyFactor p

/-- Exact infinite Mirsky Euler product `P₂ = ∏_p (1 - 2 / p²) = ⨅ P, mirskyPrimeProd P`. -/
noncomputable def mirskyP2 : ℝ := ⨅ P : ℕ, mirskyPrimeProd P

lemma mirskyFactor_pos {p : ℕ} (hp : Nat.Prime p) : 0 < mirskyFactor p := by
  unfold mirskyFactor
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp2_sq : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hdiv : 2 / ((p : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

lemma mirskyFactor_le_one (p : ℕ) : mirskyFactor p ≤ 1 := by
  unfold mirskyFactor
  have : (0 : ℝ) ≤ 2 / ((p : ℝ) ^ 2) := by positivity
  linarith

lemma prod_mirskyFactor_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, mirskyFactor p ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq]
    have hq_pos : 0 ≤ mirskyFactor q := (mirskyFactor_pos (hS q (mem_insert_self q s))).le
    have hq_le1 : mirskyFactor q ≤ 1 := mirskyFactor_le_one q
    have hs_pos : 0 ≤ ∏ p ∈ s, mirskyFactor p :=
      Finset.prod_nonneg fun p hp => (mirskyFactor_pos (hS p (mem_insert_of_mem hp))).le
    have hs_le1 : ∏ p ∈ s, mirskyFactor p ≤ 1 := ih (fun p hp => hS p (mem_insert_of_mem hp))
    nlinarith

lemma mirskyPrimeProd_pos (P : ℕ) : 0 < mirskyPrimeProd P := by
  unfold mirskyPrimeProd
  refine Finset.prod_pos fun p hp => mirskyFactor_pos (Finset.mem_filter.mp hp).2

lemma mirskyPrimeProd_antitone : Antitone mirskyPrimeProd := by
  intro P₁ P₂ hle
  unfold mirskyPrimeProd
  have hsub : (Finset.range (P₁ + 1)).filter Nat.Prime ⊆ (Finset.range (P₂ + 1)).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  rw [← Finset.prod_sdiff hsub]
  have h1 : 0 ≤ ∏ p ∈ (Finset.range (P₁ + 1)).filter Nat.Prime, mirskyFactor p :=
    (mirskyPrimeProd_pos P₁).le
  have h2 : ∏ p ∈ ((Finset.range (P₂ + 1)).filter Nat.Prime \
      (Finset.range (P₁ + 1)).filter Nat.Prime), mirskyFactor p ≤ 1 :=
    prod_mirskyFactor_le_one fun p hp => (Finset.mem_filter.mp (Finset.sdiff_subset hp)).2
  nlinarith

lemma mirskyPrimeProd_bddBelow : BddBelow (Set.range mirskyPrimeProd) :=
  ⟨0, by rintro _ ⟨P, rfl⟩; exact (mirskyPrimeProd_pos P).le⟩

lemma mirskyP2_le_primeProd (P : ℕ) : mirskyP2 ≤ mirskyPrimeProd P :=
  ciInf_le mirskyPrimeProd_bddBelow P

lemma tendsto_mirskyPrimeProd : Tendsto mirskyPrimeProd atTop (𝓝 mirskyP2) :=
  tendsto_atTop_ciInf mirskyPrimeProd_antitone mirskyPrimeProd_bddBelow

/-- If `S` is any finite set of primes `≤ P`, then `mirskyP2 ≤ ∏ p ∈ S, (1 - 2 / p²)`. -/
lemma mirskyP2_le_prod_of_primes {S : Finset ℕ} {P : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ P) :
    mirskyP2 ≤ ∏ p ∈ S, mirskyFactor p := by
  have hsub : S ⊆ (Finset.range (P + 1)).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_range]
    exact ⟨by have := (hS p hp).2; omega, (hS p hp).1⟩
  have hle : mirskyPrimeProd P ≤ ∏ p ∈ S, mirskyFactor p := by
    unfold mirskyPrimeProd
    rw [← Finset.prod_sdiff hsub]
    have hSpos : 0 ≤ ∏ p ∈ S, mirskyFactor p :=
      Finset.prod_nonneg fun p hp => (mirskyFactor_pos (hS p hp).1).le
    have hdiff : ∏ p ∈ ((Finset.range (P + 1)).filter Nat.Prime \ S), mirskyFactor p ≤ 1 :=
      prod_mirskyFactor_le_one fun p hp => (Finset.mem_filter.mp (Finset.sdiff_subset hp)).2
    nlinarith
  exact (mirskyP2_le_primeProd P).trans hle

/-- Exact expansion of `∏_{p ∈ S} (1 - 2/p²)` over pairs of disjoint subsets `(A, B)` of `S`. -/
lemma prod_mirskyFactor_eq_disjoint_sum (S : Finset ℕ) :
    ∏ p ∈ S, mirskyFactor p =
      ∑ ab ∈ (S.powerset ×ˢ S.powerset).filter (fun ab => Disjoint ab.1 ab.2),
        ((-1 : ℝ) ^ (ab.1.card + ab.2.card)) /
          (((∏ p ∈ ab.1, (p : ℝ)) ^ 2) * ((∏ p ∈ ab.2, (p : ℝ)) ^ 2)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Finset.filter_singleton]
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, ih]
    let D := (S.powerset ×ˢ S.powerset).filter (fun ab => Disjoint ab.1 ab.2)
    let D' := ((insert q S).powerset ×ˢ (insert q S).powerset).filter (fun ab => Disjoint ab.1 ab.2)
    let f : Finset ℕ × Finset ℕ → ℝ := fun ab =>
      ((-1 : ℝ) ^ (ab.1.card + ab.2.card)) /
        (((∏ p ∈ ab.1, (p : ℝ)) ^ 2) * ((∏ p ∈ ab.2, (p : ℝ)) ^ 2))
    let D0 := D'.filter (fun ab => q ∉ ab.1 ∧ q ∉ ab.2)
    let D1 := D'.filter (fun ab => q ∈ ab.1 ∧ q ∉ ab.2)
    let D2 := D'.filter (fun ab => q ∉ ab.1 ∧ q ∈ ab.2)
    have hpart : D' = D0 ∪ (D1 ∪ D2) := by
      ext ⟨A, B⟩
      simp only [D0, D1, D2, mem_union, mem_filter]
      constructor
      · intro h
        have hdisj : Disjoint A B := (mem_filter.mp h).2
        by_cases hA : q ∈ A <;> by_cases hB : q ∈ B
        · exact absurd hB (Finset.disjoint_left.mp hdisj hA)
        · exact Or.inr (Or.inl ⟨h, hA, hB⟩)
        · exact Or.inr (Or.inr ⟨h, hA, hB⟩)
        · exact Or.inl ⟨h, hA, hB⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj12 : Disjoint D1 D2 := by
      rw [Finset.disjoint_left]; intro ab h1 h2; simp only [D1, D2, mem_filter] at h1 h2; exact h2.2.1 h1.2.1
    have hdisj0 : Disjoint D0 (D1 ∪ D2) := by
      rw [Finset.disjoint_left]; intro ab h0 h12
      simp only [D0, D1, D2, mem_union, mem_filter] at h0 h12
      rcases h12 with h1 | h2
      · exact h0.2.1 h1.2.1
      · exact h0.2.2 h2.2.2
    have hD0_eq : D0 = D := by
      ext ⟨A, B⟩
      simp only [D0, D', D, mem_filter, mem_product, mem_powerset]
      constructor
      · rintro ⟨⟨⟨hA, hB⟩, hdj⟩, hqA, hqB⟩
        refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, hdj⟩
        · rcases mem_insert.mp (hA hx) with rfl | hxS
          · exact absurd hx hqA
          · exact hxS
        · rcases mem_insert.mp (hB hx) with rfl | hxS
          · exact absurd hx hqB
          · exact hxS
      · rintro ⟨⟨hA, hB⟩, hdj⟩
        exact ⟨⟨⟨fun x hx => mem_insert_of_mem (hA hx), fun x hx => mem_insert_of_mem (hB hx)⟩, hdj⟩,
               fun h => hq (hA h), fun h => hq (hB h)⟩
    have hD1_sum : ∑ ab ∈ D1, f ab = (-(1 / ((q : ℝ) ^ 2))) * ∑ ab ∈ D, f ab := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun ab _ => (ab.1.erase q, ab.2)) ?_ ?_ ?_ ?_
      · intro ⟨A, B⟩ h
        simp only [D1, D', D, mem_filter, mem_product, mem_powerset] at h ⊢
        refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, h.1.2.mono_left (Finset.erase_subset q A)⟩
        · have hx' := mem_erase.mp hx
          rcases mem_insert.mp (h.1.1.1 hx'.2) with rfl | hxS
          · exact absurd rfl hx'.1
          · exact hxS
        · rcases mem_insert.mp (h.1.1.2 hx) with rfl | hxS
          · exact absurd hx h.2.2
          · exact hxS
      · intro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
        simp only [D1, mem_filter] at h₁ h₂
        simp only [Prod.mk.injEq] at heq
        ext x
        · by_cases hxq : x = q
          · subst hxq; simp [h₁.2.1, h₂.2.1]
          · have hmem := Finset.ext_iff.mp heq.1 x
            simpa [mem_erase, hxq] using hmem
        · exact Finset.ext_iff.mp heq.2 x
      · intro ⟨A, B⟩ h
        simp only [D, mem_filter, mem_product, mem_powerset] at h
        have hqA : q ∉ A := fun hm => hq (h.1.1 hm)
        have hqB : q ∉ B := fun hm => hq (h.1.2 hm)
        refine ⟨(insert q A, B), ?_, ?_⟩
        · simp only [D1, D', mem_filter, mem_product, mem_powerset]
          refine ⟨⟨⟨Finset.insert_subset_insert q h.1.1,
                    fun x hx => mem_insert_of_mem (h.1.2 hx)⟩,
                   Finset.disjoint_insert_left.mpr ⟨hqB, h.2⟩⟩,
                  mem_insert_self q A, hqB⟩
        · simp [Finset.erase_insert hqA]
      · intro ⟨A, B⟩ h
        simp only [D1, mem_filter] at h
        have hqA : q ∈ A := h.2.1
        have hcard : A.card = (A.erase q).card + 1 := (Finset.card_erase_add_one hqA).symm
        have hprod : ∏ p ∈ A, (p : ℝ) = (q : ℝ) * ∏ p ∈ A.erase q, (p : ℝ) :=
          (Finset.mul_prod_erase A (fun p => (p : ℝ)) hqA).symm
        simp only [f]
        rw [hcard, hprod, show (A.erase q).card + 1 + B.card = ((A.erase q).card + B.card) + 1 by omega,
            pow_succ, mul_pow]
        ring
    have hD2_sum : ∑ ab ∈ D2, f ab = (-(1 / ((q : ℝ) ^ 2))) * ∑ ab ∈ D, f ab := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun ab _ => (ab.1, ab.2.erase q)) ?_ ?_ ?_ ?_
      · intro ⟨A, B⟩ h
        simp only [D2, D', D, mem_filter, mem_product, mem_powerset] at h ⊢
        refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, h.1.2.mono_right (Finset.erase_subset q B)⟩
        · rcases mem_insert.mp (h.1.1.1 hx) with rfl | hxS
          · exact absurd hx h.2.1
          · exact hxS
        · have hx' := mem_erase.mp hx
          rcases mem_insert.mp (h.1.1.2 hx'.2) with rfl | hxS
          · exact absurd rfl hx'.1
          · exact hxS
      · intro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ heq
        simp only [D2, mem_filter] at h₁ h₂
        simp only [Prod.mk.injEq] at heq
        ext x
        · exact Finset.ext_iff.mp heq.1 x
        · by_cases hxq : x = q
          · subst hxq; simp [h₁.2.2, h₂.2.2]
          · have hmem := Finset.ext_iff.mp heq.2 x
            simpa [mem_erase, hxq] using hmem
      · intro ⟨A, B⟩ h
        simp only [D, mem_filter, mem_product, mem_powerset] at h
        have hqA : q ∉ A := fun hm => hq (h.1.1 hm)
        have hqB : q ∉ B := fun hm => hq (h.1.2 hm)
        refine ⟨(A, insert q B), ?_, ?_⟩
        · simp only [D2, D', mem_filter, mem_product, mem_powerset]
          refine ⟨⟨⟨fun x hx => mem_insert_of_mem (h.1.1 hx),
                    Finset.insert_subset_insert q h.1.2⟩,
                   Finset.disjoint_insert_right.mpr ⟨hqA, h.2⟩⟩,
                  hqA, mem_insert_self q B⟩
        · simp [Finset.erase_insert hqB]
      · intro ⟨A, B⟩ h
        simp only [D2, mem_filter] at h
        have hqB : q ∈ B := h.2.2
        have hcard : B.card = (B.erase q).card + 1 := (Finset.card_erase_add_one hqB).symm
        have hprod : ∏ p ∈ B, (p : ℝ) = (q : ℝ) * ∏ p ∈ B.erase q, (p : ℝ) :=
          (Finset.mul_prod_erase B (fun p => (p : ℝ)) hqB).symm
        simp only [f]
        rw [hcard, hprod, show A.card + ((B.erase q).card + 1) = (A.card + (B.erase q).card) + 1 by omega,
            pow_succ, mul_pow]
        ring
    change mirskyFactor q * ∑ ab ∈ D, f ab = ∑ ab ∈ D', f ab
    rw [hpart, Finset.sum_union hdisj0, Finset.sum_union hdisj12, hD0_eq, hD1_sum, hD2_sum]
    unfold mirskyFactor
    ring

/-! ## Section 2: Convergence of `mirskyDoubleSum Z → mirskyP2` -/

lemma squarefree_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p) :
    Squarefree (∏ p ∈ A, p) ∧ (∏ p ∈ A, p).primeFactors = A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have hqP : Nat.Prime q := hA q (mem_insert_self q S)
    have hSP : ∀ p ∈ S, Nat.Prime p := fun p hp => hA p (mem_insert_of_mem hp)
    obtain ⟨hsqS, hpfS⟩ := ih hSP
    have hprod_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hSP p hp).pos
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hpP := hSP p hp
      have hne : q ≠ p := fun h => hq (h ▸ hp)
      exact (Nat.coprime_primes hqP hpP).mpr hne
    rw [Finset.prod_insert hq]
    constructor
    · exact (Nat.squarefree_mul hcop).mpr ⟨hqP.squarefree, hsqS⟩
    · rw [Nat.primeFactors_mul hqP.ne_zero hprod_pos.ne', hqP.primeFactors, hpfS]
      ext x; simp

lemma mu_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p) :
    (mu (∏ p ∈ A, p) : ℝ) = (-1 : ℝ) ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [mu]
  | @insert q S hq ih =>
    have hqP : Nat.Prime q := hA q (mem_insert_self q S)
    have hSP : ∀ p ∈ S, Nat.Prime p := fun p hp => hA p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hqP (hSP p hp)).mpr (fun h => hq (h ▸ hp))
    rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, pow_succ']
    have hmul : mu (q * ∏ p ∈ S, p) = mu q * mu (∏ p ∈ S, p) :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [hmul]
    push_cast
    rw [ih hSP]
    have hmuq : (mu q : ℝ) = -1 := by
      unfold mu
      rw [ArithmeticFunction.moebius_apply_prime hqP]; norm_num
    rw [hmuq]

/-- Quantitative tail comparison `|mirskyPrimeProd P - mirskyDoubleSum P| ≤ 4 / P` for `P ≥ 1`. -/
lemma abs_mirskyPrimeProd_sub_doubleSum_le {P : ℕ} (hP : 1 ≤ P) :
    |mirskyPrimeProd P - mirskyDoubleSum P| ≤ 4 / (P : ℝ) := by
  classical
  let S := (Finset.range (P + 1)).filter Nat.Prime
  have hSP : ∀ p ∈ S, Nat.Prime p := fun p hp => (mem_filter.mp hp).2
  let D := (S.powerset ×ˢ S.powerset).filter (fun ab => Disjoint ab.1 ab.2)
  let φ : Finset ℕ × Finset ℕ → ℕ × ℕ := fun ab => (∏ p ∈ ab.1, p, ∏ p ∈ ab.2, p)
  have hinj : Set.InjOn φ ↑D := by
    intro ab₁ h₁ ab₂ h₂ heq
    simp only [D, mem_coe, mem_filter, mem_product, mem_powerset] at h₁ h₂
    simp only [φ, Prod.mk.injEq] at heq
    have hA1 := (squarefree_prod_primes (fun p hp => hSP p (h₁.1.1 hp))).2
    have hA2 := (squarefree_prod_primes (fun p hp => hSP p (h₂.1.1 hp))).2
    have hB1 := (squarefree_prod_primes (fun p hp => hSP p (h₁.1.2 hp))).2
    have hB2 := (squarefree_prod_primes (fun p hp => hSP p (h₂.1.2 hp))).2
    ext1
    · rw [← hA1, ← hA2, heq.1]
    · rw [← hB1, ← hB2, heq.2]
  let T : Finset (ℕ × ℕ) := D.image φ
  let g : ℕ × ℕ → ℝ := fun d =>
    if Nat.Coprime d.1 d.2 then ((mu d.1 * mu d.2 : ℤ) : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2)) else 0
  have hprod_eq_T : mirskyPrimeProd P = ∑ d ∈ T, g d := by
    unfold mirskyPrimeProd
    rw [prod_mirskyFactor_eq_disjoint_sum S, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun ab hab => ?_
    simp only [D, mem_filter, mem_product, mem_powerset] at hab
    have hA : ∀ p ∈ ab.1, Nat.Prime p := fun p hp => hSP p (hab.1.1 hp)
    have hB : ∀ p ∈ ab.2, Nat.Prime p := fun p hp => hSP p (hab.1.2 hp)
    have hcop : Nat.Coprime (∏ p ∈ ab.1, p) (∏ p ∈ ab.2, p) := by
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hab.2 hp (heq ▸ hq)
      exact (Nat.coprime_primes (hA p hp) (hB q hq)).mpr hne
    change ((-1 : ℝ) ^ (ab.1.card + ab.2.card)) /
        (((∏ p ∈ ab.1, (p : ℝ)) ^ 2) * ((∏ p ∈ ab.2, (p : ℝ)) ^ 2)) = g (φ ab)
    simp only [g, φ, ite_eq_left hcop]
    push_cast
    rw [mu_prod_primes hA, mu_prod_primes hB, ← pow_add]
  let Q := (Finset.Icc 1 P ×ˢ Finset.Icc 1 P).filter
    (fun d => Squarefree d.1 ∧ Squarefree d.2 ∧ Nat.Coprime d.1 d.2)
  have hdouble_eq_Q : mirskyDoubleSum P = ∑ d ∈ Q, g d := by
    have hprod : ∑ d ∈ (Finset.Icc 1 P ×ˢ Finset.Icc 1 P), g d = mirskyDoubleSum P := by
      rw [Finset.sum_product]; rfl
    rw [← hprod]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro d hd hnot
    simp only [mem_filter] at hnot
    by_cases hcop : Nat.Coprime d.1 d.2
    · by_cases hsq1 : Squarefree d.1
      · have hnsq2 : ¬ Squarefree d.2 := fun hsq2 => hnot ⟨hd, hsq1, hsq2, hcop⟩
        simp [g, mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq2]
      · simp [g, mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq1]
    · simp [g, hcop]
  have hQ_sub_T : Q ⊆ T := by
    intro ⟨d₁, d₂⟩ hd
    simp only [Q, mem_filter, mem_product, mem_Icc] at hd
    rcases hd with ⟨⟨⟨hd1_lo, hd1_hi⟩, ⟨hd2_lo, hd2_hi⟩⟩, hsq1, hsq2, hcop⟩
    refine Finset.mem_image.mpr ⟨(d₁.primeFactors, d₂.primeFactors), ?_, ?_⟩
    · simp only [D, mem_filter, mem_product, mem_powerset]
      refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩, ?_⟩
      · have hp' := Nat.mem_primeFactors.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd (by omega) hp'.2.1; omega), hp'.1⟩
      · have hp' := Nat.mem_primeFactors.mp hp
        exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd (by omega) hp'.2.1; omega), hp'.1⟩
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Nat.mem_primeFactors.mp hp1).2.1
        have h2 := (Nat.mem_primeFactors.mp hp2).2.1
        have hpP := (Nat.mem_primeFactors.mp hp1).1
        exact hpP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
    · simp only [φ, Prod.mk.injEq]
      exact ⟨Nat.prod_primeFactors_of_squarefree hsq1, Nat.prod_primeFactors_of_squarefree hsq2⟩
  rw [hprod_eq_T, hdouble_eq_Q, ← Finset.sum_sdiff hQ_sub_T, add_sub_cancel_right]
  let M : ℕ := max P (∏ p ∈ S, p)
  have hsub_M : T \ Q ⊆
      ((Finset.Icc (P + 1) M) ×ˢ (Finset.Icc 1 M)) ∪ ((Finset.Icc 1 M) ×ˢ (Finset.Icc (P + 1) M)) := by
    intro d hd
    rw [Finset.mem_sdiff] at hd
    rcases Finset.mem_image.mp hd.1 with ⟨⟨A, B⟩, hab, rfl⟩
    simp only [D, mem_filter, mem_product, mem_powerset] at hab
    have hA : ∀ p ∈ A, Nat.Prime p := fun p hp => hSP p (hab.1.1 hp)
    have hB : ∀ p ∈ B, Nat.Prime p := fun p hp => hSP p (hab.1.2 hp)
    have h1_pos : 1 ≤ ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hA p hp).pos
    have h2_pos : 1 ≤ ∏ p ∈ B, p := Finset.prod_pos fun p hp => (hB p hp).pos
    have h1_le : ∏ p ∈ A, p ≤ M := le_trans
      (Finset.prod_le_prod_of_subset_of_one_le hab.1.1 (fun p hp _ => (hSP p hp).pos)) (le_max_right _ _)
    have h2_le : ∏ p ∈ B, p ≤ M := le_trans
      (Finset.prod_le_prod_of_subset_of_one_le hab.1.2 (fun p hp _ => (hSP p hp).pos)) (le_max_right _ _)
    have hnotQ : ¬ ((∏ p ∈ A, p ≤ P) ∧ (∏ p ∈ B, p ≤ P)) := by
      rintro ⟨h1P, h2P⟩
      apply hd.2
      simp only [Q, φ, mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨h1_pos, h1P⟩, ⟨h2_pos, h2P⟩⟩, (squarefree_prod_primes hA).1, (squarefree_prod_primes hB).1, ?_⟩
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hab.2 hp (heq ▸ hq)
      exact (Nat.coprime_primes (hA p hp) (hB q hq)).mpr hne
    simp only [φ, mem_union, mem_product, mem_Icc]
    by_cases h1P : ∏ p ∈ A, p ≤ P
    · refine Or.inr ⟨⟨h1_pos, h1_le⟩, ⟨?_, h2_le⟩⟩
      by_contra hlt; exact hnotQ ⟨h1P, by omega⟩
    · exact Or.inl ⟨⟨by omega, h1_le⟩, ⟨h2_pos, h2_le⟩⟩
  have hg_abs : ∀ d : ℕ × ℕ, |g d| ≤ (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2)) := by
    intro d
    unfold g
    split_ifs
    · have hden : (0 : ℝ) ≤ ((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2) := by positivity
      rw [abs_div, abs_of_nonneg hden]
      have hmu : |((mu d.1 * mu d.2 : ℤ) : ℝ)| ≤ 1 := by
        push_cast; rw [abs_mul]
        nlinarith [abs_mu_le_one d.1, abs_mu_le_one d.2, abs_nonneg (mu d.1 : ℝ), abs_nonneg (mu d.2 : ℝ)]
      exact div_le_div_of_nonneg_right hmu hden
    · simp; positivity
  calc |∑ d ∈ T \ Q, g d|
      ≤ ∑ d ∈ T \ Q, |g d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ T \ Q, (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun d _ => hg_abs d
    _ ≤ ∑ d ∈ (((Finset.Icc (P + 1) M) ×ˢ (Finset.Icc 1 M)) ∪
          ((Finset.Icc 1 M) ×ˢ (Finset.Icc (P + 1) M))),
          (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_M (fun _ _ _ => by positivity)
    _ ≤ (∑ d ∈ ((Finset.Icc (P + 1) M) ×ˢ (Finset.Icc 1 M)),
          (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2))) +
        (∑ d ∈ ((Finset.Icc 1 M) ×ˢ (Finset.Icc (P + 1) M)),
          (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2))) :=
        sum_union_le_add _ _ (fun _ _ => by positivity)
    _ ≤ (1 / (P : ℝ)) * 2 + 2 * (1 / (P : ℝ)) := by
        have hfac : ∀ A B : Finset ℕ,
            ∑ d ∈ (A ×ˢ B), (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2)) =
            (∑ a ∈ A, (1 : ℝ) / ((a : ℝ) ^ 2)) * (∑ b ∈ B, (1 : ℝ) / ((b : ℝ) ^ 2)) := by
          intro A B
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        rw [hfac, hfac]
        have h1 := mul_le_mul (sum_inv_sq_tail_le hP M) (sum_inv_sq_le_two M)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        have h2 := mul_le_mul (sum_inv_sq_le_two M) (sum_inv_sq_tail_le hP M)
          (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
        linarith
    _ = 4 / (P : ℝ) := by ring

/-- Quantitative convergence of `mirskyDoubleSum Z` to `mirskyP2`: `|mirskyDoubleSum Z - mirskyP2| ≤ 4 / Z`. -/
theorem abs_mirskyDoubleSum_sub_mirskyP2_le {Z : ℕ} (hZ : 1 ≤ Z) :
    |mirskyDoubleSum Z - mirskyP2| ≤ 4 / (Z : ℝ) := by
  have hdiff_P : ∀ P : ℕ, Z ≤ P → |mirskyDoubleSum Z - mirskyDoubleSum P| ≤ 4 / (Z : ℝ) := by
    intro P hZP
    let g : ℕ × ℕ → ℝ := fun d =>
      if Nat.Coprime d.1 d.2 then ((mu d.1 * mu d.2 : ℤ) : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2)) else 0
    have hsub : Finset.Icc 1 Z ×ˢ Finset.Icc 1 Z ⊆ Finset.Icc 1 P ×ˢ Finset.Icc 1 P :=
      Finset.product_subset_product (Finset.Icc_subset_Icc_right hZP) (Finset.Icc_subset_Icc_right hZP)
    have hrew : mirskyDoubleSum P - mirskyDoubleSum Z =
        ∑ d ∈ ((Finset.Icc 1 P ×ˢ Finset.Icc 1 P) \ (Finset.Icc 1 Z ×ˢ Finset.Icc 1 Z)), g d := by
      have h1 : mirskyDoubleSum P = ∑ d ∈ (Finset.Icc 1 P ×ˢ Finset.Icc 1 P), g d := by
        symm; rw [Finset.sum_product]; rfl
      have h2 : mirskyDoubleSum Z = ∑ d ∈ (Finset.Icc 1 Z ×ˢ Finset.Icc 1 Z), g d := by
        symm; rw [Finset.sum_product]; rfl
      rw [h1, h2, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    rw [abs_sub_comm, hrew]
    have hcov : (Finset.Icc 1 P ×ˢ Finset.Icc 1 P) \ (Finset.Icc 1 Z ×ˢ Finset.Icc 1 Z) ⊆
        (Finset.Icc (Z + 1) P ×ˢ Finset.Icc 1 P) ∪ (Finset.Icc 1 P ×ˢ Finset.Icc (Z + 1) P) := by
      intro ⟨a, b⟩ h
      simp only [Finset.mem_sdiff, mem_product, mem_Icc, mem_union] at h ⊢
      by_cases ha : a ≤ Z
      · exact Or.inr ⟨h.1.1, ⟨by omega, h.1.2.2⟩⟩
      · exact Or.inl ⟨⟨by omega, h.1.1.2⟩, h.1.2⟩
    have hg_abs : ∀ d : ℕ × ℕ, |g d| ≤ (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2)) := by
      intro d; unfold g; split_ifs
      · have hden : (0 : ℝ) ≤ ((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2) := by positivity
        rw [abs_div, abs_of_nonneg hden]
        have hmu : |((mu d.1 * mu d.2 : ℤ) : ℝ)| ≤ 1 := by
          push_cast; rw [abs_mul]
          nlinarith [abs_mu_le_one d.1, abs_mu_le_one d.2, abs_nonneg (mu d.1 : ℝ), abs_nonneg (mu d.2 : ℝ)]
        exact div_le_div_of_nonneg_right hmu hden
      · simp; positivity
    calc |∑ d ∈ ((Finset.Icc 1 P ×ˢ Finset.Icc 1 P) \ (Finset.Icc 1 Z ×ˢ Finset.Icc 1 Z)), g d|
        ≤ ∑ d ∈ ((Finset.Icc (Z + 1) P ×ˢ Finset.Icc 1 P) ∪ (Finset.Icc 1 P ×ˢ Finset.Icc (Z + 1) P)),
            (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2)) :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (le_trans (Finset.sum_le_sum fun d _ => hg_abs d)
              (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)))
      _ ≤ (∑ d ∈ (Finset.Icc (Z + 1) P ×ˢ Finset.Icc 1 P), (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2))) +
          (∑ d ∈ (Finset.Icc 1 P ×ˢ Finset.Icc (Z + 1) P), (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2))) :=
          sum_union_le_add _ _ (fun _ _ => by positivity)
      _ ≤ (1 / (Z : ℝ)) * 2 + 2 * (1 / (Z : ℝ)) := by
          have hfac : ∀ A B : Finset ℕ,
              ∑ d ∈ (A ×ˢ B), (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2)) =
              (∑ a ∈ A, (1 : ℝ) / ((a : ℝ) ^ 2)) * (∑ b ∈ B, (1 : ℝ) / ((b : ℝ) ^ 2)) := by
            intro A B; rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          rw [hfac, hfac]
          have h1 := mul_le_mul (sum_inv_sq_tail_le hZ P) (sum_inv_sq_le_two P)
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          have h2 := mul_le_mul (sum_inv_sq_le_two P) (sum_inv_sq_tail_le hZ P)
            (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
          linarith
      _ = 4 / (Z : ℝ) := by ring
  have htend_lhs : Tendsto (fun P : ℕ => |mirskyDoubleSum Z - mirskyPrimeProd P|) atTop
      (𝓝 |mirskyDoubleSum Z - mirskyP2|) :=
    ((tendsto_const_nhds.sub tendsto_mirskyPrimeProd).abs)
  have htend_rhs : Tendsto (fun P : ℕ => 4 / (Z : ℝ) + 4 / (P : ℝ)) atTop (𝓝 (4 / (Z : ℝ))) := by
    have h0 : Tendsto (fun P : ℕ => 4 / (P : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 4
    simpa using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
  filter_upwards [Filter.eventually_ge_atTop Z] with P hZP
  have hP1 : 1 ≤ P := le_trans hZ hZP
  have htri := abs_add_le (mirskyDoubleSum Z - mirskyDoubleSum P) (mirskyDoubleSum P - mirskyPrimeProd P)
  rw [sub_add_sub_cancel] at htri
  have h1 := hdiff_P P hZP
  have h2 := abs_mirskyPrimeProd_sub_doubleSum_le hP1
  rw [abs_sub_comm] at h2
  linarith

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `mirskyP2 ≤ mirskyPrimeProd 3 = 7 / 18` and convergence bound at `Z = 10`. -/
example :
    mirskyP2 ≤ mirskyPrimeProd 3
    ∧ |mirskyDoubleSum 10 - mirskyP2| ≤ 4 / (10 : ℝ) :=
  ⟨mirskyP2_le_primeProd 3, abs_mirskyDoubleSum_sub_mirskyP2_le (by norm_num)⟩

end ZeroHardGapAH.ParityLipschitz
