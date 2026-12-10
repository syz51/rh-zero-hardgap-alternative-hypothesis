/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.BFLemma22
import MicroWindow.SeamC.MicroLayerCake

/-!
# companion Seam (c) — Harmonic, Continuity & Markov Helpers (`BFHLemma71Helpers`)

100% pure-Mathlib elementary harmonic, telescoping, log-monotonicity, Dirichlet-sum
continuity, finite union bound, and Markov prime-block inequalities shared by
`BFHLemma71Blocks`, `BFHLemma71Engine`, and `SeamCProp41`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter

namespace MicroWindow.SeamC

noncomputable section

/-! ## 1. Elementary Harmonic, Monotonicity & Continuity Helpers -/

lemma sum_inv_Icc_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
    have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    linarith

lemma sum_inv_sq_Ioc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
  by_cases hab : b ≤ a
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hab
    have hstep : ∀ n ∈ Finset.Ioc a b,
        (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := fun n hn => by
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
      rw [hcast, div_sub_div _ _ (by linarith) hn_pos.ne', one_mul, mul_one,
        show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    have hsum_le := Finset.sum_le_sum hstep
    have htele : ∑ n ∈ Finset.Ioc a b, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 / (a : ℝ) - 1 / (b : ℝ) := by
      have hsh : ∑ n ∈ Finset.Ioc a b, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
          -(∑ k ∈ Finset.Ico a b, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 / (k : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_Ico]; omega
        · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Ioc] at hn₁ hn₂; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k + 1, by rw [Finset.mem_Ioc]; omega, by omega⟩
        · intro n hn; rw [Finset.mem_Ioc] at hn; rw [show n - 1 + 1 = n by omega]; ring
      rw [hsh, Finset.sum_Ico_sub (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hab.le]; ring
    rw [htele] at hsum_le
    linarith [show (0 : ℝ) ≤ 1 / (b : ℝ) by positivity]

lemma sum_inv_sq_Ico_le_two (J : ℕ) :
    ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) ≤ 2 := by
  by_cases hJ : J ≤ 1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
  · push Not at hJ
    have hbij : ∑ j ∈ Finset.Ico 1 J, (1 : ℝ) / (((J - j : ℕ) : ℝ) ^ 2) =
        ∑ m ∈ Finset.Icc 1 (J - 1), (1 : ℝ) / ((m : ℝ) ^ 2) := by
      refine Finset.sum_bij (fun j _ => J - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨J - m, by rw [Finset.mem_Ico]; omega, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hsplit : Finset.Icc 1 (J - 1) = insert 1 (Finset.Ioc 1 (J - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_inv_sq_Ioc_le 1 (J - 1) le_rfl
    norm_num at htail ⊢; linarith

lemma div_log_mono {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hloga : 1 ≤ Real.log a := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ha
  have hlogb : 1 ≤ Real.log b := hloga.trans (Real.log_le_log ha_pos hab)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : Real.log b = Real.log a + Real.log (b / a) := by
    rw [Real.log_div hb_pos.ne' ha_pos.ne']; ring
  have h2 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  have h3 : a * Real.log (b / a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left h2 ha_pos.le
    rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one] at this; exact this
  nlinarith

lemma log_sq_div_le_four_mul {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    (Real.log b) ^ 2 / b ≤ 4 * ((Real.log a) ^ 2 / a) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hloga : 1 ≤ Real.log a := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ha
  set r : ℝ := b / a
  have hr1 : 1 ≤ r := (one_le_div ha_pos).mpr hab
  have hr_pos : 0 < r := by linarith
  have hlogb : Real.log b = Real.log a + Real.log r := by
    rw [← Real.log_mul ha_pos.ne' hr_pos.ne']; congr 1; dsimp only [r]; field_simp [ha_pos.ne']
  have hlogr : Real.log r ≤ 2 * Real.sqrt r - 2 := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr_pos)
    have h2 : Real.log r = 2 * Real.log (Real.sqrt r) := by rw [Real.log_sqrt hr_pos.le]; ring
    linarith
  have hfac : 1 + Real.log r ≤ 2 * Real.sqrt r := by linarith
  have hlogb_le : Real.log b ≤ Real.log a * (2 * Real.sqrt r) := by
    rw [hlogb]
    have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
    nlinarith
  have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith [Real.add_one_le_exp 1])) hlogb_le 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hr_pos.le] at hsq
  have hbr : b = a * r := by dsimp only [r]; field_simp [ha_pos.ne']
  rw [div_le_iff₀ hb_pos]
  have h4 : 4 * ((Real.log a) ^ 2 / a) * b = (Real.log a) ^ 2 * (4 * r) := by rw [hbr]; field_simp [ha_pos.ne']
  linarith

lemma factorial_le_pow_self (q : ℕ) : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hk : (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) k
    exact mul_le_mul_of_nonneg_left (ih.trans hk) (Nat.cast_nonneg _)

lemma continuous_norm_dirichletSum_pow (S : Finset ℕ) (coeff : ℕ → ℂ) (k : ℕ → ℕ)
    (hS : ∀ p ∈ S, 1 ≤ k p) (m : ℕ) :
    Continuous (fun t : ℝ => ‖∑ p ∈ S, coeff p * (k p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ m) := by
  have hcTerm : ∀ (a : ℂ) (n : ℕ), 1 ≤ n →
      Continuous (fun t : ℝ => a * (n : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
    intro a n hn
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (fun t : ℝ => a * (n : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ => a * Complex.exp (Complex.log (n : ℂ) * (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
      ext t; rw [Complex.cpow_def_of_ne_zero hne]
    rw [heq]
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg)))
  have hcSum : Continuous (fun t : ℝ => ∑ p ∈ S, coeff p * (k p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert p s hps ih =>
      simp_rw [Finset.sum_insert hps]
      exact (hcTerm (coeff p) (k p) (hS p (Finset.mem_insert_self p s))).add
        (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
  exact (hcSum.norm).pow m

/-! ## 2. Union Bound & Markov Prime-Block Inequalities -/

lemma finset_union_bound {P : Set ℝ → ℝ}
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B)
    (hP_union : ∀ A B : Set ℝ, P (A ∪ B) ≤ P A + P B)
    (hP_empty : P ∅ = 0)
    {ι : Type*} (s : Finset ι) (A : ι → Set ℝ) :
    P (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [hP_empty]
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    have hsub : (⋃ i ∈ insert a s, A i) ⊆ A a ∪ (⋃ i ∈ s, A i) := by
      intro x hx; simp only [Set.mem_iUnion, Finset.mem_insert] at hx
      rcases hx with ⟨i, rfl | hi, hxi⟩
      · exact Or.inl hxi
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩)
    exact (hP_mono hsub).trans ((hP_union _ _).trans (add_le_add le_rfl ih))

lemma markov_prime_block_le {T C_M lam : ℝ} {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    {S : Finset ℕ} {q : ℕ} {coeff : ℕ → ℂ} {X_max : ℝ}
    (hCM : 0 ≤ C_M) (hlam : 0 < lam) (hq : 1 ≤ q)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B) (hP_empty : P ∅ = 0)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hMomP : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q' : ℕ}, 1 ≤ B →
      (∀ p ∈ S', p ≤ B) → ∀ c' : ℕ → ℂ, 1 ≤ q' → ((B ^ q' : ℕ) : ℝ) ≤ X_max →
      E (fun t => ‖∑ p ∈ S', c' p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) ≤
        C_M * (Nat.factorial q' : ℝ) * (∑ p ∈ S', ‖c' p‖ ^ 2 / (p : ℝ)) ^ q')
    (hB_le : ∀ {B : ℕ}, (∀ p ∈ S, p ≤ B) → (∃ p ∈ S, p = B) → ((B ^ q : ℕ) : ℝ) ≤ X_max) :
    P {t ∈ Set.Icc T (2 * T) | lam < ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * ((q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) / lam ^ 2) ^ q := by
  by_cases hne : S.Nonempty
  · set B : ℕ := S.max' hne
    have hB_mem : B ∈ S := Finset.max'_mem S hne
    have hB1 : 1 ≤ B := (hS B hB_mem).pos
    have hSB : ∀ p ∈ S, p ≤ B := fun p hp => Finset.le_max' S p hp
    have hBq : ((B ^ q : ℕ) : ℝ) ≤ X_max := hB_le hSB ⟨B, hB_mem, rfl⟩
    have hsub : {t ∈ Set.Icc T (2 * T) | lam < ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ⊆
        {t ∈ Set.Icc T (2 * T) | lam ^ (2 * q) < ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)} :=
      fun t ht => ⟨ht.1, pow_lt_pow_left₀ ht.2 hlam.le (by omega)⟩
    have hm1 := (hP_mono hsub).trans (hMarkov _ (lam ^ (2 * q)) (pow_pos hlam _)
      (fun t _ => pow_nonneg (norm_nonneg _) _)
      (continuous_norm_dirichletSum_pow S coeff id (fun p hp => (hS p hp).pos) (2 * q)))
    have hm2 := hMomP hS hB1 hSB coeff hq hBq
    have hfac := factorial_le_pow_self q
    have hdiv_eq : C_M * ((q : ℝ) ^ q * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) / lam ^ (2 * q) =
        C_M * ((q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) / lam ^ 2) ^ q := by
      rw [div_pow, mul_pow, ← pow_mul, mul_comm 2 q]; ring
    calc P {t ∈ Set.Icc T (2 * T) | lam < ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}
        ≤ E (fun t => ‖∑ p ∈ S, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) / lam ^ (2 * q) := hm1
      _ ≤ (C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) / lam ^ (2 * q) :=
          div_le_div_of_nonneg_right hm2 (pow_nonneg hlam.le _)
      _ ≤ (C_M * ((q : ℝ) ^ q * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q)) / lam ^ (2 * q) := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hlam.le _)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q)) hCM
      _ = C_M * ((q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / (p : ℝ)) / lam ^ 2) ^ q := hdiv_eq
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    have hemp : {t ∈ Set.Icc T (2 * T) | lam < ‖∑ p ∈ (∅ : Finset ℕ), coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} = ∅ := by
      ext t; simp only [Finset.sum_empty, norm_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _; exact hlam.le
    rw [hemp, hP_empty]; positivity

lemma markov_primeSq_block_le {T C_M lam : ℝ} {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    {S : Finset ℕ} {q : ℕ} {coeff : ℕ → ℂ} {X_max : ℝ}
    (hCM : 0 ≤ C_M) (hlam : 0 < lam) (hq : 1 ≤ q)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B) (hP_empty : P ∅ = 0)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hMomSq : ∀ {S' : Finset ℕ}, (∀ p ∈ S', Nat.Prime p) → ∀ {B q' : ℕ}, 1 ≤ B →
      (∀ p ∈ S', p ≤ B) → ∀ c' : ℕ → ℂ, 1 ≤ q' → ((B ^ (2 * q') : ℕ) : ℝ) ≤ X_max →
      E (fun t => ‖∑ p ∈ S', c' p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q')) ≤
        C_M * (Nat.factorial q' : ℝ) * (∑ p ∈ S', ‖c' p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q')
    (hB_le : ∀ {B : ℕ}, (∀ p ∈ S, p ≤ B) → (∃ p ∈ S, p = B) → ((B ^ (2 * q) : ℕ) : ℝ) ≤ X_max) :
    P {t ∈ Set.Icc T (2 * T) | lam < ‖∑ p ∈ S, coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      C_M * ((q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) / lam ^ 2) ^ q := by
  by_cases hne : S.Nonempty
  · set B : ℕ := S.max' hne
    have hB_mem : B ∈ S := Finset.max'_mem S hne
    have hB1 : 1 ≤ B := (hS B hB_mem).pos
    have hSB : ∀ p ∈ S, p ≤ B := fun p hp => Finset.le_max' S p hp
    have hBq : ((B ^ (2 * q) : ℕ) : ℝ) ≤ X_max := hB_le hSB ⟨B, hB_mem, rfl⟩
    have hsub : {t ∈ Set.Icc T (2 * T) | lam < ‖∑ p ∈ S, coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ⊆
        {t ∈ Set.Icc T (2 * T) | lam ^ (2 * q) < ‖∑ p ∈ S, coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)} :=
      fun t ht => ⟨ht.1, pow_lt_pow_left₀ ht.2 hlam.le (by omega)⟩
    have hm1 := (hP_mono hsub).trans (hMarkov _ (lam ^ (2 * q)) (pow_pos hlam _)
      (fun t _ => pow_nonneg (norm_nonneg _) _)
      (continuous_norm_dirichletSum_pow S coeff (fun p => p ^ 2) (fun p hp => Nat.pow_pos (hS p hp).pos) (2 * q)))
    have hm2 := hMomSq hS hB1 hSB coeff hq hBq
    have hfac := factorial_le_pow_self q
    have hdiv_eq : C_M * ((q : ℝ) ^ q * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) / lam ^ (2 * q) =
        C_M * ((q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) / lam ^ 2) ^ q := by
      rw [div_pow, mul_pow, ← pow_mul, mul_comm 2 q]; ring
    calc P {t ∈ Set.Icc T (2 * T) | lam < ‖∑ p ∈ S, coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖}
        ≤ E (fun t => ‖∑ p ∈ S, coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) / lam ^ (2 * q) := hm1
      _ ≤ (C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) / lam ^ (2 * q) :=
          div_le_div_of_nonneg_right hm2 (pow_nonneg hlam.le _)
      _ ≤ (C_M * ((q : ℝ) ^ q * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)) / lam ^ (2 * q) := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hlam.le _)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q)) hCM
      _ = C_M * ((q : ℝ) * (∑ p ∈ S, ‖coeff p‖ ^ 2 / ((p : ℝ) ^ 2)) / lam ^ 2) ^ q := hdiv_eq
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    have hemp : {t ∈ Set.Icc T (2 * T) | lam < ‖∑ p ∈ (∅ : Finset ℕ), coeff p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} = ∅ := by
      ext t; simp only [Finset.sum_empty, norm_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _; exact hlam.le
    rw [hemp, hP_empty]; positivity

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_inv_sq_Ico_le_two 5`, `div_log_mono` at `e ≤ 10`, and `factorial_le_pow_self 4`. -/
example :
    (∑ j ∈ Finset.Ico 1 5, (1 : ℝ) / (((5 - j : ℕ) : ℝ) ^ 2) ≤ 2) ∧
    (Real.exp 1 / Real.log (Real.exp 1) ≤ 10 / Real.log 10) ∧
    ((Nat.factorial 4 : ℝ) ≤ (4 : ℝ) ^ 4) :=
  ⟨sum_inv_sq_Ico_le_two 5, div_log_mono le_rfl (by linarith [Real.exp_one_lt_d9]),
    factorial_le_pow_self 4⟩

end MicroWindow.SeamC
