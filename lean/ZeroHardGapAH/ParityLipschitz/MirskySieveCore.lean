/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Elementary Mirsky (1949) Sieve Core: Möbius-Square Identity & Tail Moments (`companion` Thm. 2(1))

Pure-Mathlib core lemmas for Mirsky's (1949) elementary squarefree 2-point sieve (100% `Tao15`-free
and `TT25`-free):
1. **Exact Möbius-square inclusion-exclusion** (`muSq_eq_sum_moebius_sq_div`): for every `n ≥ 1`,
   `μ(n)^2 = ∑_{1 ≤ d ≤ n, d^2 ∣ n} μ(d)`.
2. **Truncated sieve split** (`muSq_eq_truncA_add_tailR`): `μ(n)^2 = A_Z(n) + R_Z(n)` at cutoff `Z`.
3. **First and second moments of square-divisor tail `τ_{sq, > Z}`** (`sum_tauSqGt_le`,
   `sum_tauSqGt_sq_le`): `∑_{m=1}^M τ_{sq, > Z}(m) ≤ M / Z` and
   `∑_{m=1}^M τ_{sq, > Z}(m)^2 ≤ 4 M (2 + log Z) / Z` for all `Z ≥ 1`.
-/

namespace ZeroHardGapAH.ParityLipschitz

open scoped BigOperators
open Finset

/-! ## Section 1: Exact Möbius-Square Inclusion-Exclusion -/

/-- Integer-valued Möbius function `μ(n)`. -/
def mu (n : ℕ) : ℤ := ArithmeticFunction.moebius n

/-- Squarefree indicator `μ(n)^2 ∈ {0, 1}` as an integer. -/
def muSq (n : ℕ) : ℤ := (mu n) ^ 2

/-- Real-valued squarefree indicator `μ(n)^2 ∈ {0, 1}`. -/
def sqfInd (n : ℕ) : ℝ := (muSq n : ℝ)

lemma muSq_eq_ite_squarefree (n : ℕ) : muSq n = if Squarefree n then 1 else 0 := by
  unfold muSq mu
  by_cases h : Squarefree n
  · rw [ite_eq_left h, ArithmeticFunction.moebius_sq_eq_one_of_squarefree h]
  · rw [ite_eq_right h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; norm_num

lemma sqfInd_nonneg (n : ℕ) : 0 ≤ sqfInd n := by
  unfold sqfInd; rw [muSq_eq_ite_squarefree]; split_ifs <;> norm_num

lemma sqfInd_le_one (n : ℕ) : sqfInd n ≤ 1 := by
  unfold sqfInd; rw [muSq_eq_ite_squarefree]; split_ifs <;> norm_num

lemma abs_mu_le_one (n : ℕ) : |(mu n : ℝ)| ≤ 1 := by
  unfold mu
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

/-- Largest square-root divisor `s = ∏_p p^{⌊v_p(n)/2⌋}` of `n ≥ 1`. -/
noncomputable def maxSqRoot (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

lemma maxSqRoot_pos (n : ℕ) : 0 < maxSqRoot n := by
  unfold maxSqRoot
  refine Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

lemma maxSqRoot_factorization (n p : ℕ) :
    (maxSqRoot n).factorization p = n.factorization p / 2 := by
  unfold maxSqRoot
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  change (Finsupp.applyAddHom p) (∑ x ∈ n.primeFactors, (x ^ (n.factorization x / 2)).factorization) = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply]
  have hterm : ∀ q ∈ n.primeFactors,
      (q ^ (n.factorization q / 2)).factorization p =
        if q = p then n.factorization p / 2 else 0 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hqp.factorization,
      Finsupp.single_apply]
    by_cases heq : q = p
    · subst heq; simp
    · simp [heq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hp : p ∈ n.primeFactors
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    have hzero : n.factorization p = 0 := by
      by_contra hne
      have hp_mem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hp_mem
      exact hp hp_mem
    simp [hzero]

lemma sq_dvd_iff_dvd_maxSqRoot {n d : ℕ} (hn : n ≠ 0) (hd : d ≠ 0) :
    d ^ 2 ∣ n ↔ d ∣ maxSqRoot n := by
  have hs0 : maxSqRoot n ≠ 0 := (maxSqRoot_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd) hn,
      ← Nat.factorization_le_iff_dvd hd hs0]
  constructor
  · intro h p
    have hp := h p
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp
    rw [maxSqRoot_factorization n p]
    omega
  · intro h p
    have hp := h p
    rw [maxSqRoot_factorization n p] at hp
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    omega

lemma maxSqRoot_eq_one_iff_squarefree {n : ℕ} (hn : n ≠ 0) :
    maxSqRoot n = 1 ↔ Squarefree n := by
  constructor
  · intro hs1
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpsq
    have hdvd : p ∣ maxSqRoot n :=
      (sq_dvd_iff_dvd_maxSqRoot hn hp.ne_zero).mp (by simpa [sq] using hpsq)
    rw [hs1] at hdvd
    exact hp.not_dvd_one hdvd
  · intro hsqf
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpsq : p ^ 2 ∣ n := (sq_dvd_iff_dvd_maxSqRoot hn hp.ne_zero).mpr hpdvd
    have hu : IsUnit p := hsqf p (by simpa [sq] using hpsq)
    exact hp.ne_one (Nat.isUnit_iff.mp hu)

/-- **Exact Möbius-square inclusion-exclusion identity:**
For every `n ≥ 1`, `μ(n)^2 = ∑_{1 ≤ d ≤ n, d^2 ∣ n} μ(d)`. -/
theorem muSq_eq_sum_moebius_sq_div {n : ℕ} (hn : 1 ≤ n) :
    muSq n = ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n), mu d := by
  have hn0 : n ≠ 0 := by omega
  have hfilt : (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n) = (maxSqRoot n).divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdvd⟩
      exact ⟨(sq_dvd_iff_dvd_maxSqRoot hn0 (by omega)).mp hdvd, (maxSqRoot_pos n).ne'⟩
    · rintro ⟨hdvd, _⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (maxSqRoot_pos n)
      have hsq : d ^ 2 ∣ n := (sq_dvd_iff_dvd_maxSqRoot hn0 hdpos.ne').mpr hdvd
      have hd_le_n : d ≤ n := le_trans (Nat.le_self_pow (by norm_num) d) (Nat.le_of_dvd (by omega) hsq)
      exact ⟨⟨hdpos, hd_le_n⟩, hsq⟩
  rw [hfilt]
  have hconv : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (maxSqRoot n) =
      (1 : ArithmeticFunction ℤ) (maxSqRoot n) := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.mul_apply] at hconv
  have hsum_eq : ∑ d ∈ (maxSqRoot n).divisors, mu d =
      ∑ x ∈ Nat.divisorsAntidiagonal (maxSqRoot n),
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 := by
    rw [Nat.sum_divisorsAntidiagonal (fun a b =>
      ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hq_pos : 0 < maxSqRoot n / d :=
      Nat.div_pos (Nat.le_of_dvd (maxSqRoot_pos n) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (maxSqRoot_pos n))
    simp [mu, ArithmeticFunction.zeta_apply, hq_pos.ne']
  rw [hsum_eq, hconv, ArithmeticFunction.one_apply, muSq_eq_ite_squarefree]
  by_cases hsq : Squarefree n
  · have hs1 : maxSqRoot n = 1 := (maxSqRoot_eq_one_iff_squarefree hn0).mpr hsq
    simp [hsq, hs1]
  · have hsne : maxSqRoot n ≠ 1 := fun h => hsq ((maxSqRoot_eq_one_iff_squarefree hn0).mp h)
    simp [hsq, hsne]

/-! ## Section 2: Truncated Sieve Split & Elementary Summation Bounds -/

/-- Truncated Möbius-square main sum `A_Z(n) = ∑_{1 ≤ d ≤ Z, d^2 ∣ n} μ(d)`. -/
def mirskyTruncA (Z n : ℕ) : ℤ :=
  ∑ d ∈ (Finset.Icc 1 Z).filter (fun d => d ^ 2 ∣ n), mu d

/-- Truncated Möbius-square tail sum `R_Z(n) = ∑_{Z < d ≤ n, d^2 ∣ n} μ(d)`. -/
def mirskyTailR (Z n : ℕ) : ℤ :=
  ∑ d ∈ (Finset.Icc (Z + 1) n).filter (fun d => d ^ 2 ∣ n), mu d

/-- Number of square divisors `d > Z` of `n`: `τ_{sq, > Z}(n) = #{Z < d ≤ n : d^2 ∣ n}`. -/
def tauSqGt (Z n : ℕ) : ℕ :=
  ((Finset.Icc (Z + 1) n).filter (fun d => d ^ 2 ∣ n)).card

lemma muSq_eq_truncA_add_tailR {n : ℕ} (hn : 1 ≤ n) (Z : ℕ) :
    muSq n = mirskyTruncA Z n + mirskyTailR Z n := by
  rw [muSq_eq_sum_moebius_sq_div hn]
  unfold mirskyTruncA mirskyTailR
  have h1 : (Finset.Icc 1 Z).filter (fun d => d ^ 2 ∣ n) =
      (Finset.Icc 1 (min Z n)).filter (fun d => d ^ 2 ∣ n) := by
    ext d
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hd1, hdZ⟩, hdvd⟩
      have hdn : d ≤ n := le_trans (Nat.le_self_pow (by norm_num) d) (Nat.le_of_dvd (by omega) hdvd)
      exact ⟨⟨hd1, le_min hdZ hdn⟩, hdvd⟩
    · rintro ⟨⟨hd1, hdm⟩, hdvd⟩
      exact ⟨⟨hd1, le_trans hdm (min_le_left Z n)⟩, hdvd⟩
  rw [h1]
  have hdisj : Disjoint ((Finset.Icc 1 (min Z n)).filter (fun d => d ^ 2 ∣ n))
      ((Finset.Icc (Z + 1) n).filter (fun d => d ^ 2 ∣ n)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [mem_filter, mem_Icc] at hd1 hd2
    have := le_trans hd1.1.2 (min_le_left Z n)
    omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext d
  simp only [mem_union, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hd1, hdn⟩, hdvd⟩
    by_cases hle : d ≤ Z
    · exact Or.inl ⟨⟨hd1, le_min hle hdn⟩, hdvd⟩
    · exact Or.inr ⟨⟨by omega, hdn⟩, hdvd⟩
  · rintro (⟨⟨hd1, hdm⟩, hdvd⟩ | ⟨⟨hdZ, hdn⟩, hdvd⟩)
    · exact ⟨⟨hd1, le_trans hdm (min_le_right Z n)⟩, hdvd⟩
    · exact ⟨⟨by omega, hdn⟩, hdvd⟩

lemma abs_mirskyTailR_le_tauSqGt (Z n : ℕ) :
    |(mirskyTailR Z n : ℝ)| ≤ (tauSqGt Z n : ℝ) := by
  unfold mirskyTailR tauSqGt
  push_cast
  calc
    |∑ d ∈ (Finset.Icc (Z + 1) n).filter (fun d => d ^ 2 ∣ n), (mu d : ℝ)|
        ≤ ∑ d ∈ (Finset.Icc (Z + 1) n).filter (fun d => d ^ 2 ∣ n), |(mu d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ (Finset.Icc (Z + 1) n).filter (fun d => d ^ 2 ∣ n), (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => abs_mu_le_one d
    _ = (((Finset.Icc (Z + 1) n).filter (fun d => d ^ 2 ∣ n)).card : ℝ) := by simp

/-- Elementary telescoping bound `∑_{d = k+1}^M 1/d^2 ≤ 1/k` for all `k ≥ 1`. -/
lemma sum_inv_sq_tail_le {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    ∑ d ∈ Finset.Icc (k + 1) M, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / (k : ℝ) := by
  by_cases hM : M < k + 1
  · have hemp : Finset.Icc (k + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hM
    have htele : ∑ d ∈ Finset.Icc (k + 1) M, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
        1 / (k : ℝ) - 1 / (M : ℝ) := by
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [show Finset.Icc (k + 1) (m + 1) = insert (m + 1) (Finset.Icc (k + 1) m) by
          ext x; simp only [mem_Icc, mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [mem_Icc]; omega), ih]
        simp only [Nat.add_sub_cancel]
        ring
    have hstep : ∀ d ∈ Finset.Icc (k + 1) M,
        (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
      intro d hd
      simp only [mem_Icc] at hd
      have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hd_cast]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
        linarith
      have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
        linarith
      have heq : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * (d : ℝ)) := by
        field_simp [hdm1_pos.ne', hd_pos.ne']; ring
      rw [heq]
      apply one_div_le_one_div_of_le (mul_pos hdm1_pos hd_pos)
      nlinarith
    calc
      ∑ d ∈ Finset.Icc (k + 1) M, (1 : ℝ) / ((d : ℝ) ^ 2)
          ≤ ∑ d ∈ Finset.Icc (k + 1) M, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
            Finset.sum_le_sum hstep
      _ = 1 / (k : ℝ) - 1 / (M : ℝ) := htele
      _ ≤ 1 / (k : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
            linarith

/-- Elementary bound `∑_{d=1}^M 1/d^2 ≤ 2`. -/
lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 2 := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_inv_sq_tail_le (k := 1) le_rfl M
    norm_num at htail ⊢
    linarith

/-- Elementary harmonic bound `∑_{g=1}^Z 1/g ≤ 1 + log Z` for `Z ≥ 1`. -/
lemma harmonic_le_one_add_log {Z : ℕ} (hZ : 1 ≤ Z) :
    ∑ g ∈ Finset.Icc 1 Z, (1 : ℝ) / (g : ℝ) ≤ 1 + Real.log (Z : ℝ) := by
  induction Z, hZ using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [Finset.sum_insert (by simp only [mem_Icc]; omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hratio : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1_pos.ne']; ring
      have hexp : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ -(1 / ((m + 1 : ℕ) : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [hratio] at h1 ⊢
        linarith
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hexp
      linarith
    linarith

/-- Divisibility count inside `Icc 1 M`: `#{m ∈ Icc 1 M : q ∣ m} = M / q` for `q ≥ 1`. -/
lemma card_Icc_dvd (M : ℕ) {q : ℕ} (hq : 0 < q) :
    ((Finset.Icc 1 M).filter (fun m => q ∣ m)).card = M / q := by
  have hbij : ((Finset.Icc 1 M).filter (fun m => q ∣ m)).card = (Finset.Icc 1 (M / q)).card := by
    refine Finset.card_bij (fun m _ => m / q) ?_ ?_ ?_
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm ⊢
      rcases hm.2 with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this; simp at hm
      have hkm : k ≤ M / q := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hm.1.2)
      rw [Nat.mul_div_cancel_left k hq]
      exact ⟨hk1, hkm⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [mem_filter] at hm₁ hm₂
      have h1 := Nat.mul_div_cancel' hm₁.2
      have h2 := Nat.mul_div_cancel' hm₂.2
      rw [← h1, ← h2, heq]
    · intro k hk
      simp only [mem_Icc] at hk
      refine ⟨q * k, ?_, Nat.mul_div_cancel_left k hq⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right q k⟩
      have := (Nat.le_div_iff_mul_le hq).mp hk.2
      linarith
  rw [hbij, Nat.card_Icc]
  simp

/-- Helper: `lcm(a, b)^2 ∣ m ↔ a^2 ∣ m ∧ b^2 ∣ m` for `a, b > 0`. -/
lemma lcm_sq_dvd_iff {a b m : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.lcm a b ^ 2 ∣ m ↔ a ^ 2 ∣ m ∧ b ^ 2 ∣ m := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hl : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hl) hm,
        ← Nat.factorization_le_iff_dvd (pow_ne_zero 2 ha) hm,
        ← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hb) hm]
    simp only [Finsupp.le_def, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_lcm ha hb, Finsupp.sup_apply]
    constructor
    · intro h
      refine ⟨fun p => ?_, fun p => ?_⟩
      · have hp := h p; exact le_trans (Nat.mul_le_mul_left 2 (le_max_left _ _)) hp
      · have hp := h p; exact le_trans (Nat.mul_le_mul_left 2 (le_max_right _ _)) hp
    · rintro ⟨h1, h2⟩ p
      have hp1 := h1 p; have hp2 := h2 p
      rcases le_total (a.factorization p) (b.factorization p) with hle | hle
      · rw [max_eq_right hle]; exact hp2
      · rw [max_eq_left hle]; exact hp1

/-! ## Section 3: First and Second Moments of `τ_{sq, > Z}` -/

/-- First moment of the square-divisor tail: `∑_{m=1}^M τ_{sq, > Z}(m) ≤ M / Z` for `Z ≥ 1`. -/
theorem sum_tauSqGt_le {Z : ℕ} (hZ : 1 ≤ Z) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (tauSqGt Z m : ℝ) ≤ (M : ℝ) / (Z : ℝ) := by
  have hswap : ∑ m ∈ Finset.Icc 1 M, (tauSqGt Z m : ℝ) =
      ∑ d ∈ Finset.Icc (Z + 1) M, (((Finset.Icc 1 M).filter (fun m => d ^ 2 ∣ m)).card : ℝ) := by
    have hnat : ∑ m ∈ Finset.Icc 1 M, tauSqGt Z m =
        ∑ d ∈ Finset.Icc (Z + 1) M, ((Finset.Icc 1 M).filter (fun m => d ^ 2 ∣ m)).card := by
      unfold tauSqGt
      simp_rw [Finset.card_filter]
      have hinner : ∀ m ∈ Finset.Icc 1 M,
          ∑ d ∈ Finset.Icc (Z + 1) m, (if d ^ 2 ∣ m then 1 else 0) =
          ∑ d ∈ Finset.Icc (Z + 1) M, (if d ^ 2 ∣ m then 1 else 0) := by
        intro m hm
        simp only [mem_Icc] at hm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm.2) ?_
        intro d hd hnot
        simp only [mem_Icc] at hd hnot
        split_ifs with hdvd
        · have hle : d ≤ m := le_trans (Nat.le_self_pow (by norm_num) d) (Nat.le_of_dvd (by omega) hdvd)
          exact absurd ⟨hd.1, hle⟩ hnot
        · rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    exact_mod_cast hnat
  rw [hswap]
  calc
    ∑ d ∈ Finset.Icc (Z + 1) M, (((Finset.Icc 1 M).filter (fun m => d ^ 2 ∣ m)).card : ℝ)
        ≤ ∑ d ∈ Finset.Icc (Z + 1) M, (M : ℝ) / ((d : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun d hd => ?_
          simp only [mem_Icc] at hd
          have hd2_pos : 0 < d ^ 2 := pow_pos (by omega) 2
          rw [card_Icc_dvd M hd2_pos]
          have hdiv : ((M / d ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / ((d ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
          simpa using hdiv
    _ = (M : ℝ) * ∑ d ∈ Finset.Icc (Z + 1) M, (1 : ℝ) / ((d : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (M : ℝ) * (1 / (Z : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hZ M) (Nat.cast_nonneg M)
    _ = (M : ℝ) / (Z : ℝ) := by ring

/-- Second moment of the square-divisor tail:
`∑_{m=1}^M τ_{sq, > Z}(m)^2 ≤ 4 M (2 + log Z) / Z` for all `Z ≥ 1`. -/
theorem sum_tauSqGt_sq_le {Z : ℕ} (hZ : 1 ≤ Z) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ((tauSqGt Z m : ℝ) ^ 2) ≤
      4 * (M : ℝ) * (2 + Real.log (Z : ℝ)) / (Z : ℝ) := by
  have hswap : ∑ m ∈ Finset.Icc 1 M, ((tauSqGt Z m : ℝ) ^ 2) =
      ∑ a ∈ Finset.Icc (Z + 1) M, ∑ b ∈ Finset.Icc (Z + 1) M,
        (((Finset.Icc 1 M).filter (fun m => Nat.lcm a b ^ 2 ∣ m)).card : ℝ) := by
    have hnat : ∑ m ∈ Finset.Icc 1 M, (tauSqGt Z m) ^ 2 =
        ∑ a ∈ Finset.Icc (Z + 1) M, ∑ b ∈ Finset.Icc (Z + 1) M,
          ((Finset.Icc 1 M).filter (fun m => Nat.lcm a b ^ 2 ∣ m)).card := by
      have hsq : ∀ m ∈ Finset.Icc 1 M,
          (tauSqGt Z m) ^ 2 =
          ∑ a ∈ Finset.Icc (Z + 1) M, ∑ b ∈ Finset.Icc (Z + 1) M,
            if Nat.lcm a b ^ 2 ∣ m then 1 else 0 := by
        intro m hm
        simp only [mem_Icc] at hm
        have htau : tauSqGt Z m = ∑ d ∈ Finset.Icc (Z + 1) M, if d ^ 2 ∣ m then 1 else 0 := by
          unfold tauSqGt
          rw [Finset.card_filter]
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm.2) ?_
          intro d hd hnot
          simp only [mem_Icc] at hd hnot
          split_ifs with hdvd
          · have hle : d ≤ m := le_trans (Nat.le_self_pow (by norm_num) d) (Nat.le_of_dvd (by omega) hdvd)
            exact absurd ⟨hd.1, hle⟩ hnot
          · rfl
        rw [sq, htau, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        simp only [mem_Icc] at ha hb
        have hlcm_sq := lcm_sq_dvd_iff (m := m) (a := a) (b := b) (by omega) (by omega)
        by_cases ha' : a ^ 2 ∣ m <;> by_cases hb' : b ^ 2 ∣ m <;> simp [hlcm_sq, ha', hb']
      rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_filter]
    exact_mod_cast hnat
  rw [hswap]
  have hle_M : ∑ a ∈ Finset.Icc (Z + 1) M, ∑ b ∈ Finset.Icc (Z + 1) M,
        (((Finset.Icc 1 M).filter (fun m => Nat.lcm a b ^ 2 ∣ m)).card : ℝ) ≤
      (M : ℝ) * ∑ p ∈ (Finset.Icc (Z + 1) M ×ˢ Finset.Icc (Z + 1) M),
        (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    simp only [mem_Icc] at ha hb
    have hl_pos : 0 < Nat.lcm a b ^ 2 := pow_pos (Nat.lcm_pos (by omega) (by omega)) 2
    rw [card_Icc_dvd M hl_pos]
    have hdiv : ((M / Nat.lcm a b ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / ((Nat.lcm a b ^ 2 : ℕ) : ℝ) :=
      Nat.cast_div_le
    simpa [div_eq_mul_inv] using hdiv
  let S3 : Finset ((ℕ × ℕ) × ℕ) :=
    ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun q => Z < q.1 * q.2)) ×ˢ Finset.Icc 1 M
  have hinj_sum : ∑ p ∈ (Finset.Icc (Z + 1) M ×ˢ Finset.Icc (Z + 1) M),
        (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) ≤
      ∑ t ∈ S3, (1 : ℝ) / (((t.1.1 : ℝ) ^ 2) * ((t.1.2 : ℝ) ^ 2) * ((t.2 : ℝ) ^ 2)) := by
    let φ : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p =>
      let g := Nat.gcd p.1 p.2
      ((g, p.1 / g), p.2 / g)
    have hmaps : ∀ p ∈ (Finset.Icc (Z + 1) M ×ˢ Finset.Icc (Z + 1) M), φ p ∈ S3 := by
      intro p hp
      simp only [mem_product, mem_Icc] at hp
      have ha0 : 0 < p.1 := by omega
      have hb0 : 0 < p.2 := by omega
      have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 ha0
      have hg_dvd_a : Nat.gcd p.1 p.2 ∣ p.1 := Nat.gcd_dvd_left p.1 p.2
      have hg_dvd_b : Nat.gcd p.1 p.2 ∣ p.2 := Nat.gcd_dvd_right p.1 p.2
      have hga : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) = p.1 := Nat.mul_div_cancel' hg_dvd_a
      simp only [S3, φ, mem_product, mem_filter, mem_Icc]
      refine ⟨⟨⟨⟨hg_pos, le_trans (Nat.le_of_dvd ha0 hg_dvd_a) hp.1.2⟩,
               ⟨Nat.div_pos (Nat.le_of_dvd ha0 hg_dvd_a) hg_pos,
                le_trans (Nat.div_le_self p.1 _) hp.1.2⟩⟩, ?_⟩,
              ⟨Nat.div_pos (Nat.le_of_dvd hb0 hg_dvd_b) hg_pos,
               le_trans (Nat.div_le_self p.2 _) hp.2.2⟩⟩
      rw [hga]; omega
    have hinj : Set.InjOn φ ↑(Finset.Icc (Z + 1) M ×ˢ Finset.Icc (Z + 1) M) := by
      intro p₁ _ p₂ _ heq
      have h1 : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := congrArg (fun x => x.1.1) heq
      have h2 : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 := congrArg (fun x => x.1.2) heq
      have h3 : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 := congrArg (fun x => x.2) heq
      have ha1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
      have ha2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
      have hb1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
      have hb2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
      ext
      · rw [← ha1, ← ha2, h2, h1]
      · rw [← hb1, ← hb2, h3, h1]
    have heq_val : ∀ p ∈ (Finset.Icc (Z + 1) M ×ˢ Finset.Icc (Z + 1) M),
        (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) =
        (1 : ℝ) / ((((φ p).1.1 : ℝ) ^ 2) * (((φ p).1.2 : ℝ) ^ 2) * (((φ p).2 : ℝ) ^ 2)) := by
      intro p hp
      simp only [mem_product, mem_Icc] at hp
      have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
      have hlcm : Nat.lcm p.1 p.2 = Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) := by
        have hmul := Nat.gcd_mul_lcm p.1 p.2
        have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
        have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
        have h3 : Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 =
            Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2)) := by
          calc Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2
              = p.1 * p.2 := hmul
            _ = (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)) *
                (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by rw [h1, h2]
            _ = Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) *
                (p.2 / Nat.gcd p.1 p.2)) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg_pos h3
      simp only [φ]
      rw [hlcm]; push_cast; ring
    rw [Finset.sum_congr rfl heq_val]
    have himg_eq := Finset.sum_image (f := fun t : (ℕ × ℕ) × ℕ =>
      (1 : ℝ) / (((t.1.1 : ℝ) ^ 2) * ((t.1.2 : ℝ) ^ 2) * ((t.2 : ℝ) ^ 2))) hinj
    rw [← himg_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
      (fun _ _ _ => by positivity)
  have hS3_factor :
      ∑ t ∈ S3, (1 : ℝ) / (((t.1.1 : ℝ) ^ 2) * ((t.1.2 : ℝ) ^ 2) * ((t.2 : ℝ) ^ 2)) =
      (∑ q ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun q => Z < q.1 * q.2),
        (1 : ℝ) / (((q.1 : ℝ) ^ 2) * ((q.2 : ℝ) ^ 2))) *
      (∑ v ∈ Finset.Icc 1 M, (1 : ℝ) / ((v : ℝ) ^ 2)) := by
    simp only [S3]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hgu_bound :
      ∑ q ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun q => Z < q.1 * q.2),
        (1 : ℝ) / (((q.1 : ℝ) ^ 2) * ((q.2 : ℝ) ^ 2)) ≤
      2 * (2 + Real.log (Z : ℝ)) / (Z : ℝ) := by
    have hrew : ∑ q ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun q => Z < q.1 * q.2),
          (1 : ℝ) / (((q.1 : ℝ) ^ 2) * ((q.2 : ℝ) ^ 2)) =
        ∑ g ∈ Finset.Icc 1 M, (1 / ((g : ℝ) ^ 2)) *
          ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Z < g * u), (1 : ℝ) / ((u : ℝ) ^ 2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [hrew]
    have hsplit_g := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun g => g ≤ Z)
      (fun g => (1 / ((g : ℝ) ^ 2)) *
        ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Z < g * u), (1 : ℝ) / ((u : ℝ) ^ 2))).symm
    rw [hsplit_g]
    have hpart1 : ∑ g ∈ (Finset.Icc 1 M).filter (fun g => g ≤ Z), (1 / ((g : ℝ) ^ 2)) *
          ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Z < g * u), (1 : ℝ) / ((u : ℝ) ^ 2) ≤
        2 * (1 + Real.log (Z : ℝ)) / (Z : ℝ) := by
      have hterm : ∀ g ∈ (Finset.Icc 1 M).filter (fun g => g ≤ Z),
          (1 / ((g : ℝ) ^ 2)) *
            ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Z < g * u), (1 : ℝ) / ((u : ℝ) ^ 2) ≤
          (2 / (Z : ℝ)) * (1 / (g : ℝ)) := by
        intro g hg
        simp only [mem_filter, mem_Icc] at hg
        have hg_pos : 0 < g := by omega
        have hk_pos : 1 ≤ Z / g := Nat.div_pos hg.2 hg_pos
        have hsub : (Finset.Icc 1 M).filter (fun u => Z < g * u) ⊆ Finset.Icc (Z / g + 1) M := by
          intro u hu
          simp only [mem_filter, mem_Icc] at hu ⊢
          refine ⟨?_, hu.1.2⟩
          by_contra hlt
          have hle : u ≤ Z / g := by omega
          have hmul : g * u ≤ Z := by
            have := (Nat.le_div_iff_mul_le hg_pos).mp hle
            linarith
          omega
        have hu_sum : ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Z < g * u), (1 : ℝ) / ((u : ℝ) ^ 2) ≤
            1 / ((Z / g : ℕ) : ℝ) :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
            (sum_inv_sq_tail_le hk_pos M)
        have hdiv_bound : (1 : ℝ) / ((Z / g : ℕ) : ℝ) ≤ 2 * (g : ℝ) / (Z : ℝ) := by
          have hk_nat : Z < 2 * g * (Z / g) := by
            have hmod := Nat.div_add_mod Z g
            have hrem : Z % g < g := Nat.mod_lt Z hg_pos
            have h1 : Z < g * (Z / g + 1) := by nlinarith
            have h2 : Z / g + 1 ≤ 2 * (Z / g) := by omega
            nlinarith
          have hk_real : (Z : ℝ) < 2 * (g : ℝ) * ((Z / g : ℕ) : ℝ) := by exact_mod_cast hk_nat
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have h1 : (1 / ((g : ℝ) ^ 2)) * (2 * (g : ℝ) / (Z : ℝ)) = (2 / (Z : ℝ)) * (1 / (g : ℝ)) := by
          have hgR : (g : ℝ) ≠ 0 := by positivity
          field_simp [hgR]
        calc (1 / ((g : ℝ) ^ 2)) *
              ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Z < g * u), (1 : ℝ) / ((u : ℝ) ^ 2)
            ≤ (1 / ((g : ℝ) ^ 2)) * (1 / ((Z / g : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hu_sum (by positivity)
          _ ≤ (1 / ((g : ℝ) ^ 2)) * (2 * (g : ℝ) / (Z : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv_bound (by positivity)
          _ = (2 / (Z : ℝ)) * (1 / (g : ℝ)) := h1
      calc ∑ g ∈ (Finset.Icc 1 M).filter (fun g => g ≤ Z), (1 / ((g : ℝ) ^ 2)) *
              ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Z < g * u), (1 : ℝ) / ((u : ℝ) ^ 2)
          ≤ ∑ g ∈ (Finset.Icc 1 M).filter (fun g => g ≤ Z), (2 / (Z : ℝ)) * (1 / (g : ℝ)) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ g ∈ Finset.Icc 1 Z, (2 / (Z : ℝ)) * (1 / (g : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro g hg; simp only [mem_filter, mem_Icc] at hg ⊢; exact ⟨hg.1.1, hg.2⟩
        _ = (2 / (Z : ℝ)) * ∑ g ∈ Finset.Icc 1 Z, (1 : ℝ) / (g : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (2 / (Z : ℝ)) * (1 + Real.log (Z : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hZ) (by positivity)
        _ = 2 * (1 + Real.log (Z : ℝ)) / (Z : ℝ) := by ring
    have hpart2 : ∑ g ∈ (Finset.Icc 1 M).filter (fun g => ¬ g ≤ Z), (1 / ((g : ℝ) ^ 2)) *
          ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Z < g * u), (1 : ℝ) / ((u : ℝ) ^ 2) ≤
        2 / (Z : ℝ) := by
      have hsub_g : (Finset.Icc 1 M).filter (fun g => ¬ g ≤ Z) ⊆ Finset.Icc (Z + 1) M := by
        intro g hg; simp only [mem_filter, mem_Icc] at hg ⊢; omega
      calc ∑ g ∈ (Finset.Icc 1 M).filter (fun g => ¬ g ≤ Z), (1 / ((g : ℝ) ^ 2)) *
              ∑ u ∈ (Finset.Icc 1 M).filter (fun u => Z < g * u), (1 : ℝ) / ((u : ℝ) ^ 2)
          ≤ ∑ g ∈ (Finset.Icc 1 M).filter (fun g => ¬ g ≤ Z), (1 / ((g : ℝ) ^ 2)) * 2 := by
            refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)) (sum_inv_sq_le_two M)
        _ ≤ ∑ g ∈ Finset.Icc (Z + 1) M, (1 / ((g : ℝ) ^ 2)) * 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_g (fun _ _ _ => by positivity)
        _ = (∑ g ∈ Finset.Icc (Z + 1) M, (1 : ℝ) / ((g : ℝ) ^ 2)) * 2 := by rw [← Finset.sum_mul]
        _ ≤ (1 / (Z : ℝ)) * 2 := mul_le_mul_of_nonneg_right (sum_inv_sq_tail_le hZ M) (by norm_num)
        _ = 2 / (Z : ℝ) := by ring
    have hadd : 2 * (1 + Real.log (Z : ℝ)) / (Z : ℝ) + 2 / (Z : ℝ) =
        2 * (2 + Real.log (Z : ℝ)) / (Z : ℝ) := by ring
    linarith
  have hlog_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast hZ)
  calc ∑ a ∈ Finset.Icc (Z + 1) M, ∑ b ∈ Finset.Icc (Z + 1) M,
          (((Finset.Icc 1 M).filter (fun m => Nat.lcm a b ^ 2 ∣ m)).card : ℝ)
      ≤ (M : ℝ) * ∑ p ∈ (Finset.Icc (Z + 1) M ×ˢ Finset.Icc (Z + 1) M),
          (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℝ) ^ 2) := hle_M
    _ ≤ (M : ℝ) * ∑ t ∈ S3, (1 : ℝ) / (((t.1.1 : ℝ) ^ 2) * ((t.1.2 : ℝ) ^ 2) * ((t.2 : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hinj_sum (Nat.cast_nonneg M)
    _ = (M : ℝ) * ((∑ q ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun q => Z < q.1 * q.2),
            (1 : ℝ) / (((q.1 : ℝ) ^ 2) * ((q.2 : ℝ) ^ 2))) *
          (∑ v ∈ Finset.Icc 1 M, (1 : ℝ) / ((v : ℝ) ^ 2))) := by rw [hS3_factor]
    _ ≤ (M : ℝ) * ((2 * (2 + Real.log (Z : ℝ)) / (Z : ℝ)) * 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hgu_bound (sum_inv_sq_le_two M)
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
            (Nat.cast_nonneg M)
    _ = 4 * (M : ℝ) * (2 + Real.log (Z : ℝ)) / (Z : ℝ) := by ring

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: Möbius-square inclusion-exclusion at `n = 6` and square-divisor tail moment
bounds at `Z = 2, M = 20`. -/
example :
    muSq 6 = ∑ d ∈ (Finset.Icc 1 6).filter (fun d => d ^ 2 ∣ 6), mu d
    ∧ ∑ m ∈ Finset.Icc 1 20, (tauSqGt 2 m : ℝ) ≤ (20 : ℝ) / (2 : ℝ)
    ∧ ∑ m ∈ Finset.Icc 1 20, ((tauSqGt 2 m : ℝ) ^ 2) ≤
        4 * (20 : ℝ) * (2 + Real.log (2 : ℝ)) / (2 : ℝ) :=
  ⟨muSq_eq_sum_moebius_sq_div (by norm_num),
   sum_tauSqGt_le (by norm_num) 20,
   sum_tauSqGt_sq_le (by norm_num) 20⟩

end ZeroHardGapAH.ParityLipschitz
