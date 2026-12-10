/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.ScaleAndVariance
import Mathlib.Tactic

/-!
# companion Large-Λ — Prime-Square Truncated Exponential & Multiplicative Majorant `majA`
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 1. Prime-Square Truncated Exponential Coefficients `sqBlockExpCoeff` -/

/-- Coefficients of `truncExp R (k * ∑_{p ∈ P} c p * (p^2)^{-s})`. -/
def sqBlockExpCoeff (P : Finset ℕ) (k : ℝ) (R : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  if ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length ≤ R then
    ((k : ℂ) ^ (Nat.sqrt n).primeFactorsList.length) *
      multPow c (Nat.sqrt n) * (multNu (Nat.sqrt n) : ℂ)
  else 0

/-- Exact evaluation of `sqBlockExpCoeff` as `truncExp R (k * ∑_{p ∈ P} c p * (p^2)^{-s})`. -/
theorem dirichletPolyAt_sqBlockExp_eq {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (k : ℝ) (R X : ℕ) (c : ℕ → ℂ) (s : ℂ)
    (hX : ∀ q : ℕ, isSmoothOn P q → q.primeFactorsList.length ≤ R → q ^ 2 ≤ X) :
    dirichletPolyAt X (sqBlockExpCoeff P k R c) s =
      truncExp R ((k : ℂ) * ∑ p ∈ P, c p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) := by
  have hterm : ∀ d ∈ Finset.range (R + 1),
      ((k : ℂ) * ∑ p ∈ P, c p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) ^ d / (Nat.factorial d : ℂ) =
      ∑ n ∈ (Finset.Icc 1 X).filter
          (fun n => ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = d),
        (((k : ℂ) ^ d) * multPow c (Nat.sqrt n) * (multNu (Nat.sqrt n) : ℂ)) * (n : ℂ) ^ (-s) := fun d hd => by
    have hdR : d ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [mul_pow, ← dirichletPolyAt_sqHom_eq hP d X c s (fun q hq hlen => hX q hq (hlen.trans hdR))]
    unfold dirichletPolyAt sqHomCoeff
    have hfac_ne : (Nat.factorial d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
      (fun n => ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = d)]
    have h0 : ∑ n ∈ (Finset.Icc 1 X).filter
        (fun n => ¬∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = d),
        (k : ℂ) ^ d * ((if ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = d then
          (Nat.factorial d : ℂ) * multPow c (Nat.sqrt n) * (multNu (Nat.sqrt n) : ℂ) else 0) *
          (n : ℂ) ^ (-s)) / (Nat.factorial d : ℂ) = 0 :=
      Finset.sum_eq_zero fun n hn => by have h := (Finset.mem_filter.mp hn).2; simp [h]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hcond := (Finset.mem_filter.mp hn).2
    simp only [hcond, ↓reduceIte]
    field_simp [hfac_ne]
  unfold truncExp
  rw [Finset.sum_congr rfl hterm]
  unfold dirichletPolyAt sqBlockExpCoeff
  set S := (Finset.Icc 1 X).filter
    (fun n => ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length ≤ R)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
    (fun n => ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length ≤ R)]
  have h0 : ∑ n ∈ (Finset.Icc 1 X).filter
      (fun n => ¬∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length ≤ R),
      (if ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length ≤ R then
        (k : ℂ) ^ (Nat.sqrt n).primeFactorsList.length * multPow c (Nat.sqrt n) * (multNu (Nat.sqrt n) : ℂ)
      else 0) * (n : ℂ) ^ (-s) = 0 :=
    Finset.sum_eq_zero fun n hn => by have h := (Finset.mem_filter.mp hn).2; simp [h]
  rw [h0, add_zero]
  have hmaps : ∀ n ∈ S, (Nat.sqrt n).primeFactorsList.length ∈ Finset.range (R + 1) := fun n hn => by
    obtain ⟨q, rfl, _, hlen⟩ := (Finset.mem_filter.mp hn).2
    rw [sq, Nat.sqrt_eq]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hlen)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdR : d ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hfeq : S.filter (fun n => (Nat.sqrt n).primeFactorsList.length = d) =
      (Finset.Icc 1 X).filter
        (fun n => ∃ q : ℕ, n = q ^ 2 ∧ isSmoothOn P q ∧ q.primeFactorsList.length = d) := by
    ext n; simp only [S, Finset.mem_filter]; constructor
    · rintro ⟨⟨hIcc, q, rfl, hsm, _⟩, hlen⟩
      rw [sq, Nat.sqrt_eq] at hlen
      exact ⟨hIcc, q, rfl, hsm, hlen⟩
    · rintro ⟨hIcc, q, rfl, hsm, hlen⟩
      refine ⟨⟨hIcc, q, rfl, hsm, hlen.le.trans hdR⟩, ?_⟩
      rw [sq, Nat.sqrt_eq]; exact hlen
  rw [hfeq]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨q, rfl, hsm, hlen⟩ := (Finset.mem_filter.mp hn).2
  have hcond : ∃ q' : ℕ, q ^ 2 = q' ^ 2 ∧ isSmoothOn P q' ∧ q'.primeFactorsList.length ≤ R :=
    ⟨q, rfl, hsm, hlen.le.trans hdR⟩
  simp only [hcond, ↓reduceIte]
  rw [sq, Nat.sqrt_eq, hlen]

/-! ## 2. Multiplicative Prime-by-Prime Majorant `alphaCoeff` & `majA` -/

/-- Local prime-power majorant coefficient `α(p, e) = ∑_{k=0}^{⌊e/2⌋} u_p^{e-2k}/(e-2k)! * v_p^k/k!`. -/
def alphaCoeff (u v : ℕ → ℝ) (p e : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (e / 2 + 1),
    (u p) ^ (e - 2 * k) / (Nat.factorial (e - 2 * k) : ℝ) *
      ((v p) ^ k / (Nat.factorial k : ℝ))

lemma alphaCoeff_nonneg {u v : ℕ → ℝ} (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p) (p e : ℕ) :
    0 ≤ alphaCoeff u v p e :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (pow_nonneg (hu p) _) (Nat.cast_nonneg _))
    (div_nonneg (pow_nonneg (hv p) _) (Nat.cast_nonneg _))

lemma alphaCoeff_zero (u v : ℕ → ℝ) (p : ℕ) : alphaCoeff u v p 0 = 1 := by
  simp [alphaCoeff]

lemma alphaCoeff_one (u v : ℕ → ℝ) (p : ℕ) : alphaCoeff u v p 1 = u p := by
  simp [alphaCoeff]

/-- Global multiplicative majorant `majA u v P₁ n = ∏_{p ∈ P₁} α(p, v_p(n))` on `P₁`-smooth `n`. -/
def majA (u v : ℕ → ℝ) (P₁ : Finset ℕ) (n : ℕ) : ℝ :=
  if isSmoothOn P₁ n then ∏ p ∈ P₁, alphaCoeff u v p (n.factorization p) else 0

lemma majA_nonneg {u v : ℕ → ℝ} (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p) (P₁ : Finset ℕ) (n : ℕ) :
    0 ≤ majA u v P₁ n := by
  unfold majA; split_ifs
  · exact Finset.prod_nonneg fun p _ => alphaCoeff_nonneg hu hv p _
  · exact le_rfl

/-- Generating-function upper bound: `∑_{e ≤ E} α(p, e) t^e ≤ exp(u_p t + v_p t²)`. -/
lemma sum_alphaCoeff_mul_pow_le_exp {u v : ℕ → ℝ} (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p)
    (p E : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e ≤
      Real.exp (u p * t + v p * t ^ 2) := by
  let f : ℕ → ℝ := fun j => (u p * t) ^ j / (Nat.factorial j : ℝ)
  let g : ℕ → ℝ := fun k => (v p * t ^ 2) ^ k / (Nat.factorial k : ℝ)
  have hf_nn : ∀ j, 0 ≤ f j := fun j => div_nonneg (pow_nonneg (mul_nonneg (hu p) ht) j) (Nat.cast_nonneg _)
  have hg_nn : ∀ k, 0 ≤ g k := fun k => div_nonneg (pow_nonneg (mul_nonneg (hv p) (sq_nonneg t)) k) (Nat.cast_nonneg _)
  have hlhs : ∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e =
      ∑ e ∈ Finset.range (E + 1), ∑ k ∈ Finset.range (e / 2 + 1), f (e - 2 * k) * g k := by
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold alphaCoeff; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : 2 * k ≤ e := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
    dsimp only [f, g]
    have htpow : t ^ e = t ^ (e - 2 * k) * (t ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hk2]
    rw [htpow, mul_pow, mul_pow]; ring
  rw [hlhs, Finset.sum_sigma']
  set S := (Finset.range (E + 1)).sigma (fun e => Finset.range (e / 2 + 1))
  set box := Finset.range (E + 1) ×ˢ Finset.range (E + 1)
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.1 - 2 * x.2, x.2)
  have hmaps : ∀ x ∈ S, φ x ∈ box := fun x hx => by
    obtain ⟨he, hk⟩ := Finset.mem_sigma.mp hx
    have he' : x.1 ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    have hk' : x.2 ≤ x.1 / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [φ]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hinj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := fun x hx y hy heq => by
    obtain ⟨_, hkx⟩ := Finset.mem_sigma.mp hx
    obtain ⟨_, hky⟩ := Finset.mem_sigma.mp hy
    have hkx' : 2 * x.2 ≤ x.1 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkx); omega
    have hky' : 2 * y.2 ≤ y.1 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hky); omega
    simp only [φ, Prod.mk.injEq] at heq
    have h2 : x.2 = y.2 := heq.2
    have h1 : x.1 = y.1 := by omega
    cases x; cases y; simp at h1 h2; subst h1; subst h2; rfl
  calc ∑ x ∈ S, f (x.1 - 2 * x.2) * g x.2
      = ∑ y ∈ S.image φ, f y.1 * g y.2 := by
        rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    _ ≤ ∑ y ∈ box, f y.1 * g y.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun y _ _ => mul_nonneg (hf_nn y.1) (hg_nn y.2)
    _ = (∑ j ∈ Finset.range (E + 1), f j) * (∑ k ∈ Finset.range (E + 1), g k) := by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [Finset.mul_sum]
    _ ≤ Real.exp (u p * t) * Real.exp (v p * t ^ 2) :=
        mul_le_mul (Real.sum_le_exp_of_nonneg (mul_nonneg (hu p) ht) (E + 1))
          (Real.sum_le_exp_of_nonneg (mul_nonneg (hv p) (sq_nonneg t)) (E + 1))
          (Finset.sum_nonneg fun k _ => hg_nn k) (Real.exp_pos _).le
    _ = Real.exp (u p * t + v p * t ^ 2) := (Real.exp_add _ _).symm

/-- Elementary `exp x - 1 - x ≤ 2 x²` for `0 ≤ x ≤ 1`. -/
lemma exp_sub_one_sub_le_two_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 - x ≤ 2 * x ^ 2 := by
  have hb := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, zero_add, pow_one, Nat.factorial_one, abs_of_nonneg hx0] at hb
  have h1 := (abs_le.mp hb).2
  have h2 : x ^ 2 * ((Nat.succ 2 : ℝ) / ((Nat.factorial 2 : ℝ) * 2)) ≤ 2 * x ^ 2 := by
    norm_num; nlinarith [sq_nonneg x]
  linarith

/-- Pointwise dominance: `‖dirichletConv (blockExpCoeff P₁ (1/2) N c₁) (sqBlockExpCoeff P₂ (1/2) N c₂) n‖ ≤ majA u v P₁ n`. -/
theorem norm_dirichletConv_prod_tilt_le {P₁ P₂ : Finset ℕ} (hP₁ : ∀ p ∈ P₁, Nat.Prime p)
    (hP₂_sub : P₂ ⊆ P₁) (N : ℕ) (c₁ c₂ : ℕ → ℂ) (n : ℕ) :
    let u : ℕ → ℝ := fun p => ‖c₁ p‖ / 2
    let v : ℕ → ℝ := fun p => if p ∈ P₂ then ‖c₂ p‖ / 2 else 0
    ‖dirichletConv (blockExpCoeff P₁ (1 / 2) N c₁) (sqBlockExpCoeff P₂ (1 / 2) N c₂) n‖ ≤
      majA u v P₁ n := by
  intro u v
  have hu : ∀ p, 0 ≤ u p := fun p => by dsimp only [u]; positivity
  have hv : ∀ p, 0 ≤ v p := fun p => by dsimp only [v]; split_ifs <;> positivity
  by_cases hn0 : n = 0
  · subst hn0; unfold dirichletConv majA; simp [isSmoothOn]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  by_cases hsm_n : isSmoothOn P₁ n
  · unfold dirichletConv majA
    simp only [hsm_n, ↓reduceIte]
    refine (norm_sum_le _ _).trans ?_
    set D := n.divisors.filter (fun d => isSmoothOn P₁ d ∧
      ∃ q : ℕ, n / d = q ^ 2 ∧ isSmoothOn P₂ q)
    rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => isSmoothOn P₁ d ∧
      ∃ q : ℕ, n / d = q ^ 2 ∧ isSmoothOn P₂ q)]
    have h0 : ∑ d ∈ n.divisors.filter (fun d => ¬(isSmoothOn P₁ d ∧
        ∃ q : ℕ, n / d = q ^ 2 ∧ isSmoothOn P₂ q)),
        ‖blockExpCoeff P₁ (1 / 2) N c₁ d * sqBlockExpCoeff P₂ (1 / 2) N c₂ (n / d)‖ = 0 :=
      Finset.sum_eq_zero fun d hd => by
        have hnot := (Finset.mem_filter.mp hd).2
        unfold blockExpCoeff sqBlockExpCoeff
        by_cases h1 : isSmoothOn P₁ d ∧ d.primeFactorsList.length ≤ N
        · have h2 : ¬∃ q : ℕ, n / d = q ^ 2 ∧ isSmoothOn P₂ q ∧ q.primeFactorsList.length ≤ N := by
            rintro ⟨q, hq1, hq2, _⟩; exact hnot ⟨h1.1, q, hq1, hq2⟩
          simp [h1, h2]
        · simp [h1]
    rw [h0, add_zero]
    let box := Fintype.piFinset (fun p : P₁ => Finset.range (n.factorization p.1 / 2 + 1))
    let ψ : ℕ → (P₁ → ℕ) := fun d p => (Nat.sqrt (n / d)).factorization p.1
    have hterm_le : ∀ d ∈ D,
        ‖blockExpCoeff P₁ (1 / 2) N c₁ d * sqBlockExpCoeff P₂ (1 / 2) N c₂ (n / d)‖ ≤
          ∏ p : P₁, (u p.1) ^ (n.factorization p.1 - 2 * ψ d p) /
              (Nat.factorial (n.factorization p.1 - 2 * ψ d p) : ℝ) *
            ((v p.1) ^ (ψ d p) / (Nat.factorial (ψ d p) : ℝ)) := fun d hd => by
      obtain ⟨hd_div, hsm_d, q, hnd_eq, hsm_q⟩ := Finset.mem_filter.mp hd
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_div).1
      have hsqrt_eq : Nat.sqrt (n / d) = q := by rw [hnd_eq, sq, Nat.sqrt_eq]
      have hmul_eq : n = d * q ^ 2 := by rw [← hnd_eq]; exact (Nat.mul_div_cancel' hd_dvd).symm
      have hd_ne : d ≠ 0 := by have := hsm_d.1; omega
      have hq_ne : q ≠ 0 := by have := hsm_q.1; omega
      have hfac_n : ∀ p : ℕ, n.factorization p = d.factorization p + 2 * q.factorization p := fun p => by
        conv_lhs => rw [hmul_eq]
        rw [Nat.factorization_mul hd_ne (pow_ne_zero 2 hq_ne), Nat.factorization_pow]
        simp
      have hterm_b1 : ‖blockExpCoeff P₁ (1 / 2) N c₁ d‖ ≤
          ∏ p : P₁, (u p.1) ^ (d.factorization p.1) / (Nat.factorial (d.factorization p.1) : ℝ) := by
        unfold blockExpCoeff; split_ifs with hc
        · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ multNu d from
              Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))]
          unfold multPow multNu
          rw [norm_prod]
          have hsub : d.primeFactors ⊆ P₁ := fun p hp => hsm_d.2 p hp
          have hlen_eq : d.primeFactorsList.length = ∑ p ∈ P₁, d.factorization p := by
            rw [primeFactorsList_length_eq_sum_factorization]
            exact Finset.sum_subset hsub fun p hpP hpnot =>
              Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                hpnot (Nat.mem_primeFactors.mpr ⟨hP₁ p hpP, hdvd, hd_ne⟩)
          have hpow1 : (1 / 2 : ℝ) ^ d.primeFactorsList.length = ∏ p ∈ P₁, (1 / 2 : ℝ) ^ (d.factorization p) := by
            rw [hlen_eq, Finset.prod_pow_eq_pow_sum]
          have hprod1 : ∏ p ∈ d.primeFactors, ‖c₁ p ^ d.factorization p‖ =
              ∏ p ∈ P₁, ‖c₁ p‖ ^ d.factorization p := by
            simp_rw [norm_pow]
            exact Finset.prod_subset hsub fun p hpP hpnot => by
              have h0 : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                hpnot (Nat.mem_primeFactors.mpr ⟨hP₁ p hpP, hdvd, hd_ne⟩)
              simp [h0]
          have hprod2 : ∏ p ∈ d.primeFactors, (1 / (Nat.factorial (d.factorization p) : ℝ)) =
              ∏ p ∈ P₁, (1 / (Nat.factorial (d.factorization p) : ℝ)) :=
            Finset.prod_subset hsub fun p hpP hpnot => by
              have h0 : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                hpnot (Nat.mem_primeFactors.mpr ⟨hP₁ p hpP, hdvd, hd_ne⟩)
              simp [h0]
          rw [hpow1, hprod1, hprod2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
            ← Finset.prod_coe_sort P₁]
          refine le_of_eq (Finset.prod_congr rfl fun p _ => ?_)
          dsimp only [u]; rw [div_pow, div_pow, one_pow]; ring
        · rw [norm_zero]; exact Finset.prod_nonneg fun p _ => div_nonneg (pow_nonneg (hu p.1) _) (Nat.cast_nonneg _)
      have hterm_b2 : ‖sqBlockExpCoeff P₂ (1 / 2) N c₂ (n / d)‖ ≤
          ∏ p : P₁, (v p.1) ^ (q.factorization p.1) / (Nat.factorial (q.factorization p.1) : ℝ) := by
        unfold sqBlockExpCoeff; split_ifs with hc
        · rw [hsqrt_eq, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ multNu q from
              Finset.prod_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))]
          unfold multPow multNu
          rw [norm_prod]
          have hsub : q.primeFactors ⊆ P₁ := fun p hp => hP₂_sub (hsm_q.2 p hp)
          have hlen_eq : q.primeFactorsList.length = ∑ p ∈ P₁, q.factorization p := by
            rw [primeFactorsList_length_eq_sum_factorization]
            exact Finset.sum_subset hsub fun p hpP hpnot =>
              Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                hpnot (Nat.mem_primeFactors.mpr ⟨hP₁ p hpP, hdvd, hq_ne⟩)
          have hpow1 : (1 / 2 : ℝ) ^ q.primeFactorsList.length = ∏ p ∈ P₁, (1 / 2 : ℝ) ^ (q.factorization p) := by
            rw [hlen_eq, Finset.prod_pow_eq_pow_sum]
          have hprod1 : ∏ p ∈ q.primeFactors, ‖c₂ p ^ q.factorization p‖ =
              ∏ p ∈ P₁, (if p ∈ P₂ then ‖c₂ p‖ else 0) ^ q.factorization p := by
            simp_rw [norm_pow]
            calc ∏ p ∈ q.primeFactors, ‖c₂ p‖ ^ q.factorization p
                = ∏ p ∈ q.primeFactors, (if p ∈ P₂ then ‖c₂ p‖ else 0) ^ q.factorization p :=
                  Finset.prod_congr rfl fun p hp => by simp [hsm_q.2 p hp]
              _ = ∏ p ∈ P₁, (if p ∈ P₂ then ‖c₂ p‖ else 0) ^ q.factorization p :=
                  Finset.prod_subset hsub fun p hpP hpnot => by
                    have h0 : q.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                      hpnot (Nat.mem_primeFactors.mpr ⟨hP₁ p hpP, hdvd, hq_ne⟩)
                    simp [h0]
          have hprod2 : ∏ p ∈ q.primeFactors, (1 / (Nat.factorial (q.factorization p) : ℝ)) =
              ∏ p ∈ P₁, (1 / (Nat.factorial (q.factorization p) : ℝ)) :=
            Finset.prod_subset hsub fun p hpP hpnot => by
              have h0 : q.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
                hpnot (Nat.mem_primeFactors.mpr ⟨hP₁ p hpP, hdvd, hq_ne⟩)
              simp [h0]
          rw [hpow1, hprod1, hprod2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
            ← Finset.prod_coe_sort P₁]
          refine le_of_eq (Finset.prod_congr rfl fun p _ => ?_)
          dsimp only [v]
          by_cases hp2 : p.1 ∈ P₂
          · simp only [hp2, ↓reduceIte, div_pow]; ring
          · have h0 : q.factorization p.1 = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
              hp2 (hsm_q.2 p.1 (Nat.mem_primeFactors.mpr ⟨hP₁ p.1 p.2, hdvd, hq_ne⟩))
            simp [hp2, h0]
        · rw [norm_zero]; exact Finset.prod_nonneg fun p _ => div_nonneg (pow_nonneg (hv p.1) _) (Nat.cast_nonneg _)
      rw [norm_mul]
      calc ‖blockExpCoeff P₁ (1 / 2) N c₁ d‖ * ‖sqBlockExpCoeff P₂ (1 / 2) N c₂ (n / d)‖
          ≤ (∏ p : P₁, (u p.1) ^ (d.factorization p.1) / (Nat.factorial (d.factorization p.1) : ℝ)) *
              (∏ p : P₁, (v p.1) ^ (q.factorization p.1) / (Nat.factorial (q.factorization p.1) : ℝ)) :=
            mul_le_mul hterm_b1 hterm_b2 (norm_nonneg _) (Finset.prod_nonneg fun p _ => by positivity)
        _ = ∏ p : P₁, (u p.1) ^ (n.factorization p.1 - 2 * ψ d p) /
              (Nat.factorial (n.factorization p.1 - 2 * ψ d p) : ℝ) *
            ((v p.1) ^ (ψ d p) / (Nat.factorial (ψ d p) : ℝ)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun p _ => ?_
            have hψ : ψ d p = q.factorization p.1 := by dsimp only [ψ]; rw [hsqrt_eq]
            have hsub : n.factorization p.1 - 2 * ψ d p = d.factorization p.1 := by
              rw [hψ, hfac_n p.1]; omega
            rw [hsub, hψ]
    have hmaps : ∀ d ∈ D, ψ d ∈ box := fun d hd => by
      obtain ⟨hd_div, hsm_d, q, hnd_eq, hsm_q⟩ := Finset.mem_filter.mp hd
      have hd_ne : d ≠ 0 := by have := hsm_d.1; omega
      have hq_ne : q ≠ 0 := by have := hsm_q.1; omega
      have hsqrt_eq : Nat.sqrt (n / d) = q := by rw [hnd_eq, sq, Nat.sqrt_eq]
      have hmul_eq : n = d * q ^ 2 := by rw [← hnd_eq]; exact (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd_div).1).symm
      rw [Fintype.mem_piFinset]
      intro p
      have hfac : n.factorization p.1 = d.factorization p.1 + 2 * q.factorization p.1 := by
        conv_lhs => rw [hmul_eq]
        rw [Nat.factorization_mul hd_ne (pow_ne_zero 2 hq_ne), Nat.factorization_pow]; simp
      dsimp only [ψ]; rw [hsqrt_eq]
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn ψ (D : Set ℕ) := fun d₁ hd₁ d₂ hd₂ heq => by
      obtain ⟨hd₁_div, _, q₁, hnd₁, hsm_q₁⟩ := Finset.mem_filter.mp hd₁
      obtain ⟨hd₂_div, _, q₂, hnd₂, hsm_q₂⟩ := Finset.mem_filter.mp hd₂
      have hq₁_ne : q₁ ≠ 0 := by have := hsm_q₁.1; omega
      have hq₂_ne : q₂ ≠ 0 := by have := hsm_q₂.1; omega
      have hsq₁ : Nat.sqrt (n / d₁) = q₁ := by rw [hnd₁, sq, Nat.sqrt_eq]
      have hsq₂ : Nat.sqrt (n / d₂) = q₂ := by rw [hnd₂, sq, Nat.sqrt_eq]
      have hq_eq : q₁ = q₂ := by
        refine Nat.eq_of_factorization_eq hq₁_ne hq₂_ne fun p => ?_
        by_cases hp : p ∈ P₁
        · have h := congrFun heq ⟨p, hp⟩
          dsimp only [ψ] at h; rwa [hsq₁, hsq₂] at h
        · by_cases hpr : Nat.Prime p
          · have h1 : q₁.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
              hp (hP₂_sub (hsm_q₁.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hq₁_ne⟩)))
            have h2 : q₂.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
              hp (hP₂_sub (hsm_q₂.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hq₂_ne⟩)))
            rw [h1, h2]
          · rw [Nat.factorization_eq_zero_of_not_prime q₁ hpr, Nat.factorization_eq_zero_of_not_prime q₂ hpr]
      have hmul₁ : d₁ * q₁ ^ 2 = n := by rw [← hnd₁]; exact Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₁_div).1
      have hmul₂ : d₂ * q₁ ^ 2 = n := by rw [hq_eq, ← hnd₂]; exact Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₂_div).1
      exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega : 0 < q₁) 2) (hmul₁.trans hmul₂.symm)
    calc ∑ d ∈ D, ‖blockExpCoeff P₁ (1 / 2) N c₁ d * sqBlockExpCoeff P₂ (1 / 2) N c₂ (n / d)‖
        ≤ ∑ d ∈ D, ∏ p : P₁, (u p.1) ^ (n.factorization p.1 - 2 * ψ d p) /
              (Nat.factorial (n.factorization p.1 - 2 * ψ d p) : ℝ) *
            ((v p.1) ^ (ψ d p) / (Nat.factorial (ψ d p) : ℝ)) := Finset.sum_le_sum hterm_le
      _ = ∑ f ∈ D.image ψ, ∏ p : P₁, (u p.1) ^ (n.factorization p.1 - 2 * f p) /
              (Nat.factorial (n.factorization p.1 - 2 * f p) : ℝ) *
            ((v p.1) ^ (f p) / (Nat.factorial (f p) : ℝ)) := by
            rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ ∑ f ∈ box, ∏ p : P₁, (u p.1) ^ (n.factorization p.1 - 2 * f p) /
              (Nat.factorial (n.factorization p.1 - 2 * f p) : ℝ) *
            ((v p.1) ^ (f p) / (Nat.factorial (f p) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun f _ _ =>
            Finset.prod_nonneg fun p _ => mul_nonneg (div_nonneg (pow_nonneg (hu p.1) _) (Nat.cast_nonneg _))
              (div_nonneg (pow_nonneg (hv p.1) _) (Nat.cast_nonneg _))
      _ = ∏ p : P₁, alphaCoeff u v p.1 (n.factorization p.1) := by
          unfold box alphaCoeff
          exact (Finset.prod_univ_sum (t := fun p : P₁ => Finset.range (n.factorization p.1 / 2 + 1))
            (f := fun p k => (u p.1) ^ (n.factorization p.1 - 2 * k) /
              (Nat.factorial (n.factorization p.1 - 2 * k) : ℝ) *
              ((v p.1) ^ k / (Nat.factorial k : ℝ)))).symm
      _ = ∏ p ∈ P₁, alphaCoeff u v p (n.factorization p) :=
          Finset.prod_coe_sort P₁ (fun p => alphaCoeff u v p (n.factorization p))
  · unfold dirichletConv majA
    simp only [hsm_n, ↓reduceIte]
    have h0 : ∑ d ∈ n.divisors, blockExpCoeff P₁ (1 / 2) N c₁ d * sqBlockExpCoeff P₂ (1 / 2) N c₂ (n / d) = 0 :=
      Finset.sum_eq_zero fun d hd => by
        by_contra hne
        have h1 : isSmoothOn P₁ d := by
          unfold blockExpCoeff at hne; split_ifs at hne with hc
          · exact hc.1
          · simp at hne
        have h2 : isSmoothOn P₁ (n / d) := by
          unfold sqBlockExpCoeff at hne; split_ifs at hne with hc
          · obtain ⟨q, hq_eq, hq_sm, _⟩ := hc
            have hq_ne : q ≠ 0 := by have := hq_sm.1; omega
            rw [hq_eq]
            refine ⟨Nat.one_le_pow 2 q hq_sm.1, fun p hp => ?_⟩
            obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
            exact hP₂_sub (hq_sm.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpr.dvd_of_dvd_pow hdvd, hq_ne⟩))
          · simp at hne
        have hd_ne : d ≠ 0 := by have := h1.1; omega
        have hnd_ne : n / d ≠ 0 := by have := h2.1; omega
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
        apply hsm_n
        refine ⟨hn_pos, fun p hp => ?_⟩
        rw [← hmul] at hp
        obtain ⟨hpr, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
        rcases hpr.dvd_mul.mp hdvd with hd1 | hd2
        · exact h1.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hd1, hd_ne⟩)
        · exact h2.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hd2, hnd_ne⟩)
    rw [h0, norm_zero]


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `alphaCoeff` exact identities at `e = 0, 1` and `exp_sub_one_sub_le_two_sq` at `x = 1/2`. -/
example :
    alphaCoeff (fun _ => 2) (fun _ => 3) 5 0 = 1 ∧
    alphaCoeff (fun _ => 2) (fun _ => 3) 5 1 = 2 ∧
    Real.exp (1 / 2 : ℝ) - 1 - (1 / 2 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ 2 :=
  ⟨alphaCoeff_zero _ _ _, alphaCoeff_one _ _ _, exp_sub_one_sub_le_two_sq (by norm_num) (by norm_num)⟩

end MicroWindow.LargeLambda
