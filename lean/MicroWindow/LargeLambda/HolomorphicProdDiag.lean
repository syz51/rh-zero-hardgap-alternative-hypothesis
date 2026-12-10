/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.HolomorphicProdAux
import Mathlib.Tactic

/-!
# companion Large-Λ — Local Diagonal Factors & Master Diagonal Bound for `E_N(½ P) · E_N(½ Q_sq)`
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

/-! ## 3. Local Prime Diagonal & Shift Factors and Global Finite-Product Bounds -/

/-- Sum of squares bounded by square of sum for nonnegative terms. -/
private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Local diagonal factor bound: for `p ≤ 100` (`v p = 0`), `≤ exp(u_p² / p)`;
for `p > 100` (`u_p ≤ 6, v_p ≤ 3`), `≤ exp(u_p² / p + 10201 / p²)`. -/
lemma local_diag_factor_le {u v : ℕ → ℝ} (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p)
    {p : ℕ} (hp : Nat.Prime p) (E : ℕ)
    (hu6 : u p ≤ 6) (hv_case : (p ≤ 100 ∧ v p = 0) ∨ (100 < p ∧ v p ≤ 3)) :
    ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e ≤
      Real.exp ((u p) ^ 2 / (p : ℝ) + if 100 < p then 10201 / ((p : ℝ) ^ 2) else 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rcases hv_case with ⟨hp100, hv0⟩ | ⟨hp100, hv3⟩
  · have hnot : ¬(100 < p) := by omega
    simp only [hnot, ↓reduceIte, add_zero]
    have hterm : ∀ e ∈ Finset.range (E + 1),
        (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e ≤ ((u p) ^ 2 / (p : ℝ)) ^ e / (Nat.factorial e : ℝ) := fun e _ => by
      have ha_eq : alphaCoeff u v p e = (u p) ^ e / (Nat.factorial e : ℝ) := by
        unfold alphaCoeff
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [hv0, zero_pow hk]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
      rw [ha_eq, div_pow, div_pow, ← pow_mul, mul_comm e 2, pow_mul, div_div]
      have hfac : (Nat.factorial e : ℝ) ≤ (Nat.factorial e : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial e : ℝ) := by exact_mod_cast Nat.factorial_pos e
        nlinarith
      rw [div_div]
      exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg _) e) (by positivity)
        (mul_le_mul_of_nonneg_left hfac (pow_nonneg hp_pos.le e) |> fun h => by linarith)
    exact (Finset.sum_le_sum hterm).trans (Real.sum_le_exp_of_nonneg (by positivity) (E + 1))
  · simp only [hp100, ↓reduceIte]
    have hge2 : ∀ e ∈ Finset.Ico 2 (E + 1),
        (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e = (alphaCoeff u v p e * (1 / Real.sqrt (p : ℝ)) ^ e) ^ 2 := fun e _ => by
      rw [mul_pow, ← pow_mul, mul_comm e 2, pow_mul, div_pow, one_pow, Real.sq_sqrt hp_pos.le,
        one_div_pow, mul_one_div]
    have hsplit : ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e ≤
        1 + (u p) ^ 2 / (p : ℝ) + ∑ e ∈ Finset.Ico 2 (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e := by
      cases E with
      | zero => simp [alphaCoeff_zero]; positivity
      | succ E' =>
        cases E' with
        | zero => simp [Finset.sum_range_succ, alphaCoeff_zero, alphaCoeff_one]
        | succ E'' =>
          have hrc : Finset.range (E'' + 2 + 1) = insert 0 (insert 1 (Finset.Ico 2 (E'' + 2 + 1))) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hrc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp [alphaCoeff_zero, alphaCoeff_one, add_assoc]
    have htail_sum : ∑ e ∈ Finset.Ico 2 (E + 1), alphaCoeff u v p e * (1 / Real.sqrt (p : ℝ)) ^ e ≤ 101 / (p : ℝ) := by
      set t : ℝ := 1 / Real.sqrt (p : ℝ)
      have ht_pos : 0 < t := by positivity
      have hsqrt_gt10 : (10 : ℝ) < Real.sqrt (p : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 100 < p)
      have ht_le : t ≤ 1 / 10 := by
        dsimp only [t]; exact one_div_le_one_div_of_le (by norm_num) hsqrt_gt10.le
      have hx_le1 : u p * t + v p * t ^ 2 ≤ 1 := by
        have h1 : u p * t ≤ 6 / 10 := by nlinarith [hu p, ht_pos]
        have h2 : v p * t ^ 2 ≤ 3 / 100 := by
          have htsq : t ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le 2
          nlinarith [hv p]
        linarith
      have hx_le7t : u p * t + v p * t ^ 2 ≤ 7 * t := by
        have h2 : v p * t ^ 2 ≤ t := by
          have : v p * t ≤ 1 := by nlinarith [hv p, ht_pos]
          nlinarith
        nlinarith [hu p, ht_pos]
      have hfull := sum_alphaCoeff_mul_pow_le_exp hu hv p E ht_pos.le
      have hsub_ge : ∑ e ∈ Finset.Ico 2 (E + 1), alphaCoeff u v p e * t ^ e ≤
          Real.exp (u p * t + v p * t ^ 2) - 1 - u p * t := by
        cases E with
        | zero => simp; linarith [Real.add_one_le_exp (u p * t + v p * t ^ 2), mul_nonneg (hv p) (sq_nonneg t)]
        | succ E' =>
          cases E' with
          | zero => simp; linarith [Real.add_one_le_exp (u p * t + v p * t ^ 2), mul_nonneg (hv p) (sq_nonneg t)]
          | succ E'' =>
            have hrc : Finset.range (E'' + 2 + 1) = insert 0 (insert 1 (Finset.Ico 2 (E'' + 2 + 1))) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hrc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hfull
            simp only [alphaCoeff_zero, pow_zero, mul_one, alphaCoeff_one, pow_one] at hfull
            linarith
      have hexp := exp_sub_one_sub_le_two_sq (add_nonneg (mul_nonneg (hu p) ht_pos.le) (mul_nonneg (hv p) (sq_nonneg t))) hx_le1
      have htsq_eq : t ^ 2 = 1 / (p : ℝ) := by
        dsimp only [t]; rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le]
      have hsq : (u p * t + v p * t ^ 2) ^ 2 ≤ 49 * t ^ 2 := by
        have := pow_le_pow_left₀ (add_nonneg (mul_nonneg (hu p) ht_pos.le) (mul_nonneg (hv p) (sq_nonneg t))) hx_le7t 2
        linarith
      have h101 : 2 * (u p * t + v p * t ^ 2) ^ 2 + v p * t ^ 2 ≤ 101 / (p : ℝ) := by
        rw [htsq_eq] at hsq ⊢
        have h49 : 49 * (1 / (p : ℝ)) = 49 / (p : ℝ) := by ring
        have h3p : v p * (1 / (p : ℝ)) ≤ 3 / (p : ℝ) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hv3 hp_pos.le
        have h98 : 2 * (49 / (p : ℝ)) + 3 / (p : ℝ) = 101 / (p : ℝ) := by ring
        linarith
      linarith
    have htail_sq : ∑ e ∈ Finset.Ico 2 (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e ≤ 10201 / ((p : ℝ) ^ 2) := by
      rw [Finset.sum_congr rfl hge2]
      have h1 := sum_sq_le_sq_sum (Finset.Ico 2 (E + 1)) (fun e => alphaCoeff u v p e * (1 / Real.sqrt (p : ℝ)) ^ e)
        fun e _ => mul_nonneg (alphaCoeff_nonneg hu hv p e) (by positivity)
      have h2 : (∑ e ∈ Finset.Ico 2 (E + 1), alphaCoeff u v p e * (1 / Real.sqrt (p : ℝ)) ^ e) ^ 2 ≤
          (101 / (p : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => mul_nonneg (alphaCoeff_nonneg hu hv p e) (by positivity)) htail_sum 2
      have h3 : (101 / (p : ℝ)) ^ 2 = 10201 / ((p : ℝ) ^ 2) := by rw [div_pow]; norm_num
      linarith
    calc ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e
        ≤ 1 + ((u p) ^ 2 / (p : ℝ) + 10201 / ((p : ℝ) ^ 2)) := by linarith
      _ ≤ Real.exp ((u p) ^ 2 / (p : ℝ) + 10201 / ((p : ℝ) ^ 2)) := by
          linarith [Real.add_one_le_exp ((u p) ^ 2 / (p : ℝ) + 10201 / ((p : ℝ) ^ 2))]

/-- Product over all `p ∈ P₁` of local diagonal factors: `≤ exp(¼ ∑_{p ∈ P₁} ‖c₁ p‖²/p + 103)`. -/
lemma prod_local_diag_le {P₁ P₂ : Finset ℕ} (hP₁ : ∀ p ∈ P₁, Nat.Prime p)
    (c₁ c₂ : ℕ → ℂ) (E : ℕ)
    (hc₁ : ∀ p ∈ P₁, ‖c₁ p‖ ≤ 12) (hc₂ : ∀ p ∈ P₂, 100 < p ∧ ‖c₂ p‖ ≤ 6) :
    let u : ℕ → ℝ := fun p => ‖c₁ p‖ / 2
    let v : ℕ → ℝ := fun p => if p ∈ P₂ then ‖c₂ p‖ / 2 else 0
    ∏ p ∈ P₁, ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e ≤
      Real.exp ((1 / 4 : ℝ) * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + 103) := by
  intro u v
  have hu : ∀ p, 0 ≤ u p := fun p => by dsimp only [u]; positivity
  have hv : ∀ p, 0 ≤ v p := fun p => by dsimp only [v]; split_ifs <;> positivity
  have hprod_le : ∏ p ∈ P₁, ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e ≤
      ∏ p ∈ P₁, Real.exp ((u p) ^ 2 / (p : ℝ) + if 100 < p then 10201 / ((p : ℝ) ^ 2) else 0) := by
    refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun e _ =>
      div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) fun p hp => ?_
    have hu6 : u p ≤ 6 := by dsimp only [u]; linarith [hc₁ p hp]
    have hv_case : (p ≤ 100 ∧ v p = 0) ∨ (100 < p ∧ v p ≤ 3) := by
      by_cases h100 : p ≤ 100
      · left; refine ⟨h100, ?_⟩
        dsimp only [v]; split_ifs with h2
        · exfalso; have := (hc₂ p h2).1; omega
        · rfl
      · right; refine ⟨by omega, ?_⟩
        dsimp only [v]; split_ifs with h2
        · linarith [(hc₂ p h2).2]
        · norm_num
    exact local_diag_factor_le hu hv (hP₁ p hp) E hu6 hv_case
  rw [← Real.exp_sum] at hprod_le
  refine hprod_le.trans (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_add_distrib]
  have h1 : ∑ p ∈ P₁, (u p) ^ 2 / (p : ℝ) = (1 / 4 : ℝ) * ∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by dsimp only [u]; ring
  have h2 : ∑ p ∈ P₁, (if 100 < p then (10201 : ℝ) / ((p : ℝ) ^ 2) else 0) ≤ 103 := by
    set N := P₁.sup id
    have hsub : P₁.filter (fun p => 100 < p) ⊆ Finset.Ioc 100 (N + 100) := fun p hp => by
      obtain ⟨hp1, hgt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Ioc.mpr ⟨hgt, (Finset.le_sup (f := id) hp1).trans (Nat.le_add_right _ 100)⟩
    rw [← Finset.sum_filter]
    calc ∑ p ∈ P₁.filter (fun p => 100 < p), (10201 : ℝ) / ((p : ℝ) ^ 2)
        = 10201 * ∑ p ∈ P₁.filter (fun p => 100 < p), (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 10201 * ∑ n ∈ Finset.Ioc 100 (N + 100), (1 : ℝ) / ((n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 10201 * (1 / (100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (MicroWindow.SeamC.sum_inv_sq_Ioc_le 100 (N + 100) (by norm_num)) (by norm_num)
      _ ≤ 103 := by norm_num
  linarith

/-- Smooth-sum-to-Euler-product inequality: for any `f : ℕ → ℕ → ℝ` (`0 ≤ f p e`),
`∑_{n ∈ Icc 1 X, smooth P₁, ∀ p, v_p(n) ≤ E} ∏_{p ∈ P₁} f p (v_p(n)) ≤ ∏_{p ∈ P₁} ∑_{e ≤ E} f p e`. -/
lemma sum_smooth_prod_le_prod_sum {P₁ : Finset ℕ} (_hP₁ : ∀ p ∈ P₁, Nat.Prime p)
    (X E : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ P₁, ∀ e, 0 ≤ f p e) :
    ∑ n ∈ (Finset.Icc 1 X).filter (fun n => isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E),
        (∏ p ∈ P₁, f p (n.factorization p)) ≤
      ∏ p ∈ P₁, ∑ e ∈ Finset.range (E + 1), f p e := by
  set S := (Finset.Icc 1 X).filter (fun n => isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)
  let box := Fintype.piFinset (fun _ : P₁ => Finset.range (E + 1))
  let φ : ℕ → (P₁ → ℕ) := fun n p => n.factorization p.1
  have hmaps : ∀ n ∈ S, φ n ∈ box := fun n hn => by
    rw [Fintype.mem_piFinset]; intro p
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_filter.mp hn).2.2 p.1 p.2))
  have hinj : Set.InjOn φ (S : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq => by
    have hsm₁ := (Finset.mem_filter.mp hn₁).2.1
    have hsm₂ := (Finset.mem_filter.mp hn₂).2.1
    have hn1_ne : n₁ ≠ 0 := by have := hsm₁.1; omega
    have hn2_ne : n₂ ≠ 0 := by have := hsm₂.1; omega
    refine Nat.eq_of_factorization_eq hn1_ne hn2_ne fun p => ?_
    by_cases hp : p ∈ P₁
    · exact congrFun heq ⟨p, hp⟩
    · by_cases hpr : Nat.Prime p
      · have h1 : n₁.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
          hp (hsm₁.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn1_ne⟩))
        have h2 : n₂.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
          hp (hsm₂.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hn2_ne⟩))
        rw [h1, h2]
      · rw [Nat.factorization_eq_zero_of_not_prime n₁ hpr, Nat.factorization_eq_zero_of_not_prime n₂ hpr]
  have hrew : ∀ n ∈ S, ∏ p ∈ P₁, f p (n.factorization p) = ∏ p : P₁, f p.1 (φ n p) := fun n _ =>
    (Finset.prod_coe_sort P₁ fun p => f p (n.factorization p)).symm
  calc ∑ n ∈ S, ∏ p ∈ P₁, f p (n.factorization p)
      = ∑ n ∈ S, ∏ p : P₁, f p.1 (φ n p) := Finset.sum_congr rfl hrew
    _ = ∑ g ∈ S.image φ, ∏ p : P₁, f p.1 (g p) := by
        rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    _ ≤ ∑ g ∈ box, ∏ p : P₁, f p.1 (g p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun g _ _ => Finset.prod_nonneg fun p _ => hf p.1 p.2 (g p)
    _ = ∏ p : P₁, ∑ e ∈ Finset.range (E + 1), f p.1 e := by
        unfold box
        exact (Finset.prod_univ_sum (t := fun _ : P₁ => Finset.range (E + 1)) (f := fun p e => f p.1 e)).symm
    _ = ∏ p ∈ P₁, ∑ e ∈ Finset.range (E + 1), f p e :=
        Finset.prod_coe_sort P₁ (fun p => ∑ e ∈ Finset.range (E + 1), f p e)

/-- Helper: `n = ∏_{p ∈ P₁} p^{v_p(n)}` as a real number for `P₁`-smooth `n`. -/
lemma cast_eq_prod_prime_pow_of_smooth {P₁ : Finset ℕ} (hP₁ : ∀ p ∈ P₁, Nat.Prime p)
    {n : ℕ} (hsm : isSmoothOn P₁ n) :
    (n : ℝ) = ∏ p ∈ P₁, (p : ℝ) ^ (n.factorization p) := by
  have hn_ne : n ≠ 0 := by have := hsm.1; omega
  have hnat : n = ∏ p ∈ P₁, p ^ (n.factorization p) := by
    have hfac := Nat.prod_factorization_pow_eq_self hn_ne
    conv_lhs => rw [← hfac]
    rw [Finsupp.prod]
    exact Finset.prod_subset (by rw [Nat.support_factorization]; exact fun p hp => hsm.2 p hp) fun p hpP hpnot => by
      rw [Nat.support_factorization] at hpnot
      have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hdvd =>
        hpnot (Nat.mem_primeFactors.mpr ⟨hP₁ p hpP, hdvd, hn_ne⟩)
      simp [h0]
  conv_lhs => rw [hnat]
  push_cast; rfl

/-- **Master Diagonal Bound for `H = E_N(½ P₁) · E_N(½ Q_{sq,P₂})`:**
`dirichletPolyDiag X a ≤ exp(¼ ∑_{p ∈ P₁} ‖c₁ p‖²/p + 103)`. -/
theorem dirichletPolyDiag_prod_tilt_le {P₁ P₂ : Finset ℕ} (hP₁ : ∀ p ∈ P₁, Nat.Prime p)
    (hP₂_sub : P₂ ⊆ P₁) (N X : ℕ) (c₁ c₂ : ℕ → ℂ)
    (hc₁ : ∀ p ∈ P₁, ‖c₁ p‖ ≤ 12) (hc₂ : ∀ p ∈ P₂, 100 < p ∧ ‖c₂ p‖ ≤ 6) :
    dirichletPolyDiag X
        (dirichletConv (blockExpCoeff P₁ (1 / 2) N c₁) (sqBlockExpCoeff P₂ (1 / 2) N c₂)) ≤
      Real.exp ((1 / 4 : ℝ) * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + 103) := by
  set a := dirichletConv (blockExpCoeff P₁ (1 / 2) N c₁) (sqBlockExpCoeff P₂ (1 / 2) N c₂)
  let u : ℕ → ℝ := fun p => ‖c₁ p‖ / 2
  let v : ℕ → ℝ := fun p => if p ∈ P₂ then ‖c₂ p‖ / 2 else 0
  have hu : ∀ p, 0 ≤ u p := fun p => by dsimp only [u]; positivity
  have hv : ∀ p, 0 ≤ v p := fun p => by dsimp only [v]; split_ifs <;> positivity
  set E := 3 * N
  have ha_supp : ∀ n ∈ Finset.Icc 1 X, a n ≠ 0 → isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E := by
    intro n _ hne
    have hmaj_ne : majA u v P₁ n ≠ 0 := by
      intro h0
      have hle := norm_dirichletConv_prod_tilt_le hP₁ hP₂_sub N c₁ c₂ n
      dsimp only at hle
      change ‖a n‖ ≤ majA u v P₁ n at hle
      rw [h0] at hle
      exact hne (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    have hsm : isSmoothOn P₁ n := by
      unfold majA at hmaj_ne; by_contra h; simp [h] at hmaj_ne
    refine ⟨hsm, fun p _ => ?_⟩
    unfold a dirichletConv at hne
    obtain ⟨d, hd, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : d.primeFactorsList.length ≤ N := by
      unfold blockExpCoeff at hterm_ne; split_ifs at hterm_ne with hc
      · exact hc.2
      · simp at hterm_ne
    have h2 : ∃ q : ℕ, n / d = q ^ 2 ∧ q.primeFactorsList.length ≤ N ∧ 0 < q := by
      unfold sqBlockExpCoeff at hterm_ne; split_ifs at hterm_ne with hc
      · obtain ⟨q, hq1, hq2, hq3⟩ := hc; exact ⟨q, hq1, hq3, hq2.1⟩
      · simp at hterm_ne
    obtain ⟨q, hnd, hqlen, hqpos⟩ := h2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hsm.1
    have hmul : n = d * q ^ 2 := by rw [← hnd]; exact (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
    have hfac : n.factorization p = d.factorization p + 2 * q.factorization p := by
      conv_lhs => rw [hmul]
      rw [Nat.factorization_mul hd_pos.ne' (pow_ne_zero 2 hqpos.ne'), Nat.factorization_pow]; simp
    have hd_le : d.factorization p ≤ d.primeFactorsList.length := by
      rw [primeFactorsList_length_eq_sum_factorization]
      by_cases hpd : p ∈ d.primeFactors
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hpd
      · have : d.factorization p = 0 := by
          by_cases hpr : Nat.Prime p
          · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd => hpd (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hd_pos.ne'⟩)
          · exact Nat.factorization_eq_zero_of_not_prime d hpr
        omega
    have hq_le : q.factorization p ≤ q.primeFactorsList.length := by
      rw [primeFactorsList_length_eq_sum_factorization]
      by_cases hpq : p ∈ q.primeFactors
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hpq
      · have : q.factorization p = 0 := by
          by_cases hpr : Nat.Prime p
          · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd => hpq (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hqpos.ne'⟩)
          · exact Nat.factorization_eq_zero_of_not_prime q hpr
        omega
    omega
  unfold dirichletPolyDiag
  set S := (Finset.Icc 1 X).filter (fun n => isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
    (fun n => isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)]
  have h0 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬(isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)),
      ‖a n‖ ^ 2 / (n : ℝ) = 0 :=
    Finset.sum_eq_zero fun n hn => by
      obtain ⟨hIcc, hnot⟩ := Finset.mem_filter.mp hn
      have han : a n = 0 := by by_contra hne; exact hnot (ha_supp n hIcc hne)
      simp [han]
  rw [h0, add_zero]
  have hterm : ∀ n ∈ S, ‖a n‖ ^ 2 / (n : ℝ) ≤
      ∏ p ∈ P₁, (alphaCoeff u v p (n.factorization p)) ^ 2 / (p : ℝ) ^ (n.factorization p) := fun n hn => by
    have hsm := (Finset.mem_filter.mp hn).2.1
    have hdom := norm_dirichletConv_prod_tilt_le hP₁ hP₂_sub N c₁ c₂ n
    have hsq : ‖a n‖ ^ 2 ≤ (majA u v P₁ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdom 2
    calc ‖a n‖ ^ 2 / (n : ℝ)
        ≤ (majA u v P₁ n) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)
      _ = (∏ p ∈ P₁, (alphaCoeff u v p (n.factorization p)) ^ 2) /
            (∏ p ∈ P₁, (p : ℝ) ^ (n.factorization p)) := by
          unfold majA; simp only [hsm, ↓reduceIte, Finset.prod_pow]
          rw [cast_eq_prod_prime_pow_of_smooth hP₁ hsm]
      _ = ∏ p ∈ P₁, (alphaCoeff u v p (n.factorization p)) ^ 2 / (p : ℝ) ^ (n.factorization p) :=
          (Finset.prod_div_distrib _ _).symm
  calc ∑ n ∈ S, ‖a n‖ ^ 2 / (n : ℝ)
      ≤ ∑ n ∈ S, ∏ p ∈ P₁, (alphaCoeff u v p (n.factorization p)) ^ 2 / (p : ℝ) ^ (n.factorization p) :=
        Finset.sum_le_sum hterm
    _ ≤ ∏ p ∈ P₁, ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e :=
        sum_smooth_prod_le_prod_sum hP₁ X E (fun p e => (alphaCoeff u v p e) ^ 2 / (p : ℝ) ^ e)
          fun _ _ _ => by positivity
    _ ≤ Real.exp ((1 / 4 : ℝ) * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + 103) :=
        prod_local_diag_le hP₁ c₁ c₂ E hc₁ hc₂


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `local_diag_factor_le` for `p = 2` with `u = 1/2, v = 0`. -/
example : ∑ e ∈ Finset.range 2, (alphaCoeff (fun _ => (1 / 2 : ℝ)) (fun _ => 0) 2 e) ^ 2 / ((2 : ℝ) ^ e) ≤
    Real.exp ((1 / 2 : ℝ) ^ 2 / 2) := by
  simpa using local_diag_factor_le (u := fun _ => (1 / 2 : ℝ)) (v := fun _ => 0)
    (fun _ => by norm_num) (fun _ => le_rfl) Nat.prime_two 1 (by norm_num) (Or.inl ⟨by norm_num, rfl⟩)

end MicroWindow.LargeLambda
