/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ShiftedHarper.ShiftedPrimeOsc
import HardGapBarrier1.HarperComb.T3B_HarperDecompPart1C

/-!
# Paper B2-2 Unified (`W2A`) — Pair-Shifted Harper Majorant Setup (`ShiftedHarperSetup`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input structures):
defines the pair-shifted prime/prime-square polynomials `pairPrimePoly`, `pairPrimeSqPoly`,
`pairHarperF`, `pairHarperQ`, `pairExpCoeff`, `pairExpAboveCoeff`, `pairSqMajorantAt` and proves
their continuity, nonnegativity, averaged prime-sum bridge `neg_avg_ccPrimeSum_le`, prime-square
prefix bound `pair_sq_pref_le`, and multi-block truncated exponential bound `pair_prod_exp_le`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.LandauGonek

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-! ## 1. Pair-Shifted Prime & Prime-Square Polynomials and Majorant Definitions -/

/-- Pair-shifted prime Dirichlet polynomial `(1/2)(P_x(s) + P_x(s + i Δ))`. -/
def pairPrimePoly (x α Δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)

/-- Pair-shifted prime-square Dirichlet polynomial `(1/2)(Q_x(s) + Q_x(s + i Δ))`. -/
def pairPrimeSqPoly (x α Δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ (Finset.Icc 2 ⌊Real.sqrt x⌋₊).filter Nat.Prime,
    pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)

/-- Block-`i` pair-shifted prime Dirichlet polynomial at cutoff `x_ℓ`. -/
def pairHarperF (T₀ α Δ : ℝ) (ℓ i : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ harperBlock T₀ i, pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ p * (p : ℂ) ^ (-s)

/-- Prime-square dyadic shell pair-shifted polynomial `Q_m^{pair}(s)`. -/
def pairHarperQ (x α Δ : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ sqShell x m, pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)

/-- Pair-shifted multi-block exponential coefficient `E_ℓ^{pair}(k)` on blocks `0, ..., ℓ`. -/
def pairExpCoeff (k T₀ α Δ : ℝ) (ℓ : ℕ) : ℕ → ℂ :=
  multiExpCoeff (harperBlock T₀) k (harperR k T₀)
    (pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ) (ℓ + 1)

/-- Filtered pair-shifted multi-block exponential coefficient disjoint from `sqShell _ m`. -/
def pairExpAboveCoeff (k T₀ α Δ : ℝ) (ℓ m : ℕ) : ℕ → ℂ :=
  multiExpCoeff (harperBlockAbove T₀ (2 ^ (m + 1))) k (harperR k T₀)
    (pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ) (ℓ + 1)

/-- Continuous 3-branch prime + prime-square pair-shifted majorant at cutoff `x_ℓ`. -/
def pairSqMajorantAt (k T₀ α Δ : ℝ) (ℓ : ℕ) (t : ℝ) : ℝ :=
  let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let x := harperCutoff T₀ ℓ
  let m₀ := sqStart k
  let m_sp := sqSplitIdx T₀
  let m_max := sqMax x
  let L_e := harperExpTotalLen k T₀ ℓ
  let L_e2 := harperExpTotalLen (2 * k) T₀ ℓ
  let C_sm := Real.exp (2 * k * ((m₀ : ℝ) + 80) + 2)
  C_sm * ‖dirichletPolyAt L_e (pairExpCoeff k T₀ α Δ ℓ) s‖ ^ 2 +
  ∑ m ∈ Finset.Icc m₀ (min m_sp m_max),
    C_sm * Real.exp (8 * k * (2 : ℝ) ^ ((m : ℝ) / 2)) *
      ‖dirichletPolyAt (L_e * (2 ^ (2 * (m + 1))) ^ sqSmallR m)
        (dirichletConv (pairExpAboveCoeff k T₀ α Δ ℓ m)
          (sqHomCoeff (sqShell x m) (sqSmallR m) (pairPrimeSqCoeff x α Δ))) s‖ ^ 2 /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (2 * sqSmallR m) +
  ∑ m ∈ Finset.Icc (m_sp + 1) m_max,
    Real.exp (120 * k + 1) * (Real.log T₀) ^ (2 * k) *
      ‖dirichletPolyAt L_e2 (pairExpCoeff (2 * k) T₀ α Δ ℓ) s‖ *
      ‖dirichletPolyAt ((2 ^ (2 * (m + 1))) ^ sqLargeR k T₀ m)
        (sqHomCoeff (sqShell x m) (sqLargeR k T₀ m) (pairPrimeSqCoeff x α Δ)) s‖ /
      ((2 : ℝ) ^ (-(m : ℝ) / 10)) ^ (sqLargeR k T₀ m)


/-! ## 2. Nonnegativity, Continuity & Averaged Prime-Sum Bridges -/

lemma pairSqMajorantAt_nonneg {k T₀ α Δ : ℝ} (hT : 1 ≤ T₀) (ℓ : ℕ) (t : ℝ) :
    0 ≤ pairSqMajorantAt k T₀ α Δ ℓ t := by
  unfold pairSqMajorantAt
  have hlog : 0 ≤ Real.log T₀ := Real.log_nonneg hT
  refine add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    (Finset.sum_nonneg fun _ _ => ?_)
  have hrp : 0 ≤ (Real.log T₀) ^ (2 * k) := Real.rpow_nonneg hlog _
  positivity


lemma continuous_pairHarperF_norm (T₀ α Δ : ℝ) (ℓ i : ℕ) :
    Continuous (fun t : ℝ => ‖pairHarperF T₀ α Δ ℓ i (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) := by
  have heq : ∀ t : ℝ, pairHarperF T₀ α Δ ℓ i (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ∑ p ∈ harperBlock T₀ i, (pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ p *
        ((Real.sqrt (p : ℝ) : ℂ)⁻¹)) * (p : ℂ) ^ (-(Complex.I * (t : ℂ))) := fun t => by
    unfold pairHarperF; refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr := harperBlock_prime T₀ i p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
    have hsplit : (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ((Real.sqrt (p : ℝ) : ℂ)⁻¹) * (p : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
      rw [show -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          (-(1 / 2 : ℝ) : ℂ) + -(Complex.I * (t : ℂ)) by push_cast; ring, Complex.cpow_add _ _ hne]
      congr 1
      rw [Complex.cpow_def_of_ne_zero hne, show (p : ℂ) = ((p : ℝ) : ℂ) by simp,
        ← Complex.ofReal_log hp_pos.le, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, ← Complex.ofReal_inv]
      congr 1; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos, ← Real.exp_neg]; congr 1; ring
    rw [hsplit]; ring
  simp_rw [heq]; refine Continuous.norm ?_
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, (p : ℂ) ≠ 0) →
      Continuous (fun t : ℝ => ∑ p ∈ S, (pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ p *
        ((Real.sqrt (p : ℝ) : ℂ)⁻¹)) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp [continuous_const]
    | insert p s hp ih =>
      intro hne; simp_rw [Finset.sum_insert hp]
      refine Continuous.add ?_ (ih fun q hq => hne q (Finset.mem_insert_of_mem hq))
      refine continuous_const.mul ?_
      have hp0 : (p : ℂ) ≠ 0 := hne p (Finset.mem_insert_self p s)
      simp_rw [Complex.cpow_def_of_ne_zero hp0]
      exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).neg)
  exact hgen _ fun p hp => Nat.cast_ne_zero.mpr (harperBlock_prime T₀ i p hp).ne_zero

lemma continuous_pairSqMajorantAt (k T₀ α Δ : ℝ) (ℓ : ℕ) :
    Continuous (pairSqMajorantAt k T₀ α Δ ℓ) := by
  unfold pairSqMajorantAt
  refine ((continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).add
    (continuous_finset_sum_real _ _ fun _ _ =>
      (continuous_const.mul (continuous_norm_sq_dirichletPolyAt _ _)).div_const _)).add
    (continuous_finset_sum_real _ _ fun _ _ =>
      ((continuous_const.mul (continuous_norm_dirichletPolyAt _ _)).mul
        (continuous_norm_dirichletPolyAt _ _)).div_const _)


/-- Averaged `neg_ccPrimeSum_le`: bounds `-(1/2)(ccPrimeSum t + ccPrimeSum (t + Δ))` by
`Re pairPrimePoly + Re pairPrimeSqPoly + 6`. -/
lemma neg_avg_ccPrimeSum_le {x α Δ t : ℝ} (hx : 2 ≤ x) (hα : 0 ≤ α) :
    -((1 / 2 : ℝ) * (ccPrimeSum x (α * Real.log x + lambda_unit) t +
      ccPrimeSum x (α * Real.log x + lambda_unit) (t + Δ))) ≤
      (pairPrimePoly x α Δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
      (pairPrimeSqPoly x α Δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re + 6 := by
  have hlam : lambda_unit ≤ α * Real.log x + lambda_unit :=
    by linarith [mul_nonneg hα (Real.log_pos (by linarith : (1 : ℝ) < x)).le]
  have h1 := neg_ccPrimeSum_le hx hlam t
  have h2 := neg_ccPrimeSum_le hx hlam (t + Δ)
  have hp_eq : (pairPrimePoly x α Δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
      (1 / 2 : ℝ) * ((ccPrimePoly x (α * Real.log x + lambda_unit) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
        (ccPrimePoly x (α * Real.log x + lambda_unit) (((1 / 2 : ℝ) : ℂ) + ((t + Δ : ℝ) : ℂ) * Complex.I)).re) := by
    unfold pairPrimePoly ccPrimePoly
    rw [Complex.re_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h := pairPrimeCoeff_re_avg_eq (x := x) (α := α) (Δ := Δ) (Finset.mem_filter.mp hp).2.one_le (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    have hs : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (Δ : ℂ) * Complex.I =
        ((1 / 2 : ℝ) : ℂ) + ((t + Δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rwa [hs] at h
  have hq_eq : (pairPrimeSqPoly x α Δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
      (1 / 2 : ℝ) * ((ccPrimeSqPoly x (α * Real.log x + lambda_unit) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
        (ccPrimeSqPoly x (α * Real.log x + lambda_unit) (((1 / 2 : ℝ) : ℂ) + ((t + Δ : ℝ) : ℂ) * Complex.I)).re) := by
    unfold pairPrimeSqPoly ccPrimeSqPoly
    rw [Complex.re_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h := pairPrimeSqCoeff_re_avg_eq (x := x) (α := α) (Δ := Δ) (Finset.mem_filter.mp hp).2.one_le (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    have hs : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + (Δ : ℂ) * Complex.I =
        ((1 / 2 : ℝ) : ℂ) + ((t + Δ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rwa [hs] at h
  linarith

lemma pairPrimePoly_eq_sum_pairHarperF {T₀ : ℝ} (hT : Real.exp (Real.exp 1) < T₀)
    (α Δ : ℝ) (ℓ : ℕ) (s : ℂ) :
    pairPrimePoly (harperCutoff T₀ ℓ) α Δ s =
      ∑ i ∈ Finset.range (ℓ + 1), pairHarperF T₀ α Δ ℓ i s := by
  unfold pairPrimePoly pairHarperF
  have hdisj : Set.PairwiseDisjoint (Finset.range (ℓ + 1) : Set ℕ) (harperBlock T₀) :=
    fun i _ j _ hne => harperBlock_disjoint hT i j hne
  rw [← Finset.sum_biUnion hdisj, harperBlock_biUnion_eq hT ℓ]

lemma pairPrimeSqPoly_split_shells (x α Δ : ℝ) (M : ℕ) (s : ℂ) :
    pairPrimeSqPoly x α Δ s =
      (∑ p ∈ (Finset.Icc 2 (min (2 ^ M) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
        pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) +
      ∑ m ∈ Finset.Icc M (sqMax x), pairHarperQ x α Δ m s := by
  unfold pairPrimeSqPoly pairHarperQ
  have hdisj_shells : Set.PairwiseDisjoint (Finset.Icc M (sqMax x) : Set ℕ) (sqShell x) := by
    intro m₁ _ m₂ _ hne
    show Disjoint (sqShell x m₁) (sqShell x m₂)
    rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := h1.2.trans (min_le_left _ _); omega
    · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := h2.2.trans (min_le_left _ _); omega
  rw [← Finset.sum_biUnion hdisj_shells]
  have hdj : Disjoint ((Finset.Icc 2 (min (2 ^ M) ⌊Real.sqrt x⌋₊)).filter Nat.Prime)
      ((Finset.Icc M (sqMax x)).biUnion (sqShell x)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp2
    have h1 : p ≤ 2 ^ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2.trans (min_le_left _ _)
    have h2 : 2 ^ m < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpm).1).1
    have h3 : 2 ^ M ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Finset.mem_Icc.mp hm).1
    omega
  rw [← Finset.sum_union hdj]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion,
    sqShell, Finset.mem_Ioc, le_min_iff]
  constructor
  · intro ⟨⟨h2, hle⟩, hp⟩
    by_cases hM : p ≤ 2 ^ M
    · exact Or.inl ⟨⟨h2, hM, hle⟩, hp⟩
    · refine Or.inr ⟨Nat.log 2 (p - 1), ?_, ⟨?_, ?_, hle⟩, hp⟩
      · refine ⟨?_, Nat.log_mono_right (by omega)⟩
        exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
      · exact Nat.lt_of_le_pred (by omega) (Nat.pow_log_le_self 2 (by omega))
      · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1); omega
  · rintro (⟨⟨h2, _, hle⟩, hp⟩ | ⟨_, _, ⟨_, _, hle⟩, hp⟩)
    · exact ⟨⟨h2, hle⟩, hp⟩
    · exact ⟨⟨hp.two_le, hle⟩, hp⟩

/-! ## 3. Core Pointwise Helpers (Prefix, Multi-Block Exp & 3-Branch Prime-Square Majorant) -/

lemma pair_sq_pref_le {x α Δ t : ℝ} (hx2 : 2 ≤ x) (hα0 : 0 ≤ α) (M : ℕ) :
    (∑ p ∈ (Finset.Icc 2 (min (2 ^ M) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
      pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re ≤
      (1 / 2 : ℝ) * (Real.log (Real.log ((2 : ℝ) ^ M)) + 64) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  by_cases hM0 : M = 0
  · subst hM0; simp only [pow_zero]
    have hempty : (Finset.Icc 2 (min 1 ⌊Real.sqrt x⌋₊)).filter Nat.Prime = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]; omega
    rw [hempty, Finset.sum_empty, Complex.zero_re]; norm_num
  · refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hterm : ∀ p ∈ (Finset.Icc 2 (min (2 ^ M) ⌊Real.sqrt x⌋₊)).filter Nat.Prime,
        ‖pairPrimeSqCoeff x α Δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hc := (norm_pairPrimeSqCoeff_le_cc (x := x) (α := α) (Δ := Δ) hp_pr.one_le).trans
        (norm_ccPrimeSqCoeff_le hx2 hα0 hp_pr.two_le (hle.trans (min_le_right _ _)))
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hp_pr.pos 2
      have hpow_n : ‖((p ^ 2 : ℕ) : ℂ) ^ (-s)‖ = (1 : ℝ) / (p : ℝ) := by
        rw [show ((p ^ 2 : ℕ) : ℂ) = (((p ^ 2 : ℕ) : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]
        simp only [s, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero]
        rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hp_pos.le, one_div]
      rw [norm_mul, hpow_n]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hsub : (Finset.Icc 2 (min (2 ^ M) ⌊Real.sqrt x⌋₊)).filter Nat.Prime ⊆
        (Finset.Icc 2 ⌊((2 : ℝ) ^ M)⌋₊).filter Nat.Prime := fun p hp => by
      have h1 := Finset.mem_filter.mp hp; have h2 := Finset.mem_Icc.mp h1.1
      have hfl : ⌊((2 : ℝ) ^ M)⌋₊ = 2 ^ M := by
        rw [show ((2 : ℝ) ^ M) = ((2 ^ M : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2.1, by rw [hfl]; exact h2.2.trans (min_le_left _ _)⟩, h1.2⟩
    have h2M : (2 : ℝ) ≤ (2 : ℝ) ^ M := by
      have hnat : 2 ^ 1 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    calc _ ≤ (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 2 (min (2 ^ M) ⌊Real.sqrt x⌋₊)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (1 / 2 : ℝ) * ∑ p ∈ (Finset.Icc 2 ⌊((2 : ℝ) ^ M)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (Real.log (Real.log ((2 : ℝ) ^ M)) + 64) :=
          mul_le_mul_of_nonneg_left (sum_inv_prime_le h2M) (by norm_num)

lemma pair_prod_exp_le {k C_sl C_maj T₀ α Δ t k' : ℝ} {ℓ : ℕ}
    (hk : 0 < k) (hkk' : k ≤ k') (hL : HarperLargeT k C_sl C_maj T₀)
    (hℓ : ℓ < harperI (harperBetaMax k C_sl) T₀)
    (B : ℕ → Finset ℕ) (hB : ∀ i, B i ⊆ harperBlock T₀ i)
    (hFbd : ∀ i ≤ ℓ, ‖∑ p ∈ B i, pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ p *
        (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 2 * harperA T₀ i) :
    Real.exp (2 * k' * (∑ i ∈ Finset.range (ℓ + 1),
        ∑ p ∈ B i, pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ p *
          (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re) ≤
      Real.exp 2 * ‖dirichletPolyAt (harperExpTotalLen k' T₀ ℓ)
        (multiExpCoeff B k' (harperR k' T₀) (pairPrimeCoeff (harperCutoff T₀ ℓ) α Δ) (ℓ + 1))
        (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  set x := harperCutoff T₀ ℓ
  have hP : ∀ i, ∀ p ∈ B i, Nat.Prime p := fun i p hp => harperBlock_prime T₀ i p (hB i hp)
  unfold harperExpTotalLen
  rw [dirichletPolyAt_multiExp hP k' (pairPrimeCoeff x α Δ) s (harper_expBlock_len_ok hL k' hB) (ℓ + 1),
    Complex.re_sum, Finset.mul_sum, Real.exp_sum, norm_prod, ← Finset.prod_pow]
  have hterm : ∀ i ∈ Finset.range (ℓ + 1),
      Real.exp (2 * k' * (∑ p ∈ B i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)).re) ≤
        Real.exp (2 * Real.exp (-(harperR k T₀ i : ℝ) / 2)) *
          ‖truncExp (harperR k' T₀ i) ((k' : ℂ) * ∑ p ∈ B i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s))‖ ^ 2 := by
    intro i hi
    have hi_le : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hR2 : 2 ≤ harperR k' T₀ i := by unfold harperR; omega
    have hA_nn : 0 ≤ harperA T₀ i := Real.rpow_nonneg (harperBeta_pos hL.hT_ee1 i).le _
    have hz_bd : ‖(k' : ℂ) * ∑ p ∈ B i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)‖ ≤ (harperR k' T₀ i : ℝ) / 10 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h1 := mul_le_mul_of_nonneg_left (hFbd i hi_le) (by linarith : 0 ≤ k')
      have hceil : 20 * (k' + 1) * harperA T₀ i ≤ (harperR k' T₀ i : ℝ) := by
        unfold harperR; push_cast; linarith [Nat.le_ceil (20 * (k' + 1) * harperA T₀ i)]
      nlinarith
    have hexp := exp_two_re_le_truncExp_sq hR2 hz_bd
    have hre_eq : 2 * ((k' : ℂ) * ∑ p ∈ B i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)).re =
        2 * k' * (∑ p ∈ B i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
    rw [hre_eq] at hexp
    refine hexp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))) (sq_nonneg _))
    have hR_mono : harperR k T₀ i ≤ harperR k' T₀ i := by
      unfold harperR; exact Nat.add_le_add_right (Nat.ceil_mono (by nlinarith)) 2
    have hR_r : (harperR k T₀ i : ℝ) ≤ (harperR k' T₀ i : ℝ) := by exact_mod_cast hR_mono
    linarith
  have hprod_le : ∏ i ∈ Finset.range (ℓ + 1), Real.exp (2 * k' * (∑ p ∈ B i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)).re) ≤
      ∏ i ∈ Finset.range (ℓ + 1), (Real.exp (2 * Real.exp (-(harperR k T₀ i : ℝ) / 2)) *
        ‖truncExp (harperR k' T₀ i) ((k' : ℂ) * ∑ p ∈ B i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s))‖ ^ 2) := by
    have hgen : ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ Finset.range (ℓ + 1)) →
        ∏ i ∈ S, Real.exp (2 * k' * (∑ p ∈ B i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s)).re) ≤
        ∏ i ∈ S, (Real.exp (2 * Real.exp (-(harperR k T₀ i : ℝ) / 2)) *
          ‖truncExp (harperR k' T₀ i) ((k' : ℂ) * ∑ p ∈ B i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s))‖ ^ 2) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a S ha ih =>
        intro hsub; rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a (hsub a (Finset.mem_insert_self a S)))
          (ih fun i hi => hsub i (Finset.mem_insert_of_mem hi))
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
    exact hgen _ fun _ hi => hi
  calc _ ≤ (∏ i ∈ Finset.range (ℓ + 1), Real.exp (2 * Real.exp (-(harperR k T₀ i : ℝ) / 2))) *
        (∏ i ∈ Finset.range (ℓ + 1), ‖truncExp (harperR k' T₀ i) ((k' : ℂ) * ∑ p ∈ B i, pairPrimeCoeff x α Δ p * (p : ℂ) ^ (-s))‖ ^ 2) := by
          rw [← Finset.prod_mul_distrib]; exact hprod_le
    _ ≤ Real.exp 2 * _ :=
        mul_le_mul_of_nonneg_right (harper_truncExp_prod_err hk hL.hT_ee1 hL.hbm_ll hℓ)
          (Finset.prod_nonneg fun _ _ => sq_nonneg _)


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `pairSqMajorantAt` is continuous and nonnegative at `T₀ = exp(exp 2)`. -/
example :
    Continuous (pairSqMajorantAt 1 (Real.exp (Real.exp 2)) 0 (1 / 2) 0) ∧
    0 ≤ pairSqMajorantAt 1 (Real.exp (Real.exp 2)) 0 (1 / 2) 0 0 :=
  ⟨continuous_pairSqMajorantAt 1 _ 0 (1 / 2) 0,
   pairSqMajorantAt_nonneg (by
     have : (1 : ℝ) < Real.exp (Real.exp 2) := Real.one_lt_exp_iff.mpr (Real.exp_pos 2)
     linarith) 0 0⟩

end ZeroHardGapAH.ShiftedHarper
