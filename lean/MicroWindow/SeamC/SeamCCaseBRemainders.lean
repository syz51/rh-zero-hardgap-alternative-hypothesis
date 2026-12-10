/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.SeamCTiltedMoments
import MicroWindow.SeamC.BFHLemma71Blocks

/-!
# companion Seam (c) — Case B Partition, Holomorphic Tilted Markov & Untilted Remainders

100% pure-Mathlib infrastructure and untilted remainder bounds for Proposition 4.1 (`companion` §4, Case B):
1. `P_x_sub_P_1_eq_base`: exact partition of `P_x - P_1` relative to any tilt base `X_tilt > 1`
   into `Delta_P + Q_0_mid_base + ∑_{r=1}^{J-1} Q_r_base`.
2. `tilted_markov_prime_block_le`: holomorphic tilted Markov inequality combining
   `seam_c_holomorphic_indicator_le` `(4.1)` with any tilted `L²` moment bound on `E₁^{hol} · Q^q`.
3. Three untilted remainder bounds (`Delta_P`, `P_2_x0`, `Q_sq_gt_x0`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1.HarperComb

namespace MicroWindow.SeamC

noncomputable section

/-! ## 1. Base-`X_tilt` Prime-Block Partition & Holomorphic Tilted Markov -/

/-- Middle prime block `(x₀(T), X_tilt^{1/W}]` for Case B with tilt base `X_tilt`. -/
def Q_0_mid_base (T X_tilt x W δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeIoc (x0 T) (X_tilt ^ (1 / W)), c_prime x δ p * (p : ℂ) ^ (-s)

/-- Upper prime block `(X_tilt^{r/W}, X_tilt^{(r+1)/W}]` for Case B with tilt base `X_tilt`. -/
def Q_r_base (X_tilt x W δ : ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeIoc (X_tilt ^ ((r : ℝ) / W)) (X_tilt ^ (((r + 1 : ℕ) : ℝ) / W)),
    c_prime x δ p * (p : ℂ) ^ (-s)

/-- Exact partition of `P_x x δ s - P_1 T δ s` for `x = X_tilt^{J/W}` (`1 < X_tilt`, `2 ≤ x₀(T) ≤ X_tilt^{1/W}`). -/
theorem P_x_sub_P_1_eq_base {T X_tilt W δ : ℝ} {J : ℕ}
    (hX : 1 < X_tilt) (hW : 0 < W) (hJ : 1 ≤ J) (hx0 : 2 ≤ x0 T)
    (hx0_le : x0 T ≤ X_tilt ^ (1 / W)) (s : ℂ) :
    P_x (X_tilt ^ ((J : ℝ) / W)) δ s - P_1 T δ s =
      Delta_P T (X_tilt ^ ((J : ℝ) / W)) δ s +
      Q_0_mid_base T X_tilt (X_tilt ^ ((J : ℝ) / W)) W δ s +
      ∑ r ∈ Finset.Ico 1 J, Q_r_base X_tilt (X_tilt ^ ((J : ℝ) / W)) W δ r s := by
  set x := X_tilt ^ ((J : ℝ) / W)
  have hx1_le : X_tilt ^ (1 / W) ≤ x :=
    Real.rpow_le_rpow_of_exponent_le hX.le (div_le_div_of_nonneg_right (by exact_mod_cast hJ) hW.le)
  have hx0_x : x0 T ≤ x := hx0_le.trans hx1_le
  have hpart1 : primeSet x = primeSet (x0 T) ∪ primeIoc (x0 T) x := by
    ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    have hfl : ⌊x0 T⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hx0_x
    have hfl2 : 2 ≤ ⌊x0 T⌋₊ := Nat.le_floor hx0
    constructor
    · rintro ⟨⟨h2, hle⟩, hp⟩; by_cases h : p ≤ ⌊x0 T⌋₊
      · exact Or.inl ⟨⟨h2, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
    · rintro (⟨⟨h2, hle⟩, hp⟩ | ⟨⟨hgt, hle⟩, hp⟩)
      · exact ⟨⟨h2, hle.trans hfl⟩, hp⟩
      · exact ⟨⟨by omega, hle⟩, hp⟩
  have hd1 : Disjoint (primeSet (x0 T)) (primeIoc (x0 T) x) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hblocks : ∀ m : ℕ, 1 ≤ m →
      primeIoc (X_tilt ^ (1 / W)) (X_tilt ^ ((m : ℝ) / W)) =
        (Finset.Ico 1 m).biUnion (fun r => primeIoc (X_tilt ^ ((r : ℝ) / W)) (X_tilt ^ (((r + 1 : ℕ) : ℝ) / W))) := by
    intro m hm; induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [primeIoc]
      · have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.biUnion_insert, ← ih (by omega)]
        ext p; simp only [primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        have hfl1 : ⌊X_tilt ^ (1 / W)⌋₊ ≤ ⌊X_tilt ^ ((m : ℝ) / W)⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX.le
            (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ m)) hW.le))
        have hfl2 : ⌊X_tilt ^ ((m : ℝ) / W)⌋₊ ≤ ⌊X_tilt ^ (((m + 1 : ℕ) : ℝ) / W)⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX.le
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hW.le))
        constructor
        · rintro ⟨⟨hgt, hle⟩, hp⟩; by_cases h : p ≤ ⌊X_tilt ^ ((m : ℝ) / W)⌋₊
          · exact Or.inr ⟨⟨hgt, h⟩, hp⟩
          · exact Or.inl ⟨⟨by omega, hle⟩, hp⟩
        · rintro (⟨⟨hgt, hle⟩, hp⟩ | ⟨⟨hgt, hle⟩, hp⟩)
          · exact ⟨⟨lt_of_le_of_lt hfl1 hgt, hle⟩, hp⟩
          · exact ⟨⟨hgt, hle.trans hfl2⟩, hp⟩
  have hpart2 : primeIoc (x0 T) x = primeIoc (x0 T) (X_tilt ^ (1 / W)) ∪ primeIoc (X_tilt ^ (1 / W)) x := by
    ext p; simp only [primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    have hfl1 : ⌊x0 T⌋₊ ≤ ⌊X_tilt ^ (1 / W)⌋₊ := Nat.floor_mono hx0_le
    have hfl2 : ⌊X_tilt ^ (1 / W)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hx1_le
    constructor
    · rintro ⟨⟨hgt, hle⟩, hp⟩; by_cases h : p ≤ ⌊X_tilt ^ (1 / W)⌋₊
      · exact Or.inl ⟨⟨hgt, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hle⟩, hp⟩
    · rintro (⟨⟨hgt, hle⟩, hp⟩ | ⟨⟨hgt, hle⟩, hp⟩)
      · exact ⟨⟨hgt, hle.trans hfl2⟩, hp⟩
      · exact ⟨⟨lt_of_le_of_lt hfl1 hgt, hle⟩, hp⟩
  have hd2 : Disjoint (primeIoc (x0 T) (X_tilt ^ (1 / W))) (primeIoc (X_tilt ^ (1 / W)) x) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hpw : Set.PairwiseDisjoint (Finset.Ico 1 J : Set ℕ)
      (fun r => primeIoc (X_tilt ^ ((r : ℝ) / W)) (X_tilt ^ (((r + 1 : ℕ) : ℝ) / W))) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
    have a := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1
    have b := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfl : ⌊X_tilt ^ (((r₁ + 1 : ℕ) : ℝ) / W)⌋₊ ≤ ⌊X_tilt ^ ((r₂ : ℝ) / W)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX.le
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : r₁ + 1 ≤ r₂)) hW.le)); omega
    · have hfl : ⌊X_tilt ^ (((r₂ + 1 : ℕ) : ℝ) / W)⌋₊ ≤ ⌊X_tilt ^ ((r₁ : ℝ) / W)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX.le
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : r₂ + 1 ≤ r₁)) hW.le)); omega
  unfold P_x P_1 Delta_P Q_0_mid_base Q_r_base
  change (∑ p ∈ primeSet x, c_prime x δ p * (p : ℂ) ^ (-s)) -
      (∑ p ∈ primeSet (x0 T), c_prime (x0 T) δ p * (p : ℂ) ^ (-s)) = _
  rw [hpart1, Finset.sum_union hd1, hpart2, Finset.sum_union hd2, hblocks J hJ, Finset.sum_biUnion hpw]
  have hsub : (∑ p ∈ primeSet (x0 T), c_prime x δ p * (p : ℂ) ^ (-s)) -
      (∑ p ∈ primeSet (x0 T), c_prime (x0 T) δ p * (p : ℂ) ^ (-s)) =
      ∑ p ∈ primeSet (x0 T), (c_prime x δ p - c_prime (x0 T) δ p) * (p : ℂ) ^ (-s) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linear_combination hsub

/-- Continuity of `t ↦ ‖E1_hol N T δ (1/2 + it)‖²`. -/
lemma continuous_norm_E1_hol_sq (N : ℕ) (T δ : ℝ) :
    Continuous (fun t : ℝ => ‖E1_hol N T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) := by
  have hsum_cont : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ),
      (∀ a ∈ s, Continuous (f a)) → Continuous (fun t => ∑ a ∈ s, f a t) := fun s f hf => by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  unfold E1_hol truncExp P_1 P_x
  have hP1 : Continuous (fun t : ℝ => ∑ p ∈ primeSet (x0 T),
      c_prime (x0 T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :=
    hsum_cont _ _ fun p hp => by
      have hp_re : 0 < ((p : ℂ)).re := by simp [(primeSet_prime (x0 T) p hp).pos]
      have harg : Continuous (fun t : ℝ => -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
      exact continuous_const.mul (Continuous.cpow continuous_const harg (fun _ => Or.inl hp_re))
  have hsum : Continuous (fun t : ℝ => ∑ d ∈ Finset.range (N + 1),
      ((1 / 2 : ℂ) * ∑ p ∈ primeSet (x0 T),
        c_prime (x0 T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) ^ d / (Nat.factorial d : ℂ)) :=
    hsum_cont _ _ fun d _ => ((continuous_const.mul hP1).pow d).div_const _
  exact (hsum.norm).pow 2

/-- **Holomorphic Tilted Markov Bound:** combines `seam_c_holomorphic_indicator_le` `(4.1)` with any
tilted `L²` moment bound on `E₁^{hol}(⌊2 V⌋₊) · Q^q` without requiring linearity of `E`. -/
lemma tilted_markov_prime_block_le {T δ V u C_t lam : ℝ} {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    {Q : Finset ℕ} {q : ℕ} {coeff : ℕ → ℂ}
    (hV : 1 ≤ V) (hCt : 1 ≤ C_t) (hlam : 0 < lam) (hq : 1 ≤ q)
    (hQ : ∀ p ∈ Q, Nat.Prime p)
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hTilt : E (fun t => ‖E1_hol ⌊2 * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
        ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
      C_t * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) :
    P {t ∈ Set.Icc T (2 * T) | u - 1 ≤ S_1 T δ t ∧
        ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
        lam < ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ≤
      4 * C_t * Real.exp (1 - u) *
        Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        ((q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) / lam ^ 2) ^ q := by
  set f : ℝ → ℝ := fun t => ‖E1_hol ⌊2 * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
    ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)
  set a : ℝ := lam ^ (2 * q) / (4 * Real.exp (1 - u))
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hf_nn : ∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t := fun t _ => mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)
  have hf_cont : Continuous f := (continuous_norm_E1_hol_sq ⌊2 * V⌋₊ T δ).mul
    (continuous_norm_dirichletSum_pow Q coeff id (fun p hp => (hQ p hp).pos) (2 * q))
  have hsub : {t ∈ Set.Icc T (2 * T) | u - 1 ≤ S_1 T δ t ∧
      ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2 ∧
      lam < ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖} ⊆
      {t ∈ Set.Icc T (2 * T) | a < f t} := by
    rintro t ⟨htI, hu, hP1, hgt⟩
    refine ⟨htI, ?_⟩
    have hind := seam_c_holomorphic_indicator_le hV hu hP1
    have hpow : lam ^ (2 * q) < ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q) :=
      pow_lt_pow_left₀ hgt hlam.le (by omega)
    have hmul : lam ^ (2 * q) < (4 * Real.exp (1 - u) * ‖E1_hol ⌊2 * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) *
        ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q) := by
      have h1 := mul_lt_mul_of_pos_left hpow (lt_of_lt_of_le zero_lt_one hind)
      have h2 := mul_le_mul_of_nonneg_right hind (pow_nonneg hlam.le (2 * q))
      linarith only [h1, h2]
    dsimp only [a, f]; rw [div_lt_iff₀ (by positivity)]
    linarith only [hmul, show 4 * Real.exp (1 - u) * ‖E1_hol ⌊2 * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
      ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q) =
      ‖E1_hol ⌊2 * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
      ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q) * (4 * Real.exp (1 - u)) by ring]
  have h1 := (hP_mono hsub).trans (hMarkov f a ha_pos hf_nn hf_cont)
  have hfac_le : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := factorial_le_pow_self q
  have hsig_nn : 0 ≤ ∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ) := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have h2 : E f / a ≤ 4 * C_t * Real.exp (1 - u) *
      Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
      ((q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) / lam ^ 2) ^ q := by
    have hdiv := div_le_div_of_nonneg_right hTilt ha_pos.le
    refine hdiv.trans ?_
    dsimp only [a]; rw [div_div_eq_mul_div, div_pow, mul_pow, show (lam ^ 2) ^ q = lam ^ (2 * q) by rw [← pow_mul]]
    have hstep : C_t * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q * (4 * Real.exp (1 - u)) ≤
        4 * C_t * Real.exp (1 - u) *
        Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        ((q : ℝ) ^ q * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) := by
      have h3 := mul_le_mul_of_nonneg_left hfac_le (show 0 ≤ 4 * C_t * Real.exp (1 - u) *
        Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hsig_nn q)
      linarith only [h4]
    calc _ ≤ (4 * C_t * Real.exp (1 - u) *
            Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
            ((q : ℝ) ^ q * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q)) / lam ^ (2 * q) :=
          div_le_div_of_nonneg_right hstep (pow_nonneg hlam.le _)
      _ = _ := by ring
  exact h1.trans h2

/-! ## 2. Three Untilted Case B Remainder Bounds (`Delta_P`, `P_2_x0`, `Q_sq_gt_x0`) -/

/-- Remainder 1 (`Delta_P` on `p ≤ x₀(T)`): weight difference variance `≤ 30000 (L_3 T)²`, giving `≤ C_M e² exp(-20 V)`. -/
lemma seam_c_delta_P_prob_le {T δ C_M V W X_tilt X_max : ℝ} {J : ℕ}
    {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    (hCM : 1 ≤ C_M) (hV : 10 ≤ V) (hW_pos : 0 < W) (hδ_pos : 0 < δ)
    (hJ : 2 ≤ J) (hJ_L3 : (J : ℝ) ≤ 2 * L_3 T) (hL3_ge1 : 1 ≤ L_3 T)
    (hlogJ : 1 ≤ Real.log (J : ℝ))
    (hx0_ge2 : 2 ≤ x0 T) (hlogx0 : 10 ≤ Real.log (x0 T)) (hx0_le_x : x0 T ≤ X_tilt ^ ((J : ℝ) / W))
    (hZx0 : Z_lam (δ * Real.log (x0 T)) ≤ 32 * L_3 T)
    (hZx : Z_lam (δ * Real.log (X_tilt ^ ((J : ℝ) / W))) ≤ (J : ℝ))
    (hlen : (x0 T) ^ ⌊10 * V⌋₊ ≤ X_max)
    (hsmall : 10 * V * (30000 * (L_3 T) ^ 2) ≤ Real.exp (-2) * ((W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 8) ^ 2)
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B)
    (hP_empty : P ∅ = 0)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hMomP : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
      (∀ p ∈ S, p ≤ B) → ∀ c : ℕ → ℂ, 1 ≤ q → ((B ^ q : ℕ) : ℝ) ≤ X_max →
      E (fun t => ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2 / (p : ℝ)) ^ q) :
    P {t ∈ Set.Icc T (2 * T) | (W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 8 <
        ‖Delta_P T (X_tilt ^ ((J : ℝ) / W)) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
      C_M * Real.exp 2 * Real.exp (-20 * V) := by
  set x := X_tilt ^ ((J : ℝ) / W)
  set w := W * Real.log (J : ℝ) / (8 * (J : ℝ))
  set q : ℕ := ⌊10 * V⌋₊
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos (by linarith only [hlogJ])) (by positivity)
  have hq_ge1 : 1 ≤ q := Nat.le_floor (by norm_num; linarith only [hV])
  have hlogx_ge : Real.log (x0 T) ≤ Real.log x := Real.log_le_log (by linarith only [hx0_ge2]) hx0_le_x
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx0, hlogx_ge]
  have hm := markov_prime_block_le (T := T) (C_M := C_M) (lam := w / 8)
    (coeff := fun p => c_prime x δ p - c_prime (x0 T) δ p) (X_max := X_max)
    (by linarith only [hCM]) (by positivity) hq_ge1 (primeSet_prime (x0 T)) hP_mono hP_empty hMarkov hMomP
    (fun {B} _ hB => by
      obtain ⟨p, hp, rfl⟩ := hB
      have hp_le : (p : ℝ) ≤ x0 T :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith only [hx0_ge2]))
      calc ((p ^ q : ℕ) : ℝ) = (p : ℝ) ^ q := by push_cast; rfl
        _ ≤ (x0 T) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le q
        _ ≤ X_max := hlen)
  have hsig : ∑ p ∈ primeSet (x0 T), ‖c_prime x δ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) ≤ 30000 * (L_3 T) ^ 2 := by
    have hterm : ∀ p ∈ primeSet (x0 T),
        ‖c_prime x δ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) ≤
          (100 * L_3 T) ^ 2 / Real.log (x0 T) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp => by
      have hpr := primeSet_prime (x0 T) p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_x0 : (p : ℝ) ≤ x0 T :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith only [hx0_ge2]))
      have hp_x : (p : ℝ) ≤ x := hp_x0.trans hx0_le_x
      have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hsub := abs_b_delta_prime_sub_le hpr hp_x0 hx0_le_x hδ_pos
      have h100 : 20 + 2 * Z_lam (δ * Real.log (x0 T)) + 2 * Z_lam (δ * Real.log x) ≤ 100 * L_3 T := by
        linarith only [hZx, hZx0, hJ_L3, hL3_ge1]
      have habs : |b_delta p x δ - b_delta p (x0 T) δ| ≤ (100 * L_3 T) * (Real.log (p : ℝ) / Real.log (x0 T)) := by
        rw [mul_comm] at hsub
        exact hsub.trans (mul_le_mul_of_nonneg_right h100 (div_nonneg hlp_nn (by linarith only [hlogx0])))
      have hnorm : ‖c_prime x δ p - c_prime (x0 T) δ p‖ ≤ (100 * L_3 T) * (Real.log (p : ℝ) / Real.log (x0 T)) := by
        unfold c_prime
        rw [← Complex.ofReal_sub, ← sub_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
        have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith only [hδ_pos])
        exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans habs
      have hlp_le : Real.log (p : ℝ) / Real.log (x0 T) ≤ 1 :=
        (div_le_one (by linarith only [hlogx0])).mpr (Real.log_le_log hp_pos hp_x0)
      have hsq : ‖c_prime x δ p - c_prime (x0 T) δ p‖ ^ 2 ≤
          (100 * L_3 T) ^ 2 * (Real.log (p : ℝ) / Real.log (x0 T)) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        rw [mul_pow] at h1
        have h2 : (Real.log (p : ℝ) / Real.log (x0 T)) ^ 2 ≤ Real.log (p : ℝ) / Real.log (x0 T) := by
          nlinarith only [hlp_le, div_nonneg hlp_nn (by linarith only [hlogx0])]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
      calc ‖c_prime x δ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)
          ≤ ((100 * L_3 T) ^ 2 * (Real.log (p : ℝ) / Real.log (x0 T))) / (p : ℝ) := div_le_div_of_nonneg_right hsq hp_pos.le
        _ = (100 * L_3 T) ^ 2 / Real.log (x0 T) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
    have hlogsum := sum_log_div_prime_le hx0_ge2
    have hrat : (Real.log (x0 T) + 6) / Real.log (x0 T) ≤ 3 := by
      rw [div_le_iff₀ (by linarith only [hlogx0])]; linarith only [hlogx0]
    calc _ ≤ (100 * L_3 T) ^ 2 / Real.log (x0 T) * ∑ p ∈ primeSet (x0 T), Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (100 * L_3 T) ^ 2 / Real.log (x0 T) * (Real.log (x0 T) + 6) := mul_le_mul_of_nonneg_left hlogsum (by positivity)
      _ = (100 * L_3 T) ^ 2 * ((Real.log (x0 T) + 6) / Real.log (x0 T)) := by ring
      _ ≤ (100 * L_3 T) ^ 2 * 3 := mul_le_mul_of_nonneg_left hrat (sq_nonneg _)
      _ = 30000 * (L_3 T) ^ 2 := by ring
  have hbase : (q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime x δ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) / (w / 8) ^ 2 ≤ Real.exp (-2) := by
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
    have hq_le : (q : ℝ) ≤ 10 * V := Nat.floor_le (by linarith only [hV])
    exact (mul_le_mul hq_le hsig (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by linarith only [hV])).trans hsmall
  have hpow_le : ((q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_prime x δ p - c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) / (w / 8) ^ 2) ^ q ≤
      Real.exp 2 * Real.exp (-20 * V) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase q
    rw [← Real.exp_nat_mul] at h1
    have hq_gt : 10 * V - 1 < (q : ℝ) := by linarith only [Nat.lt_floor_add_one (10 * V)]
    exact h1.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hq_gt]))
  have hres := hm.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  unfold Delta_P; linarith only [hres, show C_M * (Real.exp 2 * Real.exp (-20 * V)) = C_M * Real.exp 2 * Real.exp (-20 * V) by ring]

/-- Remainder 2 (`P_2_x0` on `p ≤ x₀(T)`, `p²` terms): variance `≤ 225 (L_3 T)²`, giving `≤ C_M e² exp(-20 V)`. -/
lemma seam_c_P2_x0_prob_le {T δ C_M V W X_tilt X_max : ℝ} {J : ℕ}
    {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    (hCM : 1 ≤ C_M) (hV : 10 ≤ V) (hW_pos : 0 < W) (hδ_pos : 0 < δ)
    (hJ : 2 ≤ J) (hJ_L3 : (J : ℝ) ≤ 2 * L_3 T) (hL3_ge1 : 1 ≤ L_3 T)
    (hlogJ : 1 ≤ Real.log (J : ℝ))
    (hx0_ge2 : 2 ≤ x0 T) (hx0_sq : x0 T ≤ Real.sqrt (X_tilt ^ ((J : ℝ) / W)))
    (hZx : Z_lam (δ * Real.log (X_tilt ^ ((J : ℝ) / W))) ≤ (J : ℝ))
    (hlen : (x0 T) ^ (2 * ⌊10 * V⌋₊) ≤ X_max)
    (hsmall : 10 * V * (225 * (L_3 T) ^ 2) ≤ Real.exp (-2) * ((W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 8) ^ 2)
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B)
    (hP_empty : P ∅ = 0)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hMomSq : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
      (∀ p ∈ S, p ≤ B) → ∀ c : ℕ → ℂ, 1 ≤ q → ((B ^ (2 * q) : ℕ) : ℝ) ≤ X_max →
      E (fun t => ‖∑ p ∈ S, c p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) :
    P {t ∈ Set.Icc T (2 * T) | (W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 8 <
        ‖P_2_x0 T (X_tilt ^ ((J : ℝ) / W)) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
      C_M * Real.exp 2 * Real.exp (-20 * V) := by
  set x := X_tilt ^ ((J : ℝ) / W)
  set w := W * Real.log (J : ℝ) / (8 * (J : ℝ))
  set q : ℕ := ⌊10 * V⌋₊
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos (by linarith only [hlogJ])) (by positivity)
  have hq_ge1 : 1 ≤ q := Nat.le_floor (by norm_num; linarith only [hV])
  have hx_nn : 0 ≤ x := by by_contra hlt; push Not at hlt; have := Real.sqrt_eq_zero_of_nonpos hlt.le; linarith only [hx0_ge2, hx0_sq, this]
  have hm := markov_primeSq_block_le (T := T) (C_M := C_M) (lam := w / 8)
    (coeff := c_primeSq x δ) (X_max := X_max)
    (by linarith only [hCM]) (by positivity) hq_ge1 (primeSet_prime (x0 T)) hP_mono hP_empty hMarkov hMomSq
    (fun {B} _ hB => by
      obtain ⟨p, hp, rfl⟩ := hB
      have hp_le : (p : ℝ) ≤ x0 T :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith only [hx0_ge2]))
      calc ((p ^ (2 * q) : ℕ) : ℝ) = (p : ℝ) ^ (2 * q) := by push_cast; rfl
        _ ≤ (x0 T) ^ (2 * q) := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le (2 * q)
        _ ≤ X_max := hlen)
  have hsig : ∑ p ∈ primeSet (x0 T), ‖c_primeSq x δ p‖ ^ 2 / (p : ℝ) ^ 2 ≤ 225 * (L_3 T) ^ 2 := by
    have hterm : ∀ p ∈ primeSet (x0 T), ‖c_primeSq x δ p‖ ^ 2 / (p : ℝ) ^ 2 ≤ (15 * L_3 T) ^ 2 * (1 / (p : ℝ) ^ 2) := fun p hp => by
      have hpr := primeSet_prime (x0 T) p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_x0 : (p : ℝ) ≤ x0 T :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith only [hx0_ge2]))
      have hp2_x : (p : ℝ) ^ 2 ≤ x := by
        have h1 := pow_le_pow_left₀ hp_pos.le (hp_x0.trans hx0_sq) 2
        rwa [Real.sq_sqrt hx_nn] at h1
      have hnorm : ‖c_primeSq x δ p‖ ≤ 15 * L_3 T := by
        unfold c_primeSq
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sq_pos_of_pos hp_pos) _)]
        have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith only [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le]) (by linarith only [hδ_pos])
        have hb := abs_b_delta_prime_sq_le hpr hp2_x hδ_pos
        have hlogx_pos : 0 < Real.log x := Real.log_pos (by nlinarith only [hp2_x, show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.two_le])
        have hu_le : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
          rw [div_le_one hlogx_pos]
          have h1 := Real.log_le_log (sq_pos_of_pos hp_pos) hp2_x; rwa [Real.log_pow, Nat.cast_ofNat] at h1
        have hu_prod : 2 * Real.log (p : ℝ) / Real.log x * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 / 4 := by
          nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
        have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)
        exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans (by nlinarith only [hb, hu_le, hu_prod, hZ_nn, hZx, hJ_L3, hL3_ge1])
      calc ‖c_primeSq x δ p‖ ^ 2 / (p : ℝ) ^ 2 ≤ (15 * L_3 T) ^ 2 / (p : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
        _ = (15 * L_3 T) ^ 2 * (1 / (p : ℝ) ^ 2) := by ring
    have hsub : primeSet (x0 T) ⊆ Finset.Ioc 1 ⌊x0 T⌋₊ := fun p hp => by
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ioc.mpr ⟨by omega, hI.2⟩
    have hsum1 : ∑ p ∈ primeSet (x0 T), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
      calc _ ≤ ∑ n ∈ Finset.Ioc 1 ⌊x0 T⌋₊, (1 : ℝ) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 1 / (1 : ℕ) := sum_inv_sq_Ioc_le 1 ⌊x0 T⌋₊ le_rfl
        _ = 1 := by norm_num
    calc _ ≤ (15 * L_3 T) ^ 2 * ∑ p ∈ primeSet (x0 T), (1 : ℝ) / (p : ℝ) ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (15 * L_3 T) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum1 (sq_nonneg _)
      _ = 225 * (L_3 T) ^ 2 := by ring
  have hbase : (q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_primeSq x δ p‖ ^ 2 / (p : ℝ) ^ 2) / (w / 8) ^ 2 ≤ Real.exp (-2) := by
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
    exact (mul_le_mul (Nat.floor_le (by linarith only [hV])) hsig
      (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith only [hV])).trans hsmall
  have hpow_le : ((q : ℝ) * (∑ p ∈ primeSet (x0 T), ‖c_primeSq x δ p‖ ^ 2 / (p : ℝ) ^ 2) / (w / 8) ^ 2) ^ q ≤
      Real.exp 2 * Real.exp (-20 * V) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase q
    rw [← Real.exp_nat_mul] at h1
    have hq_gt : 10 * V - 1 < (q : ℝ) := by linarith only [Nat.lt_floor_add_one (10 * V)]
    exact h1.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hq_gt]))
  have hres := hm.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  unfold P_2_x0; linarith only [hres, show C_M * (Real.exp 2 * Real.exp (-20 * V)) = C_M * Real.exp 2 * Real.exp (-20 * V) by ring]

/-- Remainder 3 (`Q_sq_gt_x0` on `x₀(T) < p ≤ √x`, `p²` terms): variance `≤ 450 J² / x₀(T)`, giving `≤ C_M exp(10 J) exp(-5 W)`. -/
lemma seam_c_Qsq_gt_x0_prob_le {T δ C_M W X_tilt X_max : ℝ} {J : ℕ}
    {P : Set ℝ → ℝ} {E : (ℝ → ℝ) → ℝ}
    (hCM : 1 ≤ C_M) (hW_pos : 0 < W) (hδ_pos : 0 < δ)
    (hX_gt1 : 1 < X_tilt) (hX_le : X_tilt ≤ X_max)
    (hJ : 2 ≤ J) (hlogJ : 1 ≤ Real.log (J : ℝ)) (hWJ : 2 * (J : ℝ) ≤ W)
    (hx0_ge2 : 2 ≤ x0 T)
    (hZx : Z_lam (δ * Real.log (X_tilt ^ ((J : ℝ) / W))) ≤ (J : ℝ))
    (hsmall : (W / (2 * (J : ℝ))) * (450 * (J : ℝ) ^ 2 / x0 T) ≤
      Real.exp (-10 * (J : ℝ)) * ((W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 8) ^ 2)
    (hP_mono : ∀ {A B : Set ℝ}, A ⊆ B → P A ≤ P B)
    (hP_empty : P ∅ = 0)
    (hMarkov : ∀ (f : ℝ → ℝ) (a : ℝ), 0 < a → (∀ t ∈ Set.Icc T (2 * T), 0 ≤ f t) →
      Continuous f → P {t ∈ Set.Icc T (2 * T) | a < f t} ≤ E f / a)
    (hMomSq : ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) → ∀ {B q : ℕ}, 1 ≤ B →
      (∀ p ∈ S, p ≤ B) → ∀ c : ℕ → ℂ, 1 ≤ q → ((B ^ (2 * q) : ℕ) : ℝ) ≤ X_max →
      E (fun t => ‖∑ p ∈ S, c p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
        C_M * (Nat.factorial q : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) :
    P {t ∈ Set.Icc T (2 * T) | (W * Real.log (J : ℝ) / (8 * (J : ℝ))) / 8 <
        ‖Q_sq_gt_x0 T (X_tilt ^ ((J : ℝ) / W)) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖} ≤
      C_M * Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W) := by
  set x := X_tilt ^ ((J : ℝ) / W)
  set w := W * Real.log (J : ℝ) / (8 * (J : ℝ))
  set q : ℕ := ⌊W / (2 * (J : ℝ))⌋₊
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hX_pos : 0 < X_tilt := lt_trans zero_lt_one hX_gt1
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hX_pos _
  have hw_pos : 0 < w := div_pos (mul_pos hW_pos (by linarith only [hlogJ])) (by positivity)
  have hq_ge1 : 1 ≤ q := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith only [hWJ])
  have hm := markov_primeSq_block_le (T := T) (C_M := C_M) (lam := w / 8)
    (coeff := c_primeSq x δ) (X_max := X_max)
    (by linarith only [hCM]) (by positivity) hq_ge1 (primeIoc_prime (x0 T) (Real.sqrt x)) hP_mono hP_empty hMarkov hMomSq
    (fun {B} _ hB => by
      obtain ⟨p, hp, rfl⟩ := hB
      have hp_le : (p : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg x))
      have hp2_le : (p : ℝ) ^ 2 ≤ x := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2; rwa [Real.sq_sqrt hx_pos.le] at h1
      have hq_le : (q : ℝ) ≤ W / (2 * (J : ℝ)) := Nat.floor_le (by positivity)
      calc ((p ^ (2 * q) : ℕ) : ℝ) = ((p : ℝ) ^ 2) ^ q := by push_cast; rw [pow_mul]
        _ ≤ x ^ q := pow_le_pow_left₀ (sq_nonneg _) hp2_le q
        _ = X_tilt ^ (((J : ℝ) * (q : ℝ)) / W) := by
            dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; congr 1; ring
        _ ≤ X_tilt ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by
            rw [div_le_one hW_pos]
            have h1 := mul_le_mul_of_nonneg_left hq_le hJ_pos.le
            have h2 : (J : ℝ) * (W / (2 * (J : ℝ))) = W / 2 := by field_simp [hJ_pos.ne']
            linarith only [h1, h2, hW_pos])
        _ = X_tilt := Real.rpow_one X_tilt
        _ ≤ X_max := hX_le)
  have hsig : ∑ p ∈ primeIoc (x0 T) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / (p : ℝ) ^ 2 ≤ 450 * (J : ℝ) ^ 2 / x0 T := by
    have hterm : ∀ p ∈ primeIoc (x0 T) (Real.sqrt x),
        ‖c_primeSq x δ p‖ ^ 2 / (p : ℝ) ^ 2 ≤ (15 * (J : ℝ)) ^ 2 * (1 / (p : ℝ) ^ 2) := fun p hp => by
      have hpr := primeIoc_prime (x0 T) (Real.sqrt x) p hp
      have hp_le : (p : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg x))
      have hp2_x : (p : ℝ) ^ 2 ≤ x := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2; rwa [Real.sq_sqrt hx_pos.le] at h1
      have hnorm : ‖c_primeSq x δ p‖ ≤ 15 * (J : ℝ) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        unfold c_primeSq
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sq_pos_of_pos hp_pos) _)]
        have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith only [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le]) (by linarith only [hδ_pos])
        have hb := abs_b_delta_prime_sq_le hpr hp2_x hδ_pos
        have hlogx_pos : 0 < Real.log x := Real.log_pos (by nlinarith only [hp2_x, show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.two_le])
        have hu_le : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
          rw [div_le_one hlogx_pos]
          have h1 := Real.log_le_log (sq_pos_of_pos hp_pos) hp2_x; rwa [Real.log_pow, Nat.cast_ofNat] at h1
        have hu_prod : 2 * Real.log (p : ℝ) / Real.log x * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 / 4 := by
          nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log x - 1 / 2)]
        have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)
        have hJ2 : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
        exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans (by nlinarith only [hb, hu_le, hu_prod, hZ_nn, hZx, hJ2])
      calc ‖c_primeSq x δ p‖ ^ 2 / (p : ℝ) ^ 2 ≤ (15 * (J : ℝ)) ^ 2 / (p : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
        _ = (15 * (J : ℝ)) ^ 2 * (1 / (p : ℝ) ^ 2) := by ring
    have hfl_ge1 : 1 ≤ ⌊x0 T⌋₊ := Nat.le_floor (by norm_num; linarith only [hx0_ge2])
    have hfl_half : x0 T / 2 ≤ (⌊x0 T⌋₊ : ℝ) := by linarith only [hx0_ge2, Nat.lt_floor_add_one (x0 T)]
    have hsum_inv : ∑ p ∈ primeIoc (x0 T) (Real.sqrt x), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / x0 T := by
      have hsub : primeIoc (x0 T) (Real.sqrt x) ⊆ Finset.Ioc ⌊x0 T⌋₊ ⌊Real.sqrt x⌋₊ := Finset.filter_subset _ _
      calc _ ≤ ∑ n ∈ Finset.Ioc ⌊x0 T⌋₊ ⌊Real.sqrt x⌋₊, (1 : ℝ) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 1 / (⌊x0 T⌋₊ : ℝ) := sum_inv_sq_Ioc_le ⌊x0 T⌋₊ ⌊Real.sqrt x⌋₊ hfl_ge1
        _ ≤ 1 / (x0 T / 2) := div_le_div_of_nonneg_left zero_le_one (by linarith only [hx0_ge2]) hfl_half
        _ = 2 / x0 T := by ring
    calc _ ≤ (15 * (J : ℝ)) ^ 2 * ∑ p ∈ primeIoc (x0 T) (Real.sqrt x), (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (15 * (J : ℝ)) ^ 2 * (2 / x0 T) := mul_le_mul_of_nonneg_left hsum_inv (sq_nonneg _)
      _ = 450 * (J : ℝ) ^ 2 / x0 T := by ring
  have hbase : (q : ℝ) * (∑ p ∈ primeIoc (x0 T) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / (p : ℝ) ^ 2) / (w / 8) ^ 2 ≤
      Real.exp (-10 * (J : ℝ)) := by
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
    exact (mul_le_mul (Nat.floor_le (by positivity)) hsig
      (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)).trans hsmall
  have hpow_le : ((q : ℝ) * (∑ p ∈ primeIoc (x0 T) (Real.sqrt x), ‖c_primeSq x δ p‖ ^ 2 / (p : ℝ) ^ 2) / (w / 8) ^ 2) ^ q ≤
      Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase q
    rw [← Real.exp_nat_mul] at h1
    have hq_gt : W / (2 * (J : ℝ)) - 1 < (q : ℝ) := by linarith only [Nat.lt_floor_add_one (W / (2 * (J : ℝ)))]
    have hexp : (q : ℝ) * (-10 * (J : ℝ)) ≤ 10 * (J : ℝ) + (-5 * W) := by
      have h2 := mul_le_mul_of_nonneg_left hq_gt.le (show 0 ≤ 10 * (J : ℝ) by positivity)
      have h3 : 10 * (J : ℝ) * (W / (2 * (J : ℝ)) - 1) = 5 * W - 10 * (J : ℝ) := by field_simp [hJ_pos.ne']; ring
      linarith only [h2, h3]
    exact h1.trans (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hexp)
  have hres := hm.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  unfold Q_sq_gt_x0
  linarith only [hres, show C_M * (Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W)) = C_M * Real.exp (10 * (J : ℝ)) * Real.exp (-5 * W) by ring]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `continuous_norm_E1_hol_sq` at `N = 2, T = 10, δ = 1/4`. -/
example : Continuous (fun t : ℝ => ‖E1_hol 2 10 (1 / 4) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2) :=
  continuous_norm_E1_hol_sq 2 10 (1 / 4)

end MicroWindow.SeamC
