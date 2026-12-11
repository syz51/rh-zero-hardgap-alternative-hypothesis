/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Data.Nat.ModEq
import ZeroHardGapAH.ParityLipschitz.MirskySieveCore

set_option autoImplicit false

/-!
# Elementary Mirsky (1949) Squarefree 2-Point Sieve (`companion` Thm. 2(1), Part II-A)

Pure-Mathlib, 100% `Tao15`-free and `TT25`-free finite-`X` quantitative proof of Mirsky's (1949)
squarefree 2-point correlation:
1. `card_Icc_modEq_error` & `crt_sq_pair_count_error`: exact CRT residue-class counting for
   `d₁^2 ∣ n ∧ d₂^2 ∣ n + h` when `Squarefree h` (zero solutions if `¬ Nat.Coprime d₁ d₂`,
   error `≤ 1` against `X / (d₁^2 d₂^2)` when coprime).
2. `mirsky_truncA_pair_sum_error`: `|∑_{n=1}^X A_Z(n) A_Z(n+h) - X · mirskyDoubleSum Z| ≤ Z^2`.
3. `mirsky_sqf_pair_finite_error`: for every `Squarefree h`, `X`, and `Z ≥ 1`,
   `|∑_{n=1}^X μ(n)^2 μ(n+h)^2 - X · mirskyDoubleSum Z|
     ≤ Z^2 + (2X + h)/Z + 4 √(X(X+h)) (2 + log Z) / Z`
   (giving the exact Mirsky `O(X^{-1/3} log X)` density error at `Z = ⌊X^{1/3}⌋`).
4. `sqf_single_finite_error`: single-point squarefree sieve
   `|∑_{n=1}^X μ(n)^2 - X ∑_{d=1}^Z μ(d)/d^2| ≤ Z + X/Z`.
-/

namespace ZeroHardGapAH.ParityLipschitz

open scoped BigOperators
open Finset

/-! ## Section 1: CRT Counting for Squarefree Shifts -/

/-- Number of `n ∈ {1, ..., X}` in a fixed residue class `r (mod Q)` obeys `|count - X/Q| ≤ 1`. -/
lemma card_Icc_modEq_error (X : ℕ) {Q : ℕ} (hQ : 0 < Q) (r : ℕ) :
    |(((Finset.Icc 1 X).filter (fun n => n ≡ r [MOD Q])).card : ℝ) - (X : ℝ) / (Q : ℝ)| ≤ 1 := by
  let r₀ := r % Q
  have hr₀_lt : r₀ < Q := Nat.mod_lt r hQ
  have hfilt_eq : (Finset.Icc 1 X).filter (fun n => n ≡ r [MOD Q]) =
      (Finset.Icc 1 X).filter (fun n => n % Q = r₀) := rfl
  rw [hfilt_eq]
  have hcount_bounds : X / Q ≤ ((Finset.Icc 1 X).filter (fun n => n % Q = r₀)).card ∧
      ((Finset.Icc 1 X).filter (fun n => n % Q = r₀)).card ≤ X / Q + 1 := by
    by_cases hr0 : r₀ = 0
    · rw [hr0]
      have hdvd : (Finset.Icc 1 X).filter (fun n => n % Q = 0) =
          (Finset.Icc 1 X).filter (fun n => Q ∣ n) := by
        ext n; simp [Nat.dvd_iff_mod_eq_zero]
      rw [hdvd, card_Icc_dvd X hQ]
      omega
    · have hr0_pos : 0 < r₀ := Nat.pos_of_ne_zero hr0
      have hcard_eq : ((Finset.Icc 1 X).filter (fun n => n % Q = r₀)).card =
          ((Finset.range (X / Q + 1)).filter (fun k => k * Q + r₀ ≤ X)).card := by
        refine Finset.card_bij (fun n _ => n / Q) ?_ ?_ ?_
        · intro n hn
          simp only [mem_filter, mem_Icc, mem_range] at hn ⊢
          have hdiv_le : n / Q ≤ X / Q := Nat.div_le_div_right hn.1.2
          have hmod_eq : n / Q * Q + r₀ = n := by
            rw [← hn.2, mul_comm, Nat.div_add_mod]
          exact ⟨by omega, by omega⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [mem_filter] at hn₁ hn₂
          have h1 := Nat.div_add_mod n₁ Q
          have h2 := Nat.div_add_mod n₂ Q
          rw [hn₁.2] at h1; rw [hn₂.2] at h2
          rw [← h1, ← h2, heq]
        · intro k hk
          simp only [mem_filter, mem_range] at hk
          refine ⟨k * Q + r₀, ?_, ?_⟩
          · simp only [mem_filter, mem_Icc]
            refine ⟨⟨by omega, hk.2⟩, ?_⟩
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₀_lt]
          · rw [mul_comm k Q, Nat.mul_add_div hQ, Nat.div_eq_of_lt hr₀_lt, add_zero]
      rw [hcard_eq]
      constructor
      · have hsub : Finset.range (X / Q) ⊆ (Finset.range (X / Q + 1)).filter (fun k => k * Q + r₀ ≤ X) := by
          intro k hk
          simp only [mem_range, mem_filter] at hk ⊢
          have hmod := Nat.div_add_mod X Q
          have hmul : (k + 1) * Q ≤ (X / Q) * Q := Nat.mul_le_mul_right Q (by omega)
          refine ⟨by omega, ?_⟩
          have h1 : k * Q + r₀ < (k + 1) * Q := by nlinarith
          have h2 : (X / Q) * Q ≤ X := by rw [mul_comm]; omega
          omega
        have := Finset.card_le_card hsub
        simpa using this
      · have := Finset.card_le_card (Finset.filter_subset (fun k => k * Q + r₀ ≤ X) (Finset.range (X / Q + 1)))
        simpa using this
  have hdiv_lo : ((X / Q : ℕ) : ℝ) ≤ (X : ℝ) / (Q : ℝ) := Nat.cast_div_le
  have hdiv_hi : (X : ℝ) / (Q : ℝ) < ((X / Q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have hnat : X < (X / Q + 1) * Q := by
      have h1 := Nat.div_add_mod X Q
      have h2 := Nat.mod_lt X hQ
      nlinarith
    have hR : (X : ℝ) < (((X / Q + 1) * Q : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    linarith
  have hc_lo : ((X / Q : ℕ) : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => n % Q = r₀)).card : ℝ) := by
    exact_mod_cast hcount_bounds.1
  have hc_hi : (((Finset.Icc 1 X).filter (fun n => n % Q = r₀)).card : ℝ) ≤ ((X / Q : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcount_bounds.2
  rw [abs_le]
  constructor <;> linarith

/-- **CRT Counting for Squarefree Shifts (`Mirsky` 1949):**
For `Squarefree h` and `d₁, d₂ ≥ 1`:
1. If `¬ Nat.Coprime d₁ d₂`, then NO `n` satisfies `d₁^2 ∣ n ∧ d₂^2 ∣ n + h`;
2. If `Nat.Coprime d₁ d₂`, the count of `n ∈ {1, ..., X}` with `d₁^2 ∣ n ∧ d₂^2 ∣ n + h` differs
   from `X / (d₁^2 d₂^2)` by at most `1`. -/
theorem crt_sq_pair_count_error {h : ℕ} (hh : Squarefree h) {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (X : ℕ) :
    (¬ Nat.Coprime d₁ d₂ →
      ((Finset.Icc 1 X).filter (fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h)).card = 0)
    ∧ (Nat.Coprime d₁ d₂ →
      |(((Finset.Icc 1 X).filter (fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h)).card : ℝ) -
        (X : ℝ) / (((d₁ : ℝ) ^ 2) * ((d₂ : ℝ) ^ 2))| ≤ 1) := by
  constructor
  · intro hncop
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n _ ⟨h1, h2⟩
    let g := Nat.gcd d₁ d₂
    have hg1 : g ^ 2 ∣ n := dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d₁ d₂) 2) h1
    have hg2 : g ^ 2 ∣ n + h := dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right d₁ d₂) 2) h2
    have hgh : g ^ 2 ∣ h := (Nat.dvd_add_right hg1).mp hg2
    have hgu : IsUnit g := hh g (by simpa [sq] using hgh)
    exact hncop (Nat.isUnit_iff.mp hgu)
  · intro hcop
    have hcop_sq : Nat.Coprime (d₁ ^ 2) (d₂ ^ 2) := (hcop.pow_left 2).pow_right 2
    let b : ℕ := (d₂ ^ 2 - h % (d₂ ^ 2)) % (d₂ ^ 2)
    obtain ⟨r, hr1, hr2⟩ := Nat.chineseRemainder hcop_sq 0 b
    have hQ_pos : 0 < d₁ ^ 2 * d₂ ^ 2 := mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) 2)
    have hb_add : b + h ≡ 0 [MOD d₂ ^ 2] := by
      rw [Nat.modEq_zero_iff_dvd]
      have hrem_le : h % (d₂ ^ 2) ≤ d₂ ^ 2 := le_of_lt (Nat.mod_lt h (pow_pos (by omega) 2))
      have hdiv : d₂ ^ 2 ∣ (d₂ ^ 2 - h % (d₂ ^ 2)) + h := by
        have hsplit := Nat.div_add_mod h (d₂ ^ 2)
        refine ⟨1 + h / d₂ ^ 2, ?_⟩
        rw [mul_add, mul_one]
        omega
      have hbm : b ≡ d₂ ^ 2 - h % (d₂ ^ 2) [MOD d₂ ^ 2] := Nat.mod_modEq _ _
      exact Nat.modEq_zero_iff_dvd.mp ((hbm.add_right h).trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
    have hfilt : (Finset.Icc 1 X).filter (fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h) =
        (Finset.Icc 1 X).filter (fun n => n ≡ r [MOD d₁ ^ 2 * d₂ ^ 2]) := by
      ext n
      simp only [mem_filter]
      refine and_congr_right fun _ => ?_
      rw [(Nat.modEq_and_modEq_iff_modEq_mul hcop_sq).symm]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(Nat.modEq_zero_iff_dvd.mpr h1).trans hr1.symm, ?_⟩
        have hadd : n + h ≡ 0 [MOD d₂ ^ 2] := Nat.modEq_zero_iff_dvd.mpr h2
        exact (Nat.ModEq.add_right_cancel' h (hadd.trans hb_add.symm)).trans hr2.symm
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.modEq_zero_iff_dvd.mp (h1.trans hr1),
               Nat.modEq_zero_iff_dvd.mp (((h2.trans hr2).add_right h).trans hb_add)⟩
    rw [hfilt]
    have herr := card_Icc_modEq_error X hQ_pos r
    simpa [Nat.cast_mul, Nat.cast_pow] using herr

/-! ## Section 2: Main Finite-`X` 2-Point and Single-Point Squarefree Sieves -/

/-- Truncated Mirsky double sum `∑_{1 ≤ d₁, d₂ ≤ Z, gcd(d₁,d₂)=1} μ(d₁) μ(d₂) / (d₁^2 d₂^2)`. -/
noncomputable def mirskyDoubleSum (Z : ℕ) : ℝ :=
  ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
    if Nat.Coprime d₁ d₂ then ((mu d₁ * mu d₂ : ℤ) : ℝ) / (((d₁ : ℝ) ^ 2) * ((d₂ : ℝ) ^ 2))
    else 0

/-- Squarefree 2-point correlation sum `∑_{n=1}^X μ(n)^2 μ(n+h)^2`. -/
def sqfPairSum (X h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, sqfInd n * sqfInd (n + h)

/-- Truncated main term `∑_{n=1}^X A_Z(n) A_Z(n+h)` differs from `X * mirskyDoubleSum Z` by `≤ Z^2`. -/
theorem mirsky_truncA_pair_sum_error {h : ℕ} (hh : Squarefree h) (X Z : ℕ) :
    |(∑ n ∈ Finset.Icc 1 X, ((mirskyTruncA Z n : ℝ) * (mirskyTruncA Z (n + h) : ℝ))) -
      (X : ℝ) * mirskyDoubleSum Z| ≤ (Z : ℝ) ^ 2 := by
  have hswap : ∑ n ∈ Finset.Icc 1 X, ((mirskyTruncA Z n : ℝ) * (mirskyTruncA Z (n + h) : ℝ)) =
      ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
        ((mu d₁ * mu d₂ : ℤ) : ℝ) *
          (((Finset.Icc 1 X).filter (fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h)).card : ℝ) := by
    have hinner : ∀ n ∈ Finset.Icc 1 X,
        (mirskyTruncA Z n : ℝ) * (mirskyTruncA Z (n + h) : ℝ) =
        ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z,
          if d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h then ((mu d₁ * mu d₂ : ℤ) : ℝ) else 0 := by
      intro n _
      unfold mirskyTruncA
      push_cast
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : d₁ ^ 2 ∣ n <;> by_cases h2 : d₂ ^ 2 ∣ n + h <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  rw [hswap]
  unfold mirskyDoubleSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ d₁ ∈ Finset.Icc 1 Z, ((∑ d₂ ∈ Finset.Icc 1 Z, ((mu d₁ * mu d₂ : ℤ) : ℝ) *
          (((Finset.Icc 1 X).filter (fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h)).card : ℝ)) -
        (X : ℝ) * ∑ d₂ ∈ Finset.Icc 1 Z,
          if Nat.Coprime d₁ d₂ then ((mu d₁ * mu d₂ : ℤ) : ℝ) / (((d₁ : ℝ) ^ 2) * ((d₂ : ℝ) ^ 2))
          else 0)|
        ≤ ∑ d₁ ∈ Finset.Icc 1 Z, ∑ d₂ ∈ Finset.Icc 1 Z, (1 : ℝ) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d₁ hd₁ => ?_)
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d₂ hd₂ => ?_)
          simp only [mem_Icc] at hd₁ hd₂
          have hcrt := crt_sq_pair_count_error hh hd₁.1 hd₂.1 X
          by_cases hcop : Nat.Coprime d₁ d₂
          · rw [ite_eq_left hcop]
            have heq : ((mu d₁ * mu d₂ : ℤ) : ℝ) *
                  (((Finset.Icc 1 X).filter (fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h)).card : ℝ) -
                (X : ℝ) * (((mu d₁ * mu d₂ : ℤ) : ℝ) / (((d₁ : ℝ) ^ 2) * ((d₂ : ℝ) ^ 2))) =
                ((mu d₁ * mu d₂ : ℤ) : ℝ) *
                  ((((Finset.Icc 1 X).filter (fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h)).card : ℝ) -
                    (X : ℝ) / (((d₁ : ℝ) ^ 2) * ((d₂ : ℝ) ^ 2))) := by ring
            rw [heq, abs_mul]
            have hmu_prod : |((mu d₁ * mu d₂ : ℤ) : ℝ)| ≤ 1 := by
              push_cast; rw [abs_mul]
              have h1 := abs_mu_le_one d₁
              have h2 := abs_mu_le_one d₂
              nlinarith [abs_nonneg (mu d₁ : ℝ), abs_nonneg (mu d₂ : ℝ)]
            nlinarith [hcrt.2 hcop, abs_nonneg ((((Finset.Icc 1 X).filter
              (fun n => d₁ ^ 2 ∣ n ∧ d₂ ^ 2 ∣ n + h)).card : ℝ) -
                (X : ℝ) / (((d₁ : ℝ) ^ 2) * ((d₂ : ℝ) ^ 2)))]
          · rw [ite_eq_right hcop, hcrt.1 hcop]; simp
    _ = (Z : ℝ) ^ 2 := by simp [Nat.card_Icc]; ring

/-- **Main Finite-`X` Mirsky (1949) 2-Point Sieve Theorem (`companion` Thm. 2(1)):**
For every squarefree shift `h ≥ 1`, every `X ≥ 1`, and every cutoff `Z ≥ 1`:
`|∑_{n=1}^X μ(n)^2 μ(n+h)^2 - X · mirskyDoubleSum Z| ≤ Z^2 + (2X + h)/Z + 4 √(X(X+h)) (2 + log Z) / Z`.
Setting `Z = ⌊X^{1/3}⌋` yields the exact Mirsky `O(X^{2/3} log X)` error (`O(X^{-1/3} log X)` density). -/
theorem mirsky_sqf_pair_finite_error {h : ℕ} (hh : Squarefree h) {X Z : ℕ}
    (hZ : 1 ≤ Z) :
    |sqfPairSum X h - (X : ℝ) * mirskyDoubleSum Z| ≤
      (Z : ℝ) ^ 2 + (2 * (X : ℝ) + (h : ℝ)) / (Z : ℝ) +
        4 * Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) * (2 + Real.log (Z : ℝ)) / (Z : ℝ) := by
  have hdecomp : sqfPairSum X h -
      ∑ n ∈ Finset.Icc 1 X, ((mirskyTruncA Z n : ℝ) * (mirskyTruncA Z (n + h) : ℝ)) =
      (∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) * sqfInd (n + h)) +
      (∑ n ∈ Finset.Icc 1 X, sqfInd n * (mirskyTailR Z (n + h) : ℝ)) -
      (∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) * (mirskyTailR Z (n + h) : ℝ)) := by
    unfold sqfPairSum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [mem_Icc] at hn
    have h1 : sqfInd n = (mirskyTruncA Z n : ℝ) + (mirskyTailR Z n : ℝ) := by
      unfold sqfInd; exact_mod_cast muSq_eq_truncA_add_tailR hn.1 Z
    have h2 : sqfInd (n + h) = (mirskyTruncA Z (n + h) : ℝ) + (mirskyTailR Z (n + h) : ℝ) := by
      unfold sqfInd; exact_mod_cast muSq_eq_truncA_add_tailR (by omega) Z
    rw [h1, h2]; ring
  have hR1 : |∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) * sqfInd (n + h)| ≤ (X : ℝ) / (Z : ℝ) := by
    calc |∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) * sqfInd (n + h)|
        ≤ ∑ n ∈ Finset.Icc 1 X, |(mirskyTailR Z n : ℝ) * sqfInd (n + h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (tauSqGt Z n : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul, abs_of_nonneg (sqfInd_nonneg _)]
          have h1 := abs_mirskyTailR_le_tauSqGt Z n
          have h2 := sqfInd_le_one (n + h)
          nlinarith [sqfInd_nonneg (n + h), abs_nonneg (mirskyTailR Z n : ℝ)]
      _ ≤ (X : ℝ) / (Z : ℝ) := sum_tauSqGt_le hZ X
  have hR2 : |∑ n ∈ Finset.Icc 1 X, sqfInd n * (mirskyTailR Z (n + h) : ℝ)| ≤
      ((X : ℝ) + (h : ℝ)) / (Z : ℝ) := by
    have hshift : ∑ n ∈ Finset.Icc 1 X, (tauSqGt Z (n + h) : ℝ) ≤
        ∑ m ∈ Finset.Icc 1 (X + h), (tauSqGt Z m : ℝ) := by
      have himg : (Finset.Icc 1 X).image (fun n => n + h) ⊆ Finset.Icc 1 (X + h) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        simp only [mem_Icc] at hn ⊢; omega
      have hinj : Set.InjOn (fun n => n + h) ↑(Finset.Icc 1 X) :=
        fun _ _ _ _ heq => Nat.add_right_cancel heq
      rw [← Finset.sum_image (f := fun m => (tauSqGt Z m : ℝ)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Nat.cast_nonneg _)
    calc |∑ n ∈ Finset.Icc 1 X, sqfInd n * (mirskyTailR Z (n + h) : ℝ)|
        ≤ ∑ n ∈ Finset.Icc 1 X, |sqfInd n * (mirskyTailR Z (n + h) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (tauSqGt Z (n + h) : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul, abs_of_nonneg (sqfInd_nonneg _)]
          have h1 := abs_mirskyTailR_le_tauSqGt Z (n + h)
          have h2 := sqfInd_le_one n
          nlinarith [sqfInd_nonneg n, abs_nonneg (mirskyTailR Z (n + h) : ℝ)]
      _ ≤ ∑ m ∈ Finset.Icc 1 (X + h), (tauSqGt Z m : ℝ) := hshift
      _ ≤ ((X + h : ℕ) : ℝ) / (Z : ℝ) := sum_tauSqGt_le hZ (X + h)
      _ = ((X : ℝ) + (h : ℝ)) / (Z : ℝ) := by push_cast; ring
  have hR3 : |∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) * (mirskyTailR Z (n + h) : ℝ)| ≤
      4 * Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) * (2 + Real.log (Z : ℝ)) / (Z : ℝ) := by
    have hcs : (∑ n ∈ Finset.Icc 1 X, (tauSqGt Z n : ℝ) * (tauSqGt Z (n + h) : ℝ)) ^ 2 ≤
        (∑ n ∈ Finset.Icc 1 X, (tauSqGt Z n : ℝ) ^ 2) *
        (∑ n ∈ Finset.Icc 1 X, (tauSqGt Z (n + h) : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 X) _ _
    have hshift2 : ∑ n ∈ Finset.Icc 1 X, (tauSqGt Z (n + h) : ℝ) ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 (X + h), (tauSqGt Z m : ℝ) ^ 2 := by
      have himg : (Finset.Icc 1 X).image (fun n => n + h) ⊆ Finset.Icc 1 (X + h) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        simp only [mem_Icc] at hn ⊢; omega
      have hinj : Set.InjOn (fun n => n + h) ↑(Finset.Icc 1 X) :=
        fun _ _ _ _ heq => Nat.add_right_cancel heq
      rw [← Finset.sum_image (f := fun m => (tauSqGt Z m : ℝ) ^ 2) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)
    have hlog_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast hZ)
    have hB1 := sum_tauSqGt_sq_le hZ X
    have hB2 : ∑ n ∈ Finset.Icc 1 X, (tauSqGt Z (n + h) : ℝ) ^ 2 ≤
        4 * ((X : ℝ) + (h : ℝ)) * (2 + Real.log (Z : ℝ)) / (Z : ℝ) := by
      have h := sum_tauSqGt_sq_le hZ (X + h)
      push_cast at h
      exact le_trans hshift2 h
    have hprod_le : (∑ n ∈ Finset.Icc 1 X, (tauSqGt Z n : ℝ) ^ 2) *
          (∑ n ∈ Finset.Icc 1 X, (tauSqGt Z (n + h) : ℝ) ^ 2) ≤
        (4 * Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) * (2 + Real.log (Z : ℝ)) / (Z : ℝ)) ^ 2 := by
      have hrhs_sq :
          (4 * Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) * (2 + Real.log (Z : ℝ)) / (Z : ℝ)) ^ 2 =
          (4 * (X : ℝ) * (2 + Real.log (Z : ℝ)) / (Z : ℝ)) *
          (4 * ((X : ℝ) + (h : ℝ)) * (2 + Real.log (Z : ℝ)) / (Z : ℝ)) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hrhs_sq]
      exact mul_le_mul hB1 hB2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hsum_le : ∑ n ∈ Finset.Icc 1 X, (tauSqGt Z n : ℝ) * (tauSqGt Z (n + h) : ℝ) ≤
        4 * Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) * (2 + Real.log (Z : ℝ)) / (Z : ℝ) := by
      have hsq_le := le_trans hcs hprod_le
      have hnn1 : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (tauSqGt Z n : ℝ) * (tauSqGt Z (n + h) : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hnn2 : 0 ≤ 4 * Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) * (2 + Real.log (Z : ℝ)) / (Z : ℝ) := by
        positivity
      nlinarith
    calc |∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) * (mirskyTailR Z (n + h) : ℝ)|
        ≤ ∑ n ∈ Finset.Icc 1 X, |(mirskyTailR Z n : ℝ) * (mirskyTailR Z (n + h) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (tauSqGt Z n : ℝ) * (tauSqGt Z (n + h) : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul]
          exact mul_le_mul (abs_mirskyTailR_le_tauSqGt Z n) (abs_mirskyTailR_le_tauSqGt Z (n + h))
            (abs_nonneg _) (Nat.cast_nonneg _)
      _ ≤ 4 * Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) * (2 + Real.log (Z : ℝ)) / (Z : ℝ) := hsum_le
  have hmain := mirsky_truncA_pair_sum_error hh X Z
  have htri : |sqfPairSum X h - (X : ℝ) * mirskyDoubleSum Z| ≤
      |sqfPairSum X h - ∑ n ∈ Finset.Icc 1 X, ((mirskyTruncA Z n : ℝ) * (mirskyTruncA Z (n + h) : ℝ))| +
      |(∑ n ∈ Finset.Icc 1 X, ((mirskyTruncA Z n : ℝ) * (mirskyTruncA Z (n + h) : ℝ))) -
        (X : ℝ) * mirskyDoubleSum Z| := by
    have := abs_add_le
      (sqfPairSum X h - ∑ n ∈ Finset.Icc 1 X, ((mirskyTruncA Z n : ℝ) * (mirskyTruncA Z (n + h) : ℝ)))
      ((∑ n ∈ Finset.Icc 1 X, ((mirskyTruncA Z n : ℝ) * (mirskyTruncA Z (n + h) : ℝ))) -
        (X : ℝ) * mirskyDoubleSum Z)
    simpa [sub_add_sub_cancel] using this
  have htri_rem : |sqfPairSum X h -
        ∑ n ∈ Finset.Icc 1 X, ((mirskyTruncA Z n : ℝ) * (mirskyTruncA Z (n + h) : ℝ))| ≤
      |∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) * sqfInd (n + h)| +
      |∑ n ∈ Finset.Icc 1 X, sqfInd n * (mirskyTailR Z (n + h) : ℝ)| +
      |∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) * (mirskyTailR Z (n + h) : ℝ)| := by
    rw [hdecomp]
    have h1 := abs_sub
      ((∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) * sqfInd (n + h)) +
       (∑ n ∈ Finset.Icc 1 X, sqfInd n * (mirskyTailR Z (n + h) : ℝ)))
      (∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) * (mirskyTailR Z (n + h) : ℝ))
    have h2 := abs_add_le
      (∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) * sqfInd (n + h))
      (∑ n ∈ Finset.Icc 1 X, sqfInd n * (mirskyTailR Z (n + h) : ℝ))
    linarith
  have hsum_frac : (X : ℝ) / (Z : ℝ) + ((X : ℝ) + (h : ℝ)) / (Z : ℝ) =
      (2 * (X : ℝ) + (h : ℝ)) / (Z : ℝ) := by ring
  linarith

/-- **Single-Point Squarefree Sieve (`∑_{n=1}^X μ(n)^2 = X ∑_{d=1}^Z μ(d)/d^2 + O(Z + X/Z)`):**
Setting `Z = ⌊√X⌋` gives the classic `6/π^2 X + O(√X)` squarefree density. -/
theorem sqf_single_finite_error (X : ℕ) {Z : ℕ} (hZ : 1 ≤ Z) :
    |(∑ n ∈ Finset.Icc 1 X, sqfInd n) -
      (X : ℝ) * (∑ d ∈ Finset.Icc 1 Z, (mu d : ℝ) / ((d : ℝ) ^ 2))| ≤
      (Z : ℝ) + (X : ℝ) / (Z : ℝ) := by
  have hdecomp : (∑ n ∈ Finset.Icc 1 X, sqfInd n) -
      (∑ n ∈ Finset.Icc 1 X, (mirskyTruncA Z n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [mem_Icc] at hn
    have h1 : sqfInd n = (mirskyTruncA Z n : ℝ) + (mirskyTailR Z n : ℝ) := by
      unfold sqfInd; exact_mod_cast muSq_eq_truncA_add_tailR hn.1 Z
    linarith
  have htail : |∑ n ∈ Finset.Icc 1 X, (mirskyTailR Z n : ℝ)| ≤ (X : ℝ) / (Z : ℝ) :=
    le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum fun n _ => abs_mirskyTailR_le_tauSqGt Z n)
        (sum_tauSqGt_le hZ X))
  have hmain : |(∑ n ∈ Finset.Icc 1 X, (mirskyTruncA Z n : ℝ)) -
      (X : ℝ) * (∑ d ∈ Finset.Icc 1 Z, (mu d : ℝ) / ((d : ℝ) ^ 2))| ≤ (Z : ℝ) := by
    have hswap : ∑ n ∈ Finset.Icc 1 X, (mirskyTruncA Z n : ℝ) =
        ∑ d ∈ Finset.Icc 1 Z, (mu d : ℝ) * (((Finset.Icc 1 X).filter (fun n => d ^ 2 ∣ n)).card : ℝ) := by
      have hinner : ∀ n ∈ Finset.Icc 1 X,
          (mirskyTruncA Z n : ℝ) = ∑ d ∈ Finset.Icc 1 Z, if d ^ 2 ∣ n then (mu d : ℝ) else 0 := by
        intro n _; unfold mirskyTruncA; push_cast; rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    rw [hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 Z, ((mu d : ℝ) *
            (((Finset.Icc 1 X).filter (fun n => d ^ 2 ∣ n)).card : ℝ) -
            (X : ℝ) * ((mu d : ℝ) / ((d : ℝ) ^ 2)))|
        ≤ ∑ d ∈ Finset.Icc 1 Z, (1 : ℝ) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d hd => ?_)
          simp only [mem_Icc] at hd
          have hd2_pos : 0 < d ^ 2 := pow_pos (by omega) 2
          rw [card_Icc_dvd X hd2_pos]
          have heq : (mu d : ℝ) * ((X / d ^ 2 : ℕ) : ℝ) - (X : ℝ) * ((mu d : ℝ) / ((d : ℝ) ^ 2)) =
              (mu d : ℝ) * (((X / d ^ 2 : ℕ) : ℝ) - (X : ℝ) / ((d : ℝ) ^ 2)) := by ring
          rw [heq, abs_mul]
          have hdiv_err : |((X / d ^ 2 : ℕ) : ℝ) - (X : ℝ) / ((d : ℝ) ^ 2)| ≤ 1 := by
            have h1 : ((X / d ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / ((d : ℝ) ^ 2) := by
              have := Nat.cast_div_le (m := X) (n := d ^ 2) (α := ℝ)
              rwa [Nat.cast_pow] at this
            have h2 : (X : ℝ) / ((d : ℝ) ^ 2) < ((X / d ^ 2 : ℕ) : ℝ) + 1 := by
              have hd2R : (0 : ℝ) < (d : ℝ) ^ 2 := by
                have hd1 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
                positivity
              rw [div_lt_iff₀ hd2R]
              have hnat : X < (X / d ^ 2 + 1) * d ^ 2 := by
                have hdm := Nat.div_add_mod X (d ^ 2)
                have hml := Nat.mod_lt X hd2_pos
                rw [add_mul, one_mul, mul_comm (X / d ^ 2) (d ^ 2)]
                omega
              have hR : (X : ℝ) < (((X / d ^ 2 + 1) * d ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
              simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using hR
            rw [abs_le]; constructor <;> linarith
          have hmu1 := abs_mu_le_one d
          have herr_nn : 0 ≤ |((X / d ^ 2 : ℕ) : ℝ) - (X : ℝ) / ((d : ℝ) ^ 2)| := abs_nonneg _
          nlinarith
      _ = (Z : ℝ) := by simp [Nat.card_Icc]
  have htri := abs_add_le
    ((∑ n ∈ Finset.Icc 1 X, sqfInd n) - (∑ n ∈ Finset.Icc 1 X, (mirskyTruncA Z n : ℝ)))
    ((∑ n ∈ Finset.Icc 1 X, (mirskyTruncA Z n : ℝ)) -
      (X : ℝ) * (∑ d ∈ Finset.Icc 1 Z, (mu d : ℝ) / ((d : ℝ) ^ 2)))
  rw [sub_add_sub_cancel, hdecomp] at htri
  linarith

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: finite-`X` Mirsky 2-point sieve error at `h = 1, X = 100, Z = 5` and
single-point squarefree sieve at `X = 100, Z = 10`. -/
example :
    |sqfPairSum 100 1 - (100 : ℝ) * mirskyDoubleSum 5| ≤
        (5 : ℝ) ^ 2 + (2 * (100 : ℝ) + (1 : ℝ)) / (5 : ℝ) +
          4 * Real.sqrt ((100 : ℝ) * ((100 : ℝ) + (1 : ℝ))) * (2 + Real.log (5 : ℝ)) / (5 : ℝ)
    ∧ |(∑ n ∈ Finset.Icc 1 100, sqfInd n) -
        (100 : ℝ) * (∑ d ∈ Finset.Icc 1 10, (mu d : ℝ) / ((d : ℝ) ^ 2))| ≤
        (10 : ℝ) + (100 : ℝ) / (10 : ℝ) :=
  ⟨mirsky_sqf_pair_finite_error squarefree_one (by norm_num),
   sqf_single_finite_error 100 (by norm_num)⟩

end ZeroHardGapAH.ParityLipschitz
