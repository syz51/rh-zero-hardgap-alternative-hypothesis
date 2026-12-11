/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.Core.ParityGevrey.ParityAndGevrey
import ZeroHardGapAH.Core.ParitySealCore.ParityZeroGapAndLipschitzSeal
import ZeroHardGapAH.ParityLipschitz.MirskyConstant

set_option autoImplicit false

/-!
# Adjacent-Step Squarefree Pairing & Chowla-Free Mirsky Variance Floor (`companion` Thm. 2(1))

Part II(A) lower bound, 100% pure Mathlib (`Bucket B = 0`), 100% `Tao15`-free, 100% `TT25`-free,
and 100% Hard-Gap-free:
1. `mobiusShortSum`, `sqfShortSum`, `oddShiftCount`, `mobiusShortVariance`.
2. `odd_adjacent_step_pairing_sum` & `mobius_parity_variance_ge_oddShift`: reuses
   `F150PureAHExtensions.mobius_parity_mod_two_sqf`, `parity_sharp_box_lower_bound`, and
   `F152ZeroHardGapParityStackR.mirsky_sqf_parity_step_pairing`.
3. `mirsky_mobius_variance_lower_bound` & `mirsky_mobius_variance_eventually_ge`:
   for EVERY `Squarefree H ≥ 1`, `H · V_disc(X, H) ≥ M_sqf - o(1)` unconditionally.
-/

namespace ZeroHardGapAH.ParityLipschitz

open scoped BigOperators Topology
open Finset Filter
open ZeroHardGapAH.Core.ParityGevrey ZeroHardGapAH.Core.ParitySealCore

/-- Short-interval Möbius sum `S_H(x) = ∑_{k=1}^H μ(x + k)`. -/
def mobiusShortSum (H x : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 H, mu (x + k)

/-- Short-interval squarefree count `Q_H(x) = ∑_{k=1}^H μ(x + k)^2`. -/
def sqfShortSum (H x : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 H, muSq (x + k)

/-- Number of shifts `x ∈ {0, ..., X}` whose short-interval squarefree count `Q_H(x)` is odd. -/
def oddShiftCount (X H : ℕ) : ℕ :=
  ((Finset.range (X + 1)).filter (fun x => Odd (sqfShortSum H x))).card

/-- Discrete short-interval Möbius variance `V_disc(X, H) = (1 / (H (X + 1))) ∑_{x=0}^X S_H(x)^2`. -/
noncomputable def mobiusShortVariance (X H : ℕ) : ℝ :=
  (∑ x ∈ Finset.range (X + 1), ((mobiusShortSum H x : ℝ) ^ 2)) /
    ((H : ℝ) * (((X + 1 : ℕ) : ℝ)))

lemma mu_values (n : ℕ) : mu n = -1 ∨ mu n = 0 ∨ mu n = 1 := by
  unfold mu
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with ⟨k, hk⟩ | ⟨k, hk⟩
    · right; right; rw [hk, ← two_mul, pow_mul]; norm_num
    · left; rw [hk, pow_add, pow_mul]; norm_num
  · right; left; exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree h

/-- Exact adjacent-step telescoping for `sqfShortSum`: `Q_H(x+1) - Q_H(x) = μ(x+H+1)^2 - μ(x+1)^2`. -/
lemma sqfShortSum_step (H x : ℕ) :
    sqfShortSum H (x + 1) - sqfShortSum H x = muSq (x + H + 1) - muSq (x + 1) := by
  unfold sqfShortSum
  by_cases hH : H = 0
  · subst hH; simp
  · have hshift : ∑ k ∈ Finset.Icc 1 H, muSq (x + 1 + k) =
        ∑ j ∈ Finset.Icc 2 (H + 1), muSq (x + j) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro j hj; simp only [mem_Icc] at hj
        exact ⟨j - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; congr 1; omega
    have hsplit1 : Finset.Icc 1 H = insert 1 (Finset.Icc 2 H) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hsplit2 : Finset.Icc 2 (H + 1) = insert (H + 1) (Finset.Icc 2 H) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    rw [hshift, hsplit1, hsplit2, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp only [mem_Icc]; omega)]
    have harg : x + (H + 1) = x + H + 1 := by omega
    rw [harg]
    ring

/-- **Adjacent-Step Squarefree Pairing Inequality (`companion` Thm. 2(1)):**
Summing `mirsky_sqf_parity_step_pairing` over `x = 0, ..., X - 1` yields
`2 · oddShiftCount X H ≥ ∑_{n=1}^X (μ(n)^2 + μ(n+H)^2 - 2 μ(n)^2 μ(n+H)^2)`. -/
theorem odd_adjacent_step_pairing_sum (X H : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (sqfInd n + sqfInd (n + H) - 2 * sqfInd n * sqfInd (n + H)) ≤
      2 * (oddShiftCount X H : ℝ) := by
  let indOdd : ℕ → ℝ := fun x => if Odd (sqfShortSum H x) then 1 else 0
  have hpt : ∀ x ∈ Finset.range X,
      sqfInd (x + 1) + sqfInd (x + 1 + H) - 2 * sqfInd (x + 1) * sqfInd (x + 1 + H) ≤
        indOdd x + indOdd (x + 1) := by
    intro x _
    have hstep : sqfShortSum H (x + 1) - sqfShortSum H x = muSq (x + H + 1) - muSq (x + 1) :=
      sqfShortSum_step H x
    have ha : muSq (x + H + 1) = 0 ∨ muSq (x + H + 1) = 1 := by
      rw [muSq_eq_ite_squarefree]; split_ifs <;> simp
    have hb : muSq (x + 1) = 0 ∨ muSq (x + 1) = 1 := by
      rw [muSq_eq_ite_squarefree]; split_ifs <;> simp
    have harg : x + 1 + H = x + H + 1 := by omega
    rw [harg]
    by_cases heq : muSq (x + H + 1) = muSq (x + 1)
    · have h1 : sqfInd (x + H + 1) = sqfInd (x + 1) := by unfold sqfInd; exact_mod_cast heq
      rw [h1]
      have hsq : sqfInd (x + 1) + sqfInd (x + 1) - 2 * sqfInd (x + 1) * sqfInd (x + 1) = 0 := by
        rcases hb with h0 | h1'
        · simp [sqfInd, h0]
        · simp [sqfInd, h1']; norm_num
      rw [hsq]
      dsimp only [indOdd]
      split_ifs <;> norm_num
    · have hodd := mirsky_sqf_parity_step_pairing (sqfShortSum H x) (sqfShortSum H (x + 1))
        (muSq (x + H + 1)) (muSq (x + 1)) hstep ha hb heq
      have hlhs : sqfInd (x + 1) + sqfInd (x + H + 1) - 2 * sqfInd (x + 1) * sqfInd (x + H + 1) = 1 := by
        rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
        · exact absurd (ha0.trans hb0.symm) heq
        · simp [sqfInd, ha0, hb1]
        · simp [sqfInd, ha1, hb0]
        · exact absurd (ha1.trans hb1.symm) heq
      rw [hlhs]
      dsimp only [indOdd]
      rcases hodd with h1 | h2
      · rw [ite_eq_left h1]; split_ifs <;> norm_num
      · rw [ite_eq_left h2]; split_ifs <;> norm_num
  have hshift_lhs :
      ∑ n ∈ Finset.Icc 1 X, (sqfInd n + sqfInd (n + H) - 2 * sqfInd n * sqfInd (n + H)) =
      ∑ x ∈ Finset.range X,
        (sqfInd (x + 1) + sqfInd (x + 1 + H) - 2 * sqfInd (x + 1) * sqfInd (x + 1 + H)) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [mem_Icc, mem_range] at hn ⊢; omega
    · intro n₁ hn₁ n₂ hn₂ heq; simp only [mem_Icc] at hn₁ hn₂; omega
    · intro x hx; simp only [mem_range] at hx
      exact ⟨x + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; simp only [mem_Icc] at hn
      have hne : n - 1 + 1 = n := by omega
      rw [hne]
  have hrhs_le : ∑ x ∈ Finset.range X, (indOdd x + indOdd (x + 1)) ≤ 2 * (oddShiftCount X H : ℝ) := by
    have hcard : (oddShiftCount X H : ℝ) = ∑ x ∈ Finset.range (X + 1), indOdd x := by
      unfold oddShiftCount indOdd
      rw [Finset.card_filter]; push_cast; rfl
    rw [hcard, Finset.sum_add_distrib]
    have h1 : ∑ x ∈ Finset.range X, indOdd x ≤ ∑ x ∈ Finset.range (X + 1), indOdd x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ X)) ?_
      intro x _ _; dsimp only [indOdd]; split_ifs <;> norm_num
    have h2 : ∑ x ∈ Finset.range X, indOdd (x + 1) ≤ ∑ x ∈ Finset.range (X + 1), indOdd x := by
      have himg : (Finset.range X).image (fun x => x + 1) ⊆ Finset.range (X + 1) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        simp only [mem_range] at hx ⊢; omega
      have hinj : Set.InjOn (fun x => x + 1) ↑(Finset.range X) := fun _ _ _ _ h => Nat.succ.inj h
      rw [← Finset.sum_image (f := indOdd) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg himg ?_
      intro x _ _; dsimp only [indOdd]; split_ifs <;> norm_num
    linarith
  rw [hshift_lhs]
  exact le_trans (Finset.sum_le_sum hpt) hrhs_le

/-- **Parity Variance Floor (`companion` + `companion`):**
`oddShiftCount X H / (H * (X + 1)) ≤ mobiusShortVariance X H` for all `H ≥ 1`. -/
theorem mobius_parity_variance_ge_oddShift (X : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    (oddShiftCount X H : ℝ) / ((H : ℝ) * (((X + 1 : ℕ) : ℝ))) ≤ mobiusShortVariance X H := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  let I := Finset.range (X + 1)
  let I_odd := I.filter (fun x => Odd (sqfShortSum H x))
  have hbound := parity_sharp_box_lower_bound I I_odd (fun x => (mobiusShortSum H x : ℝ))
    (H : ℝ) hHpos (Finset.filter_subset _ _) (fun x hx => ?_)
  · simpa [mobiusShortVariance, oddShiftCount, I, I_odd] using hbound
  · have hodd_q : Odd (sqfShortSum H x) := (mem_filter.mp hx).2
    have hmod := (mobius_parity_mod_two_sqf (fun k => mu (x + k)) (fun k => mu_values (x + k))
      (Finset.Icc 1 H)).2.2
    have hsq_eq : (∑ k ∈ Finset.Icc 1 H, mu (x + k) ^ 2) = sqfShortSum H x := rfl
    have hge1 : (1 : ℤ) ≤ (mobiusShortSum H x) ^ 2 := hmod (hsq_eq.symm ▸ hodd_q)
    exact_mod_cast hge1

/-- **Unconditional Finite-`X` Mirsky Parity Variance Lower Bound (ZERO `Tao15`, ZERO `TT25`):**
For EVERY `Squarefree H` (`H ≥ 1`) and EVERY `X ≥ max 8 H`:
`((X : ℝ) / ((X + 1 : ℕ) : ℝ)) * (M_sqf - H / X - 4 / √X - (39 + 12 log X) X^{-1/3}) ≤ H · V_disc(X, H)`. -/
theorem mirsky_mobius_variance_lower_bound {H : ℕ} (hH_sqf : Squarefree H) (hH1 : 1 ≤ H)
    {X : ℕ} (hX8 : 8 ≤ X) (hHX : H ≤ X) :
    ((X : ℝ) / (((X + 1 : ℕ) : ℝ))) *
        (M_sqf - (H : ℝ) / (X : ℝ) - 4 / Real.sqrt (X : ℝ) -
          (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) ≤
      (H : ℝ) * mobiusShortVariance X H := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  have hX1pos : (0 : ℝ) < (((X + 1 : ℕ) : ℝ)) := by positivity
  have hvar : (oddShiftCount X H : ℝ) / (((X + 1 : ℕ) : ℝ)) ≤ (H : ℝ) * mobiusShortVariance X H := by
    have h1 := mobius_parity_variance_ge_oddShift X hH1
    have h2 := mul_le_mul_of_nonneg_left h1 hHpos.le
    have hcancel : (H : ℝ) * ((oddShiftCount X H : ℝ) / ((H : ℝ) * (((X + 1 : ℕ) : ℝ)))) =
        (oddShiftCount X H : ℝ) / (((X + 1 : ℕ) : ℝ)) := by
      field_simp [hHpos.ne', hX1pos.ne']
    linarith
  let Zs := Nat.sqrt X
  have hZs2 : 2 ≤ Zs := le_trans (by norm_num : 2 ≤ Nat.sqrt 4) (Nat.sqrt_le_sqrt (by omega))
  have hZs1 : 1 ≤ Zs := by omega
  have hZs_le : (Zs : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have hsq : Zs * Zs ≤ X := Nat.sqrt_le X
    have hR : ((Zs : ℝ) ^ 2) ≤ (X : ℝ) := by
      have : ((Zs * Zs : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hsq
      push_cast at this; nlinarith
    rw [← Real.sqrt_sq (Nat.cast_nonneg Zs)]
    exact Real.sqrt_le_sqrt hR
  have hsingle4 : |(∑ n ∈ Finset.Icc 1 X, sqfInd n) - (X : ℝ) * (6 / Real.pi ^ 2)| ≤
      4 * Real.sqrt (X : ℝ) := by
    have h1 := sqf_single_asymptotic_error X hZs1
    have hlt : X < (Zs + 1) * (Zs + 1) := Nat.lt_succ_sqrt X
    have hR : (X : ℝ) < ((Zs : ℝ) + 1) ^ 2 := by
      have : (X : ℝ) < (((Zs + 1) * (Zs + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this; nlinarith
    have hrt : Real.sqrt (X : ℝ) < (Zs : ℝ) + 1 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (Zs : ℝ) + 1)]
      exact Real.sqrt_lt_sqrt (Nat.cast_nonneg X) hR
    have hZ2R : (2 : ℝ) ≤ (Zs : ℝ) := by exact_mod_cast hZs2
    have hZs_ge23 : (2 / 3 : ℝ) * Real.sqrt (X : ℝ) ≤ (Zs : ℝ) := by linarith
    have h2 : 2 * (X : ℝ) / (Zs : ℝ) ≤ 3 * Real.sqrt (X : ℝ) := by
      have hZspos : (0 : ℝ) < (Zs : ℝ) := by positivity
      rw [div_le_iff₀ hZspos]
      have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
      nlinarith [Real.sqrt_nonneg (X : ℝ)]
    linarith
  have hshift_diff : |(∑ n ∈ Finset.Icc 1 X, sqfInd (n + H)) - (∑ n ∈ Finset.Icc 1 X, sqfInd n)| ≤ (H : ℝ) := by
    have hA : ∑ n ∈ Finset.Icc 1 X, sqfInd (n + H) = ∑ m ∈ Finset.Icc (H + 1) (X + H), sqfInd m := by
      refine Finset.sum_bij (fun n _ => n + H) ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_Icc] at hn ⊢; omega
      · intro _ _ _ _ h; omega
      · intro m hm; simp only [mem_Icc] at hm
        exact ⟨m - H, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hA]
    have hsplit1 : Finset.Icc 1 X = Finset.Icc 1 H ∪ Finset.Icc (H + 1) X := by
      ext m; simp only [mem_Icc, mem_union]; omega
    have hsplit2 : Finset.Icc (H + 1) (X + H) = Finset.Icc (H + 1) X ∪ Finset.Icc (X + 1) (X + H) := by
      ext m; simp only [mem_Icc, mem_union]; omega
    have hd1 : Disjoint (Finset.Icc 1 H) (Finset.Icc (H + 1) X) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hd2 : Disjoint (Finset.Icc (H + 1) X) (Finset.Icc (X + 1) (X + H)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit1, hsplit2, Finset.sum_union hd1, Finset.sum_union hd2]
    have hsub : (∑ m ∈ Finset.Icc (H + 1) X, sqfInd m) + (∑ m ∈ Finset.Icc (X + 1) (X + H), sqfInd m) -
        ((∑ m ∈ Finset.Icc 1 H, sqfInd m) + (∑ m ∈ Finset.Icc (H + 1) X, sqfInd m)) =
        (∑ m ∈ Finset.Icc (X + 1) (X + H), sqfInd m) - (∑ m ∈ Finset.Icc 1 H, sqfInd m) := by ring
    rw [hsub]
    have hb1 : 0 ≤ ∑ m ∈ Finset.Icc (X + 1) (X + H), sqfInd m := Finset.sum_nonneg fun m _ => sqfInd_nonneg m
    have hb2 : ∑ m ∈ Finset.Icc (X + 1) (X + H), sqfInd m ≤ (H : ℝ) := by
      calc ∑ m ∈ Finset.Icc (X + 1) (X + H), sqfInd m
          ≤ ∑ _m ∈ Finset.Icc (X + 1) (X + H), (1 : ℝ) := Finset.sum_le_sum fun m _ => sqfInd_le_one m
        _ = (H : ℝ) := by simp [Nat.card_Icc]
    have hb3 : 0 ≤ ∑ m ∈ Finset.Icc 1 H, sqfInd m := Finset.sum_nonneg fun m _ => sqfInd_nonneg m
    have hb4 : ∑ m ∈ Finset.Icc 1 H, sqfInd m ≤ (H : ℝ) := by
      calc ∑ m ∈ Finset.Icc 1 H, sqfInd m
          ≤ ∑ _m ∈ Finset.Icc 1 H, (1 : ℝ) := Finset.sum_le_sum fun m _ => sqfInd_le_one m
        _ = (H : ℝ) := by simp [Nat.card_Icc]
    rw [abs_le]; constructor <;> linarith
  have hpair := mirsky_sqf_pair_explicit_cube_root_bound hH_sqf hX8 hHX
  have hpair_mul : |sqfPairSum X H - (X : ℝ) * mirskyP2| ≤
      (X : ℝ) * ((39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) := by
    have hrew : sqfPairSum X H / (X : ℝ) - mirskyP2 = (sqfPairSum X H - (X : ℝ) * mirskyP2) / (X : ℝ) := by
      field_simp [hXpos.ne']
    rw [hrew, abs_div, abs_of_pos hXpos, div_le_iff₀ hXpos] at hpair
    linarith
  have hodd := odd_adjacent_step_pairing_sum X H
  have hsum_split :
      ∑ n ∈ Finset.Icc 1 X, (sqfInd n + sqfInd (n + H) - 2 * sqfInd n * sqfInd (n + H)) =
      (∑ n ∈ Finset.Icc 1 X, sqfInd n) + (∑ n ∈ Finset.Icc 1 X, sqfInd (n + H)) - 2 * sqfPairSum X H := by
    unfold sqfPairSum
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsum_split] at hodd
  have hs1_lo4 : (X : ℝ) * (6 / Real.pi ^ 2) - 4 * Real.sqrt (X : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, sqfInd n :=
    by linarith [(abs_le.mp hsingle4).1]
  have hs2_lo : (∑ n ∈ Finset.Icc 1 X, sqfInd n) - (H : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, sqfInd (n + H) :=
    by linarith [(abs_le.mp hshift_diff).1]
  have hp_hi : sqfPairSum X H ≤
      (X : ℝ) * mirskyP2 + (X : ℝ) * ((39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) :=
    by linarith [(abs_le.mp hpair_mul).2]
  have hodd_lb : (X : ℝ) * M_sqf - (H : ℝ) / 2 - 4 * Real.sqrt (X : ℝ) -
      (X : ℝ) * ((39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) ≤ (oddShiftCount X H : ℝ) := by
    unfold M_sqf; linarith
  have hodd_lb2 : (X : ℝ) * (M_sqf - (H : ℝ) / (X : ℝ) - 4 / Real.sqrt (X : ℝ) -
        (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) ≤ (oddShiftCount X H : ℝ) := by
    have hsqrt_eq : (X : ℝ) * (4 / Real.sqrt (X : ℝ)) = 4 * Real.sqrt (X : ℝ) := by
      have hrt_pos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
      field_simp [hrt_pos.ne']
      nlinarith [Real.mul_self_sqrt hXpos.le]
    have hHX_eq : (X : ℝ) * ((H : ℝ) / (X : ℝ)) = (H : ℝ) := by field_simp [hXpos.ne']
    have hHnn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    have hlin : (X : ℝ) * (M_sqf - (H : ℝ) / (X : ℝ) - 4 / Real.sqrt (X : ℝ) -
          (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) =
        (X : ℝ) * M_sqf - (H : ℝ) - 4 * Real.sqrt (X : ℝ) -
          (X : ℝ) * ((39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) := by
      calc (X : ℝ) * (M_sqf - (H : ℝ) / (X : ℝ) - 4 / Real.sqrt (X : ℝ) -
              (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ))))
          = (X : ℝ) * M_sqf - (X : ℝ) * ((H : ℝ) / (X : ℝ)) - (X : ℝ) * (4 / Real.sqrt (X : ℝ)) -
              (X : ℝ) * ((39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) := by ring
        _ = (X : ℝ) * M_sqf - (H : ℝ) - 4 * Real.sqrt (X : ℝ) -
              (X : ℝ) * ((39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) := by
            rw [hHX_eq, hsqrt_eq]
    linarith
  have hdiv := div_le_div_of_nonneg_right hodd_lb2 hX1pos.le
  have hrew : (X : ℝ) * (M_sqf - (H : ℝ) / (X : ℝ) - 4 / Real.sqrt (X : ℝ) -
        (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) / (((X + 1 : ℕ) : ℝ)) =
      ((X : ℝ) / (((X + 1 : ℕ) : ℝ))) * (M_sqf - (H : ℝ) / (X : ℝ) - 4 / Real.sqrt (X : ℝ) -
        (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) := by ring
  linarith

/-- **Asymptotic Mirsky Parity Floor (100% `Tao15`-Free & `TT25`-Free):**
For EVERY `Squarefree H ≥ 1` and EVERY `ε > 0`, there exists `X₀` such that for all `X ≥ X₀`,
`M_sqf - ε ≤ H * mobiusShortVariance X H`. -/
theorem mirsky_mobius_variance_eventually_ge {H : ℕ} (hH_sqf : Squarefree H) (hH1 : 1 ≤ H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → M_sqf - ε ≤ (H : ℝ) * mobiusShortVariance X H := by
  have ht1 : Tendsto (fun X : ℕ => (X : ℝ) / (((X + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have hrew : ∀ X : ℕ, (X : ℝ) / (((X + 1 : ℕ) : ℝ)) = 1 - 1 / ((X : ℝ) + 1) := by
      intro X; push_cast
      have hpos : (0 : ℝ) < (X : ℝ) + 1 := by positivity
      field_simp [hpos.ne']; ring
    simp_rw [hrew]
    have h0 : Tendsto (fun X : ℕ => (1 : ℝ) / ((X : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have ht2 : Tendsto (fun X : ℕ => (H : ℝ) / (X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (H : ℝ)
  have ht3 : Tendsto (fun X : ℕ => 4 / Real.sqrt (X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ht4 : Tendsto (fun X : ℕ => (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ))))
      atTop (𝓝 0) := by
    have htop : Tendsto (fun X : ℕ => (111 : ℝ) * ((X : ℝ) ^ (-(1 / 6 : ℝ)))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun X : ℕ => ((X : ℝ) ^ (-(1 / 6 : ℝ)))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop
      simpa using hpow.const_mul (111 : ℝ)
    refine squeeze_zero_norm' ?_ htop
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    have hlog_le : Real.log (X : ℝ) ≤ 6 * ((X : ℝ) ^ (1 / 6 : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hXpos (1 / 6 : ℝ))
      rw [Real.log_rpow hXpos] at h1
      linarith
    have hX16 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
    have hmul : (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ))) ≤
        (111 * ((X : ℝ) ^ (1 / 6 : ℝ))) * ((X : ℝ) ^ (-(1 / 3 : ℝ))) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    have hcombine : (111 * ((X : ℝ) ^ (1 / 6 : ℝ))) * ((X : ℝ) ^ (-(1 / 3 : ℝ))) =
        111 * ((X : ℝ) ^ (-(1 / 6 : ℝ))) := by
      rw [mul_assoc, ← Real.rpow_add hXpos]; norm_num
    rw [Real.norm_of_nonneg (by positivity)]
    linarith
  have ht_all : Tendsto (fun X : ℕ => ((X : ℝ) / (((X + 1 : ℕ) : ℝ))) *
      (M_sqf - (H : ℝ) / (X : ℝ) - 4 / Real.sqrt (X : ℝ) -
        (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ))))) atTop (𝓝 M_sqf) := by
    have hsub := (((tendsto_const_nhds (x := M_sqf)).sub ht2).sub ht3).sub ht4
    have hmul := ht1.mul hsub
    simpa using hmul
  have hev := (tendsto_order.mp ht_all).1 (M_sqf - ε) (by linarith)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ (max 8 H), fun X hX => ?_⟩
  have h1 := (hN₀ X (le_trans (le_max_left _ _) hX)).le
  have h2 := mirsky_mobius_variance_lower_bound hH_sqf hH1
    (le_trans (le_trans (le_max_left 8 H) (le_max_right N₀ _)) hX)
    (le_trans (le_trans (le_max_right 8 H) (le_max_right N₀ _)) hX)
  linarith

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: finite-`X` Mirsky parity variance lower bound at `H = 2, X = 16`. -/
example :
    ((16 : ℝ) / (((16 + 1 : ℕ) : ℝ))) *
        (M_sqf - (2 : ℝ) / (16 : ℝ) - 4 / Real.sqrt (16 : ℝ) -
          (39 + 12 * Real.log (16 : ℝ)) * ((16 : ℝ) ^ (-(1 / 3 : ℝ)))) ≤
      (2 : ℝ) * mobiusShortVariance 16 2 :=
  mirsky_mobius_variance_lower_bound Nat.prime_two.squarefree (by norm_num) (by norm_num) (by norm_num)

end ZeroHardGapAH.ParityLipschitz
