/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.RatLG_Sigma3_Part1

/-!
# companion Theorem 3(2) — Rational Landau–Gonek `Σ₃` Part 2 (`S₃₂` & Full `Σ₃` Bound)

Pure-Mathlib completion of Step 4 (`Σ₃`) of `companion` Proposition 1.2 / Theorem 3(2):
1. `sigma3_inner_S32`: for fixed `r₂ ∈ ratSet X₁ X₂`,
   `∑_{r₁ < r₂, isNearPP r₁ r₂} (q m₁ n₂ log(2 q)) / |s| ≤ 144 X₁ X₂² L_X³`
   via prime-power divisor counting (`card_primePow_divisors_le`) and coprime residue counting.
2. `rat_sigma3_bound`: weighted AM–GM at `Δ₃ = √(X₂ L_X)` combining `sigma3_inner_S31`,
   `sigma3_inner_S32`, and the `dist ≥ 1/2` regime (`rat_sigma2_bound`) to prove
   `∑_{r₁ < r₂} ‖c r₁‖ ‖c r₂‖ √y log y / ⟨y⟩ ≤ 23200 X₁ X₂^{3/2} L_X^{5/2} C₂`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Real Finset

namespace MicroWindow.RationalMVT

noncomputable section

/-! ## 1. `S₃₂` Inner Bound (Fixed `r₂ = (m₂, n₂) ∈ ratSet X₁ X₂`) -/

/-- Shared prime-power divisor fiber bound for `S₃₂`: fixing `(n₁, sign s, |s|)` determines
`M = (m₂ n₁ - s) / n₂ = q m₁ ≤ 2 X₁ X₂`, so at most `2 L_X` values of `r₁` can occur. -/
private lemma sigma3_S32_fiber_card_real {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂)
    {r₂ : ℕ × ℕ} (hr₂ : r₂ ∈ ratSet X₁ X₂) (n₁ : ℕ) (b : Bool) (d : ℕ) :
    ((((ratSet X₁ X₂).filter (fun r₁ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂)).filter
        (fun r₁ => r₁.2 = n₁ ∧ decide (0 < sRat r₁ r₂) = b ∧ (sRat r₁ r₂).natAbs = d)).card : ℝ) ≤
      2 * Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ)) := by
  set M₂ := (ratSet X₁ X₂).filter (fun r₁ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂)
  set F := M₂.filter (fun r₁ => r₁.2 = n₁ ∧ decide (0 < sRat r₁ r₂) = b ∧ (sRat r₁ r₂).natAbs = d)
  set L := Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))
  have hX₁X₂ : 1 ≤ X₁ * X₂ := Nat.mul_pos hX₁ hX₂
  have hX₁X₂R : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast hX₁X₂
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  by_cases hne : F.Nonempty
  · obtain ⟨r₁₀, hr₁₀⟩ := hne
    set s₀ : ℤ := sRat r₁₀ r₂
    set K : ℕ := (((r₂.1 * n₁ : ℕ) : ℤ) - s₀).toNat / r₂.2
    have hn₂_pos : 0 < r₂.2 := ratSet_pos_snd hr₂
    have hK_eq : ∀ r₁ ∈ F, qRat r₁ r₂ * r₁.1 = K ∧ 1 ≤ K ∧ K ≤ 2 * X₁ * X₂ := fun r₁ hr₁ => by
      obtain ⟨hr₁M₂, hn₁_eq, hb_eq, hd_eq⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨_, _, hb₀, hd₀⟩ := Finset.mem_filter.mp hr₁₀
      obtain ⟨hr₁R, hlt, hnear⟩ := Finset.mem_filter.mp hr₁M₂
      have hp := nearPP_props hr₁R hr₂ hlt hnear
      have hs_eq : sRat r₁ r₂ = s₀ := by
        refine int_eq_of_sign_natAbs ?_ (hd_eq.trans hd₀.symm)
        have : decide (0 < sRat r₁ r₂) = decide (0 < s₀) := hb_eq.trans hb₀.symm
        exact decide_eq_decide.mp this
      have hmul_z : ((qRat r₁ r₂ * r₁.1 * r₂.2 : ℕ) : ℤ) = ((r₂.1 * n₁ : ℕ) : ℤ) - s₀ := by
        simp only [← hs_eq, sRat, hn₁_eq]; push_cast; ring
      have hqm_eq : qRat r₁ r₂ * r₁.1 = K := by
        simp only [K, ← hmul_z, Int.toNat_natCast, Nat.mul_div_cancel _ hn₂_pos]
      have hK1 : 1 ≤ K := by
        rw [← hqm_eq]
        exact Nat.mul_pos (by omega : 0 < qRat r₁ r₂) (ratSet_pos_fst hr₁R)
      have hK_hi : K ≤ 2 * X₁ * X₂ := by
        have h1 : qRat r₁ r₂ * (r₁.1 * r₂.2) ≤ 2 * (r₂.1 * r₁.2) := hp.2.2.2.1
        have h2 : r₂.1 * r₁.2 ≤ X₁ * X₂ := Nat.mul_le_mul (ratSet_le_fst hr₂) (ratSet_le_snd hr₁R)
        have h3 : qRat r₁ r₂ * r₁.1 ≤ qRat r₁ r₂ * (r₁.1 * r₂.2) := by
          rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ hn₂_pos
        rw [← hqm_eq]
        calc qRat r₁ r₂ * r₁.1 ≤ qRat r₁ r₂ * (r₁.1 * r₂.2) := h3
          _ ≤ 2 * (r₂.1 * r₁.2) := h1
          _ ≤ 2 * X₁ * X₂ := by nlinarith
      exact ⟨hqm_eq, hK1, hK_hi⟩
    have hK1 : 1 ≤ K := (hK_eq r₁₀ hr₁₀).2.1
    have hK_hi : K ≤ 2 * X₁ * X₂ := (hK_eq r₁₀ hr₁₀).2.2
    have hcard : F.card ≤ (K.divisors.filter IsPrimePow).card := by
      refine Finset.card_le_card_of_injOn (fun r₁ => qRat r₁ r₂) ?_ ?_
      · intro r₁ hr₁
        have hpp : IsPrimePow (qRat r₁ r₂) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).2.2.1
        have hqm := (hK_eq r₁ hr₁).1
        simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨⟨r₁.1, hqm.symm⟩, by omega⟩, hpp⟩
      · intro a ha b' hb' heq
        have h1 := (hK_eq a ha).1
        have h2 := (hK_eq b' hb').1
        have hq_pos : 0 < qRat a r₂ :=
          Nat.zero_lt_of_lt (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2.1.one_lt
        dsimp only at heq
        have hfst : a.1 = b'.1 := by
          rw [← heq] at h2
          exact Nat.eq_of_mul_eq_mul_left hq_pos (h1.trans h2.symm)
        have hsnd : a.2 = b'.2 :=
          (Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb').2.1.symm
        exact Prod.ext hfst hsnd
    have hdiv := HardGapBarrier1.LandauGonek.card_primePow_divisors_le hK1
    have hlogK : Real.log (K : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast hK1) (by exact_mod_cast hK_hi)
    calc (F.card : ℝ) ≤ ((K.divisors.filter IsPrimePow).card : ℝ) := by exact_mod_cast hcard
      _ ≤ 2 * Real.log (K : ℝ) := hdiv
      _ ≤ 2 * L := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity

/-- **`S₃₂` Inner Bound (`companion` Prop. 1.2 Step 4):**
For fixed `r₂ ∈ ratSet X₁ X₂`,
`∑_{r₁ < r₂, isNearPP r₁ r₂} (q m₁ n₂ log(2 q)) / |s| ≤ 144 X₁ X₂² (log(2 X₁ X₂))³`. -/
theorem sigma3_inner_S32 {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂)
    {r₂ : ℕ × ℕ} (hr₂ : r₂ ∈ ratSet X₁ X₂) :
    ∑ r₁ ∈ (ratSet X₁ X₂).filter (fun r₁ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂),
        ((qRat r₁ r₂ * (r₁.1 * r₂.2) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
          ((sRat r₁ r₂).natAbs : ℝ) ≤
      144 * (X₁ : ℝ) * (X₂ : ℝ) ^ 2 * (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))) ^ 3 := by
  set m₂ := r₂.1
  set n₂ := r₂.2
  have hn₂_pos : 0 < n₂ := ratSet_pos_snd hr₂
  have hn₂_le : n₂ ≤ X₂ := ratSet_le_snd hr₂
  have hcop₂ : Nat.Coprime m₂ n₂ := ratSet_coprime hr₂
  have hX₁X₂ : 1 ≤ X₁ * X₂ := Nat.mul_pos hX₁ hX₂
  have hX₁X₂R : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast hX₁X₂
  set L := Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  set M₂ := (ratSet X₁ X₂).filter (fun r₁ => r₁.1 * n₂ < m₂ * r₁.2 ∧ isNearPP r₁ r₂)
  -- Uniform numerator bound: q * m₁ * n₂ * log(2 q) ≤ 4 X₁ X₂ L
  have hnum_le : ∀ r₁ ∈ M₂,
      ((qRat r₁ r₂ * (r₁.1 * n₂) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
          ((sRat r₁ r₂).natAbs : ℝ) ≤
        (4 * (X₁ : ℝ) * (X₂ : ℝ) * L) / ((sRat r₁ r₂).natAbs : ℝ) := fun r₁ hr₁ => by
    obtain ⟨hr₁R, hlt, hnear⟩ := Finset.mem_filter.mp hr₁
    have hp := nearPP_props hr₁R hr₂ hlt hnear
    have hqB : (qRat r₁ r₂ * (r₁.1 * n₂) : ℕ) ≤ 2 * X₁ * X₂ := by
      have h1 : qRat r₁ r₂ * (r₁.1 * n₂) ≤ 2 * (m₂ * r₁.2) := hp.2.2.2.1
      have h2 : m₂ * r₁.2 ≤ X₁ * X₂ := Nat.mul_le_mul (ratSet_le_fst hr₂) (ratSet_le_snd hr₁R)
      calc qRat r₁ r₂ * (r₁.1 * n₂) ≤ 2 * (m₂ * r₁.2) := h1
        _ ≤ 2 * X₁ * X₂ := by nlinarith
    have hlog2q : Real.log (2 * (qRat r₁ r₂ : ℝ)) ≤ 2 * L := by
      have hq2R : (2 : ℝ) ≤ (qRat r₁ r₂ : ℝ) := by exact_mod_cast hp.1
      have hq_le : (qRat r₁ r₂ : ℝ) ≤ 2 * (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast hp.2.2.2.2.1
      have h2q : 2 * (qRat r₁ r₂ : ℝ) ≤ (2 * (X₁ : ℝ) * (X₂ : ℝ)) ^ (2 : ℕ) := by nlinarith
      calc Real.log (2 * (qRat r₁ r₂ : ℝ))
          ≤ Real.log ((2 * (X₁ : ℝ) * (X₂ : ℝ)) ^ (2 : ℕ)) :=
            Real.log_le_log (by linarith) h2q
        _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
    have hmul : ((qRat r₁ r₂ * (r₁.1 * n₂) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) ≤
        4 * (X₁ : ℝ) * (X₂ : ℝ) * L := by
      have hq2R : (2 : ℝ) ≤ (qRat r₁ r₂ : ℝ) := by exact_mod_cast hp.1
      have hqB_R : ((qRat r₁ r₂ * (r₁.1 * n₂) : ℕ) : ℝ) ≤ 2 * (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast hqB
      have hlog_nn : 0 ≤ Real.log (2 * (qRat r₁ r₂ : ℝ)) := Real.log_nonneg (by linarith)
      calc ((qRat r₁ r₂ * (r₁.1 * n₂) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ))
          ≤ (2 * (X₁ : ℝ) * (X₂ : ℝ)) * (2 * L) := mul_le_mul hqB_R hlog2q hlog_nn (by positivity)
        _ = 4 * (X₁ : ℝ) * (X₂ : ℝ) * L := by ring
    exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _)
  -- Reduce to bounding ∑_{r₁ ∈ M₂} 1 / |s| ≤ 36 X₂ L²
  have hinv_sum : ∑ r₁ ∈ M₂, (1 : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) ≤ 36 * (X₂ : ℝ) * L ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not M₂ (fun r₁ => (sRat r₁ r₂).natAbs < n₂)]
    -- Part A: 0 < |s| < n₂
    have hsmall : ∑ r₁ ∈ M₂.filter (fun r₁ => (sRat r₁ r₂).natAbs < n₂),
          (1 : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) ≤ 24 * (X₂ : ℝ) * L ^ 2 := by
      set Ms := M₂.filter (fun r₁ => (sRat r₁ r₂).natAbs < n₂)
      set pairs : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.Icc 1 n₂
      set ψ : ℕ × ℕ → Bool × ℕ := fun r₁ => (decide (0 < sRat r₁ r₂), (sRat r₁ r₂).natAbs)
      have hmaps : ∀ r₁ ∈ Ms, ψ r₁ ∈ pairs := fun r₁ hr₁ => by
        obtain ⟨hr₁M₂, hs_lt⟩ := Finset.mem_filter.mp hr₁
        obtain ⟨hr₁R, hlt, hnear⟩ := Finset.mem_filter.mp hr₁M₂
        have hs_pos := (nearPP_props hr₁R hr₂ hlt hnear).2.1
        simp only [pairs, ψ, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
        exact ⟨hs_pos, hs_lt.le⟩
      have hfiber_card : ∀ p ∈ pairs, ((Ms.filter (fun r₁ => ψ r₁ = p)).card : ℝ) ≤ 4 * (X₂ : ℝ) * L := by
        intro ⟨b, d⟩ _
        set Fbd := Ms.filter (fun r₁ => ψ r₁ = (b, d))
        set target : ℕ := if b then d % n₂ else (n₂ - d % n₂) % n₂
        set Nset := (Finset.Icc 1 X₂).filter (fun n₁ => (m₂ * n₁) % n₂ = target)
        have hmaps_n₁ : ∀ r₁ ∈ Fbd, r₁.2 ∈ Nset := fun r₁ hr₁ => by
          obtain ⟨hr₁Ms, hψ⟩ := Finset.mem_filter.mp hr₁
          obtain ⟨hr₁M₂, _⟩ := Finset.mem_filter.mp hr₁Ms
          obtain ⟨hr₁R, _, _⟩ := Finset.mem_filter.mp hr₁M₂
          simp only [ψ, Prod.mk.injEq] at hψ
          have hs_eq : (m₂ : ℤ) * (r₁.2 : ℤ) = (qRat r₁ r₂ * r₁.1 : ℤ) * (n₂ : ℤ) + sRat r₁ r₂ := by
            simp only [sRat]; push_cast; ring
          simp only [Nset, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨ratSet_pos_snd hr₁R, ratSet_le_snd hr₁R⟩, ?_⟩
          by_cases hb : b = true
          · subst hb
            have hs_pos : 0 < sRat r₁ r₂ := of_decide_eq_true hψ.1
            have hs_val : sRat r₁ r₂ = (d : ℤ) := by
              have : ((sRat r₁ r₂).natAbs : ℤ) = (d : ℤ) := by exact_mod_cast hψ.2
              rw [Int.natAbs_of_nonneg hs_pos.le] at this; exact this
            have hnat : m₂ * r₁.2 = qRat r₁ r₂ * r₁.1 * n₂ + d := by
              have : ((m₂ * r₁.2 : ℕ) : ℤ) = ((qRat r₁ r₂ * r₁.1 * n₂ + d : ℕ) : ℤ) := by
                push_cast; rw [hs_val] at hs_eq; linarith
              exact_mod_cast this
            simp only [target, ↓reduceIte]
            rw [hnat, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
          · have hbf : b = false := by cases b <;> simp_all
            subst hbf
            have hs_nonpos : sRat r₁ r₂ ≤ 0 := not_lt.mp (of_decide_eq_false hψ.1)
            have hs_val : sRat r₁ r₂ = -(d : ℤ) := by
              have : ((sRat r₁ r₂).natAbs : ℤ) = (d : ℤ) := by exact_mod_cast hψ.2
              rw [Int.ofNat_natAbs_of_nonpos hs_nonpos] at this; linarith
            have hnat : m₂ * r₁.2 + d = qRat r₁ r₂ * r₁.1 * n₂ := by
              have : ((m₂ * r₁.2 + d : ℕ) : ℤ) = ((qRat r₁ r₂ * r₁.1 * n₂ : ℕ) : ℤ) := by
                push_cast; rw [hs_val] at hs_eq; linarith
              exact_mod_cast this
            simp only [target, Bool.false_eq_true, ↓reduceIte]
            have hmod0 : (m₂ * r₁.2 + d) % n₂ = 0 := by rw [hnat, Nat.mul_mod_left]
            exact mod_eq_sub_mod_of_add_mod_zero hn₂_pos hmod0
        have hcard_Nset : Nset.card ≤ 2 * X₂ := by
          have h1 : Nset.card ≤ X₂ / n₂ + 1 := card_Icc_mul_mod_le hn₂_pos hcop₂ X₂ target
          have h2 : X₂ / n₂ ≤ X₂ := Nat.div_le_self X₂ n₂
          omega
        have hfib_n₁ : (Fbd.card : ℝ) = ∑ n₁ ∈ Nset, ((Fbd.filter (fun r₁ => r₁.2 = n₁)).card : ℝ) := by
          have hnat : Fbd.card = ∑ n₁ ∈ Nset, (Fbd.filter (fun r₁ => r₁.2 = n₁)).card := by
            simpa using (Finset.sum_fiberwise_of_maps_to (s := Fbd) (t := Nset) (g := Prod.snd)
              (f := fun _ => (1 : ℕ)) hmaps_n₁).symm
          exact_mod_cast hnat
        rw [hfib_n₁]
        have hsub_fib : ∀ n₁ ∈ Nset,
            ((Fbd.filter (fun r₁ => r₁.2 = n₁)).card : ℝ) ≤ 2 * L := fun n₁ _ => by
          have hsub : Fbd.filter (fun r₁ => r₁.2 = n₁) ⊆
              M₂.filter (fun r₁ => r₁.2 = n₁ ∧ decide (0 < sRat r₁ r₂) = b ∧ (sRat r₁ r₂).natAbs = d) := by
            intro r₁ hr₁
            obtain ⟨hr₁Fbd, hn₁_eq⟩ := Finset.mem_filter.mp hr₁
            obtain ⟨hr₁Ms, hψ⟩ := Finset.mem_filter.mp hr₁Fbd
            obtain ⟨hr₁M₂, _⟩ := Finset.mem_filter.mp hr₁Ms
            simp only [ψ, Prod.mk.injEq] at hψ
            exact Finset.mem_filter.mpr ⟨hr₁M₂, hn₁_eq, hψ.1, hψ.2⟩
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (sigma3_S32_fiber_card_real hX₁ hX₂ hr₂ n₁ b d)
        calc ∑ n₁ ∈ Nset, ((Fbd.filter (fun r₁ => r₁.2 = n₁)).card : ℝ)
            ≤ ∑ _n₁ ∈ Nset, (2 * L) := Finset.sum_le_sum hsub_fib
          _ = (Nset.card : ℝ) * (2 * L) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (X₂ : ℝ)) * (2 * L) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_Nset) (by positivity)
          _ = 4 * (X₂ : ℝ) * L := by ring
      have hHn₂ : ∑ d ∈ Finset.Icc 1 n₂, (1 : ℝ) / (d : ℝ) ≤ 3 * L := by
        simpa [L, Nat.cast_mul, mul_assoc] using
          sum_inv_Icc_le_three_log_two_mul hX₁X₂ (hn₂_le.trans (Nat.le_mul_of_pos_left X₂ hX₁))
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Ms) (t := pairs) (g := ψ)
        (f := fun r₁ => (1 : ℝ) / ((sRat r₁ r₂).natAbs : ℝ)) hmaps
      calc ∑ r₁ ∈ Ms, (1 : ℝ) / ((sRat r₁ r₂).natAbs : ℝ)
          = ∑ p ∈ pairs, ∑ r₁ ∈ Ms.filter (fun r₁ => ψ r₁ = p), (1 : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) := hfib.symm
        _ ≤ ∑ p ∈ pairs, (4 * (X₂ : ℝ) * L) * ((1 : ℝ) / (p.2 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hcongr : ∑ r₁ ∈ Ms.filter (fun r₁ => ψ r₁ = p), (1 : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) =
                ((Ms.filter (fun r₁ => ψ r₁ = p)).card : ℝ) * ((1 : ℝ) / (p.2 : ℝ)) := by
              rw [Finset.sum_congr rfl fun r₁ hr₁ => by
                have := congrArg Prod.snd (Finset.mem_filter.mp hr₁).2; simp only [ψ] at this; rw [this],
                Finset.sum_const, nsmul_eq_mul]
            rw [hcongr]
            exact mul_le_mul_of_nonneg_right (hfiber_card p hp) (by positivity)
        _ = 8 * (X₂ : ℝ) * L * ∑ d ∈ Finset.Icc 1 n₂, (1 : ℝ) / (d : ℝ) := by
            simp only [pairs, Finset.sum_product, Finset.sum_const, Finset.card_univ,
              Fintype.card_bool, nsmul_eq_mul, Finset.mul_sum]
            push_cast; refine Finset.sum_congr rfl fun d _ => by ring
        _ ≤ 8 * (X₂ : ℝ) * L * (3 * L) := mul_le_mul_of_nonneg_left hHn₂ (by positivity)
        _ = 24 * (X₂ : ℝ) * L ^ 2 := by ring
    -- Part B: |s| ≥ n₂ via grouping by (n₁, sign s, |s| / n₂)
    have hlarge : ∑ r₁ ∈ M₂.filter (fun r₁ => ¬((sRat r₁ r₂).natAbs < n₂)),
          (1 : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) ≤ 12 * (X₂ : ℝ) * L ^ 2 := by
      set Ml := M₂.filter (fun r₁ => ¬((sRat r₁ r₂).natAbs < n₂))
      set box : Finset (ℕ × Bool × ℕ) := Finset.Icc 1 X₂ ×ˢ (Finset.univ ×ˢ Finset.Icc 1 (X₁ * X₂))
      set φ : ℕ × ℕ → ℕ × Bool × ℕ :=
        fun r₁ => (r₁.2, decide (0 < sRat r₁ r₂), (sRat r₁ r₂).natAbs / n₂)
      have hmaps : ∀ r₁ ∈ Ml, φ r₁ ∈ box := fun r₁ hr₁ => by
        obtain ⟨hr₁M₂, hnotlt⟩ := Finset.mem_filter.mp hr₁
        push Not at hnotlt
        obtain ⟨hr₁R, hlt, hnear⟩ := Finset.mem_filter.mp hr₁M₂
        have hs_le := (nearPP_props hr₁R hr₂ hlt hnear).2.2.2.2.2.1
        simp only [box, φ, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
        exact ⟨⟨ratSet_pos_snd hr₁R, ratSet_le_snd hr₁R⟩, Nat.div_pos hnotlt hn₂_pos,
          (Nat.div_le_self _ _).trans hs_le⟩
      have hfiber_card : ∀ t ∈ box, ((Ml.filter (fun r₁ => φ r₁ = t)).card : ℝ) ≤ 2 * L := by
        rintro ⟨n₁, b, k⟩ _
        set Ft := Ml.filter (fun r₁ => φ r₁ = (n₁, b, k))
        by_cases hne : Ft.Nonempty
        · obtain ⟨r₁₀, hr₁₀⟩ := hne
          set d₀ : ℕ := (sRat r₁₀ r₂).natAbs
          have hsub : Ft ⊆ M₂.filter (fun r₁ => r₁.2 = n₁ ∧ decide (0 < sRat r₁ r₂) = b ∧ (sRat r₁ r₂).natAbs = d₀) := by
            intro r₁ hr₁
            obtain ⟨hr₁Ml, hφ⟩ := Finset.mem_filter.mp hr₁
            obtain ⟨hr₁₀Ml, hφ₀⟩ := Finset.mem_filter.mp hr₁₀
            have hφ_eq : φ r₁ = φ r₁₀ := hφ.trans hφ₀.symm
            simp only [φ, Prod.mk.injEq, decide_eq_decide] at hφ hφ_eq
            -- Same n₁, same sign, same quotient / n₂, and same residue mod n₂ ⇒ same natAbs!
            have hdvd_s : (n₂ : ℤ) ∣ sRat r₁ r₂ - sRat r₁₀ r₂ := by
              have h1 : sRat r₁ r₂ - sRat r₁₀ r₂ =
                  ((qRat r₁₀ r₂ : ℤ) * (r₁₀.1 : ℤ) - (qRat r₁ r₂ : ℤ) * (r₁.1 : ℤ)) * (n₂ : ℤ) := by
                simp only [sRat, hφ_eq.1]; push_cast; ring
              exact ⟨(qRat r₁₀ r₂ : ℤ) * (r₁₀.1 : ℤ) - (qRat r₁ r₂ : ℤ) * (r₁.1 : ℤ), by linarith⟩
            have hmod_nat : (sRat r₁ r₂).natAbs % n₂ = d₀ % n₂ := by
              have hdvd_abs : (n₂ : ℤ) ∣ ((sRat r₁ r₂).natAbs : ℤ) - (d₀ : ℤ) := by
                rcases lt_or_ge 0 (sRat r₁ r₂) with h1 | h1
                · have h2 : 0 < sRat r₁₀ r₂ := hφ_eq.2.1.mp h1
                  rw [Int.natAbs_of_nonneg h1.le, Int.natAbs_of_nonneg h2.le]; exact hdvd_s
                · have h2 : sRat r₁₀ r₂ ≤ 0 := not_lt.mp fun h => not_lt.mpr h1 (hφ_eq.2.1.mpr h)
                  rw [Int.ofNat_natAbs_of_nonpos h1, Int.ofNat_natAbs_of_nonpos h2]
                  have : -sRat r₁ r₂ - -sRat r₁₀ r₂ = -(sRat r₁ r₂ - sRat r₁₀ r₂) := by ring
                  rw [this]; exact dvd_neg.mpr hdvd_s
              exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (dvd_neg.mp (by
                have : -((d₀ : ℤ) - ((sRat r₁ r₂).natAbs : ℤ)) = ((sRat r₁ r₂).natAbs : ℤ) - (d₀ : ℤ) := by ring
                rw [this]; exact hdvd_abs)))
            have hd_eq : (sRat r₁ r₂).natAbs = d₀ := by
              rw [← Nat.div_add_mod (sRat r₁ r₂).natAbs n₂, ← Nat.div_add_mod d₀ n₂, hφ_eq.2.2, hmod_nat]
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr₁Ml).1, hφ.1, hφ.2.1, hd_eq⟩
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (sigma3_S32_fiber_card_real hX₁ hX₂ hr₂ n₁ b d₀)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
      have hterm_l : ∀ r₁ ∈ Ml, (1 : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) ≤ (1 : ℝ) / ((φ r₁).2.2 : ℝ) := fun r₁ hr₁ => by
        have hnotlt : n₂ ≤ (sRat r₁ r₂).natAbs := by
          have := (Finset.mem_filter.mp hr₁).2; push Not at this; exact this
        have hk_pos : 0 < (sRat r₁ r₂).natAbs / n₂ := Nat.div_pos hnotlt hn₂_pos
        have hle : (sRat r₁ r₂).natAbs / n₂ ≤ (sRat r₁ r₂).natAbs := Nat.div_le_self _ _
        simp only [φ]
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hk_pos) (by exact_mod_cast hle)
      have hH_X : ∑ k ∈ Finset.Icc 1 (X₁ * X₂), (1 : ℝ) / (k : ℝ) ≤ 3 * L := by
        simpa [L, Nat.cast_mul, mul_assoc] using sum_inv_Icc_le_three_log_two_mul hX₁X₂ le_rfl
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Ml) (t := box) (g := φ)
        (f := fun r₁ => (1 : ℝ) / ((φ r₁).2.2 : ℝ)) hmaps
      calc ∑ r₁ ∈ Ml, (1 : ℝ) / ((sRat r₁ r₂).natAbs : ℝ)
          ≤ ∑ r₁ ∈ Ml, (1 : ℝ) / ((φ r₁).2.2 : ℝ) := Finset.sum_le_sum hterm_l
        _ = ∑ t ∈ box, ∑ r₁ ∈ Ml.filter (fun r₁ => φ r₁ = t), (1 : ℝ) / ((φ r₁).2.2 : ℝ) := hfib.symm
        _ ≤ ∑ t ∈ box, (2 * L) * ((1 : ℝ) / (t.2.2 : ℝ)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hcongr : ∑ r₁ ∈ Ml.filter (fun r₁ => φ r₁ = t), (1 : ℝ) / ((φ r₁).2.2 : ℝ) =
                ((Ml.filter (fun r₁ => φ r₁ = t)).card : ℝ) * ((1 : ℝ) / (t.2.2 : ℝ)) := by
              rw [Finset.sum_congr rfl fun r₁ hr₁ => by rw [(Finset.mem_filter.mp hr₁).2],
                Finset.sum_const, nsmul_eq_mul]
            rw [hcongr]
            exact mul_le_mul_of_nonneg_right (hfiber_card t ht) (by positivity)
        _ = 4 * (X₂ : ℝ) * L * ∑ k ∈ Finset.Icc 1 (X₁ * X₂), (1 : ℝ) / (k : ℝ) := by
            simp only [box, Finset.sum_product, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
              Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Finset.mul_sum]
            push_cast; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ 4 * (X₂ : ℝ) * L * (3 * L) := mul_le_mul_of_nonneg_left hH_X (by positivity)
        _ = 12 * (X₂ : ℝ) * L ^ 2 := by ring
    linarith
  calc ∑ r₁ ∈ M₂, ((qRat r₁ r₂ * (r₁.1 * n₂) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
          ((sRat r₁ r₂).natAbs : ℝ)
      ≤ ∑ r₁ ∈ M₂, (4 * (X₁ : ℝ) * (X₂ : ℝ) * L) / ((sRat r₁ r₂).natAbs : ℝ) :=
        Finset.sum_le_sum hnum_le
    _ = (4 * (X₁ : ℝ) * (X₂ : ℝ) * L) * ∑ r₁ ∈ M₂, (1 : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (4 * (X₁ : ℝ) * (X₂ : ℝ) * L) * (36 * (X₂ : ℝ) * L ^ 2) :=
        mul_le_mul_of_nonneg_left hinv_sum (by positivity)
    _ = 144 * (X₁ : ℝ) * (X₂ : ℝ) ^ 2 * L ^ 3 := by ring

/-! ## 2. Master `Σ₃` Bound via Weighted AM–GM at `Δ₃ = √(X₂ L_X)` -/

/-- **Rational `Σ₃` Bound (`companion` Prop. 1.2 Step 4):**
For all `1 ≤ X₁`, `1 ≤ X₂` and arbitrary `c : ℕ × ℕ → ℂ`,
`∑_{r₁ < r₂} ‖c r₁‖ ‖c r₂‖ √(r₂/r₁) log(r₂/r₁) / ⟨r₂/r₁⟩ ≤ 23200 X₁ X₂^{3/2} L_X^{5/2} C₂`. -/
theorem rat_sigma3_bound {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) (c : ℕ × ℕ → ℂ) :
    ∑ r₁ ∈ ratSet X₁ X₂,
      ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
          HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) ≤
      23200 * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c := by
  set R := ratSet X₁ X₂
  set L := Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))
  set C₂ := ratDiag X₁ X₂ c
  have hX₁pos : (0 : ℝ) < (X₁ : ℝ) := by exact_mod_cast (by omega : 0 < X₁)
  have hX₂pos : (0 : ℝ) < (X₂ : ℝ) := by exact_mod_cast (by omega : 0 < X₂)
  have hX₁X₂ : 1 ≤ X₁ * X₂ := Nat.mul_pos hX₁ hX₂
  have hX₁X₂R : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast hX₁X₂
  have hL_ge : (1 / 2 : ℝ) ≤ L := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hL_pos : 0 < L := by linarith
  have hC₂_nn : 0 ≤ C₂ := ratDiag_nonneg X₁ X₂ c
  set Δ₃ : ℝ := Real.sqrt ((X₂ : ℝ) * L)
  have hΔ₃_pos : 0 < Δ₃ := Real.sqrt_pos.mpr (mul_pos hX₂pos hL_pos)
  -- Key rpow identities
  have hX₂_32 : (X₂ : ℝ) * Real.sqrt (X₂ : ℝ) = (X₂ : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one (X₂ : ℝ)]
    rw [← Real.rpow_add hX₂pos]; norm_num
  have hL_52 : L ^ 2 * Real.sqrt L = L ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]; norm_num
  have hΔ₃_mul : Δ₃ * ((X₁ : ℝ) * (X₂ : ℝ) * L ^ 2) =
      (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((5 : ℝ) / 2) := by
    dsimp only [Δ₃]
    rw [Real.sqrt_mul hX₂pos.le, ← hX₂_32, ← hL_52]; ring
  have hΔ₃_inv_mul : (1 / Δ₃) * ((X₁ : ℝ) * (X₂ : ℝ) ^ 2 * L ^ 3) =
      (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((5 : ℝ) / 2) := by
    have hsq : Δ₃ * Δ₃ = (X₂ : ℝ) * L := Real.mul_self_sqrt (mul_nonneg hX₂pos.le hL_pos.le)
    rw [← hΔ₃_mul]
    field_simp [hΔ₃_pos.ne']
    nlinarith [hsq]
  -- Split inner sum into Case A (`isNearPP`) and Case B (`¬ isNearPP`)
  have hsplit_inner : ∀ r₁ ∈ R,
      ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
            HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) =
      (∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂),
          ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
            HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁)) +
      (∑ r₂ ∈ (R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2)).filter (fun r₂ => ¬isNearPP r₁ r₂),
          ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
            HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁)) := fun r₁ _ => by
    rw [← Finset.sum_filter_add_sum_filter_not (R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2)) (isNearPP r₁)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r₂; simp [and_assoc]
  rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
  -- Bound Case B (`¬ isNearPP` ⇒ dist ≥ 1/2) via `rat_sigma2_bound`
  have hCaseB : ∑ r₁ ∈ R,
        ∑ r₂ ∈ (R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2)).filter (fun r₂ => ¬isNearPP r₁ r₂),
          ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
            HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) ≤
      12 * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((5 : ℝ) / 2) * C₂ := by
    have hstep1 : ∑ r₁ ∈ R,
          ∑ r₂ ∈ (R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2)).filter (fun r₂ => ¬isNearPP r₁ r₂),
            ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
              HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) ≤
        2 * L * ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
            ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r₁ hr₁ => ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun r₂ hr₂ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
      obtain ⟨hr₂_lt, hnot⟩ := Finset.mem_filter.mp hr₂
      obtain ⟨hr₂R, hlt⟩ := Finset.mem_filter.mp hr₂_lt
      have hB1 : 1 ≤ r₁.1 * r₂.2 := Nat.mul_pos (ratSet_pos_fst hr₁) (ratSet_pos_snd hr₂R)
      have hcases := HardGapBarrier1.LandauGonek.distNearestPrimePow_rat_cases hB1 hlt
      have h12 : (1 / 2 : ℝ) ≤ HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) := by
        rw [ratVal_div_eq hr₁ hr₂R]
        rcases hcases.2.2 with ⟨hpp, hs0, _⟩ | h12
        · exact absurd ⟨hpp, hs0⟩ hnot
        · exact h12
      have hy_le : ratVal r₂ / ratVal r₁ ≤ 2 * (X₁ : ℝ) * (X₂ : ℝ) := by
        rw [ratVal_div_eq hr₁ hr₂R]
        have hA : ((r₂.1 * r₁.2 : ℕ) : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by
          exact_mod_cast Nat.mul_le_mul (ratSet_le_fst hr₂R) (ratSet_le_snd hr₁)
        have hB : (1 : ℝ) ≤ ((r₁.1 * r₂.2 : ℕ) : ℝ) := by exact_mod_cast hB1
        exact (div_le_self (by positivity) hB).trans (by linarith)
      have hlog_le : Real.log (ratVal r₂ / ratVal r₁) ≤ L :=
        Real.log_le_log (div_pos (ratVal_pos hr₂R) (ratVal_pos hr₁)) hy_le
      have hnum : ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) ≤
          ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * L :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      calc ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
              HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁)
          ≤ (‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * L) / (1 / 2 : ℝ) :=
            div_le_div₀ (by positivity) hnum (by norm_num) h12
        _ = 2 * L * (‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁)) := by ring
    have hsig2 := rat_sigma2_bound hX₁ hX₂ c
    have hL2_le : L ^ 2 ≤ 2 * L ^ ((5 : ℝ) / 2) := by
      rw [← hL_52]
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt L := by
        rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
      nlinarith [sq_nonneg L]
    have hX₂_le : (X₂ : ℝ) ≤ (X₂ : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← hX₂_32]
      have h1 : (1 : ℝ) ≤ Real.sqrt (X₂ : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hX₂pos.le]; exact_mod_cast hX₂
      nlinarith
    have hcomb : 6 * (X₁ : ℝ) * (X₂ : ℝ) * L ^ 2 * C₂ ≤
        12 * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((5 : ℝ) / 2) * C₂ := by
      have h1 : (X₂ : ℝ) * L ^ 2 ≤ (X₂ : ℝ) ^ ((3 : ℝ) / 2) * (2 * L ^ ((5 : ℝ) / 2)) :=
        mul_le_mul hX₂_le hL2_le (sq_nonneg L) (Real.rpow_nonneg hX₂pos.le _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * (X₁ : ℝ) * C₂)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsig2 (by positivity : 0 ≤ 2 * L)
    linarith
  -- Bound Case A (`isNearPP`) via AM-GM at `Δ₃ = √(X₂ L_X)`
  have hCaseA : ∑ r₁ ∈ R,
        ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂),
          ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
            HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) ≤
      23184 * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((5 : ℝ) / 2) * C₂ := by
    have hpt : ∀ r₁ ∈ R, ∀ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂),
        ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
            HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) ≤
          Δ₃ * (‖c r₁‖ ^ 2 * (((r₁.1 * r₂.2 : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
            ((sRat r₁ r₂).natAbs : ℝ))) +
          (1 / Δ₃) * (‖c r₂‖ ^ 2 * (((qRat r₁ r₂ * (r₁.1 * r₂.2) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
            ((sRat r₁ r₂).natAbs : ℝ))) := fun r₁ hr₁ r₂ hr₂ => by
      obtain ⟨hr₂R, hlt, hnear⟩ := Finset.mem_filter.mp hr₂
      have hp := nearPP_props hr₁ hr₂R hlt hnear
      have hBpos : (0 : ℝ) < ((r₁.1 * r₂.2 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (ratSet_pos_fst hr₁) (ratSet_pos_snd hr₂R))
      have hspos : (0 : ℝ) < ((sRat r₁ r₂).natAbs : ℝ) := by exact_mod_cast hp.2.1
      have hq2R : (2 : ℝ) ≤ (qRat r₁ r₂ : ℝ) := by exact_mod_cast hp.1
      have hsqrt_le : Real.sqrt (ratVal r₂ / ratVal r₁) ≤ 2 * Real.sqrt (qRat r₁ r₂ : ℝ) := by
        calc Real.sqrt (ratVal r₂ / ratVal r₁)
            ≤ Real.sqrt (2 * (qRat r₁ r₂ : ℝ)) := Real.sqrt_le_sqrt hp.2.2.2.2.2.2.2
          _ = Real.sqrt 2 * Real.sqrt (qRat r₁ r₂ : ℝ) := Real.sqrt_mul (by norm_num) _
          _ ≤ 2 * Real.sqrt (qRat r₁ r₂ : ℝ) :=
              mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.sqrt_nonneg _)
      have hlog_le : Real.log (ratVal r₂ / ratVal r₁) ≤ Real.log (2 * (qRat r₁ r₂ : ℝ)) :=
        Real.log_le_log (div_pos (ratVal_pos hr₂R) (ratVal_pos hr₁)) hp.2.2.2.2.2.2.2
      have hlog_nn : 0 ≤ Real.log (2 * (qRat r₁ r₂ : ℝ)) := Real.log_nonneg (by linarith)
      have hdist_pos : 0 < ((sRat r₁ r₂).natAbs : ℝ) / ((r₁.1 * r₂.2 : ℕ) : ℝ) := div_pos hspos hBpos
      have hstep1 : ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
            HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) ≤
          (2 * (‖c r₁‖ * ‖c r₂‖ * Real.sqrt (qRat r₁ r₂ : ℝ))) *
            (((r₁.1 * r₂.2 : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) / ((sRat r₁ r₂).natAbs : ℝ)) := by
        have hnum : ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) ≤
            2 * (‖c r₁‖ * ‖c r₂‖ * Real.sqrt (qRat r₁ r₂ : ℝ)) * Real.log (2 * (qRat r₁ r₂ : ℝ)) := by
          have h1 := mul_le_mul hsqrt_le hlog_le
            (Real.log_nonneg ((one_le_div (ratVal_pos hr₁)).mpr ((ratVal_lt_iff (ratSet_pos_snd hr₁) (ratSet_pos_snd hr₂R)).mpr hlt).le))
            (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg (c r₁)) (norm_nonneg (c r₂)))
          linarith
        calc _ ≤ (2 * (‖c r₁‖ * ‖c r₂‖ * Real.sqrt (qRat r₁ r₂ : ℝ)) * Real.log (2 * (qRat r₁ r₂ : ℝ))) /
                (((sRat r₁ r₂).natAbs : ℝ) / ((r₁.1 * r₂.2 : ℕ) : ℝ)) :=
              div_le_div₀ (by positivity) hnum hdist_pos hp.2.2.2.2.2.2.1
          _ = _ := by field_simp [hBpos.ne', hspos.ne']
      have hamgm : 2 * (‖c r₁‖ * ‖c r₂‖ * Real.sqrt (qRat r₁ r₂ : ℝ)) ≤
          Δ₃ * ‖c r₁‖ ^ 2 + (1 / Δ₃) * (‖c r₂‖ ^ 2 * (qRat r₁ r₂ : ℝ)) := by
        have hsq : 0 ≤ (Δ₃ * ‖c r₁‖ - ‖c r₂‖ * Real.sqrt (qRat r₁ r₂ : ℝ)) ^ 2 := sq_nonneg _
        have hsq2 : (‖c r₂‖ * Real.sqrt (qRat r₁ r₂ : ℝ)) ^ 2 = ‖c r₂‖ ^ 2 * (qRat r₁ r₂ : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have h1 : 2 * Δ₃ * (‖c r₁‖ * ‖c r₂‖ * Real.sqrt (qRat r₁ r₂ : ℝ)) ≤
            Δ₃ ^ 2 * ‖c r₁‖ ^ 2 + ‖c r₂‖ ^ 2 * (qRat r₁ r₂ : ℝ) := by nlinarith
        have h2 := div_le_div_of_nonneg_right h1 hΔ₃_pos.le
        calc 2 * (‖c r₁‖ * ‖c r₂‖ * Real.sqrt (qRat r₁ r₂ : ℝ))
            = (2 * Δ₃ * (‖c r₁‖ * ‖c r₂‖ * Real.sqrt (qRat r₁ r₂ : ℝ))) / Δ₃ := by field_simp [hΔ₃_pos.ne']
          _ ≤ (Δ₃ ^ 2 * ‖c r₁‖ ^ 2 + ‖c r₂‖ ^ 2 * (qRat r₁ r₂ : ℝ)) / Δ₃ := h2
          _ = Δ₃ * ‖c r₁‖ ^ 2 + (1 / Δ₃) * (‖c r₂‖ ^ 2 * (qRat r₁ r₂ : ℝ)) := by field_simp [hΔ₃_pos.ne']
      have hmul := mul_le_mul_of_nonneg_right hamgm
        (div_nonneg (mul_nonneg hBpos.le hlog_nn) hspos.le)
      have hrew : (Δ₃ * ‖c r₁‖ ^ 2 + (1 / Δ₃) * (‖c r₂‖ ^ 2 * (qRat r₁ r₂ : ℝ))) *
            (((r₁.1 * r₂.2 : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) / ((sRat r₁ r₂).natAbs : ℝ)) =
          Δ₃ * (‖c r₁‖ ^ 2 * (((r₁.1 * r₂.2 : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
            ((sRat r₁ r₂).natAbs : ℝ))) +
          (1 / Δ₃) * (‖c r₂‖ ^ 2 * (((qRat r₁ r₂ * (r₁.1 * r₂.2) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
            ((sRat r₁ r₂).natAbs : ℝ))) := by
        push_cast; ring
      linarith
    have hS31 : ∑ r₁ ∈ R, ‖c r₁‖ ^ 2 *
          ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂),
            ((r₁.1 * r₂.2 : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) / ((sRat r₁ r₂).natAbs : ℝ) ≤
        23040 * (X₁ : ℝ) * (X₂ : ℝ) * L ^ 2 * C₂ := by
      calc _ ≤ ∑ r₁ ∈ R, ‖c r₁‖ ^ 2 * (23040 * (X₁ : ℝ) * (X₂ : ℝ) * L ^ 2) :=
            Finset.sum_le_sum fun r₁ hr₁ => mul_le_mul_of_nonneg_left (sigma3_inner_S31 hX₁ hX₂ hr₁) (sq_nonneg _)
        _ = 23040 * (X₁ : ℝ) * (X₂ : ℝ) * L ^ 2 * C₂ := by rw [← Finset.sum_mul, mul_comm]; rfl
    have hswap : ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂),
          ‖c r₂‖ ^ 2 * (((qRat r₁ r₂ * (r₁.1 * r₂.2) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
            ((sRat r₁ r₂).natAbs : ℝ)) =
        ∑ r₂ ∈ R, ‖c r₂‖ ^ 2 * ∑ r₁ ∈ R.filter (fun r₁ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂),
          ((qRat r₁ r₂ * (r₁.1 * r₂.2) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
            ((sRat r₁ r₂).natAbs : ℝ) := by
      have h1 : ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂),
            ‖c r₂‖ ^ 2 * (((qRat r₁ r₂ * (r₁.1 * r₂.2) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
              ((sRat r₁ r₂).natAbs : ℝ)) =
          ∑ r₂ ∈ R, ∑ r₁ ∈ R.filter (fun r₁ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂),
            ‖c r₂‖ ^ 2 * (((qRat r₁ r₂ * (r₁.1 * r₂.2) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
              ((sRat r₁ r₂).natAbs : ℝ)) := by
        simp_rw [Finset.sum_filter]; exact Finset.sum_comm
      rw [h1]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hS32 : ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂),
          ‖c r₂‖ ^ 2 * (((qRat r₁ r₂ * (r₁.1 * r₂.2) : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) /
            ((sRat r₁ r₂).natAbs : ℝ)) ≤
        144 * (X₁ : ℝ) * (X₂ : ℝ) ^ 2 * L ^ 3 * C₂ := by
      rw [hswap]
      calc _ ≤ ∑ r₂ ∈ R, ‖c r₂‖ ^ 2 * (144 * (X₁ : ℝ) * (X₂ : ℝ) ^ 2 * L ^ 3) :=
            Finset.sum_le_sum fun r₂ hr₂ => mul_le_mul_of_nonneg_left (sigma3_inner_S32 hX₁ hX₂ hr₂) (sq_nonneg _)
        _ = 144 * (X₁ : ℝ) * (X₂ : ℝ) ^ 2 * L ^ 3 * C₂ := by rw [← Finset.sum_mul, mul_comm]; rfl
    have hsum := Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => hpt r₁ hr₁ r₂ hr₂
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hA1 : Δ₃ * (23040 * (X₁ : ℝ) * (X₂ : ℝ) * L ^ 2 * C₂) =
        23040 * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((5 : ℝ) / 2) * C₂ := by
      calc _ = 23040 * (Δ₃ * ((X₁ : ℝ) * (X₂ : ℝ) * L ^ 2)) * C₂ := by ring
        _ = 23040 * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((5 : ℝ) / 2)) * C₂ := by rw [hΔ₃_mul]
        _ = _ := by ring
    have hA2 : (1 / Δ₃) * (144 * (X₁ : ℝ) * (X₂ : ℝ) ^ 2 * L ^ 3 * C₂) =
        144 * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((5 : ℝ) / 2) * C₂ := by
      calc _ = 144 * ((1 / Δ₃) * ((X₁ : ℝ) * (X₂ : ℝ) ^ 2 * L ^ 3)) * C₂ := by ring
        _ = 144 * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((5 : ℝ) / 2)) * C₂ := by rw [hΔ₃_inv_mul]
        _ = _ := by ring
    have hm1 := mul_le_mul_of_nonneg_left hS31 hΔ₃_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hS32 (by positivity : 0 ≤ 1 / Δ₃)
    linarith
  have hpow_nn : 0 ≤ (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((5 : ℝ) / 2) * C₂ := by positivity
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `rat_sigma3_bound` instantiated at `X₁ = 3, X₂ = 2`. -/
example :
    ∑ r₁ ∈ ratSet 3 2,
      ∑ r₂ ∈ (ratSet 3 2).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖(1 : ℂ)‖ * ‖(1 : ℂ)‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
          HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) ≤
      23200 * (3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * (3 : ℝ) * (2 : ℝ))) ^ ((5 : ℝ) / 2) * ratDiag 3 2 (fun _ => 1) :=
  rat_sigma3_bound (X₁ := 3) (X₂ := 2) (by norm_num) (by norm_num) (fun _ => 1)

end MicroWindow.RationalMVT
