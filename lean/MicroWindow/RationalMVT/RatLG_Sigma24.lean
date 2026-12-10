/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.RatLG_Aux

/-!
# companion Theorem 3(2) — Rational Landau–Gonek `Σ₄` Bound (`rat_sigma4_bound`)

Pure-Mathlib proof of Step 3 (`Σ₄`) of `companion` Proposition 1.2 / Theorem 3(2), combining
`inv_sqrt_mul_log_rat_le`, AM–GM, and coprime residue counting (`card_Icc_mul_mod_le`)
for both symmetric halves:
- `rat_sigma4_bound`:
  `∑_{r₁ < r₂} ‖c r₁‖ ‖c r₂‖ / (√(r₂/r₁) log(r₂/r₁)) ≤ 9 X₁ X₂ log(2 X₁ X₂) C₂`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Real Finset

namespace MicroWindow.RationalMVT

noncomputable section

/-- Inner sum for `Σ₄` Half 1: fixed `r₁ = (m₁, n₁) ∈ ratSet X₁ X₂`,
`∑_{r₂ ∈ R, m₁ n₂ < m₂ n₁} (m₂ n₁) / (m₂ n₁ - m₁ n₂) ≤ 9 X₁ X₂ log(2 X₁ X₂)`. -/
private lemma sigma4_inner_left {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂)
    {r₁ : ℕ × ℕ} (hr₁ : r₁ ∈ ratSet X₁ X₂) :
    ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ((r₂.1 * r₁.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ) ≤
      9 * (X₁ : ℝ) * (X₂ : ℝ) * Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ)) := by
  set m₁ := r₁.1
  set n₁ := r₁.2
  have hn₁_pos : 0 < n₁ := ratSet_pos_snd hr₁
  have hn₁_le : n₁ ≤ X₂ := ratSet_le_snd hr₁
  have hcop₁ : Nat.Coprime m₁ n₁ := ratSet_coprime hr₁
  have hX₁X₂ : 1 ≤ X₁ * X₂ := Nat.mul_pos hX₁ hX₂
  have hX₁X₂R : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast hX₁X₂
  set L := Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  -- Drop coprimality on r₂ and replace numerator m₂ n₁ by X₁ n₁
  have hdrop : ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => m₁ * r₂.2 < r₂.1 * n₁),
        ((r₂.1 * n₁ : ℕ) : ℝ) / ((r₂.1 * n₁ - m₁ * r₂.2 : ℕ) : ℝ) ≤
      ∑ n₂ ∈ Finset.Icc 1 X₂, ∑ m₂ ∈ Finset.Icc (m₁ * n₂ / n₁ + 1) X₁,
        ((X₁ * n₁ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) := by
    have hsub : (ratSet X₁ X₂).filter (fun r₂ => m₁ * r₂.2 < r₂.1 * n₁) ⊆
        (Finset.Icc 1 X₂).biUnion
          (fun n₂ => (Finset.Icc (m₁ * n₂ / n₁ + 1) X₁).image (fun m₂ => (m₂, n₂))) := by
      intro ⟨m₂, n₂⟩ hr₂
      obtain ⟨hR, hlt⟩ := Finset.mem_filter.mp hr₂
      rw [Finset.mem_biUnion]
      refine ⟨n₂, Finset.mem_Icc.mpr ⟨ratSet_pos_snd hR, ratSet_le_snd hR⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨m₂, Finset.mem_Icc.mpr ⟨?_, ratSet_le_fst hR⟩, rfl⟩
      have hdiv_lt : m₁ * n₂ / n₁ < m₂ := (Nat.div_lt_iff_lt_mul hn₁_pos).mpr hlt
      omega
    have hterm : ∀ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => m₁ * r₂.2 < r₂.1 * n₁),
        ((r₂.1 * n₁ : ℕ) : ℝ) / ((r₂.1 * n₁ - m₁ * r₂.2 : ℕ) : ℝ) ≤
        ((X₁ * n₁ : ℕ) : ℝ) / ((r₂.1 * n₁ - m₁ * r₂.2 : ℕ) : ℝ) := fun r₂ hr₂ => by
      have hm₂X : r₂.1 ≤ X₁ := ratSet_le_fst (Finset.mem_filter.mp hr₂).1
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right n₁ hm₂X) (Nat.cast_nonneg _)
    have hbi : ∑ p ∈ (Finset.Icc 1 X₂).biUnion
          (fun n₂ => (Finset.Icc (m₁ * n₂ / n₁ + 1) X₁).image (fun m₂ => (m₂, n₂))),
          ((X₁ * n₁ : ℕ) : ℝ) / ((p.1 * n₁ - m₁ * p.2 : ℕ) : ℝ) =
        ∑ n₂ ∈ Finset.Icc 1 X₂, ∑ m₂ ∈ Finset.Icc (m₁ * n₂ / n₁ + 1) X₁,
          ((X₁ * n₁ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n₂ _ => ?_
        rw [Finset.sum_image]
        intro a _ b _ h; exact congrArg Prod.fst h
      · intro n₂ _ n₂' _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
        exact hne (congrArg Prod.snd heq).symm
    exact ((Finset.sum_le_sum hterm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)).trans_eq hbi
  -- Split each inner sum into m₂ = m₂₀ (k = 0) and m₂ ≥ m₂₀ + 1 (k ≥ 1)
  have hsplit : ∀ n₂ ∈ Finset.Icc 1 X₂,
      ∑ m₂ ∈ Finset.Icc (m₁ * n₂ / n₁ + 1) X₁,
          ((X₁ * n₁ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) ≤
        ((X₁ * n₁ : ℕ) : ℝ) / ((n₁ - (m₁ * n₂) % n₁ : ℕ) : ℝ) + 3 * (X₁ : ℝ) * L := by
    intro n₂ _
    set m₂₀ := m₁ * n₂ / n₁ + 1
    by_cases hm_le : m₂₀ ≤ X₁
    · have hpart : Finset.Icc m₂₀ X₁ = insert m₂₀ (Finset.Icc (m₂₀ + 1) X₁) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m₂₀ ∉ Finset.Icc (m₂₀ + 1) X₁ := by simp
      rw [hpart, Finset.sum_insert hnotmem]
      have hdiv_mul : (m₁ * n₂ / n₁) * n₁ + (m₁ * n₂) % n₁ = m₁ * n₂ := by
        rw [mul_comm]; exact Nat.div_add_mod (m₁ * n₂) n₁
      have hmod_lt : (m₁ * n₂) % n₁ < n₁ := Nat.mod_lt _ hn₁_pos
      have hm₂₀_mul : m₂₀ * n₁ = (m₁ * n₂ / n₁) * n₁ + n₁ := by
        dsimp only [m₂₀]; rw [Nat.add_mul, one_mul]
      have hk0 : m₂₀ * n₁ - m₁ * n₂ = n₁ - (m₁ * n₂) % n₁ := by omega
      rw [hk0]
      have hk_ge1 : ∑ m₂ ∈ Finset.Icc (m₂₀ + 1) X₁,
            ((X₁ * n₁ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) ≤ 3 * (X₁ : ℝ) * L := by
        have hterm : ∀ m₂ ∈ Finset.Icc (m₂₀ + 1) X₁,
            ((X₁ * n₁ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) ≤
              (X₁ : ℝ) * ((1 : ℝ) / ((m₂ - m₂₀ : ℕ) : ℝ)) := fun m₂ hm₂ => by
          have hm_ge : m₂₀ + 1 ≤ m₂ := (Finset.mem_Icc.mp hm₂).1
          have hm_gt : m₂₀ < m₂ := by omega
          have hk_pos : (0 : ℝ) < ((m₂ - m₂₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m₂ - m₂₀)
          have hn₁R : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁_pos
          have hden_pos : (0 : ℝ) < (((m₂ - m₂₀) * n₁ : ℕ) : ℝ) := by
            rw [Nat.cast_mul]; exact mul_pos hk_pos hn₁R
          have hden_le : (m₂ - m₂₀) * n₁ ≤ m₂ * n₁ - m₁ * n₂ := by
            have hm₂_eq : m₂ * n₁ = m₂₀ * n₁ + (m₂ - m₂₀) * n₁ := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' hm_gt.le]
            omega
          calc ((X₁ * n₁ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ)
              ≤ ((X₁ * n₁ : ℕ) : ℝ) / (((m₂ - m₂₀) * n₁ : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos (by exact_mod_cast hden_le)
            _ = (X₁ : ℝ) * ((1 : ℝ) / ((m₂ - m₂₀ : ℕ) : ℝ)) := by
                push_cast; field_simp [hn₁R.ne', hk_pos.ne']
        have himg : (Finset.Icc (m₂₀ + 1) X₁).image (fun m₂ => m₂ - m₂₀) ⊆ Finset.Icc 1 X₁ := by
          intro k hk
          obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hk
          rw [Finset.mem_Icc] at hm₂ ⊢
          exact ⟨by omega, (Nat.sub_le m₂ m₂₀).trans hm₂.2⟩
        have hinj : Set.InjOn (fun m₂ => m₂ - m₂₀) (Finset.Icc (m₂₀ + 1) X₁ : Set ℕ) := by
          intro a ha b hb heq
          rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at heq; omega
        have hH1 : ∑ k ∈ Finset.Icc 1 X₁, (1 : ℝ) / (k : ℝ) ≤ 3 * L := by
          simpa [L, Nat.cast_mul, mul_assoc] using
            sum_inv_Icc_le_three_log_two_mul hX₁X₂ (Nat.le_mul_of_pos_right X₁ hX₂)
        calc ∑ m₂ ∈ Finset.Icc (m₂₀ + 1) X₁, ((X₁ * n₁ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ)
            ≤ ∑ m₂ ∈ Finset.Icc (m₂₀ + 1) X₁, (X₁ : ℝ) * ((1 : ℝ) / ((m₂ - m₂₀ : ℕ) : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = (X₁ : ℝ) * ∑ m₂ ∈ Finset.Icc (m₂₀ + 1) X₁, (1 : ℝ) / ((m₂ - m₂₀ : ℕ) : ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ = (X₁ : ℝ) * ∑ k ∈ (Finset.Icc (m₂₀ + 1) X₁).image (fun m₂ => m₂ - m₂₀),
                (1 : ℝ) / (k : ℝ) := by
              rw [Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj]
          _ ≤ (X₁ : ℝ) * ∑ k ∈ Finset.Icc 1 X₁, (1 : ℝ) / (k : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (Nat.cast_nonneg _)
          _ ≤ (X₁ : ℝ) * (3 * L) := mul_le_mul_of_nonneg_left hH1 (Nat.cast_nonneg _)
          _ = 3 * (X₁ : ℝ) * L := by ring
      linarith
    · have hempty : Finset.Icc m₂₀ X₁ = ∅ := Finset.Icc_eq_empty hm_le
      rw [hempty, Finset.sum_empty]
      positivity
  -- Sum the k = 0 part over n₂ ∈ Icc 1 X₂ using coprime residue counting mod n₁
  have hk0_sum : ∑ n₂ ∈ Finset.Icc 1 X₂,
        ((X₁ * n₁ : ℕ) : ℝ) / ((n₁ - (m₁ * n₂) % n₁ : ℕ) : ℝ) ≤ 6 * (X₁ : ℝ) * (X₂ : ℝ) * L := by
    have hmaps : ∀ n₂ ∈ Finset.Icc 1 X₂, n₁ - (m₁ * n₂) % n₁ ∈ Finset.Icc 1 n₁ := fun n₂ _ => by
      have hlt : (m₁ * n₂) % n₁ < n₁ := Nat.mod_lt _ hn₁_pos
      rw [Finset.mem_Icc]; omega
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.Icc 1 X₂) (t := Finset.Icc 1 n₁)
      (g := fun n₂ => n₁ - (m₁ * n₂) % n₁)
      (f := fun n₂ => ((X₁ * n₁ : ℕ) : ℝ) / ((n₁ - (m₁ * n₂) % n₁ : ℕ) : ℝ)) hmaps
    rw [← hfib]
    have hfiber : ∀ d ∈ Finset.Icc 1 n₁,
        ∑ n₂ ∈ (Finset.Icc 1 X₂).filter (fun n₂ => n₁ - (m₁ * n₂) % n₁ = d),
            ((X₁ * n₁ : ℕ) : ℝ) / ((n₁ - (m₁ * n₂) % n₁ : ℕ) : ℝ) ≤
          ((X₂ / n₁ + 1 : ℕ) : ℝ) * (((X₁ * n₁ : ℕ) : ℝ) / (d : ℝ)) := fun d hd => by
      have hd_le : d ≤ n₁ := (Finset.mem_Icc.mp hd).2
      have hfilt_eq : (Finset.Icc 1 X₂).filter (fun n₂ => n₁ - (m₁ * n₂) % n₁ = d) =
          (Finset.Icc 1 X₂).filter (fun n₂ => (m₁ * n₂) % n₁ = n₁ - d) := by
        ext n₂; simp only [Finset.mem_filter]
        have hlt : (m₁ * n₂) % n₁ < n₁ := Nat.mod_lt _ hn₁_pos
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      have hcard : ((Finset.Icc 1 X₂).filter (fun n₂ => n₁ - (m₁ * n₂) % n₁ = d)).card ≤ X₂ / n₁ + 1 := by
        rw [hfilt_eq]; exact card_Icc_mul_mod_le hn₁_pos hcop₁ X₂ (n₁ - d)
      calc ∑ n₂ ∈ (Finset.Icc 1 X₂).filter (fun n₂ => n₁ - (m₁ * n₂) % n₁ = d),
              ((X₁ * n₁ : ℕ) : ℝ) / ((n₁ - (m₁ * n₂) % n₁ : ℕ) : ℝ)
          = ∑ _n₂ ∈ (Finset.Icc 1 X₂).filter (fun n₂ => n₁ - (m₁ * n₂) % n₁ = d),
              ((X₁ * n₁ : ℕ) : ℝ) / (d : ℝ) :=
            Finset.sum_congr rfl fun n₂ hn₂ => by rw [(Finset.mem_filter.mp hn₂).2]
        _ = (((Finset.Icc 1 X₂).filter (fun n₂ => n₁ - (m₁ * n₂) % n₁ = d)).card : ℝ) *
              (((X₁ * n₁ : ℕ) : ℝ) / (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((X₂ / n₁ + 1 : ℕ) : ℝ) * (((X₁ * n₁ : ℕ) : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hmul_le : ((X₂ / n₁ + 1 : ℕ) : ℝ) * (n₁ : ℝ) ≤ 2 * (X₂ : ℝ) := by
      have hnat : (X₂ / n₁ + 1) * n₁ ≤ 2 * X₂ := by
        rw [Nat.add_mul, one_mul]
        have := Nat.div_mul_le_self X₂ n₁; omega
      exact_mod_cast hnat
    have hHn₁ : ∑ d ∈ Finset.Icc 1 n₁, (1 : ℝ) / (d : ℝ) ≤ 3 * L := by
      simpa [L, Nat.cast_mul, mul_assoc] using
        sum_inv_Icc_le_three_log_two_mul hX₁X₂ (hn₁_le.trans (Nat.le_mul_of_pos_left X₂ hX₁))
    calc ∑ d ∈ Finset.Icc 1 n₁,
            ∑ n₂ ∈ (Finset.Icc 1 X₂).filter (fun n₂ => n₁ - (m₁ * n₂) % n₁ = d),
              ((X₁ * n₁ : ℕ) : ℝ) / ((n₁ - (m₁ * n₂) % n₁ : ℕ) : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 n₁, ((X₂ / n₁ + 1 : ℕ) : ℝ) * (((X₁ * n₁ : ℕ) : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum hfiber
      _ = ((X₁ : ℝ) * (((X₂ / n₁ + 1 : ℕ) : ℝ) * (n₁ : ℝ))) * ∑ d ∈ Finset.Icc 1 n₁, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by push_cast; ring
      _ ≤ ((X₁ : ℝ) * (2 * (X₂ : ℝ))) * (3 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmul_le (Nat.cast_nonneg _)) hHn₁
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 6 * (X₁ : ℝ) * (X₂ : ℝ) * L := by ring
  calc ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => m₁ * r₂.2 < r₂.1 * n₁),
          ((r₂.1 * n₁ : ℕ) : ℝ) / ((r₂.1 * n₁ - m₁ * r₂.2 : ℕ) : ℝ)
      ≤ ∑ n₂ ∈ Finset.Icc 1 X₂,
          (((X₁ * n₁ : ℕ) : ℝ) / ((n₁ - (m₁ * n₂) % n₁ : ℕ) : ℝ) + 3 * (X₁ : ℝ) * L) :=
        hdrop.trans (Finset.sum_le_sum hsplit)
    _ = (∑ n₂ ∈ Finset.Icc 1 X₂, ((X₁ * n₁ : ℕ) : ℝ) / ((n₁ - (m₁ * n₂) % n₁ : ℕ) : ℝ)) +
          3 * (X₁ : ℝ) * (X₂ : ℝ) * L := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    _ ≤ 9 * (X₁ : ℝ) * (X₂ : ℝ) * L := by linarith

/-- Inner sum for `Σ₄` Half 2 (symmetric): fixed `r₂ = (m₂, n₂) ∈ ratSet X₁ X₂`,
`∑_{r₁ ∈ R, m₁ n₂ < m₂ n₁} (m₁ n₂) / (m₂ n₁ - m₁ n₂) ≤ 9 X₁ X₂ log(2 X₁ X₂)`. -/
private lemma sigma4_inner_right {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂)
    {r₂ : ℕ × ℕ} (hr₂ : r₂ ∈ ratSet X₁ X₂) :
    ∑ r₁ ∈ (ratSet X₁ X₂).filter (fun r₁ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ((r₁.1 * r₂.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ) ≤
      9 * (X₁ : ℝ) * (X₂ : ℝ) * Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ)) := by
  set m₂ := r₂.1
  set n₂ := r₂.2
  have hm₂_pos : 0 < m₂ := ratSet_pos_fst hr₂
  have hn₂_pos : 0 < n₂ := ratSet_pos_snd hr₂
  have hn₂_le : n₂ ≤ X₂ := ratSet_le_snd hr₂
  have hcop₂ : Nat.Coprime m₂ n₂ := ratSet_coprime hr₂
  have hX₁X₂ : 1 ≤ X₁ * X₂ := Nat.mul_pos hX₁ hX₂
  have hX₁X₂R : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast hX₁X₂
  set L := Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hdrop : ∑ r₁ ∈ (ratSet X₁ X₂).filter (fun r₁ => r₁.1 * n₂ < m₂ * r₁.2),
        ((r₁.1 * n₂ : ℕ) : ℝ) / ((m₂ * r₁.2 - r₁.1 * n₂ : ℕ) : ℝ) ≤
      ∑ n₁ ∈ Finset.Icc 1 X₂, ∑ m₁ ∈ Finset.Icc 1 (min X₁ ((m₂ * n₁ - 1) / n₂)),
        ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) := by
    have hsub : (ratSet X₁ X₂).filter (fun r₁ => r₁.1 * n₂ < m₂ * r₁.2) ⊆
        (Finset.Icc 1 X₂).biUnion
          (fun n₁ => (Finset.Icc 1 (min X₁ ((m₂ * n₁ - 1) / n₂))).image (fun m₁ => (m₁, n₁))) := by
      intro ⟨m₁, n₁⟩ hr₁
      obtain ⟨hR, hlt⟩ := Finset.mem_filter.mp hr₁
      dsimp only at hlt
      rw [Finset.mem_biUnion]
      refine ⟨n₁, Finset.mem_Icc.mpr ⟨ratSet_pos_snd hR, ratSet_le_snd hR⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨m₁, Finset.mem_Icc.mpr ⟨ratSet_pos_fst hR, le_min (ratSet_le_fst hR) ?_⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le hn₂_pos).mpr (by omega)
    have hterm : ∀ r₁ ∈ (ratSet X₁ X₂).filter (fun r₁ => r₁.1 * n₂ < m₂ * r₁.2),
        ((r₁.1 * n₂ : ℕ) : ℝ) / ((m₂ * r₁.2 - r₁.1 * n₂ : ℕ) : ℝ) ≤
        ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * r₁.2 - r₁.1 * n₂ : ℕ) : ℝ) := fun r₁ hr₁ => by
      have hm₁X : r₁.1 ≤ X₁ := ratSet_le_fst (Finset.mem_filter.mp hr₁).1
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right n₂ hm₁X) (Nat.cast_nonneg _)
    have hbi : ∑ p ∈ (Finset.Icc 1 X₂).biUnion
          (fun n₁ => (Finset.Icc 1 (min X₁ ((m₂ * n₁ - 1) / n₂))).image (fun m₁ => (m₁, n₁))),
          ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * p.2 - p.1 * n₂ : ℕ) : ℝ) =
        ∑ n₁ ∈ Finset.Icc 1 X₂, ∑ m₁ ∈ Finset.Icc 1 (min X₁ ((m₂ * n₁ - 1) / n₂)),
          ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.sum_image]
        intro a _ b _ h; exact congrArg Prod.fst h
      · intro n₁ _ n₁' _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
        exact hne (congrArg Prod.snd heq).symm
    exact ((Finset.sum_le_sum hterm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)).trans_eq hbi
  have hsplit : ∀ n₁ ∈ Finset.Icc 1 X₂,
      ∑ m₁ ∈ Finset.Icc 1 (min X₁ ((m₂ * n₁ - 1) / n₂)),
          ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) ≤
        ((X₁ * n₂ : ℕ) : ℝ) / (((m₂ * n₁ - 1) % n₂ + 1 : ℕ) : ℝ) + 3 * (X₁ : ℝ) * L := by
    intro n₁ hn₁
    have hn₁_pos : 0 < n₁ := (Finset.mem_Icc.mp hn₁).1
    have hprod_pos : 1 ≤ m₂ * n₁ := Nat.mul_pos hm₂_pos hn₁_pos
    set M₁ := (m₂ * n₁ - 1) / n₂
    set U := min X₁ M₁
    rcases eq_or_ne M₁ 0 with hM0 | hMpos
    · have hU0 : U = 0 := by simp [U, hM0]
      rw [hU0]; simp; positivity
    have hM1 : 1 ≤ M₁ := Nat.pos_of_ne_zero hMpos
    have hrem : m₂ * n₁ - M₁ * n₂ = (m₂ * n₁ - 1) % n₂ + 1 := by
      have hdiv := Nat.div_add_mod (m₂ * n₁ - 1) n₂
      have h1 : M₁ * n₂ + (m₂ * n₁ - 1) % n₂ = m₂ * n₁ - 1 := by rw [mul_comm]; exact hdiv
      omega
    have hnotmem : M₁ ∉ Finset.Icc 1 (min X₁ (M₁ - 1)) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; exact lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hsub_split : Finset.Icc 1 U ⊆ insert M₁ (Finset.Icc 1 (min X₁ (M₁ - 1))) := by
      intro m₁ hm₁
      rw [Finset.mem_Icc] at hm₁
      rw [Finset.mem_insert, Finset.mem_Icc]
      by_cases hEq : m₁ = M₁
      · exact Or.inl hEq
      · exact Or.inr ⟨hm₁.1, le_min (hm₁.2.trans (min_le_left _ _))
          (by have := hm₁.2.trans (min_le_right _ _); omega)⟩
    have hpart_le : ∑ m₁ ∈ Finset.Icc 1 U,
          ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) ≤
        ((X₁ * n₂ : ℕ) : ℝ) / (((m₂ * n₁ - 1) % n₂ + 1 : ℕ) : ℝ) +
          ∑ m₁ ∈ Finset.Icc 1 (min X₁ (M₁ - 1)),
            ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) := by
      calc ∑ m₁ ∈ Finset.Icc 1 U, ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ)
          ≤ ∑ m₁ ∈ insert M₁ (Finset.Icc 1 (min X₁ (M₁ - 1))),
              ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_split fun _ _ _ => by positivity
        _ = ((X₁ * n₂ : ℕ) : ℝ) / (((m₂ * n₁ - 1) % n₂ + 1 : ℕ) : ℝ) +
              ∑ m₁ ∈ Finset.Icc 1 (min X₁ (M₁ - 1)),
                ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) := by
            rw [Finset.sum_insert hnotmem, hrem]
    have hk_ge1 : ∑ m₁ ∈ Finset.Icc 1 (min X₁ (M₁ - 1)),
          ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) ≤ 3 * (X₁ : ℝ) * L := by
      have hterm2 : ∀ m₁ ∈ Finset.Icc 1 (min X₁ (M₁ - 1)),
          ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) ≤
            (X₁ : ℝ) * ((1 : ℝ) / ((min X₁ (M₁ - 1) - m₁ + 1 : ℕ) : ℝ)) := fun m₁ hm₁ => by
        have hm₁_lo : 1 ≤ m₁ := (Finset.mem_Icc.mp hm₁).1
        have hm₁_hi : m₁ ≤ min X₁ (M₁ - 1) := (Finset.mem_Icc.mp hm₁).2
        have hm₁_lt : m₁ < M₁ := lt_of_le_of_lt (hm₁_hi.trans (min_le_right _ _)) (by omega)
        have hk_pos : (0 : ℝ) < ((M₁ - m₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M₁ - m₁)
        have hn₂R : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂_pos
        have hden_pos : (0 : ℝ) < (((M₁ - m₁) * n₂ : ℕ) : ℝ) := by
          rw [Nat.cast_mul]; exact mul_pos hk_pos hn₂R
        have hden_le : (M₁ - m₁) * n₂ ≤ m₂ * n₁ - m₁ * n₂ := by
          have : M₁ * n₂ = m₁ * n₂ + (M₁ - m₁) * n₂ := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hm₁_lt.le]
          have hMn : M₁ * n₂ < m₂ * n₁ := by omega
          omega
        have h1 : ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ) ≤
            (X₁ : ℝ) * ((1 : ℝ) / ((M₁ - m₁ : ℕ) : ℝ)) := by
          calc ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ)
              ≤ ((X₁ * n₂ : ℕ) : ℝ) / (((M₁ - m₁) * n₂ : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos (by exact_mod_cast hden_le)
            _ = (X₁ : ℝ) * ((1 : ℝ) / ((M₁ - m₁ : ℕ) : ℝ)) := by
                push_cast; field_simp [hn₂R.ne', hk_pos.ne']
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        have hle : min X₁ (M₁ - 1) - m₁ + 1 ≤ M₁ - m₁ := by
          have : min X₁ (M₁ - 1) ≤ M₁ - 1 := min_le_right _ _; omega
        exact one_div_le_one_div_of_le
          (by exact_mod_cast (by omega : 0 < min X₁ (M₁ - 1) - m₁ + 1)) (by exact_mod_cast hle)
      have himg : (Finset.Icc 1 (min X₁ (M₁ - 1))).image (fun m₁ => min X₁ (M₁ - 1) - m₁ + 1) ⊆
          Finset.Icc 1 X₁ := by
        intro k hk
        obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hk
        rw [Finset.mem_Icc] at hm₁ ⊢
        have : min X₁ (M₁ - 1) ≤ X₁ := min_le_left _ _; omega
      have hinj : Set.InjOn (fun m₁ => min X₁ (M₁ - 1) - m₁ + 1)
          (Finset.Icc 1 (min X₁ (M₁ - 1)) : Set ℕ) := by
        intro a ha b hb heq
        rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at heq; omega
      have hH1 : ∑ k ∈ Finset.Icc 1 X₁, (1 : ℝ) / (k : ℝ) ≤ 3 * L := by
        simpa [L, Nat.cast_mul, mul_assoc] using
          sum_inv_Icc_le_three_log_two_mul hX₁X₂ (Nat.le_mul_of_pos_right X₁ hX₂)
      calc ∑ m₁ ∈ Finset.Icc 1 (min X₁ (M₁ - 1)), ((X₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ - m₁ * n₂ : ℕ) : ℝ)
          ≤ ∑ m₁ ∈ Finset.Icc 1 (min X₁ (M₁ - 1)),
              (X₁ : ℝ) * ((1 : ℝ) / ((min X₁ (M₁ - 1) - m₁ + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm2
        _ = (X₁ : ℝ) * ∑ m₁ ∈ Finset.Icc 1 (min X₁ (M₁ - 1)),
              (1 : ℝ) / ((min X₁ (M₁ - 1) - m₁ + 1 : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
        _ = (X₁ : ℝ) * ∑ k ∈ (Finset.Icc 1 (min X₁ (M₁ - 1))).image
              (fun m₁ => min X₁ (M₁ - 1) - m₁ + 1), (1 : ℝ) / (k : ℝ) := by
            rw [Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj]
        _ ≤ (X₁ : ℝ) * ∑ k ∈ Finset.Icc 1 X₁, (1 : ℝ) / (k : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity) (Nat.cast_nonneg _)
        _ ≤ (X₁ : ℝ) * (3 * L) := mul_le_mul_of_nonneg_left hH1 (Nat.cast_nonneg _)
        _ = 3 * (X₁ : ℝ) * L := by ring
    linarith
  have hk0_sum : ∑ n₁ ∈ Finset.Icc 1 X₂,
        ((X₁ * n₂ : ℕ) : ℝ) / (((m₂ * n₁ - 1) % n₂ + 1 : ℕ) : ℝ) ≤ 6 * (X₁ : ℝ) * (X₂ : ℝ) * L := by
    have hmaps : ∀ n₁ ∈ Finset.Icc 1 X₂, (m₂ * n₁ - 1) % n₂ + 1 ∈ Finset.Icc 1 n₂ := fun n₁ _ => by
      have hlt : (m₂ * n₁ - 1) % n₂ < n₂ := Nat.mod_lt _ hn₂_pos
      rw [Finset.mem_Icc]; omega
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.Icc 1 X₂) (t := Finset.Icc 1 n₂)
      (g := fun n₁ => (m₂ * n₁ - 1) % n₂ + 1)
      (f := fun n₁ => ((X₁ * n₂ : ℕ) : ℝ) / (((m₂ * n₁ - 1) % n₂ + 1 : ℕ) : ℝ)) hmaps
    rw [← hfib]
    have hfiber : ∀ d ∈ Finset.Icc 1 n₂,
        ∑ n₁ ∈ (Finset.Icc 1 X₂).filter (fun n₁ => (m₂ * n₁ - 1) % n₂ + 1 = d),
            ((X₁ * n₂ : ℕ) : ℝ) / (((m₂ * n₁ - 1) % n₂ + 1 : ℕ) : ℝ) ≤
          ((X₂ / n₂ + 1 : ℕ) : ℝ) * (((X₁ * n₂ : ℕ) : ℝ) / (d : ℝ)) := fun d hd => by
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hfilt_sub : (Finset.Icc 1 X₂).filter (fun n₁ => (m₂ * n₁ - 1) % n₂ + 1 = d) ⊆
          (Finset.Icc 1 X₂).filter (fun n₁ => (m₂ * n₁) % n₂ = d % n₂) := by
        intro n₁ hn₁
        obtain ⟨hn₁I, heq⟩ := Finset.mem_filter.mp hn₁
        have hn₁_pos : 0 < n₁ := (Finset.mem_Icc.mp hn₁I).1
        have hprod_pos : 1 ≤ m₂ * n₁ := Nat.mul_pos hm₂_pos hn₁_pos
        refine Finset.mem_filter.mpr ⟨hn₁I, ?_⟩
        have hadd : m₂ * n₁ = (m₂ * n₁ - 1) + 1 := (Nat.sub_add_cancel hprod_pos).symm
        rw [hadd, Nat.add_mod, show (m₂ * n₁ - 1) % n₂ = d - 1 by omega]
        by_cases h1 : n₂ = 1
        · rw [h1, Nat.mod_one, Nat.mod_one]
        · rw [Nat.mod_eq_of_lt (by omega : 1 < n₂), Nat.sub_add_cancel hd1]
      have hcard : ((Finset.Icc 1 X₂).filter (fun n₁ => (m₂ * n₁ - 1) % n₂ + 1 = d)).card ≤ X₂ / n₂ + 1 :=
        (Finset.card_le_card hfilt_sub).trans (card_Icc_mul_mod_le hn₂_pos hcop₂ X₂ (d % n₂))
      calc ∑ n₁ ∈ (Finset.Icc 1 X₂).filter (fun n₁ => (m₂ * n₁ - 1) % n₂ + 1 = d),
              ((X₁ * n₂ : ℕ) : ℝ) / (((m₂ * n₁ - 1) % n₂ + 1 : ℕ) : ℝ)
          = ∑ _n₁ ∈ (Finset.Icc 1 X₂).filter (fun n₁ => (m₂ * n₁ - 1) % n₂ + 1 = d),
              ((X₁ * n₂ : ℕ) : ℝ) / (d : ℝ) :=
            Finset.sum_congr rfl fun n₁ hn₁ => by rw [(Finset.mem_filter.mp hn₁).2]
        _ = (((Finset.Icc 1 X₂).filter (fun n₁ => (m₂ * n₁ - 1) % n₂ + 1 = d)).card : ℝ) *
              (((X₁ * n₂ : ℕ) : ℝ) / (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((X₂ / n₂ + 1 : ℕ) : ℝ) * (((X₁ * n₂ : ℕ) : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hmul_le : ((X₂ / n₂ + 1 : ℕ) : ℝ) * (n₂ : ℝ) ≤ 2 * (X₂ : ℝ) := by
      have hnat : (X₂ / n₂ + 1) * n₂ ≤ 2 * X₂ := by
        rw [Nat.add_mul, one_mul]
        have := Nat.div_mul_le_self X₂ n₂; omega
      exact_mod_cast hnat
    have hHn₂ : ∑ d ∈ Finset.Icc 1 n₂, (1 : ℝ) / (d : ℝ) ≤ 3 * L := by
      simpa [L, Nat.cast_mul, mul_assoc] using
        sum_inv_Icc_le_three_log_two_mul hX₁X₂ (hn₂_le.trans (Nat.le_mul_of_pos_left X₂ hX₁))
    calc ∑ d ∈ Finset.Icc 1 n₂,
            ∑ n₁ ∈ (Finset.Icc 1 X₂).filter (fun n₁ => (m₂ * n₁ - 1) % n₂ + 1 = d),
              ((X₁ * n₂ : ℕ) : ℝ) / (((m₂ * n₁ - 1) % n₂ + 1 : ℕ) : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 n₂, ((X₂ / n₂ + 1 : ℕ) : ℝ) * (((X₁ * n₂ : ℕ) : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum hfiber
      _ = ((X₁ : ℝ) * (((X₂ / n₂ + 1 : ℕ) : ℝ) * (n₂ : ℝ))) * ∑ d ∈ Finset.Icc 1 n₂, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by push_cast; ring
      _ ≤ ((X₁ : ℝ) * (2 * (X₂ : ℝ))) * (3 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmul_le (Nat.cast_nonneg _)) hHn₂
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 6 * (X₁ : ℝ) * (X₂ : ℝ) * L := by ring
  calc ∑ r₁ ∈ (ratSet X₁ X₂).filter (fun r₁ => r₁.1 * n₂ < m₂ * r₁.2),
          ((r₁.1 * n₂ : ℕ) : ℝ) / ((m₂ * r₁.2 - r₁.1 * n₂ : ℕ) : ℝ)
      ≤ ∑ n₁ ∈ Finset.Icc 1 X₂,
          (((X₁ * n₂ : ℕ) : ℝ) / (((m₂ * n₁ - 1) % n₂ + 1 : ℕ) : ℝ) + 3 * (X₁ : ℝ) * L) :=
        hdrop.trans (Finset.sum_le_sum hsplit)
    _ = (∑ n₁ ∈ Finset.Icc 1 X₂, ((X₁ * n₂ : ℕ) : ℝ) / (((m₂ * n₁ - 1) % n₂ + 1 : ℕ) : ℝ)) +
          3 * (X₁ : ℝ) * (X₂ : ℝ) * L := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    _ ≤ 9 * (X₁ : ℝ) * (X₂ : ℝ) * L := by linarith

/-- **Rational `Σ₄` Bound (`companion` Prop. 1.2 Step 3):**
For all `1 ≤ X₁`, `1 ≤ X₂` and arbitrary `c : ℕ × ℕ → ℂ`,
`∑_{r₁ < r₂} ‖c r₁‖ ‖c r₂‖ / (√(r₂/r₁) log(r₂/r₁)) ≤ 9 X₁ X₂ log(2 X₁ X₂) C₂`. -/
theorem rat_sigma4_bound {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) (c : ℕ × ℕ → ℂ) :
    ∑ r₁ ∈ ratSet X₁ X₂,
      ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖c r₁‖ * ‖c r₂‖ / (Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁)) ≤
      9 * (X₁ : ℝ) * (X₂ : ℝ) * Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ)) * ratDiag X₁ X₂ c := by
  set R := ratSet X₁ X₂
  set L := Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))
  have hpt : ∀ r₁ ∈ R, ∀ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
      ‖c r₁‖ * ‖c r₂‖ / (Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁)) ≤
        (1 / 2 : ℝ) * (‖c r₁‖ ^ 2 * (((r₂.1 * r₁.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ))) +
        (1 / 2 : ℝ) * (‖c r₂‖ ^ 2 * (((r₁.1 * r₂.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ))) := by
    intro r₁ hr₁ r₂ hr₂
    obtain ⟨hr₂R, hlt⟩ := Finset.mem_filter.mp hr₂
    set A := r₂.1 * r₁.2
    set B := r₁.1 * r₂.2
    have hBpos : 0 < B := Nat.mul_pos (ratSet_pos_fst hr₁) (ratSet_pos_snd hr₂R)
    have hratio : ratVal r₂ / ratVal r₁ = (A : ℝ) / (B : ℝ) := by
      unfold ratVal
      have h1 : (0 : ℝ) < (r₁.1 : ℝ) := Nat.cast_pos.mpr (ratSet_pos_fst hr₁)
      have h2 : (0 : ℝ) < (r₁.2 : ℝ) := Nat.cast_pos.mpr (ratSet_pos_snd hr₁)
      have h3 : (0 : ℝ) < (r₂.2 : ℝ) := Nat.cast_pos.mpr (ratSet_pos_snd hr₂R)
      simp only [A, B, Nat.cast_mul]; field_simp [h1.ne', h2.ne', h3.ne']
    rw [hratio]
    have hlog_bd := inv_sqrt_mul_log_rat_le hBpos hlt
    have hdiff_pos : (0 : ℝ) < ((A - B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < A - B)
    have hamgm : ‖c r₁‖ * ‖c r₂‖ * Real.sqrt ((B : ℝ) * (A : ℝ)) ≤
        (1 / 2 : ℝ) * (‖c r₁‖ ^ 2 * (A : ℝ)) + (1 / 2 : ℝ) * (‖c r₂‖ ^ 2 * (B : ℝ)) := by
      have hsq : 0 ≤ (‖c r₁‖ * Real.sqrt (A : ℝ) - ‖c r₂‖ * Real.sqrt (B : ℝ)) ^ 2 := sq_nonneg _
      have hmul : (‖c r₁‖ * Real.sqrt (A : ℝ)) * (‖c r₂‖ * Real.sqrt (B : ℝ)) =
          ‖c r₁‖ * ‖c r₂‖ * Real.sqrt ((B : ℝ) * (A : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg B)]; ring
      have hsA : (‖c r₁‖ * Real.sqrt (A : ℝ)) ^ 2 = ‖c r₁‖ ^ 2 * (A : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg A)]
      have hsB : (‖c r₂‖ * Real.sqrt (B : ℝ)) ^ 2 = ‖c r₂‖ ^ 2 * (B : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg B)]
      nlinarith
    calc ‖c r₁‖ * ‖c r₂‖ / (Real.sqrt ((A : ℝ) / (B : ℝ)) * Real.log ((A : ℝ) / (B : ℝ)))
        = (‖c r₁‖ * ‖c r₂‖) * (1 / (Real.sqrt ((A : ℝ) / (B : ℝ)) * Real.log ((A : ℝ) / (B : ℝ)))) := by ring
      _ ≤ (‖c r₁‖ * ‖c r₂‖) * (Real.sqrt ((B : ℝ) * (A : ℝ)) / ((A - B : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_bd (by positivity)
      _ = (‖c r₁‖ * ‖c r₂‖ * Real.sqrt ((B : ℝ) * (A : ℝ))) / ((A - B : ℕ) : ℝ) := by ring
      _ ≤ ((1 / 2 : ℝ) * (‖c r₁‖ ^ 2 * (A : ℝ)) + (1 / 2 : ℝ) * (‖c r₂‖ ^ 2 * (B : ℝ))) / ((A - B : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hamgm hdiff_pos.le
      _ = (1 / 2 : ℝ) * (‖c r₁‖ ^ 2 * ((A : ℝ) / ((A - B : ℕ) : ℝ))) +
          (1 / 2 : ℝ) * (‖c r₂‖ ^ 2 * ((B : ℝ) / ((A - B : ℕ) : ℝ))) := by ring
  have hswap : ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖c r₂‖ ^ 2 * (((r₁.1 * r₂.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ)) =
      ∑ r₂ ∈ R, ‖c r₂‖ ^ 2 * ∑ r₁ ∈ R.filter (fun r₁ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ((r₁.1 * r₂.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ) := by
    have h1 : ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          ‖c r₂‖ ^ 2 * (((r₁.1 * r₂.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ)) =
        ∑ r₂ ∈ R, ∑ r₁ ∈ R.filter (fun r₁ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          ‖c r₂‖ ^ 2 * (((r₁.1 * r₂.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ)) := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [h1]
    exact Finset.sum_congr rfl fun r₂ _ => (Finset.mul_sum _ _ _).symm
  have hhalf1 : ∑ r₁ ∈ R, ‖c r₁‖ ^ 2 * ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ((r₂.1 * r₁.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ) ≤
      9 * (X₁ : ℝ) * (X₂ : ℝ) * L * ratDiag X₁ X₂ c := by
    calc ∑ r₁ ∈ R, ‖c r₁‖ ^ 2 * ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
            ((r₂.1 * r₁.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ)
        ≤ ∑ r₁ ∈ R, ‖c r₁‖ ^ 2 * (9 * (X₁ : ℝ) * (X₂ : ℝ) * L) :=
          Finset.sum_le_sum fun r₁ hr₁ => mul_le_mul_of_nonneg_left (sigma4_inner_left hX₁ hX₂ hr₁) (sq_nonneg _)
      _ = 9 * (X₁ : ℝ) * (X₂ : ℝ) * L * ratDiag X₁ X₂ c := by rw [← Finset.sum_mul, mul_comm]; rfl
  have hhalf2 : ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖c r₂‖ ^ 2 * (((r₁.1 * r₂.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ)) ≤
      9 * (X₁ : ℝ) * (X₂ : ℝ) * L * ratDiag X₁ X₂ c := by
    rw [hswap]
    calc ∑ r₂ ∈ R, ‖c r₂‖ ^ 2 * ∑ r₁ ∈ R.filter (fun r₁ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
            ((r₁.1 * r₂.2 : ℕ) : ℝ) / ((r₂.1 * r₁.2 - r₁.1 * r₂.2 : ℕ) : ℝ)
        ≤ ∑ r₂ ∈ R, ‖c r₂‖ ^ 2 * (9 * (X₁ : ℝ) * (X₂ : ℝ) * L) :=
          Finset.sum_le_sum fun r₂ hr₂ => mul_le_mul_of_nonneg_left (sigma4_inner_right hX₁ hX₂ hr₂) (sq_nonneg _)
      _ = 9 * (X₁ : ℝ) * (X₂ : ℝ) * L * ratDiag X₁ X₂ c := by rw [← Finset.sum_mul, mul_comm]; rfl
  have hsum := Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => hpt r₁ hr₁ r₂ hr₂
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `rat_sigma4_bound` instantiated at `X₁ = 3, X₂ = 2`. -/
example :
    ∑ r₁ ∈ ratSet 3 2,
      ∑ r₂ ∈ (ratSet 3 2).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖(1 : ℂ)‖ * ‖(1 : ℂ)‖ / (Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁)) ≤
      9 * (3 : ℝ) * (2 : ℝ) * Real.log (2 * (3 : ℝ) * (2 : ℝ)) * ratDiag 3 2 (fun _ => 1) :=
  rat_sigma4_bound (X₁ := 3) (X₂ := 2) (by norm_num) (by norm_num) (fun _ => 1)

end MicroWindow.RationalMVT
