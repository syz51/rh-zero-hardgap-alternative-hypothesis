/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.RatLG_Aux

/-!
# companion Theorem 3(2) — Rational Landau–Gonek `Σ₃` Part 1 (`S₃₁` Bound)

Pure-Mathlib nearest-prime-power decomposition for reduced rational ratios `y = (m₂ n₁) / (m₁ n₂)`
and the complete `S₃₁` bound of `companion` Proposition 1.2 Step 4:
1. `qRat`, `sRat`, `isNearPP`, and `nearPP_props` (reusing `distNearestPrimePow_rat_cases`).
2. `sigma3_inner_S31`: for fixed `r₁ ∈ ratSet X₁ X₂`,
   `∑_{r₂ > r₁, isNearPP r₁ r₂} (m₁ n₂ log(2 q)) / |s| ≤ 23040 X₁ X₂ L_X²`
   via `d = gcd(q, n₁)` coprime residue counting (`|s| < n₁`), quotient-class injection (`|s| ≥ n₁`),
   and dyadic Chebyshev prime-power summation (`sum_primePow_log_div_le`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Real Finset

namespace MicroWindow.RationalMVT

noncomputable section

/-! ## 1. Nearest-Integer Decomposition of `ratVal r₂ / ratVal r₁` -/

/-- Nearest integer `q = ⌊(m₂ n₁ + ⌊m₁ n₂ / 2⌋) / (m₁ n₂)⌋` to `ratVal r₂ / ratVal r₁`. -/
def qRat (r₁ r₂ : ℕ × ℕ) : ℕ :=
  (r₂.1 * r₁.2 + (r₁.1 * r₂.2) / 2) / (r₁.1 * r₂.2)

/-- Signed remainder `s = m₂ n₁ - q * m₁ n₂ ∈ ℤ`. -/
def sRat (r₁ r₂ : ℕ × ℕ) : ℤ :=
  ((r₂.1 * r₁.2 : ℕ) : ℤ) - (qRat r₁ r₂ : ℤ) * ((r₁.1 * r₂.2 : ℕ) : ℤ)

/-- Near-prime-power predicate: nearest integer `q` is a prime power and `s ≠ 0`. -/
def isNearPP (r₁ r₂ : ℕ × ℕ) : Prop :=
  IsPrimePow (qRat r₁ r₂) ∧ sRat r₁ r₂ ≠ 0

lemma ratVal_div_eq {X₁ X₂ : ℕ} {r₁ r₂ : ℕ × ℕ}
    (hr₁ : r₁ ∈ ratSet X₁ X₂) (hr₂ : r₂ ∈ ratSet X₁ X₂) :
    ratVal r₂ / ratVal r₁ = ((r₂.1 * r₁.2 : ℕ) : ℝ) / ((r₁.1 * r₂.2 : ℕ) : ℝ) := by
  unfold ratVal
  have h1 : (0 : ℝ) < (r₁.1 : ℝ) := Nat.cast_pos.mpr (ratSet_pos_fst hr₁)
  have h2 : (0 : ℝ) < (r₁.2 : ℝ) := Nat.cast_pos.mpr (ratSet_pos_snd hr₁)
  have h3 : (0 : ℝ) < (r₂.2 : ℝ) := Nat.cast_pos.mpr (ratSet_pos_snd hr₂)
  rw [Nat.cast_mul, Nat.cast_mul]
  field_simp [h1.ne', h2.ne', h3.ne']

/-- Structural properties in the near-prime-power regime (`isNearPP r₁ r₂`). -/
lemma nearPP_props {X₁ X₂ : ℕ} {r₁ r₂ : ℕ × ℕ}
    (hr₁ : r₁ ∈ ratSet X₁ X₂) (hr₂ : r₂ ∈ ratSet X₁ X₂)
    (hlt : r₁.1 * r₂.2 < r₂.1 * r₁.2) (hnear : isNearPP r₁ r₂) :
    2 ≤ qRat r₁ r₂ ∧
    1 ≤ (sRat r₁ r₂).natAbs ∧
    2 * (sRat r₁ r₂).natAbs ≤ r₁.1 * r₂.2 ∧
    qRat r₁ r₂ * (r₁.1 * r₂.2) ≤ 2 * (r₂.1 * r₁.2) ∧
    qRat r₁ r₂ ≤ 2 * X₁ * X₂ ∧
    (sRat r₁ r₂).natAbs ≤ X₁ * X₂ ∧
    ((sRat r₁ r₂).natAbs : ℝ) / ((r₁.1 * r₂.2 : ℕ) : ℝ) ≤
      HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) ∧
    ratVal r₂ / ratVal r₁ ≤ 2 * (qRat r₁ r₂ : ℝ) := by
  set A := r₂.1 * r₁.2
  set B := r₁.1 * r₂.2
  have hB1 : 1 ≤ B := Nat.mul_pos (ratSet_pos_fst hr₁) (ratSet_pos_snd hr₂)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  have hcases := HardGapBarrier1.LandauGonek.distNearestPrimePow_rat_cases hB1 hlt
  have hq2 : 2 ≤ qRat r₁ r₂ := hnear.1.two_le
  have hs_pos : 1 ≤ (sRat r₁ r₂).natAbs := Int.natAbs_pos.mpr hnear.2
  have hs_abs : |(sRat r₁ r₂ : ℝ)| ≤ (B : ℝ) / 2 := hcases.2.1
  have hs_nat : 2 * (sRat r₁ r₂).natAbs ≤ B := by
    have h1 : ((sRat r₁ r₂).natAbs : ℝ) = |(sRat r₁ r₂ : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have h2 : (2 * (sRat r₁ r₂).natAbs : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast h2
  have hqB_le : qRat r₁ r₂ * B ≤ 2 * A := by
    have hs_eq : (sRat r₁ r₂ : ℝ) = (A : ℝ) - (qRat r₁ r₂ : ℝ) * (B : ℝ) := by
      simp [sRat, A, B]
    have hs_lo : -((B : ℝ) / 2) ≤ (sRat r₁ r₂ : ℝ) := (abs_le.mp hs_abs).1
    have hq2R : (2 : ℝ) ≤ (qRat r₁ r₂ : ℝ) := by exact_mod_cast hq2
    have h1 : (qRat r₁ r₂ : ℝ) * (B : ℝ) ≤ (A : ℝ) + (B : ℝ) / 2 := by linarith
    have h2 : (qRat r₁ r₂ : ℝ) * (B : ℝ) ≤ 2 * (A : ℝ) := by nlinarith
    exact_mod_cast h2
  have hA_le : A ≤ X₁ * X₂ := Nat.mul_le_mul (ratSet_le_fst hr₂) (ratSet_le_snd hr₁)
  have hB_le : B ≤ X₁ * X₂ := Nat.mul_le_mul (ratSet_le_fst hr₁) (ratSet_le_snd hr₂)
  have hq_le : qRat r₁ r₂ ≤ 2 * X₁ * X₂ := by
    have h1 : qRat r₁ r₂ ≤ qRat r₁ r₂ * B := Nat.le_mul_of_pos_right _ hB1
    nlinarith
  have hs_le : (sRat r₁ r₂).natAbs ≤ X₁ * X₂ := by omega
  have hdist : ((sRat r₁ r₂).natAbs : ℝ) / (B : ℝ) ≤
      HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) := by
    rw [ratVal_div_eq hr₁ hr₂]
    have hcast : ((sRat r₁ r₂).natAbs : ℝ) = |(sRat r₁ r₂ : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hcast]
    rcases hcases.2.2 with ⟨_, _, hd⟩ | h12
    · exact hd
    · exact ((div_le_iff₀ hBpos).mpr (by linarith)).trans h12
  have hy_le : ratVal r₂ / ratVal r₁ ≤ 2 * (qRat r₁ r₂ : ℝ) := by
    rw [ratVal_div_eq hr₁ hr₂, div_le_iff₀ hBpos]
    have hs_eq : (sRat r₁ r₂ : ℝ) = (A : ℝ) - (qRat r₁ r₂ : ℝ) * (B : ℝ) := by
      simp [sRat, A, B]
    have hs_hi : (sRat r₁ r₂ : ℝ) ≤ (B : ℝ) / 2 := (abs_le.mp hs_abs).2
    have hq2R : (2 : ℝ) ≤ (qRat r₁ r₂ : ℝ) := by exact_mod_cast hq2
    nlinarith
  exact ⟨hq2, hs_pos, hs_nat, hqB_le, hq_le, hs_le, hdist, hy_le⟩

/-! ## 2. Signed-Integer Equality Helper -/

lemma int_eq_of_sign_natAbs {a b : ℤ}
    (hsign : (0 < a ↔ 0 < b)) (habs : a.natAbs = b.natAbs) : a = b := by
  rcases lt_or_ge 0 a with h1 | h1
  · have h2 : 0 < b := hsign.mp h1
    have hcast : (a.natAbs : ℤ) = (b.natAbs : ℤ) := by exact_mod_cast habs
    rw [Int.natAbs_of_nonneg h1.le, Int.natAbs_of_nonneg h2.le] at hcast; exact hcast
  · have h2 : b ≤ 0 := not_lt.mp (fun h => not_lt.mpr h1 (hsign.mpr h))
    have hcast : (a.natAbs : ℤ) = (b.natAbs : ℤ) := by exact_mod_cast habs
    rw [Int.ofNat_natAbs_of_nonpos h1, Int.ofNat_natAbs_of_nonpos h2] at hcast; linarith

lemma mod_eq_sub_mod_of_add_mod_zero {a b n : ℕ} (hn : 0 < n) (h : (a + b) % n = 0) :
    a % n = (n - b % n) % n := by
  have ha : a % n < n := Nat.mod_lt a hn
  have hb : b % n < n := Nat.mod_lt b hn
  have hsum : (a % n + b % n) % n = 0 := by rw [← Nat.add_mod]; exact h
  rcases eq_or_ne (b % n) 0 with hb0 | hbpos
  · rw [hb0, add_zero, Nat.mod_eq_of_lt ha] at hsum
    rw [hsum, hb0, Nat.sub_zero, Nat.mod_self]
  · have hsum_ne : a % n + b % n ≠ 0 := by omega
    have hdvd : n ∣ a % n + b % n := Nat.dvd_of_mod_eq_zero hsum
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : k = 1 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hk; omega
      · by_contra hne
        have : 2 ≤ k := by omega
        have : 2 * n ≤ n * k := by nlinarith
        omega
    rw [hk1, mul_one] at hk
    have ha_eq : a % n = n - b % n := by omega
    rw [ha_eq, Nat.mod_eq_of_lt (by omega : n - b % n < n)]

/-! ## 3. `S₃₁` Inner Bound (Fixed `r₁`, Fixed Prime Power `q`, then Sum over `q`) -/

private lemma sigma3_S31_fixed_q {X₁ X₂ q : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂)
    (hq2 : 2 ≤ q) {r₁ : ℕ × ℕ} (hr₁ : r₁ ∈ ratSet X₁ X₂) :
    ∑ r₂ ∈ ((ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂)).filter
        (fun r₂ => qRat r₁ r₂ = q),
        ((r₁.1 * r₂.2 : ℕ) : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) ≤
      36 * ((X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ)) * Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ)) := by
  set m₁ := r₁.1
  set n₁ := r₁.2
  have hm₁_pos : 0 < m₁ := ratSet_pos_fst hr₁
  have hn₁_pos : 0 < n₁ := ratSet_pos_snd hr₁
  have hn₁_le : n₁ ≤ X₂ := ratSet_le_snd hr₁
  have hcop₁ : Nat.Coprime m₁ n₁ := ratSet_coprime hr₁
  have hq_pos : 0 < q := by omega
  have hX₁X₂ : 1 ≤ X₁ * X₂ := Nat.mul_pos hX₁ hX₂
  have hX₁X₂R : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast hX₁X₂
  set L := Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  set N₂ := min X₂ ((2 * X₁ * n₁) / (m₁ * q))
  have hN₂_le_X₂ : N₂ ≤ X₂ := min_le_left _ _
  have hN₂_prod : m₁ * q * N₂ ≤ 2 * X₁ * n₁ := by
    have h1 : N₂ ≤ (2 * X₁ * n₁) / (m₁ * q) := min_le_right _ _
    exact (Nat.mul_le_mul_left (m₁ * q) h1).trans (Nat.mul_div_le _ _)
  have hN₂_r1 : (m₁ : ℝ) * (N₂ : ℝ) ^ 2 / (n₁ : ℝ) ≤ 2 * (X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ) := by
    have h1 : (m₁ : ℝ) * (q : ℝ) * (N₂ : ℝ) ≤ 2 * (X₁ : ℝ) * (n₁ : ℝ) := by exact_mod_cast hN₂_prod
    have h2 : (N₂ : ℝ) ≤ (X₂ : ℝ) := by exact_mod_cast hN₂_le_X₂
    have hn₁R : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁_pos
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    rw [div_le_div_iff₀ hn₁R hqR]
    have hmul := mul_le_mul h1 h2 (Nat.cast_nonneg N₂) (by positivity)
    linarith
  have hN₂_r2 : (m₁ : ℝ) * (N₂ : ℝ) ≤ 2 * (X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ) := by
    have h1 : (m₁ : ℝ) * (q : ℝ) * (N₂ : ℝ) ≤ 2 * (X₁ : ℝ) * (n₁ : ℝ) := by exact_mod_cast hN₂_prod
    have h2 : (n₁ : ℝ) ≤ (X₂ : ℝ) := by exact_mod_cast hn₁_le
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    rw [le_div_iff₀ hqR]
    nlinarith [Nat.cast_nonneg (α := ℝ) X₁]
  set Fq := ((ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂)).filter
    (fun r₂ => qRat r₁ r₂ = q)
  have hFq_n₂ : ∀ r₂ ∈ Fq, 1 ≤ r₂.2 ∧ r₂.2 ≤ N₂ := fun r₂ hr₂ => by
    obtain ⟨hM₁, hqq⟩ := Finset.mem_filter.mp hr₂
    obtain ⟨hr₂R, hlt, hnear⟩ := Finset.mem_filter.mp hM₁
    have hp := nearPP_props hr₁ hr₂R hlt hnear
    have hqB : q * (m₁ * r₂.2) ≤ 2 * (r₂.1 * n₁) := hqq ▸ hp.2.2.2.1
    have hle_X : 2 * (r₂.1 * n₁) ≤ 2 * X₁ * n₁ := by
      have : r₂.1 ≤ X₁ := ratSet_le_fst hr₂R; nlinarith
    have hdiv : r₂.2 ≤ (2 * X₁ * n₁) / (m₁ * q) := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hm₁_pos hq_pos)]
      nlinarith
    exact ⟨ratSet_pos_snd hr₂R, le_min (ratSet_le_snd hr₂R) hdiv⟩
  -- Split Fq into |s| < n₁ and |s| ≥ n₁
  rw [← Finset.sum_filter_add_sum_filter_not Fq (fun r₂ => (sRat r₁ r₂).natAbs < n₁)]
  -- Part A: 0 < |s| < n₁ via d = gcd(q, n₁) coprime residue counting
  have hsmall : ∑ r₂ ∈ Fq.filter (fun r₂ => (sRat r₁ r₂).natAbs < n₁),
        ((m₁ * r₂.2 : ℕ) : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) ≤
      24 * ((X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ)) * L := by
    set Fs := Fq.filter (fun r₂ => (sRat r₁ r₂).natAbs < n₁)
    set d := Nat.gcd q n₁
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right q hn₁_pos
    set q' := q / d
    set n₁' := n₁ / d
    have hdq : d * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n₁)
    have hdn₁ : d * n₁' = n₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right q n₁)
    have hn₁'_pos : 0 < n₁' := by
      have : d ≤ n₁ := Nat.le_of_dvd hn₁_pos (Nat.gcd_dvd_right q n₁)
      exact Nat.div_pos this hd_pos
    have hcop_qn : Nat.Coprime (q' * m₁) n₁' := by
      have h1 : Nat.Coprime q' n₁' := Nat.coprime_div_gcd_div_gcd hd_pos
      have h2 : Nat.Coprime m₁ n₁' := hcop₁.coprime_dvd_right ⟨d, by rw [mul_comm]; exact hdn₁.symm⟩
      exact h1.mul_left h2
    set pairs : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.Icc 1 n₁'
    set ψ : ℕ × ℕ → Bool × ℕ := fun r₂ => (decide (0 < sRat r₁ r₂), (sRat r₁ r₂).natAbs / d)
    have hd_dvd_s : ∀ r₂ ∈ Fs, d ∣ (sRat r₁ r₂).natAbs := fun r₂ hr₂ => by
      obtain ⟨hFq_mem, _⟩ := Finset.mem_filter.mp hr₂
      have hqq : qRat r₁ r₂ = q := (Finset.mem_filter.mp hFq_mem).2
      have hs_eq : sRat r₁ r₂ = (r₂.1 : ℤ) * (n₁ : ℤ) - (q : ℤ) * (m₁ : ℤ) * (r₂.2 : ℤ) := by
        simp only [sRat, hqq]; push_cast; ring
      have hdvd_z : (d : ℤ) ∣ sRat r₁ r₂ := by
        rw [hs_eq]
        refine dvd_sub (dvd_mul_of_dvd_right ?_ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _)
        · exact_mod_cast Nat.gcd_dvd_right q n₁
        · exact_mod_cast Nat.gcd_dvd_left q n₁
      exact Int.natCast_dvd.mp hdvd_z
    have hmaps : ∀ r₂ ∈ Fs, ψ r₂ ∈ pairs := fun r₂ hr₂ => by
      obtain ⟨hFq_mem, hs_lt⟩ := Finset.mem_filter.mp hr₂
      obtain ⟨hM₁, _⟩ := Finset.mem_filter.mp hFq_mem
      obtain ⟨hr₂R, hlt, hnear⟩ := Finset.mem_filter.mp hM₁
      have hs_pos : 1 ≤ (sRat r₁ r₂).natAbs := (nearPP_props hr₁ hr₂R hlt hnear).2.1
      have hdvd := hd_dvd_s r₂ hr₂
      have ht_pos : 1 ≤ (sRat r₁ r₂).natAbs / d :=
        Nat.div_pos (Nat.le_of_dvd hs_pos hdvd) hd_pos
      have ht_le : (sRat r₁ r₂).natAbs / d ≤ n₁' := Nat.div_le_div_right hs_lt.le
      simp only [pairs, ψ, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
      exact ⟨ht_pos, ht_le⟩
    have hfiber_card : ∀ p ∈ pairs, ((Fs.filter (fun r₂ => ψ r₂ = p)).card : ℝ) ≤
        ((N₂ / n₁' + 1 : ℕ) : ℝ) := fun ⟨b, t⟩ _ => by
      set target : ℕ := if b then (n₁' - t % n₁') % n₁' else t % n₁'
      have hcard_le : (Fs.filter (fun r₂ => ψ r₂ = (b, t))).card ≤
          ((Finset.Icc 1 N₂).filter (fun n₂ => (q' * m₁ * n₂) % n₁' = target)).card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro r₂ hr₂
          obtain ⟨hr₂Fs, hψ⟩ := Finset.mem_filter.mp hr₂
          obtain ⟨hFq_mem, _⟩ := Finset.mem_filter.mp hr₂Fs
          have hqq : qRat r₁ r₂ = q := (Finset.mem_filter.mp hFq_mem).2
          have hn₂_bd := hFq_n₂ r₂ hFq_mem
          have hdvd := hd_dvd_s r₂ hr₂Fs
          simp only [ψ, Prod.mk.injEq] at hψ
          have hs_nat : (sRat r₁ r₂).natAbs = d * t := by
            rw [← hψ.2, Nat.mul_div_cancel' hdvd]
          have hs_eq : (r₂.1 : ℤ) * (d * n₁' : ℤ) = (d * q' : ℤ) * (m₁ : ℤ) * (r₂.2 : ℤ) + sRat r₁ r₂ := by
            have h1 : (d * n₁' : ℤ) = (n₁ : ℤ) := by exact_mod_cast hdn₁
            have h2 : (d * q' : ℤ) = (q : ℤ) := by exact_mod_cast hdq
            rw [h1, h2]; simp only [sRat, hqq]; push_cast; ring
          have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨hn₂_bd, ?_⟩
          by_cases hb : b = true
          · subst hb
            have hs_pos : 0 < sRat r₁ r₂ := of_decide_eq_true hψ.1
            have hs_val : sRat r₁ r₂ = (d * t : ℤ) := by
              have : ((sRat r₁ r₂).natAbs : ℤ) = (d * t : ℤ) := by exact_mod_cast hs_nat
              rw [Int.natAbs_of_nonneg hs_pos.le] at this; exact this
            have hnat_eq : r₂.1 * n₁' = q' * m₁ * r₂.2 + t := by
              have hz : (d : ℤ) * ((r₂.1 : ℤ) * (n₁' : ℤ)) =
                  (d : ℤ) * ((q' : ℤ) * (m₁ : ℤ) * (r₂.2 : ℤ) + (t : ℤ)) := by
                rw [hs_val] at hs_eq; linarith
              have hz' := mul_left_cancel₀ hd_ne hz
              exact_mod_cast hz'
            have hmod0 : (q' * m₁ * r₂.2 + t) % n₁' = 0 := by
              rw [← hnat_eq, Nat.mul_mod_left]
            simp only [target, ↓reduceIte]
            exact mod_eq_sub_mod_of_add_mod_zero hn₁'_pos hmod0
          · have hbf : b = false := by cases b <;> simp_all
            subst hbf
            have hs_nonpos : sRat r₁ r₂ ≤ 0 := not_lt.mp (of_decide_eq_false hψ.1)
            have hs_val : sRat r₁ r₂ = -((d * t : ℤ)) := by
              have : ((sRat r₁ r₂).natAbs : ℤ) = (d * t : ℤ) := by exact_mod_cast hs_nat
              rw [Int.ofNat_natAbs_of_nonpos hs_nonpos] at this; linarith
            have hnat_eq : r₂.1 * n₁' + t = q' * m₁ * r₂.2 := by
              have hz : (d : ℤ) * ((r₂.1 : ℤ) * (n₁' : ℤ) + (t : ℤ)) =
                  (d : ℤ) * ((q' : ℤ) * (m₁ : ℤ) * (r₂.2 : ℤ)) := by
                rw [hs_val] at hs_eq; linarith
              have hz' := mul_left_cancel₀ hd_ne hz
              exact_mod_cast hz'
            simp only [target, Bool.false_eq_true, ↓reduceIte]
            rw [← hnat_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
        · intro a ha b' hb' heq_snd
          obtain ⟨haFs, hψa⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbFs, hψb⟩ := Finset.mem_filter.mp hb'
          have hqa : qRat r₁ a = q := (Finset.mem_filter.mp (Finset.mem_filter.mp haFs).1).2
          have hqb : qRat r₁ b' = q := (Finset.mem_filter.mp (Finset.mem_filter.mp hbFs).1).2
          have hψab : ψ a = ψ b' := hψa.trans hψb.symm
          simp only [ψ, Prod.mk.injEq, decide_eq_decide] at hψab
          have habs_eq : (sRat r₁ a).natAbs = (sRat r₁ b').natAbs := by
            rw [← Nat.mul_div_cancel' (hd_dvd_s a haFs), ← Nat.mul_div_cancel' (hd_dvd_s b' hbFs), hψab.2]
          have hs_eq : sRat r₁ a = sRat r₁ b' := int_eq_of_sign_natAbs hψab.1 habs_eq
          have hfst_z : (a.1 : ℤ) * (n₁ : ℤ) = (b'.1 : ℤ) * (n₁ : ℤ) := by
            simp only [sRat, hqa, hqb, heq_snd] at hs_eq; push_cast at hs_eq; linarith
          have hfst : a.1 = b'.1 := by
            have := mul_right_cancel₀ (by exact_mod_cast hn₁_pos.ne' : (n₁ : ℤ) ≠ 0) hfst_z
            exact_mod_cast this
          exact Prod.ext hfst heq_snd
      exact_mod_cast hcard_le.trans (card_Icc_mul_mod_le hn₁'_pos hcop_qn N₂ target)
    have hterm_s : ∀ r₂ ∈ Fs,
        ((m₁ * r₂.2 : ℕ) : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) ≤
          ((m₁ * N₂ : ℕ) : ℝ) / ((d : ℝ) * ((ψ r₂).2 : ℝ)) := fun r₂ hr₂ => by
      have hFq_mem := (Finset.mem_filter.mp hr₂).1
      have hn₂_le : r₂.2 ≤ N₂ := (hFq_n₂ r₂ hFq_mem).2
      have hdvd := hd_dvd_s r₂ hr₂
      have hs_eq : ((sRat r₁ r₂).natAbs : ℝ) = (d : ℝ) * ((ψ r₂).2 : ℝ) := by
        simp only [ψ]
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hs_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left m₁ hn₂_le) (by positivity)
    have hcoeff : ((N₂ / n₁' + 1 : ℕ) : ℝ) * (((m₁ * N₂ : ℕ) : ℝ) / (d : ℝ)) ≤
        4 * ((X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ)) := by
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hn₁'R : (0 : ℝ) < (n₁' : ℝ) := Nat.cast_pos.mpr hn₁'_pos
      have hn₁R : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁_pos
      have hdn₁R : (d : ℝ) * (n₁' : ℝ) = (n₁ : ℝ) := by exact_mod_cast hdn₁
      have hdiv_le : ((N₂ / n₁' : ℕ) : ℝ) ≤ (N₂ : ℝ) / (n₁' : ℝ) := by
        rw [le_div_iff₀ hn₁'R]; exact_mod_cast Nat.div_mul_le_self N₂ n₁'
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hpart1 : ((N₂ / n₁' : ℕ) : ℝ) * (((m₁ * N₂ : ℕ) : ℝ) / (d : ℝ)) ≤
          (m₁ : ℝ) * (N₂ : ℝ) ^ 2 / (n₁ : ℝ) := by
        calc ((N₂ / n₁' : ℕ) : ℝ) * (((m₁ * N₂ : ℕ) : ℝ) / (d : ℝ))
            ≤ ((N₂ : ℝ) / (n₁' : ℝ)) * (((m₁ * N₂ : ℕ) : ℝ) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_right hdiv_le (by positivity)
          _ = (m₁ : ℝ) * (N₂ : ℝ) ^ 2 / ((d : ℝ) * (n₁' : ℝ)) := by push_cast; ring
          _ = (m₁ : ℝ) * (N₂ : ℝ) ^ 2 / (n₁ : ℝ) := by rw [hdn₁R]
      have hpart2 : ((m₁ * N₂ : ℕ) : ℝ) / (d : ℝ) ≤ (m₁ : ℝ) * (N₂ : ℝ) := by
        rw [Nat.cast_mul]; exact div_le_self (by positivity) hd_ge1
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        show 4 * ((X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ)) =
          2 * (X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ) + 2 * (X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ) by ring]
      linarith [hpart1, hpart2, hN₂_r1, hN₂_r2]
    have hHn₁' : ∑ t ∈ Finset.Icc 1 n₁', (1 : ℝ) / (t : ℝ) ≤ 3 * L := by
      have hn₁'_le : n₁' ≤ X₁ * X₂ :=
        (Nat.div_le_self n₁ d).trans (hn₁_le.trans (Nat.le_mul_of_pos_left X₂ hX₁))
      simpa [L, Nat.cast_mul, mul_assoc] using sum_inv_Icc_le_three_log_two_mul hX₁X₂ hn₁'_le
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Fs) (t := pairs) (g := ψ)
      (f := fun r₂ => ((m₁ * N₂ : ℕ) : ℝ) / ((d : ℝ) * ((ψ r₂).2 : ℝ))) hmaps
    calc ∑ r₂ ∈ Fs, ((m₁ * r₂.2 : ℕ) : ℝ) / ((sRat r₁ r₂).natAbs : ℝ)
        ≤ ∑ r₂ ∈ Fs, ((m₁ * N₂ : ℕ) : ℝ) / ((d : ℝ) * ((ψ r₂).2 : ℝ)) := Finset.sum_le_sum hterm_s
      _ = ∑ p ∈ pairs, ∑ r₂ ∈ Fs.filter (fun r₂ => ψ r₂ = p),
            ((m₁ * N₂ : ℕ) : ℝ) / ((d : ℝ) * ((ψ r₂).2 : ℝ)) := hfib.symm
      _ ≤ ∑ p ∈ pairs, ((N₂ / n₁' + 1 : ℕ) : ℝ) * (((m₁ * N₂ : ℕ) : ℝ) / ((d : ℝ) * (p.2 : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hcongr : ∑ r₂ ∈ Fs.filter (fun r₂ => ψ r₂ = p),
                ((m₁ * N₂ : ℕ) : ℝ) / ((d : ℝ) * ((ψ r₂).2 : ℝ)) =
              ((Fs.filter (fun r₂ => ψ r₂ = p)).card : ℝ) *
                (((m₁ * N₂ : ℕ) : ℝ) / ((d : ℝ) * (p.2 : ℝ))) := by
            rw [Finset.sum_congr rfl fun r₂ hr₂ => by rw [(Finset.mem_filter.mp hr₂).2],
              Finset.sum_const, nsmul_eq_mul]
          rw [hcongr]
          exact mul_le_mul_of_nonneg_right (hfiber_card p hp) (by positivity)
      _ = 2 * (((N₂ / n₁' + 1 : ℕ) : ℝ) * (((m₁ * N₂ : ℕ) : ℝ) / (d : ℝ))) *
            ∑ t ∈ Finset.Icc 1 n₁', (1 : ℝ) / (t : ℝ) := by
          simp only [pairs, Finset.sum_product, Finset.sum_const, Finset.card_univ,
            Fintype.card_bool, nsmul_eq_mul, Finset.mul_sum]
          push_cast; refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ 2 * (4 * ((X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ))) * (3 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcoeff (by norm_num)) hHn₁'
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 24 * ((X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ)) * L := by ring
  -- Part B: |s| ≥ n₁ via injection r₂ ↦ (n₂, sign s, |s| / n₁)
  have hlarge : ∑ r₂ ∈ Fq.filter (fun r₂ => ¬((sRat r₁ r₂).natAbs < n₁)),
        ((m₁ * r₂.2 : ℕ) : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) ≤
      12 * ((X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ)) * L := by
    set Fl := Fq.filter (fun r₂ => ¬((sRat r₁ r₂).natAbs < n₁))
    set box : Finset (ℕ × Bool × ℕ) := Finset.Icc 1 N₂ ×ˢ (Finset.univ ×ˢ Finset.Icc 1 (X₁ * X₂))
    set φ : ℕ × ℕ → ℕ × Bool × ℕ :=
      fun r₂ => (r₂.2, decide (0 < sRat r₁ r₂), (sRat r₁ r₂).natAbs / n₁)
    have hmaps : ∀ r₂ ∈ Fl, φ r₂ ∈ box := fun r₂ hr₂ => by
      obtain ⟨hFq_mem, hnotlt⟩ := Finset.mem_filter.mp hr₂
      push Not at hnotlt
      obtain ⟨hM₁, _⟩ := Finset.mem_filter.mp hFq_mem
      obtain ⟨hr₂R, hlt, hnear⟩ := Finset.mem_filter.mp hM₁
      have hs_le : (sRat r₁ r₂).natAbs ≤ X₁ * X₂ := (nearPP_props hr₁ hr₂R hlt hnear).2.2.2.2.2.1
      simp only [box, φ, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
      exact ⟨hFq_n₂ r₂ hFq_mem, Nat.div_pos hnotlt hn₁_pos, (Nat.div_le_self _ _).trans hs_le⟩
    have hinj : Set.InjOn φ (Fl : Set (ℕ × ℕ)) := fun a ha b hb heq => by
      simp only [φ, Prod.mk.injEq, decide_eq_decide] at heq
      obtain ⟨hn₂_eq, hsign, hdiv_eq⟩ := heq
      have hqa : qRat r₁ a = q := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      have hqb : qRat r₁ b = q := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have hdiff_z : sRat r₁ a - sRat r₁ b = ((a.1 : ℤ) - (b.1 : ℤ)) * (n₁ : ℤ) := by
        simp only [sRat, hqa, hqb, hn₂_eq]; push_cast; ring
      have hdvd_s : (n₁ : ℤ) ∣ sRat r₁ a - sRat r₁ b := ⟨(a.1 : ℤ) - (b.1 : ℤ), by linarith⟩
      have hmod_nat : (sRat r₁ a).natAbs % n₁ = (sRat r₁ b).natAbs % n₁ := by
        have hdvd_abs : (n₁ : ℤ) ∣ ((sRat r₁ a).natAbs : ℤ) - ((sRat r₁ b).natAbs : ℤ) := by
          rcases lt_or_ge 0 (sRat r₁ a) with h1 | h1
          · have h2 : 0 < sRat r₁ b := hsign.mp h1
            rw [Int.natAbs_of_nonneg h1.le, Int.natAbs_of_nonneg h2.le]; exact hdvd_s
          · have h2 : sRat r₁ b ≤ 0 := not_lt.mp fun h => not_lt.mpr h1 (hsign.mpr h)
            rw [Int.ofNat_natAbs_of_nonpos h1, Int.ofNat_natAbs_of_nonpos h2]
            have : -sRat r₁ a - -sRat r₁ b = -(sRat r₁ a - sRat r₁ b) := by ring
            rw [this]; exact dvd_neg.mpr hdvd_s
        exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (dvd_neg.mp (by
          have : -(((sRat r₁ b).natAbs : ℤ) - ((sRat r₁ a).natAbs : ℤ)) =
              ((sRat r₁ a).natAbs : ℤ) - ((sRat r₁ b).natAbs : ℤ) := by ring
          rw [this]; exact hdvd_abs)))
      have habs_eq : (sRat r₁ a).natAbs = (sRat r₁ b).natAbs := by
        rw [← Nat.div_add_mod (sRat r₁ a).natAbs n₁, ← Nat.div_add_mod (sRat r₁ b).natAbs n₁,
          hdiv_eq, hmod_nat]
      have hs_eq : sRat r₁ a = sRat r₁ b := int_eq_of_sign_natAbs hsign habs_eq
      have hfst_z : (a.1 : ℤ) * (n₁ : ℤ) = (b.1 : ℤ) * (n₁ : ℤ) := by
        simp only [sRat, hqa, hqb, hn₂_eq] at hs_eq; push_cast at hs_eq; linarith
      have hfst : a.1 = b.1 := by
        have := mul_right_cancel₀ (by exact_mod_cast hn₁_pos.ne' : (n₁ : ℤ) ≠ 0) hfst_z
        exact_mod_cast this
      exact Prod.ext hfst hn₂_eq
    have hterm_l : ∀ r₂ ∈ Fl,
        ((m₁ * r₂.2 : ℕ) : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) ≤
          ((m₁ * N₂ : ℕ) : ℝ) / ((n₁ : ℝ) * ((φ r₂).2.2 : ℝ)) := fun r₂ hr₂ => by
      obtain ⟨hFq_mem, hnotlt⟩ := Finset.mem_filter.mp hr₂
      push Not at hnotlt
      have hn₂_le : r₂.2 ≤ N₂ := (hFq_n₂ r₂ hFq_mem).2
      have hk_pos : 0 < (sRat r₁ r₂).natAbs / n₁ := Nat.div_pos hnotlt hn₁_pos
      have hden_le : n₁ * ((sRat r₁ r₂).natAbs / n₁) ≤ (sRat r₁ r₂).natAbs := Nat.mul_div_le _ _
      have hden_pos : (0 : ℝ) < (n₁ : ℝ) * ((φ r₂).2.2 : ℝ) := by
        simp only [φ]; exact mul_pos (Nat.cast_pos.mpr hn₁_pos) (Nat.cast_pos.mpr hk_pos)
      calc ((m₁ * r₂.2 : ℕ) : ℝ) / ((sRat r₁ r₂).natAbs : ℝ)
          ≤ ((m₁ * N₂ : ℕ) : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left m₁ hn₂_le) (Nat.cast_nonneg _)
        _ ≤ ((m₁ * N₂ : ℕ) : ℝ) / ((n₁ : ℝ) * ((φ r₂).2.2 : ℝ)) := by
            refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos ?_
            simp only [φ]; exact_mod_cast hden_le
    have hH_X : ∑ k ∈ Finset.Icc 1 (X₁ * X₂), (1 : ℝ) / (k : ℝ) ≤ 3 * L := by
      simpa [L, Nat.cast_mul, mul_assoc] using sum_inv_Icc_le_three_log_two_mul hX₁X₂ le_rfl
    calc ∑ r₂ ∈ Fl, ((m₁ * r₂.2 : ℕ) : ℝ) / ((sRat r₁ r₂).natAbs : ℝ)
        ≤ ∑ r₂ ∈ Fl, ((m₁ * N₂ : ℕ) : ℝ) / ((n₁ : ℝ) * ((φ r₂).2.2 : ℝ)) := Finset.sum_le_sum hterm_l
      _ = ∑ t ∈ Fl.image φ, ((m₁ * N₂ : ℕ) : ℝ) / ((n₁ : ℝ) * (t.2.2 : ℝ)) :=
          (Finset.sum_image (f := fun t : ℕ × Bool × ℕ => ((m₁ * N₂ : ℕ) : ℝ) / ((n₁ : ℝ) * (t.2.2 : ℝ))) hinj).symm
      _ ≤ ∑ t ∈ box, ((m₁ * N₂ : ℕ) : ℝ) / ((n₁ : ℝ) * (t.2.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
      _ = 2 * ((m₁ : ℝ) * (N₂ : ℝ) ^ 2 / (n₁ : ℝ)) * ∑ k ∈ Finset.Icc 1 (X₁ * X₂), (1 : ℝ) / (k : ℝ) := by
          simp only [box, Finset.sum_product, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Finset.mul_sum]
          push_cast; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 2 * (2 * (X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ)) * (3 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN₂_r1 (by norm_num)) hH_X
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 12 * ((X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ)) * L := by ring
  linarith

/-- **`S₃₁` Inner Bound (`companion` Prop. 1.2 Step 4):**
For fixed `r₁ ∈ ratSet X₁ X₂`,
`∑_{r₂ > r₁, isNearPP r₁ r₂} (m₁ n₂ log(2 q)) / |s| ≤ 23040 X₁ X₂ (log(2 X₁ X₂))²`. -/
theorem sigma3_inner_S31 {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂)
    {r₁ : ℕ × ℕ} (hr₁ : r₁ ∈ ratSet X₁ X₂) :
    ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂),
        ((r₁.1 * r₂.2 : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) / ((sRat r₁ r₂).natAbs : ℝ) ≤
      23040 * (X₁ : ℝ) * (X₂ : ℝ) * (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))) ^ 2 := by
  set M₁ := (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2 ∧ isNearPP r₁ r₂)
  set Q := (Finset.Icc 2 (2 * X₁ * X₂)).filter IsPrimePow
  set L := Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))
  have hX₁X₂ : 1 ≤ X₁ * X₂ := Nat.mul_pos hX₁ hX₂
  have hX₁X₂R : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast hX₁X₂
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hmaps : ∀ r₂ ∈ M₁, qRat r₁ r₂ ∈ Q := fun r₂ hr₂ => by
    obtain ⟨hr₂R, hlt, hnear⟩ := Finset.mem_filter.mp hr₂
    have hp := nearPP_props hr₁ hr₂R hlt hnear
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1, hp.2.2.2.2.1⟩, hnear.1⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := M₁) (t := Q) (g := qRat r₁)
    (f := fun r₂ => ((r₁.1 * r₂.2 : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) / ((sRat r₁ r₂).natAbs : ℝ))
    hmaps
  rw [← hfib]
  have hlog_4X : Real.log (2 * ((2 * X₁ * X₂ : ℕ) : ℝ)) ≤ 2 * L := by
    have hle : 2 * ((2 * X₁ * X₂ : ℕ) : ℝ) ≤ (2 * (X₁ : ℝ) * (X₂ : ℝ)) ^ (2 : ℕ) := by
      push_cast; nlinarith
    calc Real.log (2 * ((2 * X₁ * X₂ : ℕ) : ℝ))
        ≤ Real.log ((2 * (X₁ : ℝ) * (X₂ : ℝ)) ^ (2 : ℕ)) := Real.log_le_log (by positivity) hle
      _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
  have hQ_sum : ∑ q ∈ Q, Real.log (2 * (q : ℝ)) / (q : ℝ) ≤ 640 * L := by
    have hY1 : 1 ≤ 2 * X₁ * X₂ := by nlinarith
    have h1 := sum_primePow_log_div_le (Y := 2 * X₁ * X₂) hY1
    linarith
  calc ∑ q ∈ Q, ∑ r₂ ∈ M₁.filter (fun r₂ => qRat r₁ r₂ = q),
          ((r₁.1 * r₂.2 : ℕ) : ℝ) * Real.log (2 * (qRat r₁ r₂ : ℝ)) / ((sRat r₁ r₂).natAbs : ℝ)
      = ∑ q ∈ Q, Real.log (2 * (q : ℝ)) * ∑ r₂ ∈ M₁.filter (fun r₂ => qRat r₁ r₂ = q),
          ((r₁.1 * r₂.2 : ℕ) : ℝ) / ((sRat r₁ r₂).natAbs : ℝ) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r₂ hr₂ => by rw [(Finset.mem_filter.mp hr₂).2]; ring
    _ ≤ ∑ q ∈ Q, Real.log (2 * (q : ℝ)) * (36 * ((X₁ : ℝ) * (X₂ : ℝ) / (q : ℝ)) * L) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq2 : 2 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        have hlogq_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
        exact mul_le_mul_of_nonneg_left (sigma3_S31_fixed_q hX₁ hX₂ hq2 hr₁) hlogq_nn
    _ = 36 * (X₁ : ℝ) * (X₂ : ℝ) * L * ∑ q ∈ Q, Real.log (2 * (q : ℝ)) / (q : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    _ ≤ 36 * (X₁ : ℝ) * (X₂ : ℝ) * L * (640 * L) :=
        mul_le_mul_of_nonneg_left hQ_sum (by positivity)
    _ = 23040 * (X₁ : ℝ) * (X₂ : ℝ) * L ^ 2 := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sigma3_inner_S31` instantiated at `X₁ = 3, X₂ = 2, r₁ = (1, 1)`. -/
example :
    ∑ r₂ ∈ (ratSet 3 2).filter (fun r₂ => 1 * r₂.2 < r₂.1 * 1 ∧ isNearPP (1, 1) r₂),
        ((1 * r₂.2 : ℕ) : ℝ) * Real.log (2 * (qRat (1, 1) r₂ : ℝ)) / ((sRat (1, 1) r₂).natAbs : ℝ) ≤
      23040 * (3 : ℝ) * (2 : ℝ) * (Real.log (2 * (3 : ℝ) * (2 : ℝ))) ^ 2 :=
  sigma3_inner_S31 (X₁ := 3) (X₂ := 2) (by norm_num) (by norm_num)
    (mem_ratSet.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide⟩)

end MicroWindow.RationalMVT
