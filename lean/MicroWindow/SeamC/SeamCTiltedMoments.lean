/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.SeamCHolomorphicSteinhaus
import MicroWindow.SeamC.BFHMomentsDiscAndReal
import MicroWindow.SeamC.BFHLemma71Helpers

/-!
# companion Seam (c) — Continuous & Discrete RH Tilted Moments on `E₁^{hol} · Q^q` (`SeamCTiltedMoments`)

100% pure-Mathlib tilted mean-value theorems for Proposition 4.1 (`companion` §4 Step 2):
- `seam_c_tilted_shift_bound`: sharpened Harper prime-shift bound for `a` vanishing on `p * n` (`p > B`)
- `seam_c_tilted_moment_cont`: continuous MV tilted moment on `H = E₁^{hol}(N) · Q^q`
- `seam_c_tilted_moment_disc`: discrete RH BFM Thm. 3.1 tilted moment on `H = E₁^{hol}(N) · Q^q`
  with an `O(1)` constant independent of `c`, `T`, `δ`, `V`, `Q`, `q`!
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MicroWindow.SeamC

noncomputable section

/-! ## 1. Sharpened Prime-Shift Bound (Vanishing for Shift Primes `p > B`) -/

/-- Sharpened `bfm_harper_prime_shift_bound`: only requires `a (p * n) = 0` for shift primes `p > B`
(holds for `dirichletConv (blockExpCoeff P₁) (blockHomCoeff Q)` at `B = x0 T` because `Q` is homogeneous!). -/
theorem seam_c_tilted_shift_bound {X : ℕ} {B k : ℝ} (hB : 1 ≤ B) (hk : 0 ≤ k) (a : ℕ → ℂ)
    (hvanish : ∀ p n : ℕ, Nat.Prime p → 1 ≤ n → a n ≠ 0 → B < (p : ℝ) → a (p * n) = 0)
    (hrec : ∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
      ‖a (p ^ r * n)‖ ≤ k ^ r / (Nat.factorial r : ℝ) * ‖a n‖) :
    |dirichletPolyShift X a| ≤
      (k * (Real.log B + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2)) *
        dirichletPolyDiag X a := by
  have hinner : ∀ n ∈ Finset.Icc 1 X,
      |∑ q ∈ Finset.Icc 2 (X / n), (a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| ≤
        (k * (Real.log B + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2)) *
          (‖a n‖ ^ 2 / (n : ℝ)) := by
    intro n hn
    by_cases han : a n = 0
    · simp [han]
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    set I := Finset.Icc 2 (X / n)
    rw [← Finset.sum_filter_add_sum_filter_not I Nat.Prime]
    -- 1. Primes `q = p ≤ B` (primes `p > B` vanish by `hvanish`)
    have hprimes : ∑ p ∈ I.filter Nat.Prime,
        |(a (p * n) * starRingEnd ℂ (a n)).re * Λ p / ((p * n : ℕ) : ℝ)| ≤
        k * (Real.log B + Real.log 4 + 4) * (‖a n‖ ^ 2 / (n : ℝ)) := by
      have hsub : (I.filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ B) ⊆ Finset.Ioc 0 ⌊B⌋₊ := fun p hp => by
        obtain ⟨hpI, hle⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hpI).2.pos, Nat.le_floor hle⟩
      rw [← Finset.sum_filter_add_sum_filter_not (I.filter Nat.Prime) (fun p : ℕ => (p : ℝ) ≤ B)]
      have hbig0 : ∑ p ∈ (I.filter Nat.Prime).filter (fun p : ℕ => ¬((p : ℝ) ≤ B)),
          |(a (p * n) * starRingEnd ℂ (a n)).re * Λ p / ((p * n : ℕ) : ℝ)| = 0 :=
        Finset.sum_eq_zero fun p hp => by
          obtain ⟨hpI, hgt⟩ := Finset.mem_filter.mp hp
          rw [hvanish p n (Finset.mem_filter.mp hpI).2 hn1 han (not_le.mp hgt)]; simp
      rw [hbig0, add_zero]
      have hterm : ∀ p ∈ (I.filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ B),
          |(a (p * n) * starRingEnd ℂ (a n)).re * Λ p / ((p * n : ℕ) : ℝ)| ≤
            (k * (‖a n‖ ^ 2 / (n : ℝ))) * (Λ p / (p : ℝ)) := fun p hp => by
        have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hrec1 := hrec p 1 n hp_pr le_rfl hn1 han
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hrec1
        have hre : |(a (p * n) * starRingEnd ℂ (a n)).re| ≤ k * ‖a n‖ ^ 2 := by
          calc _ ≤ ‖a (p * n)‖ * ‖a n‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
            _ ≤ (k * ‖a n‖) * ‖a n‖ := mul_le_mul_of_nonneg_right hrec1 (norm_nonneg _)
            _ = k * ‖a n‖ ^ 2 := by ring
        rw [abs_div, abs_mul, abs_of_nonneg (a := Λ p) ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_nonneg (a := ((p * n : ℕ) : ℝ)) (Nat.cast_nonneg _), Nat.cast_mul]
        calc _ ≤ (k * ‖a n‖ ^ 2) * Λ p / ((p : ℝ) * (n : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hre ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
          _ = (k * (‖a n‖ ^ 2 / (n : ℝ))) * (Λ p / (p : ℝ)) := by ring
      have hmert_hi : ∑ p ∈ Finset.Ioc 0 ⌊B⌋₊, Λ p / (p : ℝ) ≤ Real.log B + Real.log 4 + 4 := by
        linarith [(abs_le.mp (Zeta23.Cheb.mertensFirst hB)).2]
      calc _ ≤ (k * (‖a n‖ ^ 2 / (n : ℝ))) * ∑ p ∈ (I.filter Nat.Prime).filter (fun p : ℕ => (p : ℝ) ≤ B), Λ p / (p : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (k * (‖a n‖ ^ 2 / (n : ℝ))) * ∑ p ∈ Finset.Ioc 0 ⌊B⌋₊, Λ p / (p : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)) (by positivity)
        _ ≤ (k * (‖a n‖ ^ 2 / (n : ℝ))) * (Real.log B + Real.log 4 + 4) := mul_le_mul_of_nonneg_left hmert_hi (by positivity)
        _ = k * (Real.log B + Real.log 4 + 4) * (‖a n‖ ^ 2 / (n : ℝ)) := by ring
    -- 2. Proper prime powers `q = p^r` (`r ≥ 2`): exact same bound as `bfm_harper_prime_shift_bound`
    have hpp : ∑ q ∈ I.filter (fun q => ¬Nat.Prime q),
        |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| ≤
        100 * k ^ 2 * Real.exp (k / 2) * (‖a n‖ ^ 2 / (n : ℝ)) := by
      set P2 := (I.filter (fun q => ¬Nat.Prime q)).filter IsPrimePow
      have hfilt : ∑ q ∈ I.filter (fun q => ¬Nat.Prime q),
          |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| =
          ∑ q ∈ P2, |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| := by
        rw [← Finset.sum_filter_add_sum_filter_not (I.filter (fun q => ¬Nat.Prime q)) IsPrimePow]
        have h0 : ∑ q ∈ (I.filter (fun q => ¬Nat.Prime q)).filter (fun q => ¬IsPrimePow q),
            |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| = 0 :=
          Finset.sum_eq_zero fun q hq => by rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hq).2]; simp
        rw [h0, add_zero]
      rw [hfilt]
      set φ : ℕ → ℕ × ℕ := fun q => (q.minFac, q.factorization q.minFac - 2)
      set box : Finset (ℕ × ℕ) := Finset.Icc 2 (X + 2) ×ˢ Finset.range (X + 2)
      have hmaps : ∀ q ∈ P2, φ q ∈ box := fun q hq => by
        obtain ⟨p, r, hp, hr0, hpr⟩ := (isPrimePow_nat_iff q).mp (Finset.mem_filter.mp hq).2
        have hqI := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hmf : q.minFac = p := by rw [← hpr, minFac_prime_pow hp (by omega)]
        have hfac : q.factorization p = r := by rw [← hpr, hp.factorization_pow]; simp
        have hqX : q ≤ X := (Finset.mem_Icc.mp hqI).2.trans (Nat.div_le_self X n)
        have hp_le : p ≤ X + 2 := by have := Nat.le_self_pow (by omega : r ≠ 0) p; omega
        have hr_lt : r - 2 < X + 2 := by
          have := Nat.lt_two_pow_self (n := r); have := Nat.pow_le_pow_left hp.two_le r; omega
        simp only [box, φ, hmf, hfac, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
        exact ⟨⟨hp.two_le, hp_le⟩, hr_lt⟩
      have hinj : Set.InjOn φ (P2 : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq => by
        obtain ⟨p₁, r₁, hp₁, hr₁, hpr₁⟩ := (isPrimePow_nat_iff q₁).mp (Finset.mem_filter.mp hq₁).2
        obtain ⟨p₂, r₂, hp₂, hr₂, hpr₂⟩ := (isPrimePow_nat_iff q₂).mp (Finset.mem_filter.mp hq₂).2
        have hnot₁ : ¬Nat.Prime q₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
        have hnot₂ : ¬Nat.Prime q₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2
        have hr1_ge : 2 ≤ r₁ := by
          by_contra hlt; have h1 : r₁ = 1 := by omega
          rw [h1, pow_one] at hpr₁; exact hnot₁ (hpr₁ ▸ hp₁)
        have hr2_ge : 2 ≤ r₂ := by
          by_contra hlt; have h2 : r₂ = 1 := by omega
          rw [h2, pow_one] at hpr₂; exact hnot₂ (hpr₂ ▸ hp₂)
        have hmf₁ : q₁.minFac = p₁ := by rw [← hpr₁, minFac_prime_pow hp₁ (by omega)]
        have hmf₂ : q₂.minFac = p₂ := by rw [← hpr₂, minFac_prime_pow hp₂ (by omega)]
        have hfac₁ : q₁.factorization p₁ = r₁ := by rw [← hpr₁, hp₁.factorization_pow]; simp
        have hfac₂ : q₂.factorization p₂ = r₂ := by rw [← hpr₂, hp₂.factorization_pow]; simp
        simp only [φ, hmf₁, hmf₂, hfac₁, hfac₂, Prod.mk.injEq] at heq
        rw [← hpr₁, ← hpr₂, heq.1, show r₁ = r₂ by omega]
      have hterm : ∀ q ∈ P2,
          |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| ≤
            k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) *
              ((Λ (φ q).1 / ((φ q).1 : ℝ) ^ (3 / 2 : ℝ)) * ((k / 2) ^ (φ q).2 / (Nat.factorial (φ q).2 : ℝ))) := fun q hq => by
        obtain ⟨p, r, hp, hr0, hpr⟩ := (isPrimePow_nat_iff q).mp (Finset.mem_filter.mp hq).2
        have hnot : ¬Nat.Prime q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        have hr2 : 2 ≤ r := by
          by_contra hlt; have h1 : r = 1 := by omega
          rw [h1, pow_one] at hpr; exact hnot (hpr ▸ hp)
        have hmf : q.minFac = p := by rw [← hpr, minFac_prime_pow hp (by omega)]
        have hfac : q.factorization p = r := by rw [← hpr, hp.factorization_pow]; simp
        have hrec_q := hrec p r n hp (by omega) hn1 han; rw [hpr] at hrec_q
        have hre : |(a (q * n) * starRingEnd ℂ (a n)).re| ≤ (k ^ r / (Nat.factorial r : ℝ)) * ‖a n‖ ^ 2 := by
          calc _ ≤ ‖a (q * n)‖ * ‖a n‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
            _ ≤ (k ^ r / (Nat.factorial r : ℝ) * ‖a n‖) * ‖a n‖ := mul_le_mul_of_nonneg_right hrec_q (norm_nonneg _)
            _ = (k ^ r / (Nat.factorial r : ℝ)) * ‖a n‖ ^ 2 := by ring
        have hΛeq : Λ q = Λ p := by
          rw [← hpr, ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hp]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hpr_ge : (p : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (r - 2) ≤ (q : ℝ) := by
          rw [show (q : ℝ) = (p : ℝ) ^ (2 : ℕ) * (p : ℝ) ^ (r - 2) by rw [← hpr, Nat.cast_pow, ← pow_add, show 2 + (r - 2) = r by omega]]
          exact mul_le_mul (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
            (pow_le_pow_left₀ (by norm_num) hp2 (r - 2)) (by positivity) (by positivity)
        have hfac_ge : (Nat.factorial (r - 2) : ℝ) ≤ (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
        have hfrac_le : (k ^ r / (Nat.factorial r : ℝ)) / (q : ℝ) ≤
            k ^ 2 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) * ((k / 2) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ)) := by
          rw [show k ^ r = k ^ 2 * k ^ (r - 2) by rw [← pow_add, show 2 + (r - 2) = r by omega], div_pow]
          have h1 : k ^ 2 * k ^ (r - 2) / (Nat.factorial r : ℝ) ≤ k ^ 2 * k ^ (r - 2) / (Nat.factorial (r - 2) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
          have h2 : (k ^ 2 * k ^ (r - 2) / (Nat.factorial (r - 2) : ℝ)) / (q : ℝ) ≤
              (k ^ 2 * k ^ (r - 2) / (Nat.factorial (r - 2) : ℝ)) / ((p : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (r - 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpr_ge
          have h3 := (div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (q : ℝ))).trans h2
          convert h3 using 1; field_simp
        simp only [φ, hmf, hfac]
        rw [abs_div, abs_mul, abs_of_nonneg (a := Λ q) ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_nonneg (a := ((q * n : ℕ) : ℝ)) (Nat.cast_nonneg _), Nat.cast_mul, hΛeq]
        have hΛp : 0 ≤ Λ p := ArithmeticFunction.vonMangoldt_nonneg
        calc _ ≤ (k ^ r / (Nat.factorial r : ℝ) * ‖a n‖ ^ 2) * Λ p / ((q : ℝ) * (n : ℝ)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hre hΛp) (by positivity)
          _ = (k ^ r / (Nat.factorial r : ℝ) / (q : ℝ)) * (‖a n‖ ^ 2 / (n : ℝ)) * Λ p := by ring
          _ ≤ (k ^ 2 * (1 / (p : ℝ) ^ (3 / 2 : ℝ)) * ((k / 2) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ))) *
                (‖a n‖ ^ 2 / (n : ℝ)) * Λ p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac_le (div_nonneg (sq_nonneg _) hn_pos.le)) hΛp
          _ = k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) * (Λ p / (p : ℝ) ^ (3 / 2 : ℝ) * ((k / 2) ^ (r - 2) / (Nat.factorial (r - 2) : ℝ))) := by ring
      have hsum_p : ∑ p ∈ Finset.Icc 2 (X + 2), Λ p / (p : ℝ) ^ (3 / 2 : ℝ) ≤ 100 := by
        have hle := (summable_vonMangoldt_div_rpow (by norm_num : (1 : ℝ) < 3 / 2)).sum_le_tsum
          (Finset.Icc 2 (X + 2)) fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith [sum_vonMangoldt_rpow_le (c := 3 / 2) (by norm_num) le_rfl]
      calc _ ≤ k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) * ∑ t ∈ P2.image φ,
              (Λ t.1 / (t.1 : ℝ) ^ (3 / 2 : ℝ)) * ((k / 2) ^ t.2 / (Nat.factorial t.2 : ℝ)) := by
            rw [Finset.sum_image hinj, Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) * ∑ t ∈ box,
              (Λ t.1 / (t.1 : ℝ) ^ (3 / 2 : ℝ)) * ((k / 2) ^ t.2 / (Nat.factorial t.2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ =>
              mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity)) (by positivity)
        _ = k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) *
              ((∑ p ∈ Finset.Icc 2 (X + 2), Λ p / (p : ℝ) ^ (3 / 2 : ℝ)) *
                (∑ j ∈ Finset.range (X + 2), (k / 2) ^ j / (Nat.factorial j : ℝ))) := by
            congr 1; rw [Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
        _ ≤ k ^ 2 * (‖a n‖ ^ 2 / (n : ℝ)) * (100 * Real.exp (k / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsum_p (Real.sum_le_exp_of_nonneg (by positivity) (X + 2))
              (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)) (by positivity)
        _ = 100 * k ^ 2 * Real.exp (k / 2) * (‖a n‖ ^ 2 / (n : ℝ)) := by ring
    linarith
  calc |dirichletPolyShift X a|
      ≤ ∑ n ∈ Finset.Icc 1 X, |∑ q ∈ Finset.Icc 2 (X / n), (a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 X, (k * (Real.log B + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2)) * (‖a n‖ ^ 2 / (n : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = (k * (Real.log B + Real.log 4 + 4) + 100 * k ^ 2 * Real.exp (k / 2)) * dirichletPolyDiag X a := by
        rw [← Finset.mul_sum]; rfl

/-! ## 2. Continuous & Discrete RH Tilted Mean-Value Theorems on `E₁^{hol} · Q^q` -/

/-- **Continuous MV Tilted Moment on `H = E₁^{hol}(N) · Q^q`:**
For any prime set `Q` disjoint from `primeSet (x0 T)` with `∀ p ∈ Q, p ≤ B_Q`, whenever
`⌊x0 T⌋₊ ^ N * B_Q ^ q ≤ T`,
`E_cont T [‖E1_hol N T δ‖² * ‖∑ p ∈ Q, coeff p * p^{-s}‖^{2 q}] ≤ (1 + C_mv) * exp(σ_P² / 4) * q! * σ_Q^{2 q}`. -/
theorem seam_c_tilted_moment_cont :
    ∃ C_t : ℝ, 1 ≤ C_t ∧
      ∀ {T δ : ℝ} (_hT : 1 < T) (_hx0 : 2 ≤ x0 T) {N : ℕ}
        {Q : Finset ℕ} (_hQ : ∀ p ∈ Q, Nat.Prime p) (_hdisj : Disjoint (primeSet (x0 T)) Q)
        {B_Q q : ℕ} (_hBQ : 1 ≤ B_Q) (_hQB : ∀ p ∈ Q, p ≤ B_Q) (coeff : ℕ → ℂ)
        (_hlen : ((⌊x0 T⌋₊ ^ N * B_Q ^ q : ℕ) : ℝ) ≤ T),
        E_cont T (fun t => ‖E1_hol N T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
            ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
          C_t * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
            (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q := by
  obtain ⟨C_mv, hCmv, hmv⟩ := cont_dirichletPolyAt_l2_bound
  refine ⟨1 + C_mv, by linarith, fun {T δ} hT hx0 {N Q} hQ hdisj {B_Q q} hBQ hQB coeff hlen => ?_⟩
  set P₁ : Finset ℕ := primeSet (x0 T)
  set B₁ : ℕ := ⌊x0 T⌋₊
  have hB1 : 1 ≤ B₁ := Nat.le_floor (by norm_num; linarith)
  have hP1B : ∀ p ∈ P₁, p ≤ B₁ := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  set X₁ : ℕ := B₁ ^ N
  set X₂ : ℕ := B_Q ^ q
  set X : ℕ := X₁ * X₂
  have hX1 : 1 ≤ X := Nat.mul_pos (pow_pos hB1 N) (pow_pos hBQ q)
  set a₁ : ℕ → ℂ := blockExpCoeff P₁ (1 / 2) N (c_prime (x0 T) δ)
  set a₂ : ℕ → ℂ := blockHomCoeff Q q coeff
  set a : ℕ → ℂ := dirichletConv a₁ a₂
  have hX1_sm : ∀ n, isSmoothOn P₁ n → n.primeFactorsList.length ≤ N → n ≤ X₁ := fun n hs hl => smooth_len_le_pow hP1B hB1 hs hl
  have hX2_sm : ∀ n, isSmoothOn Q n → n.primeFactorsList.length ≤ q → n ≤ X₂ := fun n hs hl => smooth_len_le_pow hQB hBQ hs hl
  have ha1_sm : ∀ n, ¬isSmoothOn P₁ n → a₁ n = 0 := fun n h => by unfold a₁ blockExpCoeff; simp [h]
  have ha2_sm : ∀ n, ¬isSmoothOn Q n → a₂ n = 0 := fun n h => by unfold a₂ blockHomCoeff; simp [h]
  have ha1_X : ∀ n, X₁ < n → a₁ n = 0 := fun n hgt => by unfold a₁ blockExpCoeff; rw [ite_eq_right_iff]; exact fun hc => absurd (hX1_sm n hc.1 hc.2) (not_le.mpr hgt)
  have ha2_X : ∀ n, X₂ < n → a₂ n = 0 := fun n hgt => by unfold a₂ blockHomCoeff; rw [ite_eq_right_iff]; exact fun hc => absurd (hX2_sm n hc.1 hc.2.le) (not_le.mpr hgt)
  have hpoly : ∀ t : ℝ,
      ‖E1_hol N T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
        ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q) =
      ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := fun t => by
    set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    rw [dirichletPolyAt_dirichletConv le_rfl ha1_X ha2_X s,
      dirichletPolyAt_blockExp_eq (primeSet_prime (x0 T)) (1 / 2) N X₁ (c_prime (x0 T) δ) s hX1_sm,
      dirichletPolyAt_blockHom_eq hQ q X₂ coeff s hX2_sm, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm q 2]
    unfold E1_hol P_1 P_x; push_cast; rfl
  have hdiag : dirichletPolyDiag X a ≤
      Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P₁, ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        ((Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) := by
    rw [dirichletPolyDiag_dirichletConv hdisj le_rfl ha1_sm ha2_sm ha1_X ha2_X]
    have h1 := dirichletPolyDiag_blockExp_le (primeSet_prime (x0 T)) (1 / 2) N X₁ (c_prime (x0 T) δ) hX1_sm
    have h2 := dirichletPolyDiag_blockHom_le hQ q X₂ coeff hX2_sm
    norm_num at h1
    exact mul_le_mul h1 h2 (dirichletPolyDiag_nonneg X₂ a₂) (Real.exp_pos _).le
  unfold E_cont; simp_rw [hpoly]
  have hT_pos : 0 < T := by linarith
  have h1 := hmv X a T hX1 hT_pos
  have hfac1 : (1 / T) * (T + C_mv * (X : ℝ)) = 1 + C_mv * (X : ℝ) / T := by field_simp [hT_pos.ne']
  have hrat : (X : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr hlen
  have hfac : 1 + C_mv * (X : ℝ) / T ≤ 1 + C_mv := by rw [mul_div_assoc]; nlinarith
  calc (1 / T) * ∫ t in Set.Icc T (2 * T), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ (1 / T) * ((T + C_mv * (X : ℝ)) * dirichletPolyDiag X a) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + C_mv * (X : ℝ) / T) * dirichletPolyDiag X a := by rw [← mul_assoc, hfac1]
    _ ≤ (1 + C_mv) * dirichletPolyDiag X a := mul_le_mul_of_nonneg_right hfac (dirichletPolyDiag_nonneg X a)
    _ ≤ (1 + C_mv) * (Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P₁, ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          ((Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q)) :=
        mul_le_mul_of_nonneg_left hdiag (by positivity)
    _ = (1 + C_mv) * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P₁, ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q := by ring

/-- **Discrete RH Tilted Moment on `H = E₁^{hol}(N) · Q^q` (BFM Thm. 3.1 + Prime-Shift Cancellation):**
Under `RiemannHypothesis`, for any `c > 0`, there exist `C_t ≥ 1` and `T_t` such that for all `T ≥ T_t`,
`c / L_T T ≤ δ ≤ 1/2`, any `N : ℕ`, and any prime set `Q` disjoint from `primeSet (x0 T)` (`∀ p ∈ Q, p ≤ B_Q`)
with `⌊x0 T⌋₊ ^ N * B_Q ^ q ≤ T / (L_T T)^4`:
`E_disc T [‖E1_hol N T δ‖² * ‖∑ p ∈ Q, coeff p * p^{-s}‖^{2 q}] ≤ C_t * exp(σ_P² / 4) * q! * σ_Q^{2 q}`. -/
theorem seam_c_tilted_moment_disc {c : ℝ} (hc : 0 < c) :
    ∃ C_t T_t : ℝ, 1 ≤ C_t ∧ Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_t ∧
      (RiemannHypothesis → ∀ {T δ : ℝ} (_hT : T_t ≤ T) (_hδ_lb : c / L_T T ≤ δ) (_hδ_ub : δ ≤ 1 / 2)
        {N : ℕ} {Q : Finset ℕ} (_hQ : ∀ p ∈ Q, Nat.Prime p) (_hdisj : Disjoint (primeSet (x0 T)) Q)
        {B_Q q : ℕ} (_hBQ : 1 ≤ B_Q) (_hQB : ∀ p ∈ Q, p ≤ B_Q) (coeff : ℕ → ℂ)
        (_hlen : ((⌊x0 T⌋₊ ^ N * B_Q ^ q : ℕ) : ℝ) ≤ T / (L_T T) ^ 4),
        E_disc T (fun t => ‖E1_hol N T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
            ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q)) ≤
          C_t * Real.exp ((1 / 4 : ℝ) * ∑ p ∈ primeSet (x0 T), ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
            (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) := by
  obtain ⟨C_bfm, hCbfm, hbfm⟩ := bfm_shifted_moment_Ncount
  obtain ⟨T_N, hTN100, hTN⟩ := Ncount_lower_bound_of_RvM
  set C_c : ℝ := |Real.log (1 / c)| + 30
  have hCc : 30 ≤ C_c := by dsimp only [C_c]; linarith [abs_nonneg (Real.log (1 / c))]
  set L3_req : ℝ := max (Real.exp 3) (max (C_c + 100) 200)
  set T_t : ℝ := max T_N (Real.exp (Real.exp (Real.exp L3_req)))
  have hTe4 : Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_t :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _)))).trans (le_max_right _ _)
  refine ⟨1 + 20 * (10 / Real.pi + C_bfm), T_t,
    by have hpi : (0 : ℝ) ≤ 10 / Real.pi := by positivity
       linarith only [hpi, hCbfm], hTe4,
    fun hRH {T δ} hT hδ_lb hδ_ub {N Q} hQ hdisj {B_Q q} hBQ hQB coeff hlen => ?_⟩
  have hTN_T : T_N ≤ T := (le_max_left _ _).trans hT
  have hTe3 : Real.exp (Real.exp (Real.exp L3_req)) ≤ T := (le_max_right _ _).trans hT
  have hT100 : 100 ≤ T := hTN100.trans hTN_T
  have hT_pos : 0 < T := by linarith
  have hLT_ge : Real.exp (Real.exp L3_req) ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp (Real.exp L3_req))]; exact Real.log_le_log (Real.exp_pos _) hTe3
  have hL2_ge : Real.exp L3_req ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp (Real.exp L3_req)]; exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hL3_ge : L3_req ≤ L_3 T := by
    unfold L_3 L_2 at *; rw [← Real.log_exp L3_req]; exact Real.log_le_log (Real.exp_pos _) hL2_ge
  have hL3_200 : 200 ≤ L_3 T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL3_ge
  have hL3_Cc : C_c + 100 ≤ L_3 T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL3_ge
  have hL3_pos : 0 < L_3 T := by linarith
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos _) hL2_ge
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  -- Tower bounds: `(L_3)^4 ≤ L_2` and `(L_2)^40 ≤ L_T`
  have hL2_gt_L3 : (L_3 T) ^ 4 ≤ L_2 T := by
    have hs := Real.sum_le_exp_of_nonneg hL3_pos.le 6
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    rw [show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos] at hs
    have h1 : (L_3 T) ^ 4 ≤ (L_3 T) ^ 5 / 120 := by
      nlinarith only [hL3_200, pow_nonneg hL3_pos.le 4, show (L_3 T) ^ 5 = L_3 T * (L_3 T) ^ 4 by ring]
    nlinarith only [hs, h1, hL3_pos, pow_nonneg hL3_pos.le 2, pow_nonneg hL3_pos.le 3, pow_nonneg hL3_pos.le 4]
  have hL2_ge1000 : 1000 ≤ L_2 T := by
    have h4 : (200 : ℝ) ^ 4 ≤ (L_3 T) ^ 4 := pow_le_pow_left₀ (by norm_num) hL3_200 4
    norm_num at h4; linarith only [h4, hL2_gt_L3]
  have hL2_huge : (10 ^ 26 : ℝ) ≤ L_2 T := by
    have he20 : (1000 : ℝ) ≤ Real.exp 20 := by
      have hs4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hs4; norm_num at hs4; linarith only [hs4]
    have he200 : (10 ^ 26 : ℝ) ≤ Real.exp 200 := by
      have h1 := pow_le_pow_left₀ (by norm_num) he20 10
      rw [← Real.exp_nat_mul] at h1; norm_num at h1; linarith only [h1]
    exact he200.trans ((Real.exp_le_exp.mpr hL3_200).trans (show Real.exp (L_3 T) ≤ L_2 T from (Real.exp_log hL2_pos).le))
  have hbeta0_eq : beta0 T = ((L_2 T) ^ 30)⁻¹ := by
    unfold beta0; rw [show (-30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast]
  have hlogx0_eq : Real.log (x0 T) = L_T T / (L_2 T) ^ 30 := by
    unfold x0; rw [Real.log_rpow hT_pos, hbeta0_eq, ← div_eq_inv_mul]; rfl
  have hlogx0_ge : 10 ≤ Real.log (x0 T) := by
    rw [hlogx0_eq, le_div_iff₀ (pow_pos hL2_pos 30)]
    have hLT_exp : (L_2 T / 32) ^ 32 ≤ L_T T := by
      have h2 := pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (L_2 T / 32)] : L_2 T / 32 ≤ Real.exp (L_2 T / 32)) 32
      rw [← Real.exp_nat_mul, show ((32 : ℕ) : ℝ) * (L_2 T / 32) = L_2 T by norm_num; ring,
        show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos] at h2; exact h2
    have h32 : 10 * (L_2 T) ^ 30 ≤ (L_2 T / 32) ^ 32 := by
      have hbig : 10 * (32 : ℝ) ^ 32 ≤ (L_2 T) ^ 2 := by nlinarith only [hL2_huge]
      rw [div_pow, le_div_iff₀ (by positivity)]
      rw [show (L_2 T) ^ 32 = (L_2 T) ^ 2 * (L_2 T) ^ 30 by ring]
      nlinarith only [hbig, pow_nonneg hL2_pos.le 30]
    exact h32.trans hLT_exp
  have hx0_ge2 : 2 ≤ x0 T := by
    have hx0_pos : 0 < x0 T := Real.rpow_pos_of_pos hT_pos _
    rw [← Real.exp_log hx0_pos]
    exact (by linarith only [Real.add_one_le_exp (10 : ℝ)] : (2 : ℝ) ≤ Real.exp 10).trans (Real.exp_le_exp.mpr hlogx0_ge)
  -- Setup `P₁`, `M₁`, `c'`, `k'`, `a₁`, `a₂`, `a = dirichletConv a₁ a₂`
  set P₁ : Finset ℕ := primeSet (x0 T)
  set B₁ : ℕ := ⌊x0 T⌋₊
  have hB1 : 1 ≤ B₁ := Nat.le_floor (by norm_num; linarith only [hx0_ge2])
  have hP1B : ∀ p ∈ P₁, p ≤ B₁ := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  set X₁ : ℕ := B₁ ^ N
  set X₂ : ℕ := B_Q ^ q
  set X : ℕ := X₁ * X₂
  have hX1 : 1 ≤ X := Nat.mul_pos (pow_pos hB1 N) (pow_pos hBQ q)
  set M₁ : ℝ := 15 + Z_lam (δ * Real.log (x0 T))
  have hM1_ge15 : 15 ≤ M₁ := by
    dsimp only [M₁]; linarith only [Z_lam_nonneg (mul_pos hδ_pos (by linarith only [hlogx0_ge]))]
  have hM1_pos : 0 < M₁ := by linarith only [hM1_ge15]
  set k' : ℝ := M₁ / 2
  set c' : ℕ → ℂ := fun p => c_prime (x0 T) δ p / (M₁ : ℂ)
  have hc'_le1 : ∀ p ∈ P₁, ‖c' p‖ ≤ 1 := fun p hp => by
    have hpr := primeSet_prime (x0 T) p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hpx : (p : ℝ) ≤ x0 T :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith only [hx0_ge2]))
    have hcp : ‖c_prime (x0 T) δ p‖ ≤ M₁ := by
      unfold c_prime
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
      have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith only [hδ_pos])
      have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).2
      have hu_le : Real.log (p : ℝ) / Real.log (x0 T) ≤ 1 := (div_le_one (by linarith only [hlogx0_ge])).mpr (Real.log_le_log hp_pos hpx)
      have h2u : (Real.log (p : ℝ) / Real.log (x0 T)) * (1 - Real.log (p : ℝ) / Real.log (x0 T)) ≤ 1 / 4 := by
        nlinarith only [sq_nonneg (Real.log (p : ℝ) / Real.log (x0 T) - 1 / 2)]
      have hZ_nn : 0 ≤ Z_lam (δ * Real.log (x0 T)) := Z_lam_nonneg (mul_pos hδ_pos (by linarith only [hlogx0_ge]))
      calc |b_delta p (x0 T) δ| * (p : ℝ) ^ (-δ) ≤ |b_delta p (x0 T) δ| * 1 := mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
        _ = |b_delta p (x0 T) δ| := mul_one _
        _ ≤ M₁ := by dsimp only [M₁]; nlinarith only [hb, hu_le, h2u, hZ_nn]
    dsimp only [c']; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM1_pos, div_le_one hM1_pos]
    exact hcp
  set a₁ : ℕ → ℂ := blockExpCoeff P₁ k' N c'
  set a₂ : ℕ → ℂ := blockHomCoeff Q q coeff
  set a : ℕ → ℂ := dirichletConv a₁ a₂
  have hX1_sm : ∀ n, isSmoothOn P₁ n → n.primeFactorsList.length ≤ N → n ≤ X₁ := fun n hs hl => smooth_len_le_pow hP1B hB1 hs hl
  have hX2_sm : ∀ n, isSmoothOn Q n → n.primeFactorsList.length ≤ q → n ≤ X₂ := fun n hs hl => smooth_len_le_pow hQB hBQ hs hl
  have ha1_sm : ∀ n, ¬isSmoothOn P₁ n → a₁ n = 0 := fun n h => by unfold a₁ blockExpCoeff; simp [h]
  have ha2_sm : ∀ n, ¬isSmoothOn Q n → a₂ n = 0 := fun n h => by unfold a₂ blockHomCoeff; simp [h]
  have ha1_X : ∀ n, X₁ < n → a₁ n = 0 := fun n hgt => by unfold a₁ blockExpCoeff; rw [ite_eq_right_iff]; exact fun hc => absurd (hX1_sm n hc.1 hc.2) (not_le.mpr hgt)
  have ha2_X : ∀ n, X₂ < n → a₂ n = 0 := fun n hgt => by unfold a₂ blockHomCoeff; rw [ite_eq_right_iff]; exact fun hc => absurd (hX2_sm n hc.1 hc.2.le) (not_le.mpr hgt)
  have hpoly : ∀ t : ℝ,
      ‖E1_hol N T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 *
        ‖∑ p ∈ Q, coeff p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ^ (2 * q) =
      ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := fun t => by
    set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    rw [dirichletPolyAt_dirichletConv le_rfl ha1_X ha2_X s,
      dirichletPolyAt_blockExp_eq (primeSet_prime (x0 T)) k' N X₁ c' s hX1_sm,
      dirichletPolyAt_blockHom_eq hQ q X₂ coeff s hX2_sm, norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm q 2]
    have hE_eq : truncExp N ((k' : ℂ) * ∑ p ∈ P₁, c' p * (p : ℂ) ^ (-s)) = E1_hol N T δ s := by
      unfold E1_hol P_1 P_x; congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [k', c']; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hM1_pos.ne']
    rw [hE_eq]
  have hdiag : dirichletPolyDiag X a ≤
      Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P₁, ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
        ((Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q) := by
    rw [dirichletPolyDiag_dirichletConv hdisj le_rfl ha1_sm ha2_sm ha1_X ha2_X]
    have h1 := dirichletPolyDiag_blockExp_le (primeSet_prime (x0 T)) k' N X₁ c' hX1_sm
    have h1eq : k' ^ 2 * ∑ p ∈ P₁, ‖c' p‖ ^ 2 / (p : ℝ) =
        (1 / 4 : ℝ) * ∑ p ∈ P₁, ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [k', c']; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM1_pos, div_pow]
      field_simp [hM1_pos.ne']; ring
    rw [h1eq] at h1
    exact mul_le_mul h1 (dirichletPolyDiag_blockHom_le hQ q X₂ coeff hX2_sm) (dirichletPolyDiag_nonneg X₂ a₂) (Real.exp_pos _).le
  -- Handle `X = 1` (trivial: `dirichletPolyAt 1 a s = a 1`, constant!) vs `2 ≤ X` (BFM Thm. 3.1!)
  by_cases hX2 : 2 ≤ X
  · -- Verify `hvanish` for `p > x0 T` and `hrec` with `k'`
    have ha_rec : ∀ p r n : ℕ, Nat.Prime p → 1 ≤ r → 1 ≤ n → a n ≠ 0 →
        ‖a (p ^ r * n)‖ ≤ k' ^ r / (Nat.factorial r : ℝ) * ‖a n‖ :=
      dirichletConv_prime_pow_rec hdisj (by positivity) ha1_sm ha2_sm
        (blockExpCoeff_prime_pow_rec (by positivity) N hc'_le1)
        (fun p r n hp hr hn han => by
          dsimp only [a₂] at han ⊢
          rw [blockHomCoeff_prime_pow_zero p r n hp hr hn han, norm_zero]; positivity)
    have ha_vanish : ∀ p n : ℕ, Nat.Prime p → 1 ≤ n → a n ≠ 0 → x0 T < (p : ℝ) → a (p * n) = 0 := by
      intro p n hp hn han hpgt
      have hp_not_P1 : p ∉ P₁ := by
        intro hp1
        have hle : (p : ℝ) ≤ x0 T :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2) (Nat.floor_le (by linarith only [hx0_ge2]))
        linarith only [hle, hpgt]
      by_cases hpQ : p ∈ Q
      · -- `p ∈ Q`: factor `n = n₁ * n₂`, then `a₂ (p * n₂) = 0` by `blockHomCoeff_prime_pow_zero`!
        have hn_sm : isSmoothOn (P₁ ∪ Q) n := by
          by_contra hnot; exact han (dirichletConv_smooth ha1_sm ha2_sm n hnot)
        -- Write `p * n` via `dirichletConv`: every divisor `d ∣ p * n` with `a₁ d ≠ 0` has `d` `P₁`-smooth so `p ∤ d`, hence `p ∣ (p*n)/d`!
        -- Even simpler: `dirichletConv_prime_pow_rec` at `r = 1` doesn't need `p ∉ P₁`; just check `d ∣ p * n`:
        unfold a dirichletConv
        refine Finset.sum_eq_zero fun d hd => ?_
        by_cases ha1d : a₁ d = 0
        · simp [ha1d]
        have hd_sm : isSmoothOn P₁ d := by by_contra hnot; exact ha1d (ha1_sm d hnot)
        have hd_dvd : d ∣ p * n := (Nat.mem_divisors.mp hd).1
        have hp_not_dvd_d : ¬(p ∣ d) := fun hpd => hp_not_P1 (hd_sm.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by have := hd_sm.1; omega⟩))
        have hd_dvd_n : d ∣ n := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_d).symm.dvd_of_dvd_mul_left hd_dvd
        have hquot : p * n / d = p * (n / d) := Nat.mul_div_assoc p hd_dvd_n
        rw [hquot]
        by_cases ha2q : a₂ (n / d) = 0
        · by_cases ha2pq : a₂ (p * (n / d)) = 0
          · rw [ha2pq, mul_zero]
          · exfalso
            have hpnd_sm : isSmoothOn Q (p * (n / d)) := by by_contra hnot; exact ha2pq (ha2_sm _ hnot)
            have hnd1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_n) hd_sm.1
            have hnd_sm : isSmoothOn Q (n / d) := ⟨hnd1, fun r hr => hpnd_sm.2 r
              (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1,
                dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hr).2.1 p, by have := hpnd_sm.1; omega⟩)⟩
            have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
            have han_eq : a n = a₁ d * a₂ (n / d) := by
              conv_lhs => rw [← hmul]
              exact dirichletConv_mul_of_disjoint hdisj ha1_sm ha2_sm hd_sm hnd_sm
            exact han (by rw [han_eq, ha2q, mul_zero])
        · have hnd1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_n) hd_sm.1
          have h0 := blockHomCoeff_prime_pow_zero (P := Q) (m := q) (c := coeff) p 1 (n / d) hp le_rfl hnd1 ha2q
          rw [pow_one] at h0; dsimp only [a₂]; rw [h0, mul_zero]
      · -- `p ∉ P₁ ∪ Q`: `p * n` is not `(P₁ ∪ Q)`-smooth!
        apply dirichletConv_smooth ha1_sm ha2_sm (p * n)
        intro hsm
        have hp_mem : p ∈ P₁ ∪ Q := hsm.2 p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p n, by have := hsm.1; omega⟩)
        rcases Finset.mem_union.mp hp_mem with h1 | h2
        · exact hp_not_P1 h1
        · exact hpQ h2
    -- Apply `seam_c_tilted_shift_bound` at `B = x0 T`, `k = k'`
    have hshift := seam_c_tilted_shift_bound (X := X) (B := x0 T) (k := k') (by linarith only [hx0_ge2]) (by positivity) a ha_vanish ha_rec
    -- Bound `(k' * (log(x0 T) + log 4 + 4) + 100 * k'^2 * exp(k'/2)) / L_T T ≤ 10`
    have hk'_le : k' ≤ 16 * L_3 T + C_c := by
      have hlam_ge : c * beta0 T ≤ δ * Real.log (x0 T) := by
        unfold x0; rw [Real.log_rpow hT_pos]
        have h1 := mul_le_mul_of_nonneg_right hδ_lb (show 0 ≤ beta0 T * L_T T by unfold beta0; positivity)
        have h2 : c / L_T T * (beta0 T * L_T T) = c * beta0 T := by field_simp [hLT_pos.ne']
        change c * beta0 T ≤ δ * (beta0 T * L_T T); linarith only [h1, h2]
      have hZ := (Z_lam_anti (by unfold beta0; positivity) hlam_ge).trans (Z_lam_le_log_one_add_inv (by unfold beta0; positivity))
      have hinv : 1 / (c * beta0 T) = (1 / c) * (L_2 T) ^ 30 := by
        rw [hbeta0_eq]; field_simp [hc.ne', (pow_pos hL2_pos 30).ne']
      rw [hinv] at hZ
      have h1add : 1 + (1 / c) * (L_2 T) ^ 30 ≤ (1 + 1 / c) * (L_2 T) ^ 30 := by
        have : (1 : ℝ) ≤ (L_2 T) ^ 30 := one_le_pow₀ (by linarith only [hL2_ge1000])
        nlinarith only [this, show 0 ≤ 1 / c by positivity]
      have hlog_c : Real.log (1 + 1 / c) ≤ |Real.log (1 / c)| + 2 := by
        have hlog2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        by_cases hc1 : 1 / c ≤ 1
        · calc Real.log (1 + 1 / c) ≤ Real.log 2 := Real.log_le_log (by positivity) (by linarith)
            _ ≤ |Real.log (1 / c)| + 2 := by linarith only [hlog2, abs_nonneg (Real.log (1 / c))]
        · push Not at hc1
          calc Real.log (1 + 1 / c) ≤ Real.log (2 * (1 / c)) := Real.log_le_log (by positivity) (by linarith)
            _ = Real.log 2 + Real.log (1 / c) := Real.log_mul (by norm_num) (by positivity)
            _ ≤ |Real.log (1 / c)| + 2 := by linarith only [hlog2, le_abs_self (Real.log (1 / c))]
      have hZ_bd : Z_lam (δ * Real.log (x0 T)) ≤ |Real.log (1 / c)| + 2 + 30 * L_3 T := by
        calc Z_lam (δ * Real.log (x0 T)) ≤ Real.log ((1 + 1 / c) * (L_2 T) ^ 30) := hZ.trans (Real.log_le_log (by positivity) h1add)
          _ = Real.log (1 + 1 / c) + 30 * L_3 T := by
              rw [Real.log_mul (by positivity) (pow_pos hL2_pos 30).ne', Real.log_pow]; norm_num; rfl
          _ ≤ |Real.log (1 / c)| + 2 + 30 * L_3 T := by linarith only [hlog_c]
      dsimp only [k', M₁, C_c]; linarith only [hZ_bd, hL3_pos, abs_nonneg (Real.log (1 / c))]
    have hk'_le_17 : k' ≤ 17 * L_3 T := by linarith only [hk'_le, hL3_Cc]
    have hshift_div : |dirichletPolyShift X a| ≤ 10 * L_T T * dirichletPolyDiag X a := by
      have hterm1 : k' * (Real.log (x0 T) + Real.log 4 + 4) ≤ 5 * L_T T := by
        have h4 : Real.log 4 + 4 ≤ 10 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hsum_le : Real.log (x0 T) + Real.log 4 + 4 ≤ 2 * (L_T T / (L_2 T) ^ 30) := by
          rw [hlogx0_eq] at hlogx0_ge ⊢; linarith only [h4, hlogx0_ge]
        have hkL2 : 17 * L_3 T ≤ (L_2 T) ^ 30 := by
          have h1 : (L_2 T) ^ 1 ≤ (L_2 T) ^ 30 := pow_le_pow_right₀ (by linarith only [hL2_ge1000]) (by norm_num)
          have h2 : 17 * L_3 T ≤ (L_3 T) ^ 4 := by
            have h3 : (200 : ℝ) ^ 3 ≤ (L_3 T) ^ 3 := pow_le_pow_left₀ (by norm_num) hL3_200 3
            norm_num at h3; nlinarith only [h3, hL3_pos, show (L_3 T) ^ 4 = L_3 T * (L_3 T) ^ 3 by ring]
          linarith only [h1, h2, hL2_gt_L3, pow_one (L_2 T)]
        calc k' * (Real.log (x0 T) + Real.log 4 + 4) ≤ (17 * L_3 T) * (2 * (L_T T / (L_2 T) ^ 30)) :=
              mul_le_mul hk'_le_17 hsum_le (by linarith only [hlogx0_ge, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) (by positivity)
          _ ≤ (L_2 T) ^ 30 * (2 * (L_T T / (L_2 T) ^ 30)) := mul_le_mul_of_nonneg_right hkL2 (by positivity)
          _ = 2 * L_T T := by field_simp [(pow_pos hL2_pos 30).ne']
          _ ≤ 5 * L_T T := by linarith only [hLT_pos]
      have hterm2 : 100 * k' ^ 2 * Real.exp (k' / 2) ≤ 5 * L_T T := by
        have hexp_k : Real.exp (k' / 2) ≤ (L_2 T) ^ 9 := by
          calc Real.exp (k' / 2) ≤ Real.exp (9 * L_3 T) := Real.exp_le_exp.mpr (by linarith only [hk'_le_17, hL3_pos])
            _ = (L_2 T) ^ 9 := by
                rw [show 9 * L_3 T = ((9 : ℕ) : ℝ) * L_3 T by norm_num, Real.exp_nat_mul,
                  show Real.exp (L_3 T) = L_2 T from Real.exp_log hL2_pos]
        have hk2 : 100 * k' ^ 2 ≤ (L_2 T) ^ 2 := by
          have h1 : 100 * (17 * L_3 T) ^ 2 ≤ (L_3 T) ^ 4 := by
            have h2 : (200 : ℝ) ^ 2 ≤ (L_3 T) ^ 2 := pow_le_pow_left₀ (by norm_num) hL3_200 2
            norm_num at h2; nlinarith only [h2, pow_nonneg hL3_pos.le 2, show (L_3 T) ^ 4 = (L_3 T) ^ 2 * (L_3 T) ^ 2 by ring]
          have h3 : 100 * k' ^ 2 ≤ 100 * (17 * L_3 T) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk'_le_17 2) (by norm_num)
          have h4 : L_2 T ≤ (L_2 T) ^ 2 := by nlinarith only [hL2_ge1000]
          linarith only [h1, h3, h4, hL2_gt_L3]
        have h11 : (L_2 T) ^ 11 ≤ L_T T := by
          have h2 := pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (L_2 T / 12)] : L_2 T / 12 ≤ Real.exp (L_2 T / 12)) 12
          rw [← Real.exp_nat_mul, show ((12 : ℕ) : ℝ) * (L_2 T / 12) = L_2 T by norm_num; ring,
            show Real.exp (L_2 T) = L_T T from Real.exp_log hLT_pos, div_pow, div_le_iff₀ (by positivity)] at h2
          have h12 : (12 : ℝ) ^ 12 ≤ L_2 T := (by norm_num : (12 : ℝ) ^ 12 ≤ 10 ^ 26).trans hL2_huge
          have h3 : (L_2 T) ^ 11 * (12 : ℝ) ^ 12 ≤ (L_2 T) ^ 12 := by
            rw [show (L_2 T) ^ 12 = (L_2 T) ^ 11 * L_2 T by ring]
            exact mul_le_mul_of_nonneg_left h12 (pow_nonneg hL2_pos.le 11)
          nlinarith only [h3, h2, show (0 : ℝ) < (12 : ℝ) ^ 12 by positivity]
        calc 100 * k' ^ 2 * Real.exp (k' / 2) ≤ (L_2 T) ^ 2 * (L_2 T) ^ 9 := mul_le_mul hk2 hexp_k (Real.exp_pos _).le (by positivity)
          _ = (L_2 T) ^ 11 := by ring
          _ ≤ 5 * L_T T := by linarith only [h11, hLT_pos]
      exact hshift.trans (mul_le_mul_of_nonneg_right (by linarith only [hterm1, hterm2]) (dirichletPolyDiag_nonneg X a))
    -- Apply `bfm_shifted_moment_Ncount`!
    have hTe4 : Real.exp 4 ≤ T := by
      have h200 : (200 : ℝ) ≤ L3_req := (le_max_right (C_c + 100) 200).trans (le_max_right _ _)
      have h1 : (4 : ℝ) ≤ Real.exp (Real.exp L3_req) := by
        linarith only [Real.add_one_le_exp (Real.exp L3_req), Real.add_one_le_exp L3_req, h200]
      exact (Real.exp_le_exp.mpr h1).trans hTe3
    have hXlen : (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T := by
      have hLT4 : 4 ≤ L_T T := by unfold L_T; rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hTe4
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      have hX_le_T : (X : ℝ) ≤ T := hlen.trans (div_le_self hT_pos.le (one_le_pow₀ (by linarith only [hLT4])))
      have hlogXT : Real.log ((X : ℝ) * T) ≤ 2 * L_T T := by
        rw [Real.log_mul hX_pos.ne' hT_pos.ne']
        have h1 : Real.log (X : ℝ) ≤ L_T T := Real.log_le_log hX_pos hX_le_T
        change Real.log (X : ℝ) + L_T T ≤ 2 * L_T T; linarith only [h1]
      have hlogXT_nn : 0 ≤ Real.log ((X : ℝ) * T) :=
        Real.log_nonneg (by nlinarith only [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX1, show (1 : ℝ) ≤ T by linarith only [hT100]])
      have hsq : (Real.log ((X : ℝ) * T)) ^ 2 ≤ 4 * (L_T T) ^ 2 := by
        have := pow_le_pow_left₀ hlogXT_nn hlogXT 2; linarith only [this]
      calc _ ≤ (T / (L_T T) ^ 4) * (4 * (L_T T) ^ 2) := mul_le_mul hlen hsq (sq_nonneg _) (by positivity)
        _ = T * (4 / (L_T T) ^ 2) := by field_simp [(by linarith only [hLT4] : L_T T ≠ 0)]
        _ ≤ T * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith only [hLT4])) hT_pos.le
        _ = T := mul_one T
    have hbfm_bd := hbfm hRH X T a hX2 (by linarith only [hT100])
    have hN_lb : T * L_T T / 20 ≤ (Zeta23.Ncount T (2 * T) : ℝ) := hTN hTN_T
    have hN_pos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) := by linarith only [hN_lb, mul_pos hT_pos hLT_pos]
    simp_rw [hpoly]
    unfold E_disc
    have hsum_eq_rho :
        ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ 2 =
        ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hnt := ((Zeta23.zerosIn_finite T (2 * T)).mem_toFinset.mp hρ).1
      have hre : ρ.re = 1 / 2 := hRH ρ hnt.1
        (fun ⟨n, hn⟩ => by have h := congrArg Complex.re hn; simp at h; linarith [hnt.2.1])
        (fun h1 => by have h := congrArg Complex.re h1; simp at h; linarith [hnt.2.2])
      have hρ_eq : (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) = ρ := by
        apply Complex.ext <;> simp [hre]
      rw [hρ_eq]
    rw [hsum_eq_rho]
    have hsum_le : ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
        ((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) * dirichletPolyDiag X a := by
      have h1 := (abs_le.mp hbfm_bd).2
      have h2 : -(T / Real.pi * dirichletPolyShift X a) ≤ (10 / Real.pi) * (T * L_T T) * dirichletPolyDiag X a := by
        have h3 := (abs_le.mp hshift_div).1
        have h4 := mul_le_mul_of_nonneg_left (show -dirichletPolyShift X a ≤ 10 * L_T T * dirichletPolyDiag X a by linarith only [h3])
          (show 0 ≤ T / Real.pi by positivity)
        linarith only [h4, show T / Real.pi * (-dirichletPolyShift X a) = -(T / Real.pi * dirichletPolyShift X a) by ring,
          show T / Real.pi * (10 * L_T T * dirichletPolyDiag X a) = (10 / Real.pi) * (T * L_T T) * dirichletPolyDiag X a by ring]
      have hLT1 : 1 ≤ L_T T := by linarith only [hLT_ge, Real.add_one_le_exp (Real.exp L3_req), Real.exp_pos L3_req]
      have h3 : C_bfm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a ≤
          C_bfm * (T * L_T T) * dirichletPolyDiag X a := by
        have hT_le : T ≤ T * L_T T := by nlinarith only [hT_pos, hLT1]
        have hXT : (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T * L_T T := hXlen.trans hT_le
        have h4 := mul_le_mul_of_nonneg_left hXT hCbfm.le
        have h5 := mul_le_mul_of_nonneg_right h4 (dirichletPolyDiag_nonneg X a)
        linarith only [h5, show C_bfm * ((X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2) * dirichletPolyDiag X a =
          C_bfm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a by ring]
      linarith only [h1, h2, h3, show ((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) * dirichletPolyDiag X a =
        (Zeta23.Ncount T (2 * T) : ℝ) * dirichletPolyDiag X a +
          (10 / Real.pi) * (T * L_T T) * dirichletPolyDiag X a +
          C_bfm * (T * L_T T) * dirichletPolyDiag X a by ring]
    -- Clean divide by `Ncount`!
    have hrat : (T * L_T T) / (Zeta23.Ncount T (2 * T) : ℝ) ≤ 20 := by
      rw [div_le_iff₀ hN_pos]; linarith only [hN_lb]
    have hdiv : ((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) / (Zeta23.Ncount T (2 * T) : ℝ) ≤
        1 + 20 * (10 / Real.pi + C_bfm) := by
      rw [add_div, div_self hN_pos.ne', mul_div_assoc]
      have hpos_c : 0 ≤ 10 / Real.pi + C_bfm := by positivity
      nlinarith only [hrat, hpos_c]
    calc _ ≤ (((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) * dirichletPolyDiag X a) /
            (Zeta23.Ncount T (2 * T) : ℝ) := div_le_div_of_nonneg_right hsum_le hN_pos.le
      _ = (((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) / (Zeta23.Ncount T (2 * T) : ℝ)) *
            dirichletPolyDiag X a := by ring
      _ ≤ (1 + 20 * (10 / Real.pi + C_bfm)) * dirichletPolyDiag X a :=
          mul_le_mul_of_nonneg_right hdiv (dirichletPolyDiag_nonneg X a)
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hdiag (by positivity : 0 ≤ 1 + 20 * (10 / Real.pi + C_bfm))
          linarith only [this, show (1 + 20 * (10 / Real.pi + C_bfm)) *
            (Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P₁, ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
              ((Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q)) =
            (1 + 20 * (10 / Real.pi + C_bfm)) *
              Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P₁, ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
              (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q by ring]
  · -- `X = 1` (`X < 2` and `1 ≤ X`): `dirichletPolyAt 1 a s = a 1` is constant, `E_disc T (fun _ => ‖a 1‖²) = ‖a 1‖² = dirichletPolyDiag 1 a`!
    have hXeq : X = 1 := by omega
    simp_rw [hpoly, hXeq]
    have hconst : ∀ t : ℝ, ‖dirichletPolyAt 1 a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = dirichletPolyDiag 1 a := fun t => by
      unfold dirichletPolyAt dirichletPolyDiag; simp
    simp_rw [hconst]
    have hE_const : E_disc T (fun _ => dirichletPolyDiag 1 a) ≤ dirichletPolyDiag 1 a := by
      unfold E_disc
      rw [← Finset.sum_mul]
      have hsum_eq : ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) =
          (Zeta23.Ncount T (2 * T) : ℝ) := by
        unfold Zeta23.Ncount
        rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T)), Nat.cast_sum]
      rw [hsum_eq]
      by_cases hN : (Zeta23.Ncount T (2 * T) : ℝ) = 0
      · simp [hN, dirichletPolyDiag_nonneg]
      · rw [mul_div_cancel_left₀ _ hN]
    rw [hXeq] at hdiag
    have hle1 : dirichletPolyDiag 1 a ≤ (1 + 20 * (10 / Real.pi + C_bfm)) * dirichletPolyDiag 1 a := by
      have hpos_c : 0 ≤ 10 / Real.pi + C_bfm := by positivity
      nlinarith only [dirichletPolyDiag_nonneg 1 a, hpos_c]
    exact hE_const.trans (hle1.trans (by
      have := mul_le_mul_of_nonneg_left hdiag (by positivity : 0 ≤ 1 + 20 * (10 / Real.pi + C_bfm))
      linarith only [this, show (1 + 20 * (10 / Real.pi + C_bfm)) *
        (Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P₁, ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          ((Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q)) =
        (1 + 20 * (10 / Real.pi + C_bfm)) *
          Real.exp ((1 / 4 : ℝ) * ∑ p ∈ P₁, ‖c_prime (x0 T) δ p‖ ^ 2 / (p : ℝ)) *
          (Nat.factorial q : ℝ) * (∑ p ∈ Q, ‖coeff p‖ ^ 2 / (p : ℝ)) ^ q by ring]))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: both continuous and discrete tilted moments yield explicit finite constants. -/
example :
    (∃ C_t : ℝ, 1 ≤ C_t) ∧
    (∃ C_t T_t : ℝ, 1 ≤ C_t ∧ Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_t) := by
  obtain ⟨C1, h1, _⟩ := seam_c_tilted_moment_cont
  obtain ⟨C2, T2, h2, hT2, _⟩ := seam_c_tilted_moment_disc (c := 1) (by norm_num)
  exact ⟨⟨C1, h1⟩, ⟨C2, T2, h2, hT2⟩⟩

end MicroWindow.SeamC
