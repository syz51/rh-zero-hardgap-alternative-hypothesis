/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.RatDefs
import HardGapBarrier1.LandauGonek.T3A_BFMPart1A_Aux

/-!
# companion Theorem 3(2) — Shared Arithmetic Helpers & Rational `Σ₂` Bound

Pure-Mathlib arithmetic, coprime residue-counting, and dyadic Chebyshev bounds shared by
`RatLG_Sigma24.lean` and `RatLG_Sigma3.lean`, together with the Cauchy–Schwarz `Σ₂` bound:
1. `sum_inv_Icc_le_three_log_two_mul`, `sum_nat_Icc_le_sq`.
2. `card_Icc_mul_mod_le`: coprime congruence `(c * x) % q = a` has `≤ N / q + 1` solutions in `Icc 1 N`.
3. `sum_primePow_log_div_le`: dyadic Chebyshev bound `∑_{2 ≤ q ≤ Y, IsPrimePow q} log(2q)/q ≤ 320 log(2Y)`.
4. `inv_sqrt_mul_log_rat_le`: `(√(A/B) log(A/B))⁻¹ ≤ √(BA) / (A - B)` for `0 < B < A`.
5. `rat_sigma2_bound`: `∑_{r₁ < r₂} ‖c r₁‖ ‖c r₂‖ √(r₂/r₁) ≤ 3 X₁ X₂ log(2 X₁ X₂) C₂`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Real Finset

namespace MicroWindow.RationalMVT

noncomputable section

/-! ## 1. Harmonic, Linear, Coprime Residue & Prime-Power Sum Helpers -/

lemma sum_inv_Icc_le_three_log_two_mul {N M : ℕ} (hM : 1 ≤ M) (hNM : N ≤ M) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 3 * Real.log (2 * (M : ℝ)) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogM : Real.log 2 ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  rcases eq_or_ne N 0 with rfl | hN0
  · simp; linarith
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hNM_R : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
    have heq : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) = (harmonic N : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast
      exact Finset.sum_congr rfl fun n _ => one_div _
    rw [heq]
    have h1 : (harmonic N : ℝ) ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N
    have hlogN : Real.log (N : ℝ) ≤ Real.log (2 * (M : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hN1) (by linarith)
    linarith

lemma sum_nat_Icc_le_sq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ≤ (N : ℝ) ^ 2 := by
  calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ)
      ≤ ∑ _n ∈ Finset.Icc 1 N, (N : ℝ) :=
        Finset.sum_le_sum fun n hn => by exact_mod_cast (Finset.mem_Icc.mp hn).2
    _ = ((Finset.Icc 1 N).card : ℝ) * (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (N : ℝ) ^ 2 := by rw [Nat.card_Icc, Nat.add_sub_cancel]; ring

/-- Coprime residue-class counting bound: if `1 ≤ q` and `Nat.Coprime c q`, then any
congruence `(c * x) % q = a` has at most `N / q + 1` solutions `x ∈ Icc 1 N`. -/
lemma card_Icc_mul_mod_le {q c : ℕ} (_hq : 1 ≤ q) (hcop : Nat.Coprime c q) (N a : ℕ) :
    ((Finset.Icc 1 N).filter (fun x => (c * x) % q = a)).card ≤ N / q + 1 := by
  set S := (Finset.Icc 1 N).filter (fun x => (c * x) % q = a)
  by_cases hne : S.Nonempty
  · have hcard_box : (Finset.Icc 0 (N / q)).card = N / q + 1 := by
      simp [Nat.card_Icc]
    rw [← hcard_box]
    refine Finset.card_le_card_of_injOn (fun x => x / q) ?_ ?_
    · intro x hx
      have hxN : x ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Nat.zero_le _, Nat.div_le_div_right hxN⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : (c * x₁) % q = a := (Finset.mem_filter.mp hx₁).2
      have h2 : (c * x₂) % q = a := (Finset.mem_filter.mp hx₂).2
      have hmod_c : c * x₁ ≡ c * x₂ [MOD q] := by
        change (c * x₁) % q = (c * x₂) % q
        rw [h1, h2]
      have hmod : x₁ % q = x₂ % q := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod_c
      dsimp only at heq
      rw [← Nat.div_add_mod x₁ q, ← Nat.div_add_mod x₂ q, heq, hmod]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Dyadic prime-power reciprocal-log sum bound:
`∑_{2 ≤ q ≤ Y, IsPrimePow q} log(2 q) / q ≤ 320 * log(2 Y)` for all `1 ≤ Y`. -/
lemma sum_primePow_log_div_le {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ q ∈ (Finset.Icc 2 Y).filter IsPrimePow, Real.log (2 * (q : ℝ)) / (q : ℝ) ≤
      320 * Real.log (2 * (Y : ℝ)) := by
  have hY1R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hlog2Y_nn : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by linarith)
  by_cases hY1 : Y < 2
  · have hempty : (Finset.Icc 2 Y).filter IsPrimePow = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro q hq
      rw [Finset.mem_Icc] at hq; omega
    rw [hempty, Finset.sum_empty]
    positivity
  push Not at hY1
  set P := (Finset.Icc 2 Y).filter IsPrimePow
  set L := Nat.log 2 Y
  have hmaps : ∀ q ∈ P, Nat.log 2 q ∈ Finset.Icc 1 L := fun q hq => by
    obtain ⟨hqI, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq2, hqY⟩ := Finset.mem_Icc.mp hqI
    rw [Finset.mem_Icc]
    exact ⟨Nat.le_log_of_pow_le (by norm_num) (by simpa using hq2), Nat.log_mono_right hqY⟩
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := P) (t := Finset.Icc 1 L) (g := fun q => Nat.log 2 q)
    (f := fun q => Real.log (2 * (q : ℝ)) / (q : ℝ)) hmaps
  rw [← hfib]
  have hblock : ∀ j ∈ Finset.Icc 1 L,
      ∑ q ∈ P.filter (fun q => Nat.log 2 q = j), Real.log (2 * (q : ℝ)) / (q : ℝ) ≤ 160 := by
    intro j hj
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    set Bj : Finset ℕ := (Finset.Icc 2 ((2 : ℕ) ^ (j + 1))).filter IsPrimePow
    have hsub : P.filter (fun q => Nat.log 2 q = j) ⊆ Bj := by
      intro q hq
      obtain ⟨hqP, hlogq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqI, hpp⟩ := Finset.mem_filter.mp hqP
      obtain ⟨hq2, _⟩ := Finset.mem_Icc.mp hqI
      have hlt : q < 2 ^ (j + 1) := by
        rw [← hlogq]; exact Nat.lt_pow_succ_log_self (by norm_num) q
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2, hlt.le⟩, hpp⟩
    have hterm : ∀ q ∈ P.filter (fun q => Nat.log 2 q = j),
        Real.log (2 * (q : ℝ)) / (q : ℝ) ≤ (2 / ((2 ^ j : ℕ) : ℝ)) * Real.log (q : ℝ) := fun q hq => by
      obtain ⟨hqP, hlogq⟩ := Finset.mem_filter.mp hq
      have hq2 : 2 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqP).1).1
      have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hq_ge : (2 ^ j : ℕ) ≤ q := by
        rw [← hlogq]; exact Nat.pow_log_le_self 2 (by omega)
      have hq_geR : ((2 ^ j : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
      have hlog2q : Real.log (2 * (q : ℝ)) ≤ 2 * Real.log (q : ℝ) := by
        rw [Real.log_mul two_ne_zero (by linarith)]
        linarith [Real.log_le_log (by norm_num) hq2R]
      calc Real.log (2 * (q : ℝ)) / (q : ℝ)
          ≤ (2 * Real.log (q : ℝ)) / ((2 ^ j : ℕ) : ℝ) :=
            div_le_div₀ (by positivity) hlog2q h2j_pos hq_geR
        _ = (2 / ((2 ^ j : ℕ) : ℝ)) * Real.log (q : ℝ) := by ring
    have hcheb : ∑ q ∈ Bj, Real.log (q : ℝ) ≤ 40 * (((2 : ℕ) ^ (j + 1) : ℕ) : ℝ) :=
      HardGapBarrier1.LandauGonek.sum_primePow_log_le (Y := (2 : ℕ) ^ (j + 1))
        (Nat.one_le_pow _ _ (by norm_num))
    calc ∑ q ∈ P.filter (fun q => Nat.log 2 q = j), Real.log (2 * (q : ℝ)) / (q : ℝ)
        ≤ ∑ q ∈ P.filter (fun q => Nat.log 2 q = j), (2 / ((2 ^ j : ℕ) : ℝ)) * Real.log (q : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (2 / ((2 ^ j : ℕ) : ℝ)) * ∑ q ∈ P.filter (fun q => Nat.log 2 q = j), Real.log (q : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / ((2 ^ j : ℕ) : ℝ)) * ∑ q ∈ Bj, Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
              have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
                exact_mod_cast (by omega : 1 ≤ q)
              exact Real.log_nonneg hq1)
            (by positivity)
      _ ≤ (2 / ((2 ^ j : ℕ) : ℝ)) * (40 * (((2 : ℕ) ^ (j + 1) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcheb (by positivity)
      _ = 160 := by
          rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
          field_simp [h2j_pos.ne']; ring
  have hL_le : (L : ℝ) ≤ 2 * Real.log (2 * (Y : ℝ)) := by
    have hpow : (2 : ℝ) ^ L ≤ (Y : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogY : Real.log (Y : ℝ) ≤ Real.log (2 * (Y : ℝ)) :=
      Real.log_le_log hYpos (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  calc ∑ j ∈ Finset.Icc 1 L, ∑ q ∈ P.filter (fun q => Nat.log 2 q = j),
          Real.log (2 * (q : ℝ)) / (q : ℝ)
      ≤ ∑ _j ∈ Finset.Icc 1 L, (160 : ℝ) := Finset.sum_le_sum hblock
    _ = (L : ℝ) * 160 := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (2 * Real.log (2 * (Y : ℝ))) * 160 := mul_le_mul_of_nonneg_right hL_le (by norm_num)
    _ = 320 * Real.log (2 * (Y : ℝ)) := by ring

/-- Elementary lower bound `(A - B) / √(BA) ≤ √(A/B) log(A/B)` for `0 < B < A`. -/
lemma inv_sqrt_mul_log_rat_le {A B : ℕ} (hB : 0 < B) (hBA : B < A) :
    (1 : ℝ) / (Real.sqrt ((A : ℝ) / (B : ℝ)) * Real.log ((A : ℝ) / (B : ℝ))) ≤
      Real.sqrt ((B : ℝ) * (A : ℝ)) / ((A - B : ℕ) : ℝ) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (lt_trans hB hBA)
  set y : ℝ := (A : ℝ) / (B : ℝ)
  have hy1 : 1 < y := (one_lt_div hBpos).mpr (by exact_mod_cast hBA)
  have hypos : 0 < y := by linarith
  have hlog_inv : Real.log y⁻¹ ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hypos)
  rw [Real.log_inv] at hlog_inv
  have hylog : y - 1 ≤ y * Real.log y := by
    have hmul := mul_le_mul_of_nonneg_left (show 1 - y⁻¹ ≤ Real.log y by linarith) hypos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hypos.ne'] at hmul
    exact hmul
  have hdiff_pos : (0 : ℝ) < ((A - B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < A - B)
  have hdiff_eq : ((A - B : ℕ) : ℝ) = (A : ℝ) - (B : ℝ) := Nat.cast_sub hBA.le
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
  have hlog_pos : 0 < Real.log y := Real.log_pos hy1
  rw [div_le_div_iff₀ (mul_pos hsqrt_pos hlog_pos) hdiff_pos, one_mul, hdiff_eq]
  have hsq_eq : Real.sqrt ((B : ℝ) * (A : ℝ)) * Real.sqrt y = (A : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have : (B : ℝ) * (A : ℝ) * y = (A : ℝ) ^ 2 := by simp only [y]; field_simp
    rw [this, Real.sqrt_sq hApos.le]
  calc (A : ℝ) - (B : ℝ) = (B : ℝ) * (y - 1) := by simp only [y]; field_simp
    _ ≤ (B : ℝ) * (y * Real.log y) := mul_le_mul_of_nonneg_left hylog hBpos.le
    _ = (A : ℝ) * Real.log y := by simp only [y]; field_simp
    _ = Real.sqrt ((B : ℝ) * (A : ℝ)) * (Real.sqrt y * Real.log y) := by
        rw [← mul_assoc, hsq_eq]

/-! ## 2. Rational `Σ₂` Bound (Cauchy–Schwarz) -/

/-- **Rational `Σ₂` Bound (`companion` Prop. 1.2 Step 2):**
For all `1 ≤ X₁`, `1 ≤ X₂` and arbitrary `c : ℕ × ℕ → ℂ`,
`∑_{r₁ < r₂} ‖c r₁‖ ‖c r₂‖ √(r₂ / r₁) ≤ 3 X₁ X₂ log(2 X₁ X₂) C₂`. -/
theorem rat_sigma2_bound {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) (c : ℕ × ℕ → ℂ) :
    ∑ r₁ ∈ ratSet X₁ X₂,
      ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) ≤
      3 * (X₁ : ℝ) * (X₂ : ℝ) * Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ)) * ratDiag X₁ X₂ c := by
  set R := ratSet X₁ X₂
  set L := Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))
  set C₂ := ratDiag X₁ X₂ c
  have hX₁X₂ : 1 ≤ X₁ * X₂ := Nat.mul_pos hX₁ hX₂
  have hX₁X₂R : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast hX₁X₂
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hC₂_nn : 0 ≤ C₂ := ratDiag_nonneg X₁ X₂ c
  have hdrop : ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) ≤
      (∑ r₁ ∈ R, ‖c r₁‖ / Real.sqrt (ratVal r₁)) * (∑ r₂ ∈ R, ‖c r₂‖ * Real.sqrt (ratVal r₂)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r₁ hr₁ => ?_
    rw [Finset.mul_sum]
    have hrew : ∀ r₂ ∈ R,
        ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) =
        (‖c r₁‖ / Real.sqrt (ratVal r₁)) * (‖c r₂‖ * Real.sqrt (ratVal r₂)) := fun r₂ hr₂ => by
      rw [Real.sqrt_div (ratVal_pos hr₂).le]; ring
    calc ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
            ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁)
        ≤ ∑ r₂ ∈ R, ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = ∑ r₂ ∈ R, (‖c r₁‖ / Real.sqrt (ratVal r₁)) * (‖c r₂‖ * Real.sqrt (ratVal r₂)) :=
          Finset.sum_congr rfl hrew
  have hcs1 : (∑ r ∈ R, ‖c r‖ / Real.sqrt (ratVal r)) ^ 2 ≤ C₂ * (∑ r ∈ R, (ratVal r)⁻¹) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq R (fun r => ‖c r‖) (fun r => (Real.sqrt (ratVal r))⁻¹)
    have hl : ∑ r ∈ R, ‖c r‖ / Real.sqrt (ratVal r) = ∑ r ∈ R, ‖c r‖ * (Real.sqrt (ratVal r))⁻¹ :=
      Finset.sum_congr rfl fun _ _ => div_eq_mul_inv _ _
    have hr : ∑ r ∈ R, ((Real.sqrt (ratVal r))⁻¹) ^ 2 = ∑ r ∈ R, (ratVal r)⁻¹ :=
      Finset.sum_congr rfl fun r hr => by rw [inv_pow, Real.sq_sqrt (ratVal_pos hr).le]
    rw [hl, ← hr]; exact h
  have hcs2 : (∑ r ∈ R, ‖c r‖ * Real.sqrt (ratVal r)) ^ 2 ≤ C₂ * (∑ r ∈ R, ratVal r) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq R (fun r => ‖c r‖) (fun r => Real.sqrt (ratVal r))
    have hr : ∑ r ∈ R, (Real.sqrt (ratVal r)) ^ 2 = ∑ r ∈ R, ratVal r :=
      Finset.sum_congr rfl fun r hr => Real.sq_sqrt (ratVal_pos hr).le
    rw [← hr]; exact h
  have hinv_sum : ∑ r ∈ R, (ratVal r)⁻¹ ≤ 3 * (X₂ : ℝ) ^ 2 * L := by
    have hsub : R ⊆ Finset.Icc 1 X₁ ×ˢ Finset.Icc 1 X₂ := Finset.filter_subset _ _
    have hle : ∑ r ∈ R, (ratVal r)⁻¹ ≤
        ∑ p ∈ Finset.Icc 1 X₁ ×ˢ Finset.Icc 1 X₂, (p.2 : ℝ) / (p.1 : ℝ) := by
      refine (Finset.sum_congr rfl fun r _ => by unfold ratVal; rw [inv_div]).trans_le ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hprod : ∑ p ∈ Finset.Icc 1 X₁ ×ˢ Finset.Icc 1 X₂, (p.2 : ℝ) / (p.1 : ℝ) =
        (∑ m ∈ Finset.Icc 1 X₁, (1 : ℝ) / (m : ℝ)) * (∑ n ∈ Finset.Icc 1 X₂, (n : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    have hH1 : ∑ m ∈ Finset.Icc 1 X₁, (1 : ℝ) / (m : ℝ) ≤ 3 * L := by
      simpa [L, Nat.cast_mul, mul_assoc] using
        sum_inv_Icc_le_three_log_two_mul hX₁X₂ (Nat.le_mul_of_pos_right X₁ hX₂)
    calc ∑ r ∈ R, (ratVal r)⁻¹
        ≤ (∑ m ∈ Finset.Icc 1 X₁, (1 : ℝ) / (m : ℝ)) * (∑ n ∈ Finset.Icc 1 X₂, (n : ℝ)) :=
          hle.trans_eq hprod
      _ ≤ (3 * L) * (X₂ : ℝ) ^ 2 :=
          mul_le_mul hH1 (sum_nat_Icc_le_sq X₂)
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = 3 * (X₂ : ℝ) ^ 2 * L := by ring
  have hval_sum : ∑ r ∈ R, ratVal r ≤ 3 * (X₁ : ℝ) ^ 2 * L := by
    have hsub : R ⊆ Finset.Icc 1 X₁ ×ˢ Finset.Icc 1 X₂ := Finset.filter_subset _ _
    have hle : ∑ r ∈ R, ratVal r ≤
        ∑ p ∈ Finset.Icc 1 X₁ ×ˢ Finset.Icc 1 X₂, (p.1 : ℝ) / (p.2 : ℝ) := by
      refine (Finset.sum_congr rfl fun _ _ => rfl).trans_le ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hprod : ∑ p ∈ Finset.Icc 1 X₁ ×ˢ Finset.Icc 1 X₂, (p.1 : ℝ) / (p.2 : ℝ) =
        (∑ m ∈ Finset.Icc 1 X₁, (m : ℝ)) * (∑ n ∈ Finset.Icc 1 X₂, (1 : ℝ) / (n : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    have hH2 : ∑ n ∈ Finset.Icc 1 X₂, (1 : ℝ) / (n : ℝ) ≤ 3 * L := by
      simpa [L, Nat.cast_mul, mul_assoc] using
        sum_inv_Icc_le_three_log_two_mul hX₁X₂ (Nat.le_mul_of_pos_left X₂ hX₁)
    calc ∑ r ∈ R, ratVal r
        ≤ (∑ m ∈ Finset.Icc 1 X₁, (m : ℝ)) * (∑ n ∈ Finset.Icc 1 X₂, (1 : ℝ) / (n : ℝ)) :=
          hle.trans_eq hprod
      _ ≤ (X₁ : ℝ) ^ 2 * (3 * L) :=
          mul_le_mul (sum_nat_Icc_le_sq X₁) hH2
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 3 * (X₁ : ℝ) ^ 2 * L := by ring
  set A1 := ∑ r ∈ R, ‖c r‖ / Real.sqrt (ratVal r)
  set A2 := ∑ r ∈ R, ‖c r‖ * Real.sqrt (ratVal r)
  have hA1_nn : 0 ≤ A1 := Finset.sum_nonneg fun _ _ => by positivity
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ => by positivity
  have hprod_sq : (A1 * A2) ^ 2 ≤ (3 * (X₁ : ℝ) * (X₂ : ℝ) * L * C₂) ^ 2 := by
    have h1 : A1 ^ 2 ≤ C₂ * (3 * (X₂ : ℝ) ^ 2 * L) := hcs1.trans (mul_le_mul_of_nonneg_left hinv_sum hC₂_nn)
    have h2 : A2 ^ 2 ≤ C₂ * (3 * (X₁ : ℝ) ^ 2 * L) := hcs2.trans (mul_le_mul_of_nonneg_left hval_sum hC₂_nn)
    calc (A1 * A2) ^ 2 = A1 ^ 2 * A2 ^ 2 := mul_pow A1 A2 2
      _ ≤ (C₂ * (3 * (X₂ : ℝ) ^ 2 * L)) * (C₂ * (3 * (X₁ : ℝ) ^ 2 * L)) :=
          mul_le_mul h1 h2 (sq_nonneg A2) (by positivity)
      _ = (3 * (X₁ : ℝ) * (X₂ : ℝ) * L * C₂) ^ 2 := by ring
  have hA12 : A1 * A2 ≤ 3 * (X₁ : ℝ) * (X₂ : ℝ) * L * C₂ := by
    nlinarith [mul_nonneg hA1_nn hA2_nn, show 0 ≤ 3 * (X₁ : ℝ) * (X₂ : ℝ) * L * C₂ by positivity]
  exact hdrop.trans hA12

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `rat_sigma2_bound` instantiated at `X₁ = 3, X₂ = 2`. -/
example :
    ∑ r₁ ∈ ratSet 3 2,
      ∑ r₂ ∈ (ratSet 3 2).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖(1 : ℂ)‖ * ‖(1 : ℂ)‖ * Real.sqrt (ratVal r₂ / ratVal r₁) ≤
      3 * (3 : ℝ) * (2 : ℝ) * Real.log (2 * (3 : ℝ) * (2 : ℝ)) * ratDiag 3 2 (fun _ => 1) :=
  rat_sigma2_bound (X₁ := 3) (X₂ := 2) (by norm_num) (by norm_num) (fun _ => 1)

end MicroWindow.RationalMVT
