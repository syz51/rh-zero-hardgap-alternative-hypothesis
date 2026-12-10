/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.HolomorphicProdDiag
import Mathlib.Tactic

/-!
# companion Large-Λ — Local Prime-Shift Factors & Master Prime-Shift Bound for `E_N(½ P) · E_N(½ Q_sq)`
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

/-- Local prime-shift sum bound for a single prime `p ∈ P₁`:
- If `p ≤ 100` (`v p = 0`): `≤ exp 12`.
- If `p > 100` (`u p ≤ 6, v p ≤ 3`): `≤ 6 / p + 300 / p^{3/2}`. -/
lemma local_shift_factor_le {u v : ℕ → ℝ} (hu : ∀ p, 0 ≤ u p) (hv : ∀ p, 0 ≤ v p)
    {p : ℕ} (hp : Nat.Prime p) (E : ℕ)
    (hu6 : u p ≤ 6) (hv_case : (p ≤ 100 ∧ v p = 0) ∨ (100 < p ∧ v p ≤ 3)) :
    ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
        alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
      if 100 < p then 6 / (p : ℝ) + 300 / (p : ℝ) ^ (3 / 2 : ℝ) else Real.exp 12 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  set t : ℝ := 1 / Real.sqrt (p : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_sq : t ^ 2 = 1 / (p : ℝ) := by dsimp only [t]; rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le]
  have hpow_ge : ∀ r e : ℕ, 1 ≤ r →
      1 / (p : ℝ) ^ (e + r) ≤ t * t ^ (e + r) * t ^ e := fun r e hr => by
    have h1 : t * t ^ (e + r) * t ^ e = (1 / Real.sqrt (p : ℝ)) ^ (2 * e + r + 1) := by
      dsimp only [t]; rw [← pow_succ', ← pow_add]; congr 1; omega
    have h2 : 1 / (p : ℝ) ^ (e + r) = (1 / Real.sqrt (p : ℝ)) ^ (2 * (e + r)) := by
      rw [pow_mul, div_pow, one_pow, Real.sq_sqrt hp_pos.le, one_div_pow]
    rw [h1, h2]
    have ht1 : 1 / Real.sqrt (p : ℝ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hp_pos), Real.one_le_sqrt]; exact hp_ge1
    exact pow_le_pow_of_le_one (by positivity) ht1 (by omega)
  rcases hv_case with ⟨hp100, hv0⟩ | ⟨hp100, hv3⟩
  · have hnot : ¬(100 < p) := by omega
    simp only [hnot, ↓reduceIte]
    have hterm : ∀ r ∈ Finset.Icc 1 E, ∀ e ∈ Finset.range (E + 1),
        alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
          (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) := fun r hr e _ => by
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have ht1 : t ≤ 1 := by
        dsimp only [t]; rw [div_le_one (Real.sqrt_pos.mpr hp_pos), Real.one_le_sqrt]; exact hp_ge1
      have h1 : 1 / (p : ℝ) ^ (e + r) ≤ t ^ (e + r) * t ^ e := by
        have h := hpow_ge r e hr1
        have h2 : t * t ^ (e + r) * t ^ e ≤ 1 * t ^ (e + r) * t ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht1 (pow_nonneg ht_pos.le _)) (pow_nonneg ht_pos.le _)
        linarith
      rw [div_eq_mul_one_div]
      calc alphaCoeff u v p (e + r) * alphaCoeff u v p e * (1 / (p : ℝ) ^ (e + r))
          ≤ alphaCoeff u v p (e + r) * alphaCoeff u v p e * (t ^ (e + r) * t ^ e) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg (alphaCoeff_nonneg hu hv p _) (alphaCoeff_nonneg hu hv p _))
        _ = (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) := by ring
    have hsum1 : ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
        alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
        (∑ s ∈ Finset.range (2 * E + 1), alphaCoeff u v p s * t ^ s) *
          (∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e) := by
      calc _ ≤ ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
              (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) :=
            Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun e he => hterm r hr e he
        _ = ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e * t ^ e) *
              (∑ r ∈ Finset.Icc 1 E, alphaCoeff u v p (e + r) * t ^ (e + r)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p e * t ^ e) *
              (∑ s ∈ Finset.range (2 * E + 1), alphaCoeff u v p s * t ^ s) := by
            refine Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (alphaCoeff_nonneg hu hv p e) (by positivity))
            have heE : e ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
            have hmaps : ∀ r ∈ Finset.Icc 1 E, e + r ∈ Finset.range (2 * E + 1) := fun r hr =>
              Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega)
            have hinj : Set.InjOn (fun r => e + r) (Finset.Icc 1 E : Set ℕ) := fun _ _ _ _ h => Nat.add_left_cancel h
            calc ∑ r ∈ Finset.Icc 1 E, alphaCoeff u v p (e + r) * t ^ (e + r)
                = ∑ s ∈ (Finset.Icc 1 E).image (fun r => e + r), alphaCoeff u v p s * t ^ s := by
                  rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
              _ ≤ ∑ s ∈ Finset.range (2 * E + 1), alphaCoeff u v p s * t ^ s :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                    fun s _ _ => mul_nonneg (alphaCoeff_nonneg hu hv p s) (by positivity)
        _ = _ := by rw [← Finset.sum_mul, mul_comm]
    have he1 := sum_alphaCoeff_mul_pow_le_exp hu hv p (2 * E) ht_pos.le
    have he2 := sum_alphaCoeff_mul_pow_le_exp hu hv p E ht_pos.le
    have hut : u p * t + v p * t ^ 2 ≤ 6 := by
      have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one (Real.sqrt_pos.mpr hp_pos), Real.one_le_sqrt]; exact hp_ge1
      rw [hv0, zero_mul, add_zero]; nlinarith [hu p, ht_pos]
    calc _ ≤ Real.exp (u p * t + v p * t ^ 2) * Real.exp (u p * t + v p * t ^ 2) :=
          hsum1.trans (mul_le_mul he1 he2 (Finset.sum_nonneg fun _ _ => by exact mul_nonneg (alphaCoeff_nonneg hu hv p _) (by positivity)) (Real.exp_pos _).le)
      _ = Real.exp (2 * (u p * t + v p * t ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 12 := Real.exp_le_exp.mpr (by linarith)
  · simp only [hp100, ↓reduceIte]
    -- Split `(r = 1, e = 0)` (`u p / p ≤ 6 / p`) from `e + r ≥ 2`!
    have hsplit : ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
        alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
        u p / (p : ℝ) +
          t * (∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) *
            (∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e) := by
      have hrew : ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
          alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) =
          ∑ e ∈ Finset.range (E + 1), ∑ r ∈ Finset.Icc 1 E,
            alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) := Finset.sum_comm
      rw [hrew]
      have hterm_ge2 : ∀ e ∈ Finset.range (E + 1), ∀ r ∈ Finset.Icc 1 E, 2 ≤ e + r →
          alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
            t * (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) := fun e _ r hr _ => by
        have h1 := hpow_ge r e (Finset.mem_Icc.mp hr).1
        rw [div_eq_mul_one_div]
        calc alphaCoeff u v p (e + r) * alphaCoeff u v p e * (1 / (p : ℝ) ^ (e + r))
            ≤ alphaCoeff u v p (e + r) * alphaCoeff u v p e * (t * t ^ (e + r) * t ^ e) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (alphaCoeff_nonneg hu hv p _) (alphaCoeff_nonneg hu hv p _))
          _ = t * (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) := by ring
      have hstep : ∀ e ∈ Finset.range (E + 1),
          ∑ r ∈ Finset.Icc 1 E, alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
            (if e = 0 then u p / (p : ℝ) else 0) +
            (alphaCoeff u v p e * t ^ e) *
              (t * ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) := fun e he => by
        have heE : e ≤ E := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 E) (fun r => e + r = 1)]
        have h1_bd : ∑ r ∈ (Finset.Icc 1 E).filter (fun r => e + r = 1),
            alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
            if e = 0 then u p / (p : ℝ) else 0 := by
          by_cases he0 : e = 0
          · subst he0; simp only [zero_add, ↓reduceIte]
            by_cases hE1 : 1 ≤ E
            · have hf : (Finset.Icc 1 E).filter (fun r => r = 1) = {1} := by
                ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
              rw [hf, Finset.sum_singleton, alphaCoeff_one, alphaCoeff_zero, mul_one, pow_one]
            · have hf : (Finset.Icc 1 E).filter (fun r => r = 1) = ∅ := by
                ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
              rw [hf, Finset.sum_empty]; exact div_nonneg (hu p) hp_pos.le
          · simp only [he0, ↓reduceIte]
            have hf : (Finset.Icc 1 E).filter (fun r => e + r = 1) = ∅ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hf, Finset.sum_empty]
        have h2_bd : ∑ r ∈ (Finset.Icc 1 E).filter (fun r => ¬e + r = 1),
            alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
            (alphaCoeff u v p e * t ^ e) *
              (t * ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) := by
          set F := (Finset.Icc 1 E).filter (fun r => ¬e + r = 1)
          have hmaps : ∀ r ∈ F, e + r ∈ Finset.Ico 2 (2 * E + 1) := fun r hr => by
            obtain ⟨hrI, hne1⟩ := Finset.mem_filter.mp hr
            have h1 := (Finset.mem_Icc.mp hrI).1; have h2 := (Finset.mem_Icc.mp hrI).2
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hinj : Set.InjOn (fun r => e + r) (F : Set ℕ) := fun _ _ _ _ h => Nat.add_left_cancel h
          calc ∑ r ∈ F, alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r)
              ≤ ∑ r ∈ F, t * (alphaCoeff u v p (e + r) * t ^ (e + r)) * (alphaCoeff u v p e * t ^ e) :=
                Finset.sum_le_sum fun r hr => hterm_ge2 e he r (Finset.mem_filter.mp hr).1 (by
                  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
                  have := (Finset.mem_filter.mp hr).2; omega)
            _ = (alphaCoeff u v p e * t ^ e) * (t * ∑ r ∈ F, alphaCoeff u v p (e + r) * t ^ (e + r)) := by
                rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = (alphaCoeff u v p e * t ^ e) * (t * ∑ s ∈ F.image (fun r => e + r), alphaCoeff u v p s * t ^ s) := by
                rw [Finset.sum_image hinj]
            _ ≤ (alphaCoeff u v p e * t ^ e) * (t * ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                    fun s _ _ => mul_nonneg (alphaCoeff_nonneg hu hv p s) (by positivity)) ht_pos.le)
                  (mul_nonneg (alphaCoeff_nonneg hu hv p e) (by positivity))
        linarith
      calc ∑ e ∈ Finset.range (E + 1), ∑ r ∈ Finset.Icc 1 E,
              alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r)
          ≤ ∑ e ∈ Finset.range (E + 1), ((if e = 0 then u p / (p : ℝ) else 0) +
              (alphaCoeff u v p e * t ^ e) * (t * ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s)) :=
            Finset.sum_le_sum hstep
        _ = (∑ e ∈ Finset.range (E + 1), if e = 0 then u p / (p : ℝ) else 0) +
            (∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e) *
              (t * ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = u p / (p : ℝ) + t * (∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) *
              (∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e) := by
            rw [Finset.sum_ite_eq' (Finset.range (E + 1)) 0]; simp; ring
    have hsqrt_gt10 : (10 : ℝ) < Real.sqrt (p : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast hp100
    have ht_le : t ≤ 1 / 10 := by dsimp only [t]; exact one_div_le_one_div_of_le (by norm_num) hsqrt_gt10.le
    have hx_le1 : u p * t + v p * t ^ 2 ≤ 1 := by
      have h1 : u p * t ≤ 6 / 10 := by nlinarith [hu p, ht_pos]
      have h2 : v p * t ^ 2 ≤ 3 / 100 := by
        have htsq : t ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le 2
        nlinarith [hv p]
      linarith
    have hx_le7t : u p * t + v p * t ^ 2 ≤ 7 * t := by
      have : v p * t ≤ 1 := by nlinarith [hv p, ht_pos]
      nlinarith [hu p, ht_pos]
    have htail_101 : ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s ≤ 101 / (p : ℝ) := by
      have hfull := sum_alphaCoeff_mul_pow_le_exp hu hv p (2 * E) ht_pos.le
      have hsub_ge : ∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s ≤
          Real.exp (u p * t + v p * t ^ 2) - 1 - u p * t := by
        cases E with
        | zero => simp; linarith [Real.add_one_le_exp (u p * t + v p * t ^ 2), mul_nonneg (hv p) (sq_nonneg t)]
        | succ E' =>
          have hrc : Finset.range (2 * (E' + 1) + 1) = insert 0 (insert 1 (Finset.Ico 2 (2 * (E' + 1) + 1))) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hrc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hfull
          simp only [alphaCoeff_zero, pow_zero, mul_one, alphaCoeff_one, pow_one] at hfull
          linarith
      have hexp := exp_sub_one_sub_le_two_sq (add_nonneg (mul_nonneg (hu p) ht_pos.le) (mul_nonneg (hv p) (sq_nonneg t))) hx_le1
      have hsq : (u p * t + v p * t ^ 2) ^ 2 ≤ 49 * t ^ 2 := by
        have := pow_le_pow_left₀ (add_nonneg (mul_nonneg (hu p) ht_pos.le) (mul_nonneg (hv p) (sq_nonneg t))) hx_le7t 2
        linarith
      rw [ht_sq] at hsq hexp hsub_ge
      have hv_bd : v p * (1 / (p : ℝ)) ≤ 3 / (p : ℝ) := by rw [mul_one_div]; exact div_le_div_of_nonneg_right hv3 hp_pos.le
      have h49 : 49 * (1 / (p : ℝ)) = 49 / (p : ℝ) := by ring
      have h101eq : 2 * (49 / (p : ℝ)) + 3 / (p : ℝ) = 101 / (p : ℝ) := by ring
      linarith
    have hfull_e : ∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e ≤ Real.exp 1 :=
      (sum_alphaCoeff_mul_pow_le_exp hu hv p E ht_pos.le).trans (Real.exp_le_exp.mpr hx_le1)
    have hprod_300 : t * (∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) *
        (∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e) ≤ 300 / (p : ℝ) ^ (3 / 2 : ℝ) := by
      have h1 : t * (∑ s ∈ Finset.Ico 2 (2 * E + 1), alphaCoeff u v p s * t ^ s) *
          (∑ e ∈ Finset.range (E + 1), alphaCoeff u v p e * t ^ e) ≤
          t * (101 / (p : ℝ)) * Real.exp 1 := by
        apply mul_le_mul _ hfull_e (Finset.sum_nonneg fun _ _ => mul_nonneg (alphaCoeff_nonneg hu hv p _) (by positivity)) (by positivity)
        exact mul_le_mul_of_nonneg_left htail_101 ht_pos.le
      have hrpow : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * Real.sqrt (p : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      have h2 : t * (101 / (p : ℝ)) * Real.exp 1 = (101 * Real.exp 1) / (p : ℝ) ^ (3 / 2 : ℝ) := by
        rw [hrpow]; dsimp only [t]; field_simp [hp_pos.ne', (Real.sqrt_pos.mpr hp_pos).ne']
      have h3 : 101 * Real.exp 1 ≤ 300 := by linarith [Real.exp_one_lt_d9]
      exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h3 (by positivity))
    have hu_div : u p / (p : ℝ) ≤ 6 / (p : ℝ) := div_le_div_of_nonneg_right hu6 hp_pos.le
    linarith

/-- **Master Prime-Shift Bound for `H = E_N(½ P₁) · E_N(½ Q_{sq,P₂})`:**
`|dirichletPolyShift X a| ≤ (6 * Real.log B₁ + 30036 + 500 * Real.exp 12) * exp(¼ ∑_{p ∈ P₁} ‖c₁ p‖²/p + 103)`. -/
theorem dirichletPolyShift_prod_tilt_le {P₁ P₂ : Finset ℕ} (hP₁ : ∀ p ∈ P₁, Nat.Prime p)
    (hP₂_sub : P₂ ⊆ P₁) {B₁ : ℝ} (hB₁ : 2 ≤ B₁) (hP₁_le : ∀ p ∈ P₁, (p : ℝ) ≤ B₁)
    (N X : ℕ) (c₁ c₂ : ℕ → ℂ)
    (hc₁ : ∀ p ∈ P₁, ‖c₁ p‖ ≤ 12) (hc₂ : ∀ p ∈ P₂, 100 < p ∧ ‖c₂ p‖ ≤ 6) :
    |dirichletPolyShift X
        (dirichletConv (blockExpCoeff P₁ (1 / 2) N c₁) (sqBlockExpCoeff P₂ (1 / 2) N c₂))| ≤
      (6 * Real.log B₁ + 30036 + 500 * Real.exp 12) *
        Real.exp ((1 / 4 : ℝ) * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + 103) := by
  set a := dirichletConv (blockExpCoeff P₁ (1 / 2) N c₁) (sqBlockExpCoeff P₂ (1 / 2) N c₂)
  let u : ℕ → ℝ := fun p => ‖c₁ p‖ / 2
  let v : ℕ → ℝ := fun p => if p ∈ P₂ then ‖c₂ p‖ / 2 else 0
  have hu : ∀ p, 0 ≤ u p := fun p => by dsimp only [u]; positivity
  have hv : ∀ p, 0 ≤ v p := fun p => by dsimp only [v]; split_ifs <;> positivity
  set E := 3 * N
  have ha_supp : ∀ m : ℕ, a m ≠ 0 → isSmoothOn P₁ m ∧ ∀ p ∈ P₁, m.factorization p ≤ E := by
    intro m hne
    have hmaj_ne : majA u v P₁ m ≠ 0 := by
      intro h0
      have hle := norm_dirichletConv_prod_tilt_le hP₁ hP₂_sub N c₁ c₂ m
      dsimp only at hle
      change ‖a m‖ ≤ majA u v P₁ m at hle
      rw [h0] at hle
      exact hne (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    have hsm : isSmoothOn P₁ m := by unfold majA at hmaj_ne; by_contra h; simp [h] at hmaj_ne
    refine ⟨hsm, fun p _ => ?_⟩
    unfold a dirichletConv at hne
    obtain ⟨d, hd, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : d.primeFactorsList.length ≤ N := by
      unfold blockExpCoeff at hterm_ne; split_ifs at hterm_ne with hc
      · exact hc.2
      · simp at hterm_ne
    have h2 : ∃ q : ℕ, m / d = q ^ 2 ∧ q.primeFactorsList.length ≤ N ∧ 0 < q := by
      unfold sqBlockExpCoeff at hterm_ne; split_ifs at hterm_ne with hc
      · obtain ⟨q, hq1, hq2, hq3⟩ := hc; exact ⟨q, hq1, hq3, hq2.1⟩
      · simp at hterm_ne
    obtain ⟨q, hmd, hqlen, hqpos⟩ := h2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hsm.1
    have hmul : m = d * q ^ 2 := by rw [← hmd]; exact (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
    have hfac : m.factorization p = d.factorization p + 2 * q.factorization p := by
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
  set S_n := (Finset.Icc 1 X).filter (fun n => isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)
  -- Step 1: Absolute value and majorize by `majA`, restrict to `(n ∈ S_n, q = p^r, p ∈ P₁, 1 ≤ r ≤ E)`
  have habs_le : |dirichletPolyShift X a| ≤
      ∑ p ∈ P₁, Real.log (p : ℝ) * ∑ r ∈ Finset.Icc 1 E,
        ∑ n ∈ S_n, majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ) := by
    unfold dirichletPolyShift
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 X, |∑ q ∈ Finset.Icc 2 (X / n), (a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)|
        ≤ ∑ n ∈ Finset.Icc 1 X, ∑ q ∈ Finset.Icc 2 (X / n),
            |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S_n, ∑ p ∈ P₁, ∑ r ∈ Finset.Icc 1 E,
            Real.log (p : ℝ) * (majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
            (fun n => isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)]
          have h0 : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬(isSmoothOn P₁ n ∧ ∀ p ∈ P₁, n.factorization p ≤ E)),
              ∑ q ∈ Finset.Icc 2 (X / n), |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| = 0 :=
            Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun q _ => by
              have han : a n = 0 := by by_contra hne; exact (Finset.mem_filter.mp hn).2 (ha_supp n hne)
              simp [han]
          rw [h0, add_zero]
          refine Finset.sum_le_sum fun n hn => ?_
          set Q_act := (Finset.Icc 2 (X / n)).filter (fun q => IsPrimePow q ∧ a (q * n) ≠ 0)
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 (X / n)) (fun q => IsPrimePow q ∧ a (q * n) ≠ 0)]
          have hq0 : ∑ q ∈ (Finset.Icc 2 (X / n)).filter (fun q => ¬(IsPrimePow q ∧ a (q * n) ≠ 0)),
              |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| = 0 :=
            Finset.sum_eq_zero fun q hq => by
              have hnot := (Finset.mem_filter.mp hq).2
              by_cases hpp : IsPrimePow q
              · have ha0 : a (q * n) = 0 := by by_contra hne; exact hnot ⟨hpp, hne⟩
                simp [ha0]
              · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]; simp
          rw [hq0, add_zero]
          let ψ : ℕ → ℕ × ℕ := fun q => (q.minFac, q.factorization q.minFac)
          have hmaps : ∀ q ∈ Q_act, ψ q ∈ P₁ ×ˢ Finset.Icc 1 E := fun q hq => by
            obtain ⟨_, hpp, hne⟩ := Finset.mem_filter.mp hq
            obtain ⟨p, r, hp_pr, hr0, hpr⟩ := (isPrimePow_nat_iff q).mp hpp
            have hmf : q.minFac = p := by rw [← hpr, minFac_prime_pow hp_pr (by omega)]
            have hfac : q.factorization p = r := by rw [← hpr, hp_pr.factorization_pow]; simp
            obtain ⟨hsm_qn, hle_qn⟩ := ha_supp (q * n) hne
            have hqn_ne : q * n ≠ 0 := by have := hsm_qn.1; omega
            have hn_ne : n ≠ 0 := by have := (Finset.mem_filter.mp hn).2.1.1; omega
            have hp_in : p ∈ P₁ := hsm_qn.2 p (Nat.mem_primeFactors.mpr
              ⟨hp_pr, dvd_mul_of_dvd_left (hpr ▸ dvd_pow_self p (by omega)) n, hqn_ne⟩)
            have hr_le : r ≤ E := by
              have hle := hle_qn p hp_in
              have hmul_fac : (q * n).factorization p = r + n.factorization p := by
                rw [Nat.factorization_mul (by rw [← hpr]; exact pow_ne_zero r hp_pr.ne_zero) hn_ne]
                simp [Finsupp.coe_add, hfac]
              omega
            dsimp only [ψ]; rw [hmf, hfac]
            exact Finset.mem_product.mpr ⟨hp_in, Finset.mem_Icc.mpr ⟨by omega, hr_le⟩⟩
          have hinj : Set.InjOn ψ (Q_act : Set ℕ) := fun q₁ hq₁ q₂ hq₂ heq => by
            obtain ⟨p₁, r₁, hp₁, hr₁, hpr₁⟩ := (isPrimePow_nat_iff q₁).mp (Finset.mem_filter.mp hq₁).2.1
            obtain ⟨p₂, r₂, hp₂, hr₂, hpr₂⟩ := (isPrimePow_nat_iff q₂).mp (Finset.mem_filter.mp hq₂).2.1
            have hmf₁ : q₁.minFac = p₁ := by rw [← hpr₁, minFac_prime_pow hp₁ (by omega)]
            have hmf₂ : q₂.minFac = p₂ := by rw [← hpr₂, minFac_prime_pow hp₂ (by omega)]
            have hfac₁ : q₁.factorization p₁ = r₁ := by rw [← hpr₁, hp₁.factorization_pow]; simp
            have hfac₂ : q₂.factorization p₂ = r₂ := by rw [← hpr₂, hp₂.factorization_pow]; simp
            simp only [ψ, hmf₁, hmf₂, hfac₁, hfac₂, Prod.mk.injEq] at heq
            rw [← hpr₁, ← hpr₂, heq.1, heq.2]
          have hpt : ∀ q ∈ Q_act,
              |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)| ≤
                Real.log ((ψ q).1 : ℝ) * (majA u v P₁ ((ψ q).1 ^ (ψ q).2 * n) * majA u v P₁ n /
                  (((ψ q).1 ^ (ψ q).2 * n : ℕ) : ℝ)) := fun q hq => by
            obtain ⟨p, r, hp_pr, hr0, hpr⟩ := (isPrimePow_nat_iff q).mp (Finset.mem_filter.mp hq).2.1
            have hmf : q.minFac = p := by rw [← hpr, minFac_prime_pow hp_pr (by omega)]
            have hfac : q.factorization p = r := by rw [← hpr, hp_pr.factorization_pow]; simp
            simp only [ψ, hmf, hfac, hpr]
            rw [abs_div, abs_mul, abs_of_nonneg (a := Λ q) ArithmeticFunction.vonMangoldt_nonneg,
              abs_of_nonneg (a := ((q * n : ℕ) : ℝ)) (Nat.cast_nonneg _)]
            have hΛq : Λ q = Real.log (p : ℝ) := by
              rw [← hpr, ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
            rw [hΛq]
            have hre : |(a (q * n) * starRingEnd ℂ (a n)).re| ≤ majA u v P₁ (q * n) * majA u v P₁ n := by
              calc |(a (q * n) * starRingEnd ℂ (a n)).re|
                  ≤ ‖a (q * n)‖ * ‖a n‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
                _ ≤ majA u v P₁ (q * n) * majA u v P₁ n :=
                    mul_le_mul (norm_dirichletConv_prod_tilt_le hP₁ hP₂_sub N c₁ c₂ (q * n))
                      (norm_dirichletConv_prod_tilt_le hP₁ hP₂_sub N c₁ c₂ n) (norm_nonneg _) (majA_nonneg hu hv P₁ _)
            rw [mul_div_assoc', mul_comm (Real.log (p : ℝ))]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hre (Real.log_nonneg (by exact_mod_cast hp_pr.one_le)))
              (Nat.cast_nonneg _)
          calc ∑ q ∈ Q_act, |(a (q * n) * starRingEnd ℂ (a n)).re * Λ q / ((q * n : ℕ) : ℝ)|
              ≤ ∑ q ∈ Q_act, Real.log ((ψ q).1 : ℝ) *
                  (majA u v P₁ ((ψ q).1 ^ (ψ q).2 * n) * majA u v P₁ n / (((ψ q).1 ^ (ψ q).2 * n : ℕ) : ℝ)) :=
                Finset.sum_le_sum hpt
            _ = ∑ t ∈ Q_act.image ψ, Real.log (t.1 : ℝ) *
                  (majA u v P₁ (t.1 ^ t.2 * n) * majA u v P₁ n / ((t.1 ^ t.2 * n : ℕ) : ℝ)) := by
                rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
            _ ≤ ∑ t ∈ P₁ ×ˢ Finset.Icc 1 E, Real.log (t.1 : ℝ) *
                  (majA u v P₁ (t.1 ^ t.2 * n) * majA u v P₁ n / ((t.1 ^ t.2 * n : ℕ) : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun t ht _ =>
                  mul_nonneg (Real.log_nonneg (by exact_mod_cast (hP₁ t.1 (Finset.mem_product.mp ht).1).one_le))
                    (div_nonneg (mul_nonneg (majA_nonneg hu hv P₁ _) (majA_nonneg hu hv P₁ _)) (Nat.cast_nonneg _))
            _ = ∑ p ∈ P₁, ∑ r ∈ Finset.Icc 1 E, Real.log (p : ℝ) *
                  (majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ)) := Finset.sum_product _ _ _
      _ = ∑ p ∈ P₁, Real.log (p : ℝ) * ∑ r ∈ Finset.Icc 1 E,
            ∑ n ∈ S_n, majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          calc ∑ n ∈ S_n, ∑ r ∈ Finset.Icc 1 E,
                  Real.log (p : ℝ) * (majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ))
              = ∑ r ∈ Finset.Icc 1 E, ∑ n ∈ S_n,
                  Real.log (p : ℝ) * (majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ)) := Finset.sum_comm
            _ = ∑ r ∈ Finset.Icc 1 E, Real.log (p : ℝ) *
                  ∑ n ∈ S_n, majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ) :=
                Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  -- Step 2: Factor the `n`-sum for each `(p, r)` via `sum_smooth_prod_le_prod_sum`!
  set D_prod : ℝ := ∏ p' ∈ P₁, ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p' e) ^ 2 / (p' : ℝ) ^ e
  have hD_le : D_prod ≤ Real.exp ((1 / 4 : ℝ) * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + 103) :=
    prod_local_diag_le hP₁ c₁ c₂ E hc₁ hc₂
  have hD_nn : 0 ≤ D_prod := Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hfac_ge1 : ∀ p' ∈ P₁, (1 : ℝ) ≤ ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v p' e) ^ 2 / (p' : ℝ) ^ e := fun p' _ => by
    have h0 : (0 : ℕ) ∈ Finset.range (E + 1) := Finset.mem_range.mpr (Nat.succ_pos E)
    have hle := Finset.single_le_sum (f := fun e => (alphaCoeff u v p' e) ^ 2 / (p' : ℝ) ^ e)
      (fun _ _ => by positivity) h0
    simpa [alphaCoeff_zero] using hle
  have hinner_p : ∀ p ∈ P₁,
      ∑ r ∈ Finset.Icc 1 E, ∑ n ∈ S_n, majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ) ≤
        D_prod * ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
          alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) := fun p hp => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hpr_p := hP₁ p hp
    let g : ℕ → ℕ → ℝ := fun q e =>
      if q = p then alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r)
      else (alphaCoeff u v q e) ^ 2 / (q : ℝ) ^ e
    have hrew : ∀ n ∈ S_n, majA u v P₁ (p ^ r * n) * majA u v P₁ n / ((p ^ r * n : ℕ) : ℝ) =
        ∏ q ∈ P₁, g q (n.factorization q) := fun n hn => by
      have hsm_n := (Finset.mem_filter.mp hn).2.1
      have hn_ne : n ≠ 0 := by have := hsm_n.1; omega
      have hsm_prn : isSmoothOn P₁ (p ^ r * n) := by
        refine ⟨Nat.mul_pos (pow_pos hpr_p.pos r) hsm_n.1, fun q hq => ?_⟩
        obtain ⟨hqr, hdvd, _⟩ := Nat.mem_primeFactors.mp hq
        rcases hqr.dvd_mul.mp hdvd with h1 | h2
        · have : q = p := (Nat.prime_dvd_prime_iff_eq hqr hpr_p).mp (hqr.dvd_of_dvd_pow h1)
          rwa [this]
        · exact hsm_n.2 q (Nat.mem_primeFactors.mpr ⟨hqr, h2, hn_ne⟩)
      have hfac_prn : ∀ q : ℕ, (p ^ r * n).factorization q = (if q = p then r else 0) + n.factorization q := fun q => by
        rw [Nat.factorization_mul (pow_ne_zero r hpr_p.ne_zero) hn_ne, hpr_p.factorization_pow]
        simp [Finsupp.single_apply, eq_comm]
      unfold majA; simp only [hsm_n, hsm_prn, ↓reduceIte]
      rw [← Finset.prod_mul_distrib, cast_eq_prod_prime_pow_of_smooth hP₁ hsm_prn, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      dsimp only [g]; rw [hfac_prn q]
      by_cases hqp : q = p
      · subst hqp; simp [add_comm]
      · simp [hqp, sq]
    rw [Finset.sum_congr rfl hrew]
    have hprod_bound := sum_smooth_prod_le_prod_sum hP₁ X E g fun q _ e => by
      dsimp only [g]; split_ifs
      · exact div_nonneg (mul_nonneg (alphaCoeff_nonneg hu hv p _) (alphaCoeff_nonneg hu hv p _)) (pow_nonneg (Nat.cast_nonneg _) _)
      · exact div_nonneg (sq_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
    refine hprod_bound.trans ?_
    rw [← Finset.mul_prod_erase P₁ _ hp]
    have herase : ∏ q ∈ P₁.erase p, ∑ e ∈ Finset.range (E + 1), g q e =
        ∏ q ∈ P₁.erase p, ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v q e) ^ 2 / (q : ℝ) ^ e :=
      Finset.prod_congr rfl fun q hq => Finset.sum_congr rfl fun e _ => by
        dsimp only [g]; simp [(Finset.mem_erase.mp hq).1]
    have hp_term : ∑ e ∈ Finset.range (E + 1), g p e =
        ∑ e ∈ Finset.range (E + 1), alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) :=
      Finset.sum_congr rfl fun e _ => by dsimp only [g]; simp
    rw [herase, hp_term, mul_comm]
    have herase_le_D : ∏ q ∈ P₁.erase p, ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v q e) ^ 2 / (q : ℝ) ^ e ≤ D_prod := by
      dsimp only [D_prod]
      rw [← Finset.mul_prod_erase P₁ _ hp]
      have hnn : 0 ≤ ∏ q ∈ P₁.erase p, ∑ e ∈ Finset.range (E + 1), (alphaCoeff u v q e) ^ 2 / (q : ℝ) ^ e :=
        Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have h1 := hfac_ge1 p hp
      nlinarith
    exact mul_le_mul_of_nonneg_right herase_le_D
      (Finset.sum_nonneg fun _ _ => div_nonneg (mul_nonneg (alphaCoeff_nonneg hu hv p _) (alphaCoeff_nonneg hu hv p _)) (by positivity))
  -- Step 3: Sum `log p * local_shift_factor` over `p ∈ P₁`
  have hsum_log : ∑ p ∈ P₁, Real.log (p : ℝ) * ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
      alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
      6 * Real.log B₁ + 30036 + 500 * Real.exp 12 := by
    have hpt : ∀ p ∈ P₁, Real.log (p : ℝ) * ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
        alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) ≤
        Real.log (p : ℝ) * (if 100 < p then 6 / (p : ℝ) + 300 / (p : ℝ) ^ (3 / 2 : ℝ) else Real.exp 12) := fun p hp => by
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
      exact mul_le_mul_of_nonneg_left (local_shift_factor_le hu hv (hP₁ p hp) E hu6 hv_case)
        (Real.log_nonneg (by exact_mod_cast (hP₁ p hp).one_le))
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not P₁ (fun p => 100 < p)]
    have hhi : ∑ p ∈ P₁.filter (fun p => 100 < p),
        Real.log (p : ℝ) * (if 100 < p then 6 / (p : ℝ) + 300 / (p : ℝ) ^ (3 / 2 : ℝ) else Real.exp 12) ≤
        6 * Real.log B₁ + 30036 := by
      have heq : ∑ p ∈ P₁.filter (fun p => 100 < p),
          Real.log (p : ℝ) * (if 100 < p then 6 / (p : ℝ) + 300 / (p : ℝ) ^ (3 / 2 : ℝ) else Real.exp 12) =
          6 * (∑ p ∈ P₁.filter (fun p => 100 < p), Real.log (p : ℝ) / (p : ℝ)) +
          300 * (∑ p ∈ P₁.filter (fun p => 100 < p), Λ p / (p : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hp1, hgt⟩ := Finset.mem_filter.mp hp
        simp only [hgt, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime (hP₁ p hp1)]; ring
      rw [heq]
      have hsub1 : P₁.filter (fun p => 100 < p) ⊆ primeSet B₁ := fun p hp => by
        have hp1 := (Finset.mem_filter.mp hp).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hP₁ p hp1).two_le, Nat.le_floor (hP₁_le p hp1)⟩, hP₁ p hp1⟩
      have hs1 : ∑ p ∈ P₁.filter (fun p => 100 < p), Real.log (p : ℝ) / (p : ℝ) ≤ Real.log B₁ + 6 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun p hp _ =>
          div_nonneg (Real.log_nonneg (by exact_mod_cast (primeSet_prime B₁ p hp).one_le)) (Nat.cast_nonneg _)).trans
          (sum_log_div_prime_le hB₁)
      have hs2 : ∑ p ∈ P₁.filter (fun p => 100 < p), Λ p / (p : ℝ) ^ (3 / 2 : ℝ) ≤ 100 := by
        have hle := (summable_vonMangoldt_div_rpow (by norm_num : (1 : ℝ) < 3 / 2)).sum_le_tsum
          (P₁.filter (fun p => 100 < p)) fun _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith [sum_vonMangoldt_rpow_le (c := 3 / 2) (by norm_num) le_rfl]
      linarith
    have hlo : ∑ p ∈ P₁.filter (fun p => ¬100 < p),
        Real.log (p : ℝ) * (if 100 < p then 6 / (p : ℝ) + 300 / (p : ℝ) ^ (3 / 2 : ℝ) else Real.exp 12) ≤
        500 * Real.exp 12 := by
      have hcard : (P₁.filter (fun p => ¬100 < p)).card ≤ 100 := by
        have hsub : P₁.filter (fun p => ¬100 < p) ⊆ Finset.Icc 1 100 := fun p hp =>
          Finset.mem_Icc.mpr ⟨(hP₁ p (Finset.mem_filter.mp hp).1).one_le, by have := (Finset.mem_filter.mp hp).2; omega⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      have hlog100 : Real.log 100 ≤ 5 := by
        have h1 : (100 : ℝ) ≤ Real.exp 5 := by
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 7
          simp [Finset.sum_range_succ, Nat.factorial] at hs; norm_num at hs; linarith
        calc Real.log 100 ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) h1
          _ = 5 := Real.log_exp 5
      calc ∑ p ∈ P₁.filter (fun p => ¬100 < p),
            Real.log (p : ℝ) * (if 100 < p then 6 / (p : ℝ) + 300 / (p : ℝ) ^ (3 / 2 : ℝ) else Real.exp 12)
          ≤ ∑ _p ∈ P₁.filter (fun p => ¬100 < p), (5 * Real.exp 12) := Finset.sum_le_sum fun p hp => by
            obtain ⟨hp1, hle⟩ := Finset.mem_filter.mp hp
            simp only [hle, ↓reduceIte]
            have hlp : Real.log (p : ℝ) ≤ 5 :=
              (Real.log_le_log (by exact_mod_cast (hP₁ p hp1).pos) (by exact_mod_cast (by omega : p ≤ 100))).trans hlog100
            exact mul_le_mul_of_nonneg_right hlp (Real.exp_pos 12).le
        _ = ((P₁.filter (fun p => ¬100 < p)).card : ℝ) * (5 * Real.exp 12) := by simp
        _ ≤ 100 * (5 * Real.exp 12) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 500 * Real.exp 12 := by ring
    linarith
  calc |dirichletPolyShift X a|
      ≤ ∑ p ∈ P₁, Real.log (p : ℝ) * (D_prod * ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
          alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r)) :=
        habs_le.trans (Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hinner_p p hp)
          (Real.log_nonneg (by exact_mod_cast (hP₁ p hp).one_le)))
    _ = D_prod * ∑ p ∈ P₁, Real.log (p : ℝ) * ∑ r ∈ Finset.Icc 1 E, ∑ e ∈ Finset.range (E + 1),
          alphaCoeff u v p (e + r) * alphaCoeff u v p e / (p : ℝ) ^ (e + r) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ D_prod * (6 * Real.log B₁ + 30036 + 500 * Real.exp 12) := mul_le_mul_of_nonneg_left hsum_log hD_nn
    _ ≤ Real.exp ((1 / 4 : ℝ) * (∑ p ∈ P₁, ‖c₁ p‖ ^ 2 / (p : ℝ)) + 103) *
          (6 * Real.log B₁ + 30036 + 500 * Real.exp 12) :=
        mul_le_mul_of_nonneg_right hD_le (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ B₁); positivity)
    _ = _ := mul_comm _ _


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `local_shift_factor_le` for `p = 2, E = 1` with `u = 1/2, v = 0`. -/
example : ∑ r ∈ Finset.Icc 1 1, ∑ e ∈ Finset.range 2,
      alphaCoeff (fun _ => (1 / 2 : ℝ)) (fun _ => 0) 2 (e + r) *
      alphaCoeff (fun _ => (1 / 2 : ℝ)) (fun _ => 0) 2 e / ((2 : ℝ) ^ (e + r)) ≤
    Real.exp 12 := by
  simpa using local_shift_factor_le (u := fun _ => (1 / 2 : ℝ)) (v := fun _ => 0)
    (fun _ => by norm_num) (fun _ => le_rfl) Nat.prime_two 1 (by norm_num) (Or.inl ⟨by norm_num, rfl⟩)

end MicroWindow.LargeLambda
