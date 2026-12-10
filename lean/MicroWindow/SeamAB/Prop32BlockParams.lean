/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.Prop32RatShift
import MicroWindow.SeamAB.Prop32GridCover
import HardGapBarrier1.HarperComb.T3B_PrimeMomentsPart1A
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Multi-Scale Block Parameter Bounds (Shared by Prop. 3.2 & Prop. 3.3)

100% pure-Mathlib quantitative parameter bounds on the BFH multi-scale blocks `S_block i T`
(`this-series`, Wave 2A-2):
1. `S_block_subset_primeSet` & `sum_inv_prime_S_block_le`: `∑_{p ∈ S_block i T} 1 / p ≤ 10` (`i ≥ 2`).
2. `prime_block_norm_le_four`: uniform `O(1)` prime-coefficient bound
   `‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖ ≤ 4` for ALL `p ∈ primeSet (T_j ℓ T)`
   (zero `Z_j` / `L_3` loss!).
3. `sum_small_primes_log_div_sqrt_le`: `∑_{p ≤ P₀} log p / √p ≤ 2 √P₀ log(max 2 P₀)`.
4. `tail_block_W_sum_le`: `∑_{p ∈ S_block i T} (‖v_p‖ + ‖w_p‖)² ≤ 10 (28 + 3 |log(1/c)| + 3 z_i)²`
   (independent of `L_2` and `T`!).
5. `block_prime_shift_sum_le`: bounds `∑_{p ∈ S_block i T} (log p / √p) ‖v_p‖`.
6. `block_N_prod_le` & `ratPoly_length_budget`: `N_prod ≤ T^{(1/2) δ_ℓ}` and
   `X₁ X₂^{3/2} ≤ T / L_T⁵` for `X_Q ≤ T^{a_ℓ}`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open MicroWindow.RationalMVT
open MicroWindow.SeamC
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 1. Prime-Block Coefficient & Reciprocal-Prime Bounds -/

lemma S_block_subset_primeSet {i : ℕ} (hi : 1 ≤ i) (T : ℝ) :
    S_block i T ⊆ primeSet (T_j i T) := by
  intro p hp
  unfold S_block at hp
  split_ifs at hp with h1
  · subst h1; exact hp
  · unfold primeIoc at hp
    have h1' := Finset.mem_filter.mp hp
    have h2' := Finset.mem_Ioc.mp h1'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1'.2.two_le, h2'.2⟩, h1'.2⟩

/-- For `i ≥ 2` and `e⁴ ≤ T_j 1 T`, `∑_{p ∈ S_block i T} 1 / p ≤ 10`. -/
lemma sum_inv_prime_S_block_le {T : ℝ} {i : ℕ} (hi : 2 ≤ i) (hT : 1 ≤ T) (hL2 : 0 < L_2 T)
    (hT1 : Real.exp 4 ≤ T_j 1 T) :
    ∑ p ∈ S_block i T, (1 : ℝ) / (p : ℝ) ≤ 10 := by
  have hTi_1 : Real.exp 4 ≤ T_j (i - 1) T := hT1.trans (T_j_mono (by omega : 1 ≤ i - 1) hT hL2)
  have hle : T_j (i - 1) T ≤ T_j i T := T_j_mono (by omega) hT hL2
  have hSeq : S_block i T = (Finset.Ioc ⌊T_j (i - 1) T⌋₊ ⌊T_j i T⌋₊).filter Nat.Prime := by
    unfold S_block; rw [ite_eq_right_iff.mpr (fun h => by omega)]; rfl
  rw [hSeq]
  have h1 := HarperComb.sum_inv_prime_Ioc_le hTi_1 hle
  have hT_pos : 0 < T := by linarith
  have hlog_pos : 4 ≤ Real.log (T_j (i - 1) T) := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hTi_1
  have hrat : Real.log (T_j i T) / Real.log (T_j (i - 1) T) = r_bfh := by
    rw [log_T_j (by omega) hT_pos, log_T_j (by omega) hT_pos]
    have hβeq : β_j i T = r_bfh * β_j (i - 1) T := by
      have hi1 : i - 1 = (i - 2) + 1 := by omega
      have hi2 : i - 1 - 1 = i - 2 := by omega
      unfold β_j r_bfh; rw [hi2, hi1, pow_succ]; ring
    have hLT_pos : 0 < L_T T := by
      have : 0 < Real.log (T_j (i - 1) T) := by linarith
      rw [log_T_j (by omega) hT_pos] at this
      exact pos_of_mul_pos_right this (β_j_pos (i - 1) hL2).le
    rw [hβeq]; field_simp [(β_j_pos (i - 1) hL2).ne', hLT_pos.ne']
  rw [hrat] at h1
  have hlog_r : Real.log r_bfh ≤ 1 := by
    unfold r_bfh; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
  have hdiv : 32 / Real.log (T_j (i - 1) T) ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

lemma norm_v_x_le {p : ℕ} (hpr : Nat.Prime p) {z δ : ℝ} (hδ : 0 < δ)
    (hpz : (p : ℝ) ≤ z) (hLz : 0 < Real.log z) :
    ‖v_x z δ p‖ ≤ (11 + 2 * Z_lam (δ * Real.log z)) / Real.sqrt (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log z) := Z_lam_nonneg (mul_pos hδ hLz)
  have hb1 := (abs_b_delta_prime_add_one_le hpr hpz hδ).1
  have hu1 : Real.log (p : ℝ) / Real.log z ≤ 1 := (div_le_one hLz).mpr (Real.log_le_log hp_pos hpz)
  have hb_le : |b_delta p z δ| ≤ 11 + 2 * Z_lam (δ * Real.log z) := by
    have := abs_le.mp (hb1.trans (mul_le_of_le_one_left (by linarith) hu1))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold v_x c_prime
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp_pos), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith))).trans hb_le)
    (inv_nonneg.mpr (Real.sqrt_pos.mpr hp_pos).le)

lemma norm_w_x_le {p : ℕ} (hpr : Nat.Prime p) {z δ : ℝ} (hδ : 0 < δ)
    (hpz : (p : ℝ) ≤ z) (hLz : 0 < Real.log z) :
    ‖w_x z δ p‖ ≤ (11 + Z_lam (δ * Real.log z)) / Real.sqrt (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log z) := Z_lam_nonneg (mul_pos hδ hLz)
  unfold w_x; split_ifs with hpsq
  · have hp2z : (p : ℝ) ^ 2 ≤ z := by
      calc (p : ℝ) ^ 2 ≤ (Real.sqrt z) ^ 2 := pow_le_pow_left₀ hp_pos.le hpsq 2
        _ = z := Real.sq_sqrt (by linarith [hp_pos, hpz])
    have hb2 := abs_b_delta_prime_sq_le hpr hp2z hδ
    have hu_le1 : 2 * Real.log (p : ℝ) / Real.log z ≤ 1 := by
      rw [div_le_one hLz, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (pow_pos hp_pos 2) hp2z
    have hu_nn : 0 ≤ 2 * Real.log (p : ℝ) / Real.log z :=
      div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hpr.one_le))) hLz.le
    have hb_le : |b_delta (p ^ 2) z δ| ≤ 11 + Z_lam (δ * Real.log z) := by
      have : (2 * Real.log (p : ℝ) / Real.log z) * (1 - 2 * Real.log (p : ℝ) / Real.log z) ≤ 1 := by
        nlinarith [sq_nonneg (2 * Real.log (p : ℝ) / Real.log z - 1 / 2)]
      nlinarith
    unfold c_primeSq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _), Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_pos hp_pos, div_eq_mul_inv]
    have hinv : (p : ℝ)⁻¹ ≤ (Real.sqrt (p : ℝ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hp_pos) (by
        rw [Real.sqrt_le_left hp_pos.le]; nlinarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.two_le])
    exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith))).trans hb_le)
      (inv_nonneg.mpr hp_pos.le)).trans (mul_le_mul_of_nonneg_left hinv (by linarith))
  · simp only [norm_zero]; positivity

private lemma norm_vw_small_le {p : ℕ} (hpr : Nat.Prime p) {z δ K : ℝ} (hδ : 0 < δ)
    (hKz : 4 * (10 + 2 * Z_lam (δ * Real.log z)) ≤ K)
    (hpz : (p : ℝ) ≤ z) (hlog_le : Real.log (p : ℝ) / Real.log z ≤ 1 / K) (hLz : 0 < Real.log z) :
    ‖v_x z δ p‖ + ‖w_x z δ p‖ ≤ 4 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log z) := Z_lam_nonneg (mul_pos hδ hLz)
  have hsp_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hp_pos.le]; norm_num; exact_mod_cast hpr.one_le
  have hv_bd : ‖v_x z δ p‖ ≤ 2 / Real.sqrt (p : ℝ) := by
    have hb1 := (abs_b_delta_prime_add_one_le hpr hpz hδ).1
    have hprod : (Real.log (p : ℝ) / Real.log z) * (10 + 2 * Z_lam (δ * Real.log z)) ≤ 1 / 4 := by
      calc _ ≤ (1 / K) * (10 + 2 * Z_lam (δ * Real.log z)) := mul_le_mul_of_nonneg_right hlog_le (by linarith)
        _ ≤ 1 / 4 := by rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
    have hb_le : |b_delta p z δ| ≤ 2 := by
      have := abs_le.mp (hb1.trans hprod); exact abs_le.mpr ⟨by linarith, by linarith⟩
    unfold v_x c_prime
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp_pos), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith))).trans hb_le)
      (inv_nonneg.mpr (Real.sqrt_pos.mpr hp_pos).le)
  have hw_bd : ‖w_x z δ p‖ ≤ 2 / Real.sqrt (p : ℝ) := by
    unfold w_x; split_ifs with hpsq
    · have hp2z : (p : ℝ) ^ 2 ≤ z := by
        calc (p : ℝ) ^ 2 ≤ (Real.sqrt z) ^ 2 := pow_le_pow_left₀ hp_pos.le hpsq 2
          _ = z := Real.sq_sqrt (by linarith [hp_pos, hpz])
      have hb2 := abs_b_delta_prime_sq_le hpr hp2z hδ
      have hu_nn : 0 ≤ 2 * Real.log (p : ℝ) / Real.log z :=
        div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hpr.one_le))) hLz.le
      have hu_le1 : 2 * Real.log (p : ℝ) / Real.log z ≤ 1 := by
        rw [div_le_one hLz, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
        exact Real.log_le_log (pow_pos hp_pos 2) hp2z
      have hu_K : 2 * Real.log (p : ℝ) / Real.log z ≤ 2 / K := by
        rw [show 2 * Real.log (p : ℝ) / Real.log z = 2 * (Real.log (p : ℝ) / Real.log z) by ring,
          show 2 / K = 2 * (1 / K) by ring]; linarith
      have hb_le : |b_delta (p ^ 2) z δ| ≤ 2 := by
        have hprod : (2 * Real.log (p : ℝ) / Real.log z) * (1 - 2 * Real.log (p : ℝ) / Real.log z) ≤ 2 / K := by nlinarith
        have h1 : 5 * (2 * Real.log (p : ℝ) / Real.log z) +
            (2 * Real.log (p : ℝ) / Real.log z) * (1 - 2 * Real.log (p : ℝ) / Real.log z) * Z_lam (δ * Real.log z) ≤ 1 := by
          calc _ ≤ 5 * (2 / K) + (2 / K) * Z_lam (δ * Real.log z) :=
                add_le_add (by linarith) (mul_le_mul_of_nonneg_right hprod hZ_nn)
            _ = (10 + 2 * Z_lam (δ * Real.log z)) / K := by ring
            _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith [hb2]
      unfold c_primeSq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _), Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp_pos, div_eq_mul_inv]
      have hinv : (p : ℝ)⁻¹ ≤ (Real.sqrt (p : ℝ))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hp_pos) (by
          rw [Real.sqrt_le_left hp_pos.le]; nlinarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.two_le])
      exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith))).trans hb_le)
        (inv_nonneg.mpr hp_pos.le)).trans (mul_le_mul_of_nonneg_left hinv (by norm_num))
    · simp only [norm_zero]; positivity
  have h4 : 4 / Real.sqrt (p : ℝ) ≤ 4 := div_le_self (by norm_num) hsp_ge1
  have hsum : 2 / Real.sqrt (p : ℝ) + 2 / Real.sqrt (p : ℝ) = 4 / Real.sqrt (p : ℝ) := by ring
  linarith

/-- Uniform `O(1)` bound `‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖ ≤ 4` for ALL `p ∈ primeSet (T_j ℓ T)`. -/
theorem prime_block_norm_le_four {c T δ : ℝ} {ℓ j : ℕ} (hc : 0 < c) (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j)
    (hT : 1 < T) (hL2 : 1000 ≤ L_2 T) (hLT_big : (L_2 T) ^ (31 : ℕ) ≤ L_T T)
    (hL3_small : 100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T)
    (hδ_lb : c / L_T T ≤ δ) {p : ℕ} (hp : p ∈ primeSet (T_j ℓ T)) :
    ‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖ ≤ 4 := by
  have hT_pos : 0 < T := by linarith
  have hL2_pos : 0 < L_2 T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hL3_pos : 1 ≤ L_3 T := by
    have hL2_eq : L_2 T = Real.log (Real.log T) := rfl
    unfold L_3; rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, hL2_eq])
  have hβ1_le1 : β_j 1 T ≤ 1 := by
    rw [β_j_one]; unfold beta0
    rw [Real.rpow_neg hL2_pos.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hZ1 := Z_lam_T_j_le hc le_rfl (by omega : 1 ≤ j) hT hL2_pos hβ1_le1 hδ_lb
  rw [z_bfh_one hL2_pos] at hZ1
  set K : ℝ := 1000 * (1 + |Real.log (1 / c)|) * L_3 T
  have hK_ge4 : 4 * (10 + 2 * Z_lam (δ * Real.log (T_j j T))) ≤ K := by
    dsimp only [K]; nlinarith [abs_nonneg (Real.log (1 / c))]
  have hlogT1 : Real.log (T_j 1 T) = L_T T / (L_2 T) ^ (30 : ℕ) := by
    rw [log_T_j le_rfl hT_pos, β_j_one]; unfold beta0
    rw [Real.rpow_neg hL2_pos.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hlogT1_ge : L_2 T ≤ Real.log (T_j 1 T) := by
    rw [hlogT1, le_div_iff₀ (pow_pos hL2_pos 30)]
    linarith [hLT_big, show L_2 T * (L_2 T) ^ 30 = (L_2 T) ^ 31 by ring]
  have hT1_le_Tj : T_j 1 T ≤ T_j j T := T_j_mono (by omega) hT.le hL2_pos
  have hTℓ_le_Tj : T_j ℓ T ≤ T_j j T := T_j_mono hℓj hT.le hL2_pos
  have hlogTj_pos : 0 < Real.log (T_j j T) :=
    lt_of_lt_of_le (by linarith) (Real.log_le_log (T_j_pos 1 hT_pos) hT1_le_Tj)
  set y1 : ℝ := (T_j 1 T) ^ (1 / K)
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; nlinarith [abs_nonneg (Real.log (1 / c))]
  have hlogy1 : Real.log y1 = Real.log (T_j 1 T) / K := by
    dsimp only [y1]; rw [Real.log_rpow (T_j_pos 1 hT_pos)]; ring
  have hlogy1_pos : 0 < Real.log y1 := by rw [hlogy1]; exact div_pos (by linarith) (by linarith)
  have hy1_pos : 0 < y1 := Real.rpow_pos_of_pos (T_j_pos 1 hT_pos) _
  have hpr := primeSet_prime _ p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hpTj : (p : ℝ) ≤ T_j j T :=
    (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
      (Nat.floor_le (T_j_pos ℓ hT_pos).le)).trans hTℓ_le_Tj
  by_cases hpy1 : (p : ℝ) ≤ y1
  · have hlogp_le : Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 / K := by
      have h1 : Real.log (p : ℝ) ≤ Real.log (T_j 1 T) / K := by rw [← hlogy1]; exact Real.log_le_log hp_pos hpy1
      have h2 : Real.log (T_j 1 T) ≤ Real.log (T_j j T) := Real.log_le_log (T_j_pos 1 hT_pos) hT1_le_Tj
      rw [div_le_div_iff₀ hlogTj_pos (by linarith)]
      have h3 := (le_div_iff₀ (by linarith : 0 < K)).mp h1; linarith
    exact norm_vw_small_le hpr hδ_pos hK_ge4 hpTj hlogp_le hlogTj_pos
  · push Not at hpy1
    have hloglogy1 : (1 / 2 : ℝ) * L_2 T + 100 ≤ Real.log (Real.log y1) := by
      have hloglogT1 : Real.log (Real.log (T_j 1 T)) = L_2 T - 30 * L_3 T := by
        rw [hlogT1, Real.log_div hLT_pos.ne' (pow_pos hL2_pos 30).ne', Real.log_pow]
        unfold L_2 L_3 L_T; push_cast; ring
      rw [hlogy1, Real.log_div (by linarith) (by linarith), hloglogT1]; linarith
    have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) := Z_lam_nonneg (mul_pos hδ_pos hlogTj_pos)
    have hK_le_sqrty1 : 22 + 3 * Z_lam (δ * Real.log (T_j j T)) ≤ Real.sqrt y1 := by
      have h1 : 22 + 3 * Z_lam (δ * Real.log (T_j j T)) ≤ K := by linarith
      have hlogK : Real.log K ≤ (1 / 2 : ℝ) * L_2 T := by linarith
      have h6 : 2 * L_2 T ≤ Real.exp ((1 / 2 : ℝ) * L_2 T + 100) := by
        have h4 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
        have h5 : (1 / 2 : ℝ) * L_2 T ≤ Real.exp ((1 / 2 : ℝ) * L_2 T) := by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * L_2 T)]
        have h3 : 2 * L_2 T ≤ Real.exp ((1 / 2 : ℝ) * L_2 T) * Real.exp 100 := by nlinarith
        rwa [← Real.exp_add] at h3
      have hlogK_le : Real.log K ≤ (1 / 2 : ℝ) * Real.log y1 := by
        have hexp : 2 * Real.log K ≤ Real.log y1 := by
          calc 2 * Real.log K ≤ L_2 T := by linarith
            _ ≤ Real.exp ((1 / 2 : ℝ) * L_2 T + 100) := by linarith
            _ ≤ Real.exp (Real.log (Real.log y1)) := Real.exp_le_exp.mpr hloglogy1
            _ = Real.log y1 := Real.exp_log hlogy1_pos
        linarith
      calc 22 + 3 * Z_lam (δ * Real.log (T_j j T)) ≤ K := h1
        _ = Real.exp (Real.log K) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log y1) := Real.exp_le_exp.mpr hlogK_le
        _ = Real.sqrt y1 := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy1_pos]; ring_nf
    have hv_bd := norm_v_x_le hpr hδ_pos hpTj hlogTj_pos
    have hw_bd := norm_w_x_le hpr hδ_pos hpTj hlogTj_pos
    have hsum : (11 + 2 * Z_lam (δ * Real.log (T_j j T))) / Real.sqrt (p : ℝ) +
        (11 + Z_lam (δ * Real.log (T_j j T))) / Real.sqrt (p : ℝ) =
        (22 + 3 * Z_lam (δ * Real.log (T_j j T))) / Real.sqrt (p : ℝ) := by ring
    have hle1 : (22 + 3 * Z_lam (δ * Real.log (T_j j T))) / Real.sqrt (p : ℝ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hp_pos)]
      exact hK_le_sqrty1.trans (Real.sqrt_le_sqrt hpy1.le)
    linarith

/-! ## 2. Small-Prime Shift Sum & Tail-Block Variance Bound -/

private lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
        (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
      have h1' : (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
      have h2' : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
      push_cast at h1' ⊢; nlinarith
    have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      have := Real.sqrt_le_sqrt (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by push_cast; linarith); linarith
    have hpos_sum : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by positivity
    have hinv : (1 : ℝ) / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        (1 : ℝ) / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) :=
      one_div_le_one_div_of_le hpos_sum hsum_le
    have hsub_eq : Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) =
        1 / (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by
      rw [eq_div_iff hpos_sum.ne']; exact hdiff
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      rw [hsub_eq]; have := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show 2 * (1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))) = 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) by
        field_simp [(Real.sqrt_pos.mpr hk1_pos).ne']]
    linarith

/-- Elementary telescoping bound `∑_{p ∈ primesUpTo P₀} log p / √p ≤ 2 √P₀ log(max 2 P₀)`. -/
lemma sum_small_primes_log_div_sqrt_le (P₀ : ℕ) :
    ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤
      2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ)) := by
  have hlog_nn : 0 ≤ Real.log (max 2 (P₀ : ℝ)) := Real.log_nonneg (by linarith [le_max_left (2 : ℝ) (P₀ : ℝ)])
  have h1 : ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤
      Real.log (max 2 (P₀ : ℝ)) * ∑ n ∈ Finset.Icc 1 P₀, (1 : ℝ) / Real.sqrt (n : ℝ) := by
    rw [Finset.mul_sum]
    have hsub : primesUpTo P₀ ⊆ Finset.Icc 1 P₀ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(mem_primesUpTo.mp hp).2.one_le, (mem_primesUpTo.mp hp).1⟩
    refine (Finset.sum_le_sum fun p hp => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg hlog_nn (by positivity))
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (mem_primesUpTo.mp hp).2.pos
    have hlog : Real.log (p : ℝ) ≤ Real.log (max 2 (P₀ : ℝ)) :=
      Real.log_le_log hp_pos ((Nat.cast_le.mpr (mem_primesUpTo.mp hp).1).trans (le_max_right 2 _))
    rw [mul_one_div]; exact div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg _)
  exact h1.trans ((mul_le_mul_of_nonneg_left (sum_inv_sqrt_le P₀) hlog_nn).trans_eq (by ring))

/-- Tail-block coefficient variance bound (INDEPENDENT of `L_2 T` and `T`!):
for `2 ≤ i ≤ j`, `∑_{p ∈ S_block i T} (‖v_p‖ + ‖w_p‖)² ≤ 10 * (28 + 3 |log(1/c)| + 3 z_i)²`. -/
lemma tail_block_W_sum_le {c T δ : ℝ} {i j : ℕ} (hc : 0 < c) (hi : 2 ≤ i) (hij : i ≤ j)
    (hT : 1 < T) (hL2 : 0 < L_2 T) (hT1 : Real.exp 4 ≤ T_j 1 T)
    (hβi_le1 : β_j i T ≤ 1) (hδ_lb : c / L_T T ≤ δ) :
    ∑ p ∈ S_block i T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2 ≤
      10 * (28 + 3 * |Real.log (1 / c)| + 3 * z_bfh i T) ^ 2 := by
  have hT_pos : 0 < T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hTi_le_Tj : T_j i T ≤ T_j j T := T_j_mono hij hT.le hL2
  have hlogTj_pos : 0 < Real.log (T_j j T) := by
    have h4 : 4 ≤ Real.log (T_j 1 T) := by rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hT1
    linarith [Real.log_le_log (T_j_pos 1 hT_pos) (T_j_mono (by omega : 1 ≤ j) hT.le hL2)]
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) := Z_lam_nonneg (mul_pos hδ_pos hlogTj_pos)
  have hZi := Z_lam_T_j_le hc (by omega : 1 ≤ i) hij hT hL2 hβi_le1 hδ_lb
  have hterm : ∀ p ∈ S_block i T,
      (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2 ≤
        (22 + 3 * Z_lam (δ * Real.log (T_j j T))) ^ 2 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
    have hpS := S_block_subset_primeSet (by omega) T hp
    have hpr := primeSet_prime _ p hpS
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hpTj : (p : ℝ) ≤ T_j j T :=
      (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2)
        (Nat.floor_le (T_j_pos i hT_pos).le)).trans hTi_le_Tj
    have hv := norm_v_x_le hpr hδ_pos hpTj hlogTj_pos
    have hw := norm_w_x_le hpr hδ_pos hpTj hlogTj_pos
    have hsum : ‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖ ≤ (22 + 3 * Z_lam (δ * Real.log (T_j j T))) / Real.sqrt (p : ℝ) := by
      have : (11 + 2 * Z_lam (δ * Real.log (T_j j T))) / Real.sqrt (p : ℝ) +
          (11 + Z_lam (δ * Real.log (T_j j T))) / Real.sqrt (p : ℝ) =
          (22 + 3 * Z_lam (δ * Real.log (T_j j T))) / Real.sqrt (p : ℝ) := by ring
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hsum 2
    rw [div_pow, Real.sq_sqrt hp_pos.le] at hsq
    exact hsq.trans_eq (by ring)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hinv10 := sum_inv_prime_S_block_le hi hT.le hL2 hT1
  have hZ_bd : (22 + 3 * Z_lam (δ * Real.log (T_j j T))) ^ 2 ≤
      (28 + 3 * |Real.log (1 / c)| + 3 * z_bfh i T) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h1 := mul_le_mul hZ_bd hinv10 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  linarith

/-! ## 3. Prime-Shift Weight Sum Bound & `N_prod` / `a_ell` Length Budget -/

/-- Prime-shift weight sum on a single block `S_block i T`:
`∑_{p ∈ S_block i T} (log p / √p) * ‖v_p‖ ≤ (11 + 2 Z_j) * (β_i * L_T T + 6)`. -/
lemma block_prime_shift_sum_le {T δ : ℝ} {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hT : 1 < T) (hL2 : 0 < L_2 T) (hT1 : 2 ≤ T_j 1 T) (hδ : 0 < δ) :
    ∑ p ∈ S_block i T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖ ≤
      (11 + 2 * Z_lam (δ * Real.log (T_j j T))) * (β_j i T * L_T T + 6) := by
  have hT_pos : 0 < T := by linarith
  have hTi_ge2 : 2 ≤ T_j i T := hT1.trans (T_j_mono hi hT.le hL2)
  have hTi_le_Tj : T_j i T ≤ T_j j T := T_j_mono hij hT.le hL2
  have hlogTj_pos : 0 < Real.log (T_j j T) := Real.log_pos (by linarith)
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) := Z_lam_nonneg (mul_pos hδ hlogTj_pos)
  have hsub := S_block_subset_primeSet hi T
  have hterm : ∀ p ∈ S_block i T,
      (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖ ≤
        (11 + 2 * Z_lam (δ * Real.log (T_j j T))) * (Real.log (p : ℝ) / (p : ℝ)) := fun p hp => by
    have hpS := hsub hp
    have hpr := primeSet_prime _ p hpS
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hpTj : (p : ℝ) ≤ T_j j T :=
      (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2)
        (Nat.floor_le (T_j_pos i hT_pos).le)).trans hTi_le_Tj
    have hv := norm_v_x_le hpr hδ hpTj hlogTj_pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) / Real.sqrt (p : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_left hv hlog_nn).trans_eq ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt hp_pos.le]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (primeSet_prime _ p hp).one_le)) (Nat.cast_nonneg _)).trans
    (sum_log_div_prime_le hTi_ge2)
  rwa [log_T_j hi hT_pos] at h1

/-- Multi-block `N_prod` degree-length bound:
`∏_{i : Fin (m + 1)} ⌊T_j (i + 1) T⌋₊^{2 d_i} ≤ T^{(1/2) δ_ℓ}`. -/
lemma block_N_prod_le {C1' T : ℝ} {m : ℕ} (hT : 1 ≤ T) (_hL2 : 0 < L_2 T) :
    ((∏ i : Fin (m + 1), (⌊T_j (i.1 + 1) T⌋₊) ^ (2 * d_blk C1' (i.1 + 1) T) : ℕ) : ℝ) ≤
      T ^ ((1 / 2 : ℝ) * δ_ell C1' (m + 1) T) := by
  have hT_pos : 0 < T := by linarith
  push_cast
  have hprod_le : ∏ i : Fin (m + 1), ((⌊T_j (i.1 + 1) T⌋₊ : ℝ)) ^ (2 * d_blk C1' (i.1 + 1) T) ≤
      ∏ i : Fin (m + 1), T ^ ((2 * (d_blk C1' (i.1 + 1) T : ℝ)) * β_j (i.1 + 1) T) := by
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    have hfl : (⌊T_j (i.1 + 1) T⌋₊ : ℝ) ≤ T_j (i.1 + 1) T := Nat.floor_le (T_j_pos _ hT_pos).le
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl (2 * d_blk C1' (i.1 + 1) T)
    refine hpow.trans_eq ?_
    unfold T_j
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
    congr 1; push_cast; ring
  refine hprod_le.trans ?_
  rw [← Real.rpow_sum_of_pos hT_pos]
  refine Real.rpow_le_rpow_of_exponent_le hT ?_
  have hsum_eq : ∑ i : Fin (m + 1), 2 * (d_blk C1' (i.1 + 1) T : ℝ) * β_j (i.1 + 1) T =
      (1 / 2 : ℝ) * δ_ell C1' (m + 1) T := by
    unfold δ_ell; rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
    · intro i _; have hi := i.isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by omega)
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro _ _; ring
  exact hsum_eq.le

/-- Length-budget consequences for `X_Q ≤ T^{a_ℓ}` and `N_prod ≤ T^{(1/2) δ_ℓ}` (`S01` `(2.6)`):
both `X₁ X₂ ≤ T / L_T⁵` and `X₁ X₂^{3/2} ≤ T / L_T⁵`. -/
lemma ratPoly_length_budget {C1' T : ℝ} {m X_Q N_prod : ℕ}
    (hT : Real.exp 1 ≤ T) (hL2 : 0 < L_2 T)
    (hXQ_le : (X_Q : ℝ) ≤ T ^ (a_ell C1' (m + 1) T))
    (hN_le : (N_prod : ℝ) ≤ T ^ ((1 / 2 : ℝ) * δ_ell C1' (m + 1) T)) :
    let X₁ : ℕ := X_Q * N_prod
    let X₂ : ℕ := N_prod
    (X₁ : ℝ) * (X₂ : ℝ) ≤ T / (L_T T) ^ 5 ∧
    (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) ≤ T / (L_T T) ^ 5 := by
  intro X₁ X₂
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hT_ge1 : 1 ≤ T := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hT
  have hLT_ge1 : 1 ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hT
  have hLT_pos : 0 < L_T T := by linarith
  have hδ_nn : 0 ≤ δ_ell C1' (m + 1) T :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (β_j_pos i hL2).le
  have hT_5L2 : T ^ (-(5 * L_2 T / L_T T)) = ((L_T T) ^ 5)⁻¹ := by
    rw [Real.rpow_def_of_pos hT_pos]
    have harg : Real.log T * -(5 * L_2 T / L_T T) = -5 * Real.log (L_T T) := by
      have hne : Real.log T ≠ 0 := hLT_pos.ne'
      unfold L_2 L_T; field_simp [hne]
    rw [harg, show -5 * Real.log (L_T T) = -(5 * Real.log (L_T T)) by ring, Real.exp_neg,
      show 5 * Real.log (L_T T) = Real.log ((L_T T) ^ 5) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (pow_pos hLT_pos 5)]
  have hRHS : T ^ (1 - 5 * L_2 T / L_T T) = T / (L_T T) ^ 5 := by
    rw [sub_eq_add_neg, Real.rpow_add hT_pos, Real.rpow_one, hT_5L2, div_eq_mul_inv]
  have h1 : (X₁ : ℝ) * (X₂ : ℝ) ≤ T / (L_T T) ^ 5 := by
    dsimp only [X₁, X₂]; push_cast
    calc (X_Q : ℝ) * (N_prod : ℝ) * (N_prod : ℝ)
        ≤ T ^ (a_ell C1' (m + 1) T) * T ^ ((1 / 2 : ℝ) * δ_ell C1' (m + 1) T) *
            T ^ ((1 / 2 : ℝ) * δ_ell C1' (m + 1) T) :=
          mul_le_mul (mul_le_mul hXQ_le hN_le (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _))
            hN_le (Nat.cast_nonneg _) (by positivity)
      _ = T ^ (a_ell C1' (m + 1) T + δ_ell C1' (m + 1) T) := by
          rw [mul_assoc, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring
      _ ≤ T ^ (1 - 5 * L_2 T / L_T T) :=
          Real.rpow_le_rpow_of_exponent_le hT_ge1 (by unfold a_ell; linarith)
      _ = T / (L_T T) ^ 5 := hRHS
  have h2 : (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) ≤ T / (L_T T) ^ 5 := by
    dsimp only [X₁, X₂]; push_cast
    have hN32 : (N_prod : ℝ) ^ ((3 : ℝ) / 2) ≤ T ^ ((3 / 4 : ℝ) * δ_ell C1' (m + 1) T) := by
      calc (N_prod : ℝ) ^ ((3 : ℝ) / 2)
          ≤ (T ^ ((1 / 2 : ℝ) * δ_ell C1' (m + 1) T)) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num)
        _ = T ^ ((3 / 4 : ℝ) * δ_ell C1' (m + 1) T) := by rw [← Real.rpow_mul hT_pos.le]; congr 1; ring
    calc (X_Q : ℝ) * (N_prod : ℝ) * (N_prod : ℝ) ^ ((3 : ℝ) / 2)
        ≤ T ^ (a_ell C1' (m + 1) T) * T ^ ((1 / 2 : ℝ) * δ_ell C1' (m + 1) T) *
            T ^ ((3 / 4 : ℝ) * δ_ell C1' (m + 1) T) :=
          mul_le_mul (mul_le_mul hXQ_le hN_le (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _))
            hN32 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = T ^ (a_ell C1' (m + 1) T + (5 / 4 : ℝ) * δ_ell C1' (m + 1) T) := by
          rw [mul_assoc, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring
      _ ≤ T ^ (1 - 5 * L_2 T / L_T T) :=
          Real.rpow_le_rpow_of_exponent_le hT_ge1 (by unfold a_ell; linarith)
      _ = T / (L_T T) ^ 5 := hRHS
  exact ⟨h1, h2⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_small_primes_log_div_sqrt_le` at `P₀ = 4`. -/
example :
    ∑ p ∈ primesUpTo 4, Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤
      2 * Real.sqrt (4 : ℝ) * Real.log (max 2 (4 : ℝ)) :=
  sum_small_primes_log_div_sqrt_le 4

end MicroWindow.SeamAB
