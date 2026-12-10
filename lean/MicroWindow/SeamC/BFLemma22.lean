/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.BFHLemma21Uniform

/-!
# companion Seam (c) — BF Lemma 2.2: Pointwise Littlewood Ceiling under RH (`BFLemma22`)

100% pure-Mathlib proof of Bui–Florea (`2302.07226v1`) Lemma 2.2 under `RiemannHypothesis`:
1. `bf_lemma22_sharp`: for `c > 0`, there exist `C_BF, T_BF > 0` such that under `RiemannHypothesis`,
   for all `T ≥ T_BF`, `c / L_T T ≤ δ ≤ 1/2`, and `t ∈ [T, 2T]`:
   `W_delta δ t ≤ C_BF * (L_T T / L_2 T) * (1 + Z_lam (δ * L_2 T))`.
2. `bf_lemma22_pointwise_littlewood`: uniform Littlewood ceiling `W_delta δ t ≤ C_BF * L_T T`
   for all `T ≥ T_BF`, `c / L_T T ≤ δ ≤ 1/2`, and `t ∈ [T, 2T]`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MicroWindow.SeamC

noncomputable section

/-- Elementary telescoping sum bound: `∑_{n ∈ Icc 1 N} 1 / √n ≤ 2 * √N`. -/
lemma sum_inv_sqrt_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hstep : (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt (k : ℝ) := by
      have hk1 : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
          (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
        have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; ring
        have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith
      have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        linarith
      rw [div_le_iff₀ hk1]
      nlinarith [show 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) by linarith]
    linarith

/-- **BF Lemma 2.2 (Sharp Littlewood Upper Bound under RH):**
Evaluates `W_delta_le_prime_sq_uniform` at `x = L_T T = log T`, yielding
`W_delta δ t ≤ C_BF * (L_T T / L_2 T) * (1 + Z_lam (δ * L_2 T))`. -/
theorem bf_lemma22_sharp {c : ℝ} (hc : 0 < c) :
    ∃ C_BF T_BF : ℝ, 0 < C_BF ∧ Real.exp (Real.exp 3) ≤ T_BF ∧
      (RiemannHypothesis → ∀ {T δ t : ℝ},
        T_BF ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → t ∈ Set.Icc T (2 * T) →
        W_delta δ t ≤ C_BF * (L_T T / L_2 T) * (1 + Z_lam (δ * L_2 T))) := by
  obtain ⟨C_U, hC_U, hU⟩ := W_delta_le_prime_sq_uniform
  set T_BF : ℝ := max (Real.exp (Real.exp 3)) (max 100 (Real.exp (2 / c + 2)))
  refine ⟨C_U + 200, T_BF, by positivity, le_max_left _ _,
    fun hRH {T δ t} hT hδ_lb hδ_ub ht => ?_⟩
  have hTe3 : Real.exp (Real.exp 3) ≤ T := le_trans (le_max_left _ _) hT
  have hT100 : 100 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTc : Real.exp (2 / c + 2) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT_pos : 0 < T := by linarith
  have hLT_ge : Real.exp 3 ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) hTe3
  have hLT_c : 2 / c + 2 ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (2 / c + 2)]; exact Real.log_le_log (Real.exp_pos _) hTc
  have hLT_ge10 : 10 ≤ L_T T := by
    have he3 : (10 : ℝ) ≤ Real.exp 3 := by
      have h3 : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
      rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
    linarith
  have hL2_ge3 : 3 ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hLT_ge
  have hLT_pos : 0 < L_T T := by linarith
  have hL2_pos : 0 < L_2 T := by linarith
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have ht12 : 12 ≤ t := by linarith [ht.1]
  have hx2 : 2 ≤ L_T T := by linarith
  have hxt : L_T T ≤ t := by
    have h1 : L_T T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
    linarith [ht.1]
  have hδ_1t : 1 / t ≤ δ := by
    have h1 : L_T T / c ≤ T := by
      have hcL : c * T ≥ L_T T := by
        -- From `2/c ≤ log T` we get `1/c ≤ log T`, and `log T ≤ 2 √T`? Even simpler: `log T / T ≤ 2 / √T`!
        -- Wait: `T ≥ exp(2/c + 2) ≥ 1 + 2/c`? We need `log T / T ≤ c`!
        -- Note: `log T ≤ 2 √T`, and `2 / c ≤ log T ≤ 2 √T`, so `1/c ≤ √T`, hence `log T / T ≤ 2 / √T ≤ 2 c`?
        -- Almost! Better: `e^u ≥ u²/2`, so at `u = log T ≥ 2/c + 2`, `T = e^{log T} ≥ (log T)² / 2 ≥ (1/c) * log T`!!
        have hu : (L_T T) ^ 2 / 2 ≤ T := by
          have hsum := Real.sum_le_exp_of_nonneg hLT_pos.le 3
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          have hexp : Real.exp (L_T T) = T := Real.exp_log hT_pos
          rw [hexp] at hsum; linarith
        have h2c : 2 ≤ c * L_T T := by
          have := mul_le_mul_of_nonneg_left (show 2 / c ≤ L_T T by linarith) hc.le
          rwa [mul_div_cancel₀ _ hc.ne'] at this
        nlinarith [mul_nonneg hc.le hLT_pos.le]
      exact (div_le_iff₀ hc).mpr (by linarith)
    have h2 : 1 / T ≤ c / L_T T := by
      rw [div_le_div_iff₀ hT_pos hLT_pos]; nlinarith [(div_le_iff₀ hc).mp h1]
    exact (one_div_le_one_div_of_le hT_pos ht.1).trans (h2.trans hδ_lb)
  have hbase := hU hRH ht12 hx2 hxt hδ_1t (by linarith)
  have hZ_nn : 0 ≤ Z_lam (δ * L_2 T) := Z_lam_nonneg (mul_pos hδ_pos hL2_pos)
  -- Bound `‖P_x (L_T T) δ (1/2 + i t)‖ ≤ (11 + Z_lam) * 2 √(L_T T)`
  have hPx_le : (P_x (L_T T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤
      (11 + Z_lam (δ * L_2 T)) * (2 * Real.sqrt (L_T T)) := by
    refine (Complex.re_le_norm _).trans ?_
    unfold P_x
    calc ‖∑ p ∈ primeSet (L_T T), c_prime (L_T T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ ∑ p ∈ primeSet (L_T T), ‖c_prime (L_T T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ primeSet (L_T T), (11 + Z_lam (δ * L_2 T)) * ((1 : ℝ) / Real.sqrt (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := primeSet_prime (L_T T) p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have hpx : (p : ℝ) ≤ L_T T := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
            (Nat.floor_le hLT_pos.le)
          rw [norm_mul]
          have hcpow : ‖(p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = 1 / Real.sqrt (p : ℝ) := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
            simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
            rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, one_div]
          rw [hcpow]
          have hc_le : ‖c_prime (L_T T) δ p‖ ≤ 11 + Z_lam (δ * L_2 T) := by
            unfold c_prime
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
            have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
            have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).2
            have hu_le : Real.log (p : ℝ) / Real.log (L_T T) ≤ 1 :=
              (div_le_one hL2_pos).mpr (Real.log_le_log hp_pos hpx)
            have h2u : 2 * (Real.log (p : ℝ) / Real.log (L_T T)) * (1 - Real.log (p : ℝ) / Real.log (L_T T)) ≤ 1 := by
              nlinarith [sq_nonneg (Real.log (p : ℝ) / Real.log (L_T T) - 1 / 2)]
            have hlog_eq : Real.log (L_T T) = L_2 T := rfl
            rw [hlog_eq] at hb hu_le h2u
            calc |b_delta p (L_T T) δ| * (p : ℝ) ^ (-δ) ≤ |b_delta p (L_T T) δ| * 1 :=
                  mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
              _ = |b_delta p (L_T T) δ| := mul_one _
              _ ≤ 11 + Z_lam (δ * L_2 T) := by nlinarith only [hb, hu_le, h2u, hZ_nn]
          exact mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = (11 + Z_lam (δ * L_2 T)) * ∑ p ∈ primeSet (L_T T), (1 : ℝ) / Real.sqrt (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (11 + Z_lam (δ * L_2 T)) * ∑ n ∈ Finset.Icc 1 ⌊L_T T⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity) (by linarith)
          have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
      _ ≤ (11 + Z_lam (δ * L_2 T)) * (2 * Real.sqrt (⌊L_T T⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_Icc_le ⌊L_T T⌋₊) (by linarith)
      _ ≤ (11 + Z_lam (δ * L_2 T)) * (2 * Real.sqrt (L_T T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hLT_pos.le)) (by norm_num)) (by linarith)
  -- Bound `‖Q_sq_x (L_T T) δ (1/2 + i t)‖ ≤ (11 + Z_lam) * 2 √(L_T T)`
  have hQsq_le : (Q_sq_x (L_T T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤
      (11 + Z_lam (δ * L_2 T)) * (2 * Real.sqrt (L_T T)) := by
    refine (Complex.re_le_norm _).trans ?_
    unfold Q_sq_x
    calc ‖∑ p ∈ primeSet (Real.sqrt (L_T T)), c_primeSq (L_T T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ ∑ p ∈ primeSet (Real.sqrt (L_T T)), ‖c_primeSq (L_T T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ primeSet (Real.sqrt (L_T T)), (11 + Z_lam (δ * L_2 T)) * ((1 : ℝ) / Real.sqrt (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := primeSet_prime _ p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have hpsq : (p : ℝ) ≤ Real.sqrt (L_T T) := le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
            (Nat.floor_le (Real.sqrt_nonneg _))
          have hp2x : (p : ℝ) ^ 2 ≤ L_T T := (Real.le_sqrt hp_pos.le hLT_pos.le).mp hpsq
          rw [norm_mul]
          have hcpow : ‖((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = 1 / (p : ℝ) := by
            have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hpr.pos (n := 2)
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp2_pos]
            simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
            rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hp_pos.le, one_div]
          have hinv_le : (1 : ℝ) / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp_pos) (Real.sqrt_le_iff.mpr ⟨hp_pos.le, by
              have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
              nlinarith⟩)
          have hc_le : ‖c_primeSq (L_T T) δ p‖ ≤ 11 + Z_lam (δ * L_2 T) := by
            unfold c_primeSq
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _)]
            have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 := by
              have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hpr.one_le)
              exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
            have hb := abs_b_delta_prime_sq_le hpr hp2x hδ_pos
            have hu_le : 2 * Real.log (p : ℝ) / Real.log (L_T T) ≤ 1 := by
              rw [show Real.log (L_T T) = L_2 T from rfl, div_le_one hL2_pos,
                show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
              exact Real.log_le_log (pow_pos hp_pos 2) hp2x
            have h2u : (2 * Real.log (p : ℝ) / Real.log (L_T T)) * (1 - 2 * Real.log (p : ℝ) / Real.log (L_T T)) ≤ 1 := by
              nlinarith [sq_nonneg (2 * Real.log (p : ℝ) / Real.log (L_T T) - 1 / 2)]
            have hlog_eq : Real.log (L_T T) = L_2 T := rfl
            rw [hlog_eq] at hb hu_le h2u
            calc |b_delta (p ^ 2) (L_T T) δ| * ((p : ℝ) ^ 2) ^ (-δ) ≤ |b_delta (p ^ 2) (L_T T) δ| * 1 :=
                  mul_le_mul_of_nonneg_left hrp (abs_nonneg _)
              _ = |b_delta (p ^ 2) (L_T T) δ| := mul_one _
              _ ≤ 11 + Z_lam (δ * L_2 T) := by nlinarith only [hb, hu_le, h2u, hZ_nn]
          rw [hcpow]
          exact mul_le_mul hc_le hinv_le (by positivity) (by linarith)
      _ = (11 + Z_lam (δ * L_2 T)) * ∑ p ∈ primeSet (Real.sqrt (L_T T)), (1 : ℝ) / Real.sqrt (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (11 + Z_lam (δ * L_2 T)) * ∑ n ∈ Finset.Icc 1 ⌊L_T T⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity) (by linarith)
          have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          have hsq_le : ⌊Real.sqrt (L_T T)⌋₊ ≤ ⌊L_T T⌋₊ := Nat.floor_mono (by rw [Real.sqrt_le_left hLT_pos.le]; nlinarith)
          exact Finset.mem_Icc.mpr ⟨by omega, h1.2.trans hsq_le⟩
      _ ≤ (11 + Z_lam (δ * L_2 T)) * (2 * Real.sqrt (L_T T)) := by
          refine mul_le_mul_of_nonneg_left ((sum_inv_sqrt_Icc_le ⌊L_T T⌋₊).trans ?_) (by linarith)
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hLT_pos.le)) (by norm_num)
  -- Combine all pieces using `√(L_T T) ≤ 2 * L_T T / L_2 T` (from `L_2 T = log (L_T T) ≤ 2 √(L_T T)`)
  have hsqrt_le : Real.sqrt (L_T T) ≤ 2 * (L_T T / L_2 T) := by
    have h1 : L_2 T ≤ 2 * Real.sqrt (L_T T) := log_le_two_sqrt hLT_pos
    rw [← mul_div_assoc, le_div_iff₀ hL2_pos]
    have h2 : Real.sqrt (L_T T) * Real.sqrt (L_T T) = L_T T := Real.mul_self_sqrt hLT_pos.le
    nlinarith only [h1, h2, Real.sqrt_nonneg (L_T T)]
  have hLt_le : Real.log (t / (2 * Real.pi)) ≤ L_T T := by
    unfold L_T
    have h1 : t / (2 * Real.pi) ≤ T := by
      have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      rw [div_le_iff₀ (by positivity)]; nlinarith only [h2pi, ht.2, hT_pos]
    exact Real.log_le_log (by positivity) h1
  have hratio_ge1 : (1 : ℝ) ≤ L_T T / L_2 T := by
    rw [one_le_div hL2_pos]; exact (Real.log_le_sub_one_of_pos hLT_pos).trans (by linarith)
  have hlog_eq : Real.log (L_T T) = L_2 T := rfl
  rw [Complex.add_re, hlog_eq] at hbase
  have hmain1 : (Real.log (t / (2 * Real.pi)) / L_2 T + 6) * Z_lam (δ * L_2 T) ≤
      7 * (L_T T / L_2 T) * (1 + Z_lam (δ * L_2 T)) := by
    have h1 : Real.log (t / (2 * Real.pi)) / L_2 T ≤ L_T T / L_2 T := div_le_div_of_nonneg_right hLt_le hL2_pos.le
    nlinarith only [h1, hratio_ge1, hZ_nn]
  have hmain2 : (11 + Z_lam (δ * L_2 T)) * (2 * Real.sqrt (L_T T)) ≤
      44 * (L_T T / L_2 T) * (1 + Z_lam (δ * L_2 T)) := by
    have h1 : 2 * Real.sqrt (L_T T) ≤ 4 * (L_T T / L_2 T) := by linarith only [hsqrt_le]
    have h2 : 11 + Z_lam (δ * L_2 T) ≤ 11 * (1 + Z_lam (δ * L_2 T)) := by linarith only [hZ_nn]
    have h3 : 0 ≤ 2 * Real.sqrt (L_T T) := by positivity
    nlinarith only [h1, h2, h3, hZ_nn, hratio_ge1]
  have hCU_le : C_U ≤ C_U * (L_T T / L_2 T) * (1 + Z_lam (δ * L_2 T)) := by
    calc C_U = C_U * 1 * 1 := by ring
      _ ≤ C_U * (L_T T / L_2 T) * (1 + Z_lam (δ * L_2 T)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hratio_ge1 hC_U.le) (by linarith only [hZ_nn]) zero_le_one (by positivity)
  have hpos_prod : 0 ≤ (L_T T / L_2 T) * (1 + Z_lam (δ * L_2 T)) := by positivity
  linarith only [hbase, hPx_le, hQsq_le, hmain1, hmain2, hCU_le, hpos_prod]

/-- **BF Lemma 2.2 (Uniform Pointwise Littlewood Ceiling `W_δ ≤ C_* L_T` under RH):**
For any `c > 0`, there exist `C_* > 0, T_* ≥ exp(exp 3)` such that under `RiemannHypothesis`,
for all `T ≥ T_*`, `c / L_T T ≤ δ ≤ 1/2`, and `t ∈ [T, 2T]`, `W_delta δ t ≤ C_* * L_T T`. -/
theorem bf_lemma22_pointwise_littlewood {c : ℝ} (hc : 0 < c) :
    ∃ C_BF T_BF : ℝ, 1 ≤ C_BF ∧ Real.exp (Real.exp 3) ≤ T_BF ∧
      (RiemannHypothesis → ∀ {T δ t : ℝ},
        T_BF ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → t ∈ Set.Icc T (2 * T) →
        W_delta δ t ≤ C_BF * L_T T) := by
  obtain ⟨C1, T1, hC1, hT1, hsh⟩ := bf_lemma22_sharp hc
  refine ⟨max 1 (C1 * (|Real.log (1 / c)| + 5)), T1, le_max_left _ _, hT1,
    fun hRH {T δ t} hT hδ_lb hδ_ub ht => ?_⟩
  have hTe3 : Real.exp (Real.exp 3) ≤ T := hT1.trans hT
  have hLT_ge : Real.exp 3 ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp 3)]; exact Real.log_le_log (Real.exp_pos _) hTe3
  have hL2_ge3 : 3 ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hLT_ge
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos 3) hLT_ge
  have hL2_pos : 0 < L_2 T := by linarith
  have hbase := hsh hRH hT hδ_lb hδ_ub ht
  -- Bound `Z_lam (δ * L_2 T) ≤ L_2 T + |log (1 / c)| + 2`
  have hZ_le : Z_lam (δ * L_2 T) ≤ L_2 T + |Real.log (1 / c)| + 2 := by
    have hlam_ge : c * L_2 T / L_T T ≤ δ * L_2 T := by
      have := mul_le_mul_of_nonneg_right hδ_lb hL2_pos.le
      linarith [show c / L_T T * L_2 T = c * L_2 T / L_T T by ring]
    have h1 := (Z_lam_anti (by positivity) hlam_ge).trans (Z_lam_le_log_one_add_inv (by positivity))
    have hinv : 1 / (c * L_2 T / L_T T) = (1 / c) * (L_T T / L_2 T) := by
      field_simp [hc.ne', hL2_pos.ne', hLT_pos.ne']
    rw [hinv] at h1
    have hrat_le : L_T T / L_2 T ≤ L_T T := div_le_self hLT_pos.le (by linarith)
    have hadd_le : 1 + (1 / c) * (L_T T / L_2 T) ≤ (1 + 1 / c) * L_T T := by
      have h1_le : (1 : ℝ) ≤ L_T T := by linarith [Real.add_one_le_exp 3]
      nlinarith [show 0 ≤ 1 / c by positivity]
    have hlog_add : Real.log (1 + 1 / c) ≤ |Real.log (1 / c)| + 2 := by
      by_cases hc1 : 1 / c ≤ 1
      · calc Real.log (1 + 1 / c) ≤ Real.log 2 := Real.log_le_log (by positivity) (by linarith)
          _ ≤ |Real.log (1 / c)| + 2 := by linarith [Real.log_two_lt_d9, abs_nonneg (Real.log (1 / c))]
      · push Not at hc1
        calc Real.log (1 + 1 / c) ≤ Real.log (2 * (1 / c)) := Real.log_le_log (by positivity) (by linarith)
          _ = Real.log 2 + Real.log (1 / c) := Real.log_mul (by norm_num) (by positivity)
          _ ≤ |Real.log (1 / c)| + 2 := by linarith [Real.log_two_lt_d9, le_abs_self (Real.log (1 / c))]
    calc Z_lam (δ * L_2 T)
        ≤ Real.log (1 + (1 / c) * (L_T T / L_2 T)) := h1
      _ ≤ Real.log ((1 + 1 / c) * L_T T) := Real.log_le_log (by positivity) hadd_le
      _ = Real.log (1 + 1 / c) + L_2 T := by rw [Real.log_mul (by positivity) hLT_pos.ne']; rfl
      _ ≤ L_2 T + |Real.log (1 / c)| + 2 := by linarith
  have h1Z : (1 + Z_lam (δ * L_2 T)) / L_2 T ≤ |Real.log (1 / c)| + 5 := by
    rw [div_le_iff₀ hL2_pos]; nlinarith [abs_nonneg (Real.log (1 / c))]
  have hprod : C1 * (L_T T / L_2 T) * (1 + Z_lam (δ * L_2 T)) ≤ C1 * (|Real.log (1 / c)| + 5) * L_T T := by
    have hrew : C1 * (L_T T / L_2 T) * (1 + Z_lam (δ * L_2 T)) = C1 * ((1 + Z_lam (δ * L_2 T)) / L_2 T) * L_T T := by
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1Z hC1.le) hLT_pos.le
  calc W_delta δ t ≤ C1 * (L_T T / L_2 T) * (1 + Z_lam (δ * L_2 T)) := hbase
    _ ≤ C1 * (|Real.log (1 / c)| + 5) * L_T T := hprod
    _ ≤ max 1 (C1 * (|Real.log (1 / c)| + 5)) * L_T T := mul_le_mul_of_nonneg_right (le_max_right _ _) hLT_pos.le

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_inv_sqrt_Icc_le` at `N = 4` and `bf_lemma22_pointwise_littlewood` at `c = 1`. -/
example :
    (∑ n ∈ Finset.Icc (1 : ℕ) 4, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((4 : ℕ) : ℝ)) ∧
    ∃ C_BF T_BF : ℝ, 1 ≤ C_BF ∧ Real.exp (Real.exp 3) ≤ T_BF ∧
      (RiemannHypothesis → ∀ {T δ t : ℝ},
        T_BF ≤ T → 1 / L_T T ≤ δ → δ ≤ 1 / 2 → t ∈ Set.Icc T (2 * T) →
        W_delta δ t ≤ C_BF * L_T T) :=
  ⟨sum_inv_sqrt_Icc_le 4, bf_lemma22_pointwise_littlewood one_pos⟩

end MicroWindow.SeamC
