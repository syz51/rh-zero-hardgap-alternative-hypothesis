/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.HolomorphicProdShift
import Mathlib.Tactic

/-!
# companion Large-Λ — Continuous & Discrete RH Mean-Value Bounds for `E_N(½ P_{x_big}) · E_N(½ Q_{sq,>100})`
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

/-! ## 4. Continuous & Discrete RH Mean-Value Bounds for the Holomorphic Product Tilt -/

/-- **Continuous MV Bound for `E_N(½ P_{x_big}) · E_N(½ Q_{sq,>100})`:**
For `T ≥ exp(exp(exp 200))`, `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`, `N = ⌊240 * L_2 T⌋₊`:
`E_cont T [‖E_N(½ P_{x_big}) * E_N(½ Q_{sq,>100})‖²] ≤ C_hc * δ^{-1/4}`. -/
theorem large_lambda_hol_tilt_cont :
    ∃ C_hc : ℝ, 0 < C_hc ∧
      ∀ {T δ : ℝ}, Real.exp (Real.exp (Real.exp 200)) ≤ T →
        (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
        let N := ⌊240 * L_2 T⌋₊
        let Q_gt : ℝ → ℂ := fun t => ∑ p ∈ primeIoc 100 (Real.sqrt (x_big T)),
          c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        E_cont T (fun t =>
          ‖truncExp N ((1 / 2 : ℂ) * P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            truncExp N ((1 / 2 : ℂ) * Q_gt t)‖ ^ 2) ≤ C_hc * δ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C_mv, hCmv, hmv⟩ := cont_dirichletPolyAt_l2_bound
  refine ⟨(1 + C_mv) * Real.exp 1566, by positivity, fun {T δ} hT hδ_lb hδ_ub => ?_⟩
  intro N Q_gt
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, hlogx, _, hxe6, hx2, hxT⟩ := large_lambda_tower_L3 hT
  obtain ⟨hδ_pos, _, _, _, hZ1, _, _⟩ := large_lambda_Z_and_err_le hT hδ_lb hδ_ub ⟨le_rfl, by linarith⟩
  set P₁ := primeSet (x_big T)
  set P₂ := primeIoc 100 (Real.sqrt (x_big T))
  set B₁ : ℕ := ⌊x_big T⌋₊
  have hB1 : 1 ≤ B₁ := Nat.le_floor (by norm_cast; linarith)
  set X₁ : ℕ := B₁ ^ N
  set X : ℕ := X₁ * X₁
  have hX1 : 1 ≤ X := Nat.mul_pos (pow_pos hB1 N) (pow_pos hB1 N)
  have hP₂_sub : P₂ ⊆ P₁ := fun p hp => by
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hpsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hIoc).2) (Nat.floor_le (Real.sqrt_nonneg _))
    have hpx : (p : ℝ) ≤ x_big T := hpsq.trans (by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hpx⟩, hpr⟩
  have hP₁B : ∀ p ∈ P₁, p ≤ B₁ := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hP₂B : ∀ p ∈ P₂, p ^ 2 ≤ B₁ := fun p hp => by
    have hpsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
    have hp2 : ((p ^ 2 : ℕ) : ℝ) ≤ x_big T := by
      have := (Real.le_sqrt (Nat.cast_nonneg p) (by linarith)).mp hpsq
      simpa [Nat.cast_pow] using this
    exact Nat.le_floor hp2
  have hX1_sm : ∀ n, isSmoothOn P₁ n → n.primeFactorsList.length ≤ N → n ≤ X₁ := fun n hs hl =>
    smooth_len_le_pow hP₁B hB1 hs hl
  have hX2_sm : ∀ q, isSmoothOn P₂ q → q.primeFactorsList.length ≤ N → q ^ 2 ≤ X₁ := fun q hs hl => by
    have hq_ne : q ≠ 0 := by have := hs.1; omega
    have hq_le : q ^ 2 ≤ B₁ ^ N := by
      have hfac : ∀ p ∈ q.primeFactors, p ^ 2 ≤ B₁ := fun p hp => hP₂B p (hs.2 p hp)
      have hnat : q ^ 2 = ∏ p ∈ q.primeFactors, (p ^ 2) ^ (q.factorization p) := by
        have hf := Nat.prod_factorization_pow_eq_self hq_ne
        conv_lhs => rw [← hf, Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, ← pow_mul, mul_comm]
      calc q ^ 2 = ∏ p ∈ q.primeFactors, (p ^ 2) ^ (q.factorization p) := hnat
        _ ≤ ∏ p ∈ q.primeFactors, B₁ ^ (q.factorization p) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp => Nat.pow_le_pow_left (hfac p hp) _
        _ = B₁ ^ (∑ p ∈ q.primeFactors, q.factorization p) := Finset.prod_pow_eq_pow_sum _ _ _
        _ = B₁ ^ q.primeFactorsList.length := by rw [primeFactorsList_length_eq_sum_factorization]
        _ ≤ B₁ ^ N := Nat.pow_le_pow_right hB1 hl
    exact hq_le
  set a₁ := blockExpCoeff P₁ (1 / 2) N (c_prime (x_big T) δ)
  set a₂ := sqBlockExpCoeff P₂ (1 / 2) N (c_primeSq (x_big T) δ)
  set a := dirichletConv a₁ a₂
  have ha1_X : ∀ n, X₁ < n → a₁ n = 0 := fun n hgt => by
    unfold a₁ blockExpCoeff; rw [ite_eq_right_iff]; exact fun hc => absurd (hX1_sm n hc.1 hc.2) (not_le.mpr hgt)
  have ha2_X : ∀ n, X₁ < n → a₂ n = 0 := fun n hgt => by
    unfold a₂ sqBlockExpCoeff; rw [ite_eq_right_iff]
    rintro ⟨q, rfl, hq1, hq2⟩; exact absurd (hX2_sm q hq1 hq2) (not_le.mpr hgt)
  have hpoly : ∀ t : ℝ,
      ‖truncExp N ((1 / 2 : ℂ) * P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        truncExp N ((1 / 2 : ℂ) * Q_gt t)‖ ^ 2 =
      ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := fun t => by
    set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    rw [dirichletPolyAt_dirichletConv le_rfl ha1_X ha2_X s,
      dirichletPolyAt_blockExp_eq (primeSet_prime _) (1 / 2) N X₁ (c_prime (x_big T) δ) s hX1_sm,
      dirichletPolyAt_sqBlockExp_eq (primeIoc_prime _ _) (1 / 2) N X₁ (c_primeSq (x_big T) δ) s hX2_sm]
    simp only [P_x, Q_gt, s, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hX_le_T : (X : ℝ) ≤ T := by
    have hN_le : (N : ℝ) ≤ 240 * L_2 T := Nat.floor_le (by positivity)
    have hlogX : Real.log (X : ℝ) ≤ Real.log T := by
      have hB_le : (B₁ : ℝ) ≤ x_big T := Nat.floor_le (by linarith)
      have hX_le : (X : ℝ) ≤ (x_big T) ^ (2 * N) := by
        dsimp only [X, X₁]; push_cast
        rw [← pow_add, show N + N = 2 * N by ring]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le (2 * N)
      calc Real.log (X : ℝ) ≤ Real.log ((x_big T) ^ (2 * N)) := Real.log_le_log (by exact_mod_cast hX1) hX_le
        _ = (2 * (N : ℝ)) * Real.log (x_big T) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (480 * L_2 T) * (L_T T / (L_2 T) ^ 12) := by
            rw [hlogx]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (480 / (L_2 T) ^ 11) * Real.log T := by unfold L_T; field_simp [hL2_pos.ne']
        _ ≤ 1 * Real.log T := by
            refine mul_le_mul_of_nonneg_right ?_ hLT_pos.le
            rw [div_le_one (pow_pos hL2_pos 11)]
            have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
            have h2 : L_2 T ≤ (L_2 T) ^ 11 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 11)
            linarith only [hL2_huge, h2]
        _ = Real.log T := one_mul _
    rw [← Real.exp_log (by exact_mod_cast hX1 : (0 : ℝ) < (X : ℝ)), ← Real.exp_log hT_pos]
    exact Real.exp_le_exp.mpr hlogX
  have hc₁ : ∀ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ≤ 12 := fun p hp =>
    norm_c_prime_le_twelve (primeSet_prime _ p hp)
      (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith)))
      hδ_pos hZ1
  have hc₂ : ∀ p ∈ P₂, 100 < p ∧ ‖c_primeSq (x_big T) δ p‖ ≤ 6 := fun p hp => by
    have hIoc := (Finset.mem_filter.mp hp).1
    refine ⟨by have := (Finset.mem_Ioc.mp hIoc).1; rwa [Nat.floor_ofNat] at this,
      norm_c_primeSq_le_six (primeIoc_prime _ _ p hp)
        (le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hIoc).2) (Nat.floor_le (Real.sqrt_nonneg _))) hx2 hδ_pos hZ1⟩
  have hdiag := dirichletPolyDiag_prod_tilt_le (primeSet_prime _) hP₂_sub N X _ _ hc₁ hc₂
  have hvar := variance_x_big_le hT hδ_lb hδ_ub
  have hdiag_δ : dirichletPolyDiag X a ≤ Real.exp 1566 * δ ^ (-(1 / 4 : ℝ)) := by
    have hδ_eq : Real.exp ((1 / 4 : ℝ) * L_delta δ) = δ ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_def_of_pos hδ_pos]; congr 1
      simp only [L_delta, one_div, Real.log_inv]; ring
    calc dirichletPolyDiag X a
        ≤ Real.exp ((1 / 4 : ℝ) * (L_delta δ + 5850) + 103) := hdiag.trans (Real.exp_le_exp.mpr (by linarith))
      _ ≤ Real.exp (1566 + (1 / 4 : ℝ) * L_delta δ) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1566 * δ ^ (-(1 / 4 : ℝ)) := by rw [Real.exp_add, hδ_eq]
  unfold E_cont; simp_rw [hpoly]
  have h1 := hmv X a T hX1 hT_pos
  have hfac1 : (1 / T) * (T + C_mv * (X : ℝ)) = 1 + C_mv * ((X : ℝ) / T) := by field_simp [hT_pos.ne']
  have hfac : 1 + C_mv * ((X : ℝ) / T) ≤ 1 + C_mv := by
    have : (X : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr hX_le_T
    nlinarith [hCmv]
  calc (1 / T) * ∫ t in Set.Icc T (2 * T), ‖dirichletPolyAt X a (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2
      ≤ (1 / T) * ((T + C_mv * (X : ℝ)) * dirichletPolyDiag X a) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + C_mv * ((X : ℝ) / T)) * dirichletPolyDiag X a := by rw [← mul_assoc, hfac1]
    _ ≤ (1 + C_mv) * dirichletPolyDiag X a := mul_le_mul_of_nonneg_right hfac (dirichletPolyDiag_nonneg X a)
    _ ≤ (1 + C_mv) * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hdiag_δ (by positivity)
    _ = (1 + C_mv) * Real.exp 1566 * δ ^ (-(1 / 4 : ℝ)) := by ring

/-- **Discrete RH BFM Bound for `E_N(½ P_{x_big}) · E_N(½ Q_{sq,>100})`:**
Under `RiemannHypothesis`, `∃ C_hd T_hd`, uniformly for `T ≥ T_hd`, `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`,
`N = ⌊240 * L_2 T⌋₊`:
`E_disc T [‖E_N(½ P_{x_big}) * E_N(½ Q_{sq,>100})‖²] ≤ C_hd * δ^{-1/4}`. -/
theorem large_lambda_hol_tilt_disc :
    ∃ C_hd T_hd : ℝ, 0 < C_hd ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_hd ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_hd ≤ T →
        (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
        let N := ⌊240 * L_2 T⌋₊
        let Q_gt : ℝ → ℂ := fun t => ∑ p ∈ primeIoc 100 (Real.sqrt (x_big T)),
          c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        E_disc T (fun t =>
          ‖truncExp N ((1 / 2 : ℂ) * P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            truncExp N ((1 / 2 : ℂ) * Q_gt t)‖ ^ 2) ≤ C_hd * δ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_bfm, hCbfm, hbfm⟩ := bfm_shifted_moment_Ncount
  obtain ⟨T_N, hTN100, hTN⟩ := Ncount_lower_bound_of_RvM
  set T_hd : ℝ := max T_N (Real.exp (Real.exp (Real.exp 200)))
  refine ⟨(1 + 20 * (10 / Real.pi + C_bfm)) * Real.exp 1566, T_hd, by positivity, le_max_right _ _,
    fun hRH {T δ} hT hδ_lb hδ_ub => ?_⟩
  intro N Q_gt
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := (le_max_right _ _).trans hT
  have hTN_T : T_N ≤ T := (le_max_left _ _).trans hT
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, hlogx, _, hxe6, hx2, hxT⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hδ_pos, _, _, _, hZ1, _, _⟩ := large_lambda_Z_and_err_le hT200 hδ_lb hδ_ub ⟨le_rfl, by linarith⟩
  have hT100 : 100 ≤ T := hTN100.trans hTN_T
  set P₁ := primeSet (x_big T)
  set P₂ := primeIoc 100 (Real.sqrt (x_big T))
  set B₁ : ℕ := ⌊x_big T⌋₊
  have hB1 : 1 ≤ B₁ := Nat.le_floor (by norm_cast; linarith)
  have hB1_2 : 2 ≤ B₁ := Nat.le_floor hx2
  set X₁ : ℕ := B₁ ^ N
  set X : ℕ := X₁ * X₁
  have hX1 : 1 ≤ X := Nat.mul_pos (pow_pos hB1 N) (pow_pos hB1 N)
  have hN_pos : 1 ≤ N := Nat.le_floor (by norm_cast; linarith only [hL2_huge])
  have hX2 : 2 ≤ X := by
    have h1 : 2 ≤ X₁ := hB1_2.trans (Nat.le_self_pow (by omega) B₁)
    exact h1.trans (Nat.le_mul_of_pos_right X₁ (by omega))
  have hP₂_sub : P₂ ⊆ P₁ := fun p hp => by
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hpsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hIoc).2) (Nat.floor_le (Real.sqrt_nonneg _))
    have hpx : (p : ℝ) ≤ x_big T := hpsq.trans (by rw [Real.sqrt_le_left (by linarith)]; nlinarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hpx⟩, hpr⟩
  have hP₁B : ∀ p ∈ P₁, p ≤ B₁ := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hP₂B : ∀ p ∈ P₂, p ^ 2 ≤ B₁ := fun p hp => by
    have hpsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
      le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
    have hp2 : ((p ^ 2 : ℕ) : ℝ) ≤ x_big T := by
      have := (Real.le_sqrt (Nat.cast_nonneg p) (by linarith)).mp hpsq
      simpa [Nat.cast_pow] using this
    exact Nat.le_floor hp2
  have hX1_sm : ∀ n, isSmoothOn P₁ n → n.primeFactorsList.length ≤ N → n ≤ X₁ := fun n hs hl =>
    smooth_len_le_pow hP₁B hB1 hs hl
  have hX2_sm : ∀ q, isSmoothOn P₂ q → q.primeFactorsList.length ≤ N → q ^ 2 ≤ X₁ := fun q hs hl => by
    have hq_ne : q ≠ 0 := by have := hs.1; omega
    have hfac : ∀ p ∈ q.primeFactors, p ^ 2 ≤ B₁ := fun p hp => hP₂B p (hs.2 p hp)
    have hnat : q ^ 2 = ∏ p ∈ q.primeFactors, (p ^ 2) ^ (q.factorization p) := by
      have hf := Nat.prod_factorization_pow_eq_self hq_ne
      conv_lhs => rw [← hf, Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, ← pow_mul, mul_comm]
    calc q ^ 2 = ∏ p ∈ q.primeFactors, (p ^ 2) ^ (q.factorization p) := hnat
      _ ≤ ∏ p ∈ q.primeFactors, B₁ ^ (q.factorization p) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun p hp => Nat.pow_le_pow_left (hfac p hp) _
      _ = B₁ ^ (∑ p ∈ q.primeFactors, q.factorization p) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = B₁ ^ q.primeFactorsList.length := by rw [primeFactorsList_length_eq_sum_factorization]
      _ ≤ B₁ ^ N := Nat.pow_le_pow_right hB1 hl
  set a₁ := blockExpCoeff P₁ (1 / 2) N (c_prime (x_big T) δ)
  set a₂ := sqBlockExpCoeff P₂ (1 / 2) N (c_primeSq (x_big T) δ)
  set a := dirichletConv a₁ a₂
  have ha1_X : ∀ n, X₁ < n → a₁ n = 0 := fun n hgt => by
    unfold a₁ blockExpCoeff; rw [ite_eq_right_iff]; exact fun hc => absurd (hX1_sm n hc.1 hc.2) (not_le.mpr hgt)
  have ha2_X : ∀ n, X₁ < n → a₂ n = 0 := fun n hgt => by
    unfold a₂ sqBlockExpCoeff; rw [ite_eq_right_iff]
    rintro ⟨q, rfl, hq1, hq2⟩; exact absurd (hX2_sm q hq1 hq2) (not_le.mpr hgt)
  have hc₁ : ∀ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ≤ 12 := fun p hp =>
    norm_c_prime_le_twelve (primeSet_prime _ p hp)
      (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith)))
      hδ_pos hZ1
  have hc₂ : ∀ p ∈ P₂, 100 < p ∧ ‖c_primeSq (x_big T) δ p‖ ≤ 6 := fun p hp => by
    have hIoc := (Finset.mem_filter.mp hp).1
    refine ⟨by have := (Finset.mem_Ioc.mp hIoc).1; rwa [Nat.floor_ofNat] at this,
      norm_c_primeSq_le_six (primeIoc_prime _ _ p hp)
        (le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hIoc).2) (Nat.floor_le (Real.sqrt_nonneg _))) hx2 hδ_pos hZ1⟩
  have hdiag := dirichletPolyDiag_prod_tilt_le (primeSet_prime _) hP₂_sub N X _ _ hc₁ hc₂
  have hshift := dirichletPolyShift_prod_tilt_le (primeSet_prime _) hP₂_sub hx2
    (fun p hp => le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by linarith)))
    N X _ _ hc₁ hc₂
  have hvar := variance_x_big_le hT200 hδ_lb hδ_ub
  have hδ_eq : Real.exp ((1 / 4 : ℝ) * L_delta δ) = δ ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_def_of_pos hδ_pos]; congr 1
    simp only [L_delta, one_div, Real.log_inv]; ring
  have hexp_δ : Real.exp ((1 / 4 : ℝ) * (∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) + 103) ≤
      Real.exp 1566 * δ ^ (-(1 / 4 : ℝ)) := by
    calc _ ≤ Real.exp ((1 / 4 : ℝ) * (L_delta δ + 5850) + 103) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (1566 + (1 / 4 : ℝ) * L_delta δ) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1566 * δ ^ (-(1 / 4 : ℝ)) := by rw [Real.exp_add, hδ_eq]
  have hdiag_δ : dirichletPolyDiag X a ≤ Real.exp 1566 * δ ^ (-(1 / 4 : ℝ)) := hdiag.trans hexp_δ
  have hshift_coeff : 6 * Real.log (x_big T) + 30036 + 500 * Real.exp 12 ≤ 10 * L_T T := by
    have hlogx_le : Real.log (x_big T) ≤ L_T T := by
      rw [hlogx]; exact div_le_self hLT_pos.le (one_le_pow₀ (by linarith only [hL2_huge]))
    have he12 : 500 * Real.exp 12 ≤ (10 ^ 10 : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h12 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 12
      rw [← Real.exp_nat_mul] at h12; norm_num at h12; linarith
    have hLT_big : (10 ^ 26 : ℝ) ≤ L_T T := by
      have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
      have h2 : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 31)
      linarith only [hL2_huge, h2, hL2_31]
    linarith
  have hshift_δ : |dirichletPolyShift X a| ≤ 10 * L_T T * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) := by
    calc |dirichletPolyShift X a|
        ≤ (6 * Real.log (x_big T) + 30036 + 500 * Real.exp 12) *
            Real.exp ((1 / 4 : ℝ) * (∑ p ∈ P₁, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) + 103) := hshift
      _ ≤ (10 * L_T T) * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul hshift_coeff hexp_δ (Real.exp_pos _).le (by positivity)
  have hX_len : (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 ≤ T * L_T T := by
    have hN_le : (N : ℝ) ≤ 240 * L_2 T := Nat.floor_le (by positivity)
    have hB_le : (B₁ : ℝ) ≤ x_big T := Nat.floor_le (by linarith)
    have hX_le_pow : (X : ℝ) ≤ (x_big T) ^ (2 * N) := by
      dsimp only [X, X₁]; push_cast
      rw [← pow_add, show N + N = 2 * N by ring]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le (2 * N)
    have hlogX_half : Real.log (X : ℝ) ≤ (1 / 2 : ℝ) * L_T T := by
      calc Real.log (X : ℝ) ≤ Real.log ((x_big T) ^ (2 * N)) := Real.log_le_log (by exact_mod_cast hX1) hX_le_pow
        _ = (2 * (N : ℝ)) * Real.log (x_big T) := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (480 * L_2 T) * (L_T T / (L_2 T) ^ 12) := by
            rw [hlogx]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (480 / (L_2 T) ^ 11) * L_T T := by field_simp [hL2_pos.ne']
        _ ≤ (1 / 2 : ℝ) * L_T T := by
            refine mul_le_mul_of_nonneg_right ?_ hLT_pos.le
            rw [div_le_iff₀ (pow_pos hL2_pos 11)]
            have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
            have h2 : L_2 T ≤ (L_2 T) ^ 11 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 11)
            linarith only [hL2_huge, h2]
    have hX_le_div : (X : ℝ) ≤ T / (4 * L_T T) := by
      rw [le_div_iff₀ (by positivity)]
      have hlog4L : Real.log (4 * L_T T) ≤ (1 / 2 : ℝ) * L_T T := by
        have h1 : Real.log (4 * L_T T) = Real.log 4 + L_2 T := by
          rw [Real.log_mul (by norm_num) hLT_pos.ne']; rfl
        have hlog4 : Real.log 4 ≤ 2 := by
          have : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
          linarith [Real.log_two_lt_d9]
        have h2L2 : 2 * L_2 T + 4 ≤ L_T T := by
          have h1' : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
          have h2' : (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ h1' (by norm_num : 2 ≤ 31)
          nlinarith only [hL2_huge, h2', hL2_31]
        linarith
      have hsum_log : Real.log ((X : ℝ) * (4 * L_T T)) ≤ Real.log T := by
        rw [Real.log_mul (by exact_mod_cast hX1 : (0 : ℝ) < (X : ℝ)).ne' (by positivity)]
        unfold L_T at hlogX_half hlog4L ⊢; linarith only [hlogX_half, hlog4L]
      have h2 := Real.exp_le_exp.mpr hsum_log
      rwa [Real.exp_log (mul_pos (by exact_mod_cast hX1 : (0 : ℝ) < (X : ℝ)) (by positivity)),
        Real.exp_log hT_pos] at h2
    have hlogXT : Real.log ((X : ℝ) * T) ≤ 2 * L_T T := by
      rw [Real.log_mul (by exact_mod_cast hX1 : (0 : ℝ) < (X : ℝ)).ne' hT_pos.ne']
      unfold L_T at *; linarith
    have hlogXT_nn : 0 ≤ Real.log ((X : ℝ) * T) :=
      Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX1, hT100])
    have hsq : (Real.log ((X : ℝ) * T)) ^ 2 ≤ 4 * (L_T T) ^ 2 := by
      have := pow_le_pow_left₀ hlogXT_nn hlogXT 2; linarith
    calc (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2
        ≤ (T / (4 * L_T T)) * (4 * (L_T T) ^ 2) := mul_le_mul hX_le_div hsq (sq_nonneg _) (by positivity)
      _ = T * L_T T := by field_simp [hLT_pos.ne']
  have hbfm_hi := (abs_le.mp (hbfm hRH X T a hX2 (by linarith))).2
  have hsum_eq : ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) *
          ‖truncExp N ((1 / 2 : ℂ) * P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)) *
            truncExp N ((1 / 2 : ℂ) * Q_gt ρ.im)‖ ^ 2 =
      ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hnt : Zeta23.IsNontrivialZero ρ := ((Zeta23.zerosIn_finite T (2 * T)).mem_toFinset.mp hρ).1
    have hre : ρ.re = 1 / 2 := riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hnt
    have hρ_eq : ρ = (((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) := by apply Complex.ext <;> simp [hre]
    congr 1
    rw [dirichletPolyAt_dirichletConv le_rfl ha1_X ha2_X ρ,
      dirichletPolyAt_blockExp_eq (primeSet_prime _) (1 / 2) N X₁ (c_prime (x_big T) δ) ρ hX1_sm,
      dirichletPolyAt_sqBlockExp_eq (primeIoc_prime _ _) (1 / 2) N X₁ (c_primeSq (x_big T) δ) ρ hX2_sm]
    conv_rhs => rw [hρ_eq]
    simp only [P_x, Q_gt, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hN_lb : T * L_T T / 20 ≤ (Zeta23.Ncount T (2 * T) : ℝ) := hTN hTN_T
  have hN_pos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) := lt_of_lt_of_le (by positivity) hN_lb
  have hshift_term : -(T / Real.pi) * dirichletPolyShift X a ≤
      (10 / Real.pi) * (T * L_T T) * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) := by
    have h1 : -(T / Real.pi) * dirichletPolyShift X a ≤ (T / Real.pi) * |dirichletPolyShift X a| := by
      have hneg : -dirichletPolyShift X a ≤ |dirichletPolyShift X a| := neg_le_abs _
      have hm := mul_le_mul_of_nonneg_left hneg (div_nonneg hT_pos.le Real.pi_pos.le)
      linarith only [hm]
    have h2 : (T / Real.pi) * |dirichletPolyShift X a| ≤
        (T / Real.pi) * (10 * L_T T * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hshift_δ (by positivity)
    have h3 : (T / Real.pi) * (10 * L_T T * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ)))) =
        (10 / Real.pi) * (T * L_T T) * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) := by ring
    linarith only [h1, h2, h3]
  have herr_term : C_bfm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a ≤
      C_bfm * (T * L_T T) * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) := by
    calc C_bfm * (X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2 * dirichletPolyDiag X a
        = C_bfm * ((X : ℝ) * (Real.log ((X : ℝ) * T)) ^ 2) * dirichletPolyDiag X a := by ring
      _ ≤ C_bfm * (T * L_T T) * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX_len hCbfm.le) hdiag_δ
            (dirichletPolyDiag_nonneg X a) (by positivity)
  have hmain_term : (Zeta23.Ncount T (2 * T) : ℝ) * dirichletPolyDiag X a ≤
      (Zeta23.Ncount T (2 * T) : ℝ) * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) :=
    mul_le_mul_of_nonneg_left hdiag_δ hN_pos.le
  unfold E_disc
  rw [hsum_eq, div_le_iff₀ hN_pos]
  have htot : ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2 ≤
      ((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) *
        (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) := by
    have hsum3 : (Zeta23.Ncount T (2 * T) : ℝ) * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) +
        (10 / Real.pi) * (T * L_T T) * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) +
        C_bfm * (T * L_T T) * (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) =
        ((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) *
          (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) := by ring
    linarith only [hbfm_hi, hmain_term, hshift_term, herr_term, hsum3]
  have hcoef : (Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T) ≤
      (1 + 20 * (10 / Real.pi + C_bfm)) * (Zeta23.Ncount T (2 * T) : ℝ) := by
    have hTL : T * L_T T ≤ 20 * (Zeta23.Ncount T (2 * T) : ℝ) := by linarith only [hN_lb]
    have hpos_c : 0 ≤ 10 / Real.pi + C_bfm := by positivity
    have hm := mul_le_mul_of_nonneg_left hTL hpos_c
    linarith only [hm]
  calc ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖dirichletPolyAt X a ρ‖ ^ 2
      ≤ ((Zeta23.Ncount T (2 * T) : ℝ) + (10 / Real.pi + C_bfm) * (T * L_T T)) *
          (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) := htot
    _ ≤ ((1 + 20 * (10 / Real.pi + C_bfm)) * (Zeta23.Ncount T (2 * T) : ℝ)) *
          (Real.exp 1566 * δ ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = (1 + 20 * (10 / Real.pi + C_bfm)) * Real.exp 1566 * δ ^ (-(1 / 4 : ℝ)) *
          (Zeta23.Ncount T (2 * T) : ℝ) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: existence of continuous holomorphic product tilt constant `C_H > 0`. -/
example : ∃ C_H : ℝ, 0 < C_H := by
  obtain ⟨C_H, hC, _⟩ := large_lambda_hol_tilt_cont
  exact ⟨C_H, hC⟩

end MicroWindow.LargeLambda
