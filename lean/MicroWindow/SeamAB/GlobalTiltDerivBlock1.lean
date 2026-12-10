/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.GlobalTiltAssembly
import MicroWindow.Localization.GridCoverHoeffding
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Block-1 Derivative-Envelope Grid Sum

100% pure-Mathlib Block-1 derivative grid sum (`this-series`):
- `block1_local_grid_sum_deriv_le`: Block-1 tilted grid sum for `blockDerivEnv`, giving
  `O(Δ₁^{12} * e^{2 H_max} * σ₁⁻¹) * Z` via `sum_grid_widened_indicator_le_two` + 4 unit intervals.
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

private lemma norm_fourier_one_two (k : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier k x‖ = 1 := by
  have h1 : ((‖fourier k x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← fourier_neg, ← fourier_add]; simp
  have h2 : ‖fourier k x‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (fourier k x)]

/-! ## 1. Block-1 Local Tilted Grid Sum for `blockDerivEnv` -/

private lemma block1_deriv_single_term_le {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w v_F w_F : ℕ → ℂ) {Δ X lam μ_s u_n R_u a_tail E_deriv : ℝ}
    (hΔ : 10 ≤ Δ) (ha : 0 ≤ a_tail) (hRu : |u_n| ≤ R_u)
    (hsmall : ∀ p ∈ S, |μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ 1 / 2)
    (herr : let d := (bfhBumpPoly Δ X).natDegree
      Real.exp (|lam| * R_u) *
        (100 * (d : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2) *
            Real.exp (4 * |lam| * |μ_s| * ∑ p ∈ S, (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖)) +
          32 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 +
            μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
            (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (X - 1) +
            (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) +
            4 * |lam| * |μ_s| * ∑ p ∈ S, (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖))) ≤ E_deriv) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let F_hat := steinhausPrimeBlockSum M S hS v_F w_F
    let Z := ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ ω + μ_s * F_hat ω) ∂(steinhausMeasure M)
    Real.exp (lam * u_n) *
        (∫ ω, Real.exp (μ_s * F_hat ω) * blockDerivEnv Δ X (Ŷ ω - u_n) ∂(steinhausMeasure M)) ≤
      800 * Δ ^ 12 * Real.exp (2 * |lam| * Δ⁻¹) *
        (∫ ω, (if Ŷ ω - u_n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ∂(steinhausMeasure M)) +
      E_deriv * Z := by
  intro Ŷ F_hat Z
  set d := (bfhBumpPoly Δ X).natDegree
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  have hF_cont : Continuous F_hat := continuous_steinhausPrimeBlockSum S hS v_F w_F
  have hZ_nn : 0 ≤ Z := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  set C_cross := ∑ p ∈ S, (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖)
  have hjensen : ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M) ≤
      Real.exp (4 * |lam| * |μ_s| * C_cross) * Z :=
    steinhaus_tilted_jensen_ratio S hS v w v_F w_F lam μ_s hsmall
  have h1_le_EF : (1 : ℝ) ≤ ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M) := by
    have h0 := steinhaus_tilted_jensen_ratio S hS v_F w_F (fun _ => 0) (fun _ => 0) μ_s 0 (fun _ _ => by simp)
    simp only [zero_mul, add_zero, Real.exp_zero, MeasureTheory.integral_const, probReal_univ,
      one_smul, abs_zero, mul_zero, one_mul] at h0
    exact h0
  have hZ_ge : (1 : ℝ) ≤ Real.exp (4 * |lam| * |μ_s| * C_cross) * Z := h1_le_EF.trans hjensen
  have h3Δ4_le : 3 * Δ ^ (-4 : ℤ) ≤ Δ⁻¹ := by
    rw [zpow_neg, zpow_ofNat, mul_inv_le_iff₀ (by positivity)]
    have h1000 : (3 : ℝ) ≤ Δ ^ 3 := by
      have : (10 : ℝ) ^ 3 ≤ Δ ^ 3 := pow_le_pow_left₀ (by norm_num) hΔ 3
      linarith [show (10 : ℝ) ^ 3 = 1000 by norm_num]
    have h4 : Δ⁻¹ * Δ ^ 4 = Δ ^ 3 := by field_simp [(by linarith : Δ ≠ 0)]
    linarith
  have hE_cont : Continuous (fun ω => Real.exp (μ_s * F_hat ω)) :=
    Real.continuous_exp.comp ((continuous_const (y := μ_s)).mul hF_cont)
  have hm1 : MeasurableSet {ω : SteinhausSpace M | Ŷ ω - u_n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))} :=
    measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
  have hI1 : Integrable (fun ω => if Ŷ ω - u_n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
      then Real.exp (μ_s * F_hat ω) else 0) (steinhausMeasure M) :=
    ((hE_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hm1).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hsp := steinhaus_derivEnv_expect_split S hS v w v_F w_F μ_s Δ X u_n
  have htail := steinhaus_primeBlock_tilted_exp_tail_bound S hS v w v_F w_F μ_s u_n (X - 1)
    (lam0 := 4 * Real.pi * Δ ^ 8) ha
  have heu : Real.exp (lam * u_n) ≤ Real.exp (|lam| * R_u) := Real.exp_le_exp.mpr (by
    calc lam * u_n ≤ |lam * u_n| := le_abs_self _
      _ = |lam| * |u_n| := abs_mul _ _
      _ ≤ |lam| * R_u := mul_le_mul_of_nonneg_left hRu (abs_nonneg _))
  have hmain_n : Real.exp (lam * u_n) *
      (∫ ω, (if Ŷ ω - u_n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
        then Real.exp (μ_s * F_hat ω) else 0) ∂(steinhausMeasure M)) ≤
      Real.exp (2 * |lam| * Δ⁻¹) *
      (∫ ω, (if Ŷ ω - u_n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
        then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ∂(steinhausMeasure M)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    have hi1 : Integrable (fun ω => Real.exp (lam * u_n) *
        (if Ŷ ω - u_n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then Real.exp (μ_s * F_hat ω) else 0))
        (steinhausMeasure M) := hI1.const_mul (Real.exp (lam * u_n))
    have hi2 : Integrable (fun ω => Real.exp (2 * |lam| * Δ⁻¹) *
        (if Ŷ ω - u_n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0))
        (steinhausMeasure M) :=
      ((((Real.continuous_exp.comp (((continuous_const (y := lam)).mul hŶ_cont).add
        ((continuous_const (y := μ_s)).mul hF_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hm1).const_mul (Real.exp (2 * |lam| * Δ⁻¹))).congr
        (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
    refine MeasureTheory.integral_mono hi1 hi2 fun ω => ?_
    split_ifs with hmem
    · rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hdiff : |u_n - Ŷ ω| ≤ 2 * Δ⁻¹ := abs_le.mpr
        ⟨by linarith [hmem.2, h3Δ4_le], by linarith [hmem.1, h3Δ4_le, inv_pos.mpr (show 0 < Δ by linarith)]⟩
      have hlam_d : lam * (u_n - Ŷ ω) ≤ 2 * |lam| * Δ⁻¹ := by
        calc lam * (u_n - Ŷ ω) ≤ |lam * (u_n - Ŷ ω)| := le_abs_self _
          _ = |lam| * |u_n - Ŷ ω| := abs_mul _ _
          _ ≤ |lam| * (2 * Δ⁻¹) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          _ = 2 * |lam| * Δ⁻¹ := by ring
      linarith
    · simp
  have htail_Z : 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
      (∫ ω, (if X - 1 < |Ŷ ω - u_n|
        then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u_n|) else 0)
        ∂(steinhausMeasure M)) ≤
      32 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 +
        μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
        (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (X - 1) +
        (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) +
        4 * |lam| * |μ_s| * C_cross) * Z := by
    have h1 := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8))
    have h2 : Real.exp (μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
          (4 * Real.pi * Δ ^ 8 + a_tail) * |u_n| - a_tail * (X - 1) +
          (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2)) ≤
        Real.exp (μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
          (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (X - 1) +
          (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 ≤ 4 * Real.pi * Δ ^ 8 + a_tail := by positivity
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 32 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8))
    have h4 := mul_le_mul_of_nonneg_left hZ_ge (by positivity : 0 ≤ 32 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
      Real.exp (μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
        (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (X - 1) +
        (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2)))
    rw [mul_one] at h4
    refine (((h1.trans_eq (by ring)).trans h3).trans h4).trans_eq ?_
    rw [← mul_assoc, mul_assoc (32 * Real.pi * Δ ^ 40), ← Real.exp_add,
      mul_assoc (32 * Real.pi * Δ ^ 40), ← Real.exp_add]
    congr 2; ring_nf
  set E_raw : ℝ := 100 * (d : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2) * Real.exp (4 * |lam| * |μ_s| * C_cross) +
    32 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 +
      μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
      (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (X - 1) +
      (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) +
      4 * |lam| * |μ_s| * C_cross)
  have herr_n : Real.exp (lam * u_n) *
      (100 * (d : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2) * (∫ ω, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M)) +
        16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
          (∫ ω, (if X - 1 < |Ŷ ω - u_n|
            then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u_n|) else 0)
            ∂(steinhausMeasure M))) ≤ E_deriv * Z := by
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hjensen
      (by positivity : 0 ≤ 100 * (d : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2))) htail_Z
    have hcomb2 : 100 * (d : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2) * (∫ ω, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M)) +
        16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
          (∫ ω, (if X - 1 < |Ŷ ω - u_n|
            then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u_n|) else 0)
            ∂(steinhausMeasure M)) ≤ E_raw * Z := by dsimp only [E_raw]; linarith
    calc _ ≤ Real.exp (|lam| * R_u) * (E_raw * Z) := mul_le_mul heu hcomb2
          (add_nonneg (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le))
            (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun ω => by split_ifs <;> positivity)))
          (Real.exp_pos _).le
      _ = (Real.exp (|lam| * R_u) * E_raw) * Z := by ring
      _ ≤ E_deriv * Z := mul_le_mul_of_nonneg_right herr hZ_nn
  rw [hsp]
  have hmul_m := mul_le_mul_of_nonneg_left hmain_n (by positivity : 0 ≤ 800 * Δ ^ 12)
  linarith

/-- **Block-1 Local Tilted Grid Sum for Derivative Envelope (`blockDerivEnv`):**
Sums `e^{λ u_n} * E_r[e^{μ_s F_hat} blockDerivEnv Δ X (Ŷ - u_n)]` over `n ∈ I₀`
with `u_n ∈ [a_win - 2, a_win]`, producing `O(Δ¹² * σ₁⁻¹) * Z`! -/
theorem block1_local_grid_sum_deriv_le {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w v_F w_F : ℕ → ℂ) {Δ X τ lam μ_s B_max H_max σ₁ a_win R_u a_tail E_deriv : ℝ}
    (hΔ : 10 ≤ Δ) (hBmax : 0 < B_max) (hσ₁ : 0 < σ₁) (ha : 0 ≤ a_tail)
    (hf_bdd : ∀ p ∈ S, ‖v p‖ + ‖w p‖ ≤ B_max)
    (hh_bdd : ∀ p ∈ S, |lam| * (‖v p‖ + ‖w p‖) + |μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ H_max)
    (hvar : σ₁ ^ 2 ≤ blockVar S v w)
    (I₀ : Finset ℤ) (hI₀_win : ∀ n ∈ I₀, gridPoint Δ τ n ∈ Set.Icc (a_win - 2) a_win)
    (hI₀_bdd : ∀ n ∈ I₀, |gridPoint Δ τ n| ≤ R_u)
    (hsmall : ∀ p ∈ S, |μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ 1 / 2)
    (herr : let d := (bfhBumpPoly Δ X).natDegree
      Real.exp (|lam| * R_u) *
        (100 * (d : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2) *
            Real.exp (4 * |lam| * |μ_s| * ∑ p ∈ S, (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖)) +
          32 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 +
            μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
            (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (X - 1) +
            (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) +
            4 * |lam| * |μ_s| * ∑ p ∈ S, (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖))) ≤ E_deriv) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let F_hat := steinhausPrimeBlockSum M S hS v_F w_F
    let Z := ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ ω + μ_s * F_hat ω) ∂(steinhausMeasure M)
    ∑ n ∈ I₀, Real.exp (lam * gridPoint Δ τ n) *
        (∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) *
          blockDerivEnv Δ X (Ŷ ω - gridPoint Δ τ n) ∂(steinhausMeasure M)) ≤
      (6400 * Δ ^ 12 * Real.exp (2 * |lam| * Δ⁻¹) *
          ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi * Real.exp (2 * H_max) * σ₁⁻¹) +
        (I₀.card : ℝ) * E_deriv) * Z := by
  intro Ŷ F_hat Z
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  have hF_cont : Continuous F_hat := continuous_steinhausPrimeBlockSum S hS v_F w_F
  have h3Δ4_le : 3 * Δ ^ (-4 : ℤ) ≤ Δ⁻¹ := by
    rw [zpow_neg, zpow_ofNat, mul_inv_le_iff₀ (by positivity)]
    have h1000 : (3 : ℝ) ≤ Δ ^ 3 := by
      have : (10 : ℝ) ^ 3 ≤ Δ ^ 3 := pow_le_pow_left₀ (by norm_num) hΔ 3
      linarith [show (10 : ℝ) ^ 3 = 1000 by norm_num]
    have h4 : Δ⁻¹ * Δ ^ 4 = Δ ^ 3 := by field_simp [(by linarith : Δ ≠ 0)]
    linarith
  have hΔinv_le : Δ⁻¹ ≤ 1 / 10 := by rw [one_div]; exact inv_anti₀ (by norm_num) hΔ
  have hterm : ∀ n ∈ I₀,
      Real.exp (lam * gridPoint Δ τ n) *
        (∫ ω, Real.exp (μ_s * F_hat ω) * blockDerivEnv Δ X (Ŷ ω - gridPoint Δ τ n) ∂(steinhausMeasure M)) ≤
      800 * Δ ^ 12 * Real.exp (2 * |lam| * Δ⁻¹) *
        (∫ ω, (if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ∂(steinhausMeasure M)) +
      E_deriv * Z := fun n hn =>
    block1_deriv_single_term_le S hS v w v_F w_F hΔ ha (hI₀_bdd n hn) hsmall herr
  have hsum1 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum1
  have hind_sum : ∑ n ∈ I₀, ∫ ω : SteinhausSpace M,
        (if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ∂(steinhausMeasure M) ≤
      8 * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi * Real.exp (2 * H_max) * σ₁⁻¹) * Z := by
    have hint_n : ∀ n ∈ I₀, Integrable (fun ω : SteinhausSpace M =>
        if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) (steinhausMeasure M) := fun n _ => by
      have hm : MeasurableSet {ω : SteinhausSpace M |
          Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))} :=
        measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
      exact (((Real.continuous_exp.comp (((continuous_const (y := lam)).mul hŶ_cont).add
        ((continuous_const (y := μ_s)).mul hF_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hm).congr
        (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
    let gm : ℕ → SteinhausSpace M → ℝ := fun m ω =>
      if Ŷ ω ∈ Set.Icc (a_win - 3 + (m : ℝ)) (a_win - 3 + (m : ℝ) + 1)
        then 2 * Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0
    have hgm_int : ∀ m ∈ Finset.range 4, Integrable (gm m) (steinhausMeasure M) := fun m _ => by
      have hm : MeasurableSet {ω : SteinhausSpace M |
          Ŷ ω ∈ Set.Icc (a_win - 3 + (m : ℝ)) (a_win - 3 + (m : ℝ) + 1)} :=
        measurableSet_Icc.preimage hŶ_cont.measurable
      exact ((((continuous_const (y := (2 : ℝ))).mul (Real.continuous_exp.comp
        (((continuous_const (y := lam)).mul hŶ_cont).add ((continuous_const (y := μ_s)).mul hF_cont)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hm).congr
        (Filter.Eventually.of_forall fun ω => by simp [gm, Set.indicator])
    obtain ⟨hI0_int, hI0_eq⟩ := integral_finset_sum_steinhaus M I₀ _ hint_n
    obtain ⟨hgm_sum_int, hgm_sum_eq⟩ := integral_finset_sum_steinhaus M (Finset.range 4) gm hgm_int
    rw [← hI0_eq]
    have hpt_cov : ∀ ω : SteinhausSpace M,
        (∑ n ∈ I₀, if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ≤ ∑ m ∈ Finset.range 4, gm m ω := fun ω => by
      by_cases hex : ∃ n ∈ I₀, Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
      · obtain ⟨n₀, hn₀, hmem₀⟩ := hex
        have hwin := hI₀_win n₀ hn₀
        have hY_in : Ŷ ω ∈ Set.Icc (a_win - 3) (a_win + 1) :=
          ⟨by linarith [hwin.1, hmem₀.1, h3Δ4_le, hΔinv_le], by linarith [hwin.2, hmem₀.2, h3Δ4_le, hΔinv_le]⟩
        set m₀ : ℕ := min 3 ⌊Ŷ ω - (a_win - 3)⌋₊
        have hm₀_mem : m₀ ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
        have hY_m0 : Ŷ ω ∈ Set.Icc (a_win - 3 + (m₀ : ℝ)) (a_win - 3 + (m₀ : ℝ) + 1) := by
          have hnn : 0 ≤ Ŷ ω - (a_win - 3) := by linarith [hY_in.1]
          by_cases hfl : ⌊Ŷ ω - (a_win - 3)⌋₊ ≤ 3
          · have hm0_eq : m₀ = ⌊Ŷ ω - (a_win - 3)⌋₊ := min_eq_right hfl
            rw [hm0_eq]; exact ⟨by linarith [Nat.floor_le hnn], by linarith [Nat.lt_floor_add_one (Ŷ ω - (a_win - 3))]⟩
          · have hm0_eq : m₀ = 3 := min_eq_left (by omega)
            have hge : ((4 : ℕ) : ℝ) ≤ Ŷ ω - (a_win - 3) :=
              le_trans (by exact_mod_cast (by omega : 4 ≤ ⌊Ŷ ω - (a_win - 3)⌋₊)) (Nat.floor_le hnn)
            rw [hm0_eq]; push_cast at hge ⊢; exact ⟨by linarith [hY_in.2], by linarith [hY_in.2]⟩
        have hlhs_le : (∑ n ∈ I₀, if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
              then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ≤ 2 * Real.exp (lam * Ŷ ω + μ_s * F_hat ω) := by
          have hpull : (∑ n ∈ I₀, if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
                then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) =
              (∑ n ∈ I₀, if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) *
                Real.exp (lam * Ŷ ω + μ_s * F_hat ω) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          rw [hpull]
          exact mul_le_mul_of_nonneg_right (sum_grid_widened_indicator_le_two hΔ I₀ (Ŷ ω)) (Real.exp_pos _).le
        have hsingle := Finset.single_le_sum (f := fun m => gm m ω)
          (fun m _ => by dsimp only [gm]; split_ifs <;> positivity) hm₀_mem
        simp only [gm, hY_m0, ↓reduceIte] at hsingle
        exact hlhs_le.trans hsingle
      · push Not at hex
        have h0 : ∑ n ∈ I₀, (if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
            then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) = 0 :=
          Finset.sum_eq_zero fun n hn => by simp only [hex n hn, ↓reduceIte]
        rw [h0]; exact Finset.sum_nonneg fun m _ => by dsimp only [gm]; split_ifs <;> positivity
    have hmono := MeasureTheory.integral_mono hI0_int hgm_sum_int hpt_cov
    rw [hgm_sum_eq] at hmono
    refine hmono.trans ?_
    have hsb : ∀ m ∈ Finset.range 4, ∫ ω, gm m ω ∂(steinhausMeasure M) ≤
        2 * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi * Real.exp (2 * H_max) * σ₁⁻¹ * Z) := fun m _ => by
      let fp : ℕ → AddCircle (1 : ℝ) → ℝ := fun p x => (v p * fourier (1 : ℤ) x + w p * fourier (2 : ℤ) x).re
      let hp : ℕ → AddCircle (1 : ℝ) → ℝ := fun p x =>
        lam * fp p x + μ_s * (v_F p * fourier (1 : ℤ) x + w_F p * fourier (2 : ℤ) x).re
      have hvar' : σ₁ ^ 2 ≤ ∑ p ∈ S,
          ((∫ x : AddCircle (1 : ℝ), (fp p x) ^ 2 ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) -
            (∫ x : AddCircle (1 : ℝ), fp p x ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) ^ 2) := by
        refine hvar.trans_eq ?_
        unfold blockVar; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [(haar_primeBlock_mean_and_var (v p) (w p)).1, (haar_primeBlock_mean_and_var (v p) (w p)).2]; ring
      have h1 := steinhaus_local_small_ball_general_tilt S hS fp hp hBmax hσ₁
        (fun p _ => Complex.continuous_re.comp ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
          (continuous_const.mul (fourier (2 : ℤ)).continuous)))
        (fun p _ => (continuous_const.mul (Complex.continuous_re.comp ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
          (continuous_const.mul (fourier (2 : ℤ)).continuous)))).add
          (continuous_const.mul (Complex.continuous_re.comp ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
          (continuous_const.mul (fourier (2 : ℤ)).continuous)))))
        (fun p hpS x => (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by
          rw [norm_mul, norm_mul, norm_fourier_one_two 1 x, norm_fourier_one_two 2 x, mul_one, mul_one]; exact hf_bdd p hpS)))
        (fun p hpS x => (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          have h1' : |fp p x| ≤ ‖v p‖ + ‖w p‖ := (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by
            rw [norm_mul, norm_mul, norm_fourier_one_two 1 x, norm_fourier_one_two 2 x, mul_one, mul_one]))
          have h2' : |(v_F p * fourier (1 : ℤ) x + w_F p * fourier (2 : ℤ) x).re| ≤ ‖v_F p‖ + ‖w_F p‖ :=
            (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by
              rw [norm_mul, norm_mul, norm_fourier_one_two 1 x, norm_fourier_one_two 2 x, mul_one, mul_one]))
          exact (add_le_add (mul_le_mul_of_nonneg_left h1' (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2' (abs_nonneg _))).trans (hh_bdd p hpS)))
        hvar' (a_win - 3 + (m : ℝ))
      have hS_eq : ∀ ω, ∑ p ∈ S.attach, fp p.1 (ω ⟨p.1, hS p.2⟩) = Ŷ ω := fun ω => by
        unfold Ŷ steinhausPrimeBlockSum fp; exact (Complex.re_sum _ _).symm
      have hT_eq : ∀ ω, ∑ p ∈ S.attach, hp p.1 (ω ⟨p.1, hS p.2⟩) = lam * Ŷ ω + μ_s * F_hat ω := fun ω => by
        dsimp only [hp]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS_eq ω]
        congr 2; unfold F_hat steinhausPrimeBlockSum; exact (Complex.re_sum _ _).symm
      have hgm_eq : ∫ ω, gm m ω ∂(steinhausMeasure M) =
          2 * ∫ ω, (if Ŷ ω ∈ Set.Icc (a_win - 3 + (m : ℝ)) (a_win - 3 + (m : ℝ) + 1)
            then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ∂(steinhausMeasure M) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp only [gm]; split_ifs <;> ring)
      rw [hgm_eq]
      exact mul_le_mul_of_nonneg_left (by simpa only [hS_eq, hT_eq, Z] using h1) (by norm_num)
    calc ∑ m ∈ Finset.range 4, ∫ ω, gm m ω ∂(steinhausMeasure M)
        ≤ ∑ _m ∈ Finset.range 4,
            (2 * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi * Real.exp (2 * H_max) * σ₁⁻¹ * Z)) :=
          Finset.sum_le_sum hsb
      _ = 8 * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi * Real.exp (2 * H_max) * σ₁⁻¹) * Z := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h1 := mul_le_mul_of_nonneg_left hind_sum (by positivity : 0 ≤ 800 * Δ ^ 12 * Real.exp (2 * |lam| * Δ⁻¹))
  linarith


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `blockDerivEnv_nonneg` at `Δ = 10, X = 1, z = 1`. -/
example : 0 ≤ blockDerivEnv 10 1 1 := blockDerivEnv_nonneg 10 1 1

end MicroWindow.SeamAB
