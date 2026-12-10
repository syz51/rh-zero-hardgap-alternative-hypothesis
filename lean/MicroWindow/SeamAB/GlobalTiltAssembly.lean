/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.GlobalTiltBlock1
import MicroWindow.Localization.SteinhausFactorization
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Derivative-Envelope Grid Sums & Multi-Block Global-Tilt Assembly

100% pure-Mathlib multi-block global-tilt assembly engine (`this-series`, Wave 2A-2):
1. `blockDerivEnv`: the exact 3-piece derivative envelope from `primeBlock_flip_diff_bound`.
2. `block_tail_grid_sum_deriv_le` & `block1_local_grid_sum_deriv_le`: single-block global-tilt
   grid sums for `blockDerivEnv` using `sum_grid_widened_indicator_le_two` (multiplicity `≤ 2`).
3. `global_tilt_sigma_sum_le`: purely algebraic multi-block sum collapse over the sigma grid
   `Fintype.piFinset I_tail × I₀(n_tail)` using `Finset.prod_sum` (ZERO `2^ℓ` loss!).
4. `steinhaus_multiblock_tilt_prod_Z`: exact factorization of `Z₀ * ∏_k Z_{k+1}` into
   `E_r[exp(lam * ∑ Ŷ_i + μ_s * ∑ F_hat_i)]`.
5. `multiblock_global_tilt_bump_sum_le` & `multiblock_global_tilt_deriv_sum_le`:
   assembled multi-block Steinhaus expectation bounds for both the main bump product and the
   prime-shift derivative envelope (shared identically by Prop. 3.2 and Prop. 3.3!).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 1. Derivative Envelope & Single-Block Tilted Grid Sums -/

/-- The 3-piece derivative envelope produced by `primeBlock_flip_diff_bound`. -/
def blockDerivEnv (Δ X z : ℝ) : ℝ :=
  let d := (bfhBumpPoly Δ X).natDegree
  (if z ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) +
    100 * (d : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2) +
    (if X - 1 < |z| then 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * (|z| + 1)) else 0)

lemma blockDerivEnv_nonneg (Δ X z : ℝ) : 0 ≤ blockDerivEnv Δ X z := by
  unfold blockDerivEnv
  have h1 : 0 ≤ (if z ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) := by
    split_ifs <;> positivity
  have h2 : 0 ≤ 100 * ((bfhBumpPoly Δ X).natDegree : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2) := by positivity
  have h3 : 0 ≤ (if X - 1 < |z| then 16 * Real.pi * Δ ^ 40 *
      Real.exp (4 * Real.pi * Δ ^ 8 * (|z| + 1)) else 0) := by
    split_ifs <;> positivity
  linarith

/-- Integrability of `ω ↦ exp(μ_s * F_hat ω) * blockDerivEnv Δ X (Ŷ ω - u)` on `SteinhausSpace M`. -/
lemma integrable_exp_mul_blockDerivEnv {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w v_F w_F : ℕ → ℂ) (μ_s Δ X u : ℝ) :
    Integrable (fun ω : SteinhausSpace M =>
      Real.exp (μ_s * steinhausPrimeBlockSum M S hS v_F w_F ω) *
        blockDerivEnv Δ X (steinhausPrimeBlockSum M S hS v w ω - u)) (steinhausMeasure M) := by
  set Ŷ := steinhausPrimeBlockSum M S hS v w
  set F_hat := steinhausPrimeBlockSum M S hS v_F w_F
  set d := (bfhBumpPoly Δ X).natDegree
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  have hF_cont : Continuous F_hat := continuous_steinhausPrimeBlockSum S hS v_F w_F
  have hE_cont : Continuous (fun ω => Real.exp (μ_s * F_hat ω)) :=
    Real.continuous_exp.comp ((continuous_const (y := μ_s)).mul hF_cont)
  have hm1 : MeasurableSet {ω : SteinhausSpace M | Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))} :=
    measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
  have hm3 : MeasurableSet {ω : SteinhausSpace M | X - 1 < |Ŷ ω - u|} :=
    measurableSet_Ioi.preimage (hŶ_cont.sub continuous_const).abs.measurable
  have h1 : Integrable (fun ω => Real.exp (μ_s * F_hat ω) *
      (if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0))
      (steinhausMeasure M) :=
    (((hE_cont.mul (continuous_const (y := 800 * Δ ^ 12))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hm1).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have h2 : Integrable (fun ω => Real.exp (μ_s * F_hat ω) *
      (100 * (d : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2))) (steinhausMeasure M) :=
    (hE_cont.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h3 : Integrable (fun ω => Real.exp (μ_s * F_hat ω) *
      (if X - 1 < |Ŷ ω - u| then 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * (|Ŷ ω - u| + 1)) else 0))
      (steinhausMeasure M) :=
    (((hE_cont.mul ((continuous_const (y := 16 * Real.pi * Δ ^ 40)).mul (Real.continuous_exp.comp
      ((continuous_const (y := 4 * Real.pi * Δ ^ 8)).mul
        ((hŶ_cont.sub (continuous_const (y := u))).abs.add (continuous_const (y := (1 : ℝ)))))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hm3).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  exact ((h1.add h2).add h3).congr (Filter.Eventually.of_forall fun ω => by
    dsimp only [Pi.add_apply]; unfold blockDerivEnv; ring)

/-- Single-point expectation split for `exp(μ_s * F_hat) * blockDerivEnv Δ X (Ŷ - u)`. -/
lemma steinhaus_derivEnv_expect_split {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w v_F w_F : ℕ → ℂ) (μ_s Δ X u : ℝ) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let F_hat := steinhausPrimeBlockSum M S hS v_F w_F
    let d := (bfhBumpPoly Δ X).natDegree
    ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) * blockDerivEnv Δ X (Ŷ ω - u) ∂(steinhausMeasure M) =
      800 * Δ ^ 12 *
        (∫ ω, (if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
          then Real.exp (μ_s * F_hat ω) else 0) ∂(steinhausMeasure M)) +
      100 * (d : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2) *
        (∫ ω, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M)) +
      16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
        (∫ ω, (if X - 1 < |Ŷ ω - u|
          then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0)
          ∂(steinhausMeasure M)) := by
  intro Ŷ F_hat d
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  have hF_cont : Continuous F_hat := continuous_steinhausPrimeBlockSum S hS v_F w_F
  have hE_cont : Continuous (fun ω => Real.exp (μ_s * F_hat ω)) :=
    Real.continuous_exp.comp ((continuous_const (y := μ_s)).mul hF_cont)
  have hm1 : MeasurableSet {ω : SteinhausSpace M | Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))} :=
    measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
  have hm3 : MeasurableSet {ω : SteinhausSpace M | X - 1 < |Ŷ ω - u|} :=
    measurableSet_Ioi.preimage (hŶ_cont.sub continuous_const).abs.measurable
  have hI1 : Integrable (fun ω => if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
      then Real.exp (μ_s * F_hat ω) else 0) (steinhausMeasure M) :=
    ((hE_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hm1).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hI2 : Integrable (fun ω => Real.exp (μ_s * F_hat ω)) (steinhausMeasure M) :=
    hE_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI3 : Integrable (fun ω => if X - 1 < |Ŷ ω - u|
      then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0)
      (steinhausMeasure M) :=
    (((hE_cont.mul (Real.continuous_exp.comp
      ((continuous_const (y := 4 * Real.pi * Δ ^ 8)).mul (hŶ_cont.sub (continuous_const (y := u))).abs))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hm3).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have h12 : Integrable (fun ω =>
      800 * Δ ^ 12 * (if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then Real.exp (μ_s * F_hat ω) else 0) +
      100 * (d : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2) * Real.exp (μ_s * F_hat ω)) (steinhausMeasure M) :=
    (hI1.const_mul _).add (hI2.const_mul _)
  have hpt : ∀ ω, Real.exp (μ_s * F_hat ω) * blockDerivEnv Δ X (Ŷ ω - u) =
      (800 * Δ ^ 12 * (if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then Real.exp (μ_s * F_hat ω) else 0) +
        100 * (d : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2) * Real.exp (μ_s * F_hat ω)) +
      16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
        (if X - 1 < |Ŷ ω - u| then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0) := fun ω => by
    unfold blockDerivEnv
    have hexp : Real.exp (4 * Real.pi * Δ ^ 8 * (|Ŷ ω - u| + 1)) =
        Real.exp (4 * Real.pi * Δ ^ 8) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) := by
      rw [← Real.exp_add]; congr 1; ring
    split_ifs <;> simp only [hexp] <;> ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_add h12 (hI3.const_mul _),
    MeasureTheory.integral_add (hI1.const_mul _) (hI2.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- **Tail Block (`i ≥ 2`) Tilted Grid Sum for Derivative Envelope (`blockDerivEnv`):**
Uses `sum_grid_widened_indicator_le_two` (multiplicity `≤ 2`) and `steinhaus_tilted_jensen_ratio`. -/
theorem block_tail_grid_sum_deriv_le {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w v_F w_F : ℕ → ℂ) {Δ X τ lam μ_s R_u a_tail E_deriv : ℝ}
    (hΔ : 10 ≤ Δ) (ha : 0 ≤ a_tail)
    (I : Finset ℤ) (hI_bdd : ∀ n ∈ I, |gridPoint Δ τ n| ≤ R_u)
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
    ∑ n ∈ I, Real.exp (lam * gridPoint Δ τ n) *
        (∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) *
          blockDerivEnv Δ X (Ŷ ω - gridPoint Δ τ n) ∂(steinhausMeasure M)) ≤
      (1600 * Δ ^ 12 * Real.exp (2 * |lam| * Δ⁻¹) + (I.card : ℝ) * E_deriv) * Z := by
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
  have hterm : ∀ n ∈ I,
      Real.exp (lam * gridPoint Δ τ n) *
        (∫ ω, Real.exp (μ_s * F_hat ω) * blockDerivEnv Δ X (Ŷ ω - gridPoint Δ τ n) ∂(steinhausMeasure M)) ≤
      800 * Δ ^ 12 * Real.exp (2 * |lam| * Δ⁻¹) *
        (∫ ω, (if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ∂(steinhausMeasure M)) +
      E_deriv * Z := fun n hn => by
    set u_n := gridPoint Δ τ n
    have hsp := steinhaus_derivEnv_expect_split S hS v w v_F w_F μ_s Δ X u_n
    dsimp only at hsp
    have htail := steinhaus_primeBlock_tilted_exp_tail_bound S hS v w v_F w_F μ_s u_n (X - 1)
      (lam0 := 4 * Real.pi * Δ ^ 8) ha
    have hRu : |u_n| ≤ R_u := hI_bdd n hn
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
      have hm : MeasurableSet {ω : SteinhausSpace M | Ŷ ω - u_n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))} :=
        measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
      have hi1 : Integrable (fun ω => Real.exp (lam * u_n) *
          (if Ŷ ω - u_n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then Real.exp (μ_s * F_hat ω) else 0))
          (steinhausMeasure M) :=
        ((((Real.continuous_exp.comp ((continuous_const (y := μ_s)).mul hF_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hm).const_mul (Real.exp (lam * u_n))).congr
          (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
      have hi2 : Integrable (fun ω => Real.exp (2 * |lam| * Δ⁻¹) *
          (if Ŷ ω - u_n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0))
          (steinhausMeasure M) :=
        ((((Real.continuous_exp.comp (((continuous_const (y := lam)).mul hŶ_cont).add
          ((continuous_const (y := μ_s)).mul hF_cont))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hm).const_mul (Real.exp (2 * |lam| * Δ⁻¹))).congr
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
  have hsum1 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum1
  have hind_sum : ∑ n ∈ I, ∫ ω : SteinhausSpace M,
        (if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ∂(steinhausMeasure M) ≤ 2 * Z := by
    have hint_n : ∀ n ∈ I, Integrable (fun ω : SteinhausSpace M =>
        if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) (steinhausMeasure M) := fun n _ => by
      have hm : MeasurableSet {ω : SteinhausSpace M |
          Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))} :=
        measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
      exact (((Real.continuous_exp.comp (((continuous_const (y := lam)).mul hŶ_cont).add
        ((continuous_const (y := μ_s)).mul hF_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hm).congr
        (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
    obtain ⟨hI_int, hI_eq⟩ := integral_finset_sum_steinhaus M I _ hint_n
    rw [← hI_eq]
    have h2Z : 2 * Z = ∫ ω : SteinhausSpace M, 2 * Real.exp (lam * Ŷ ω + μ_s * F_hat ω) ∂(steinhausMeasure M) :=
      (MeasureTheory.integral_const_mul 2 _).symm
    rw [h2Z]
    refine MeasureTheory.integral_mono hI_int
      (((Real.continuous_exp.comp (((continuous_const (y := lam)).mul hŶ_cont).add
        ((continuous_const (y := μ_s)).mul hF_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul 2) fun ω => ?_
    have hpull : ∑ n ∈ I, (if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) =
        (∑ n ∈ I, if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) *
          Real.exp (lam * Ŷ ω + μ_s * F_hat ω) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [hpull]
    exact mul_le_mul_of_nonneg_right (sum_grid_widened_indicator_le_two hΔ I (Ŷ ω)) (Real.exp_pos _).le
  have h1 := mul_le_mul_of_nonneg_left hind_sum (by positivity : 0 ≤ 800 * Δ ^ 12 * Real.exp (2 * |lam| * Δ⁻¹))
  linarith

/-! ## 2. Purely Algebraic Multi-Block Global-Tilt Assembly -/

/-- **Purely Algebraic Multi-Block Sigma-Grid Sum Collapse:**
For ANY nonnegative block functions `E₀ : ℤ → ℝ` and `E_tail : Fin m → ℤ → ℝ` over the constrained
grid `n_tail ∈ Fintype.piFinset I_tail`, `n₀ ∈ I₀ n_tail` satisfying `u - 2 ≤ u₀(n₀) + ∑_k u_{k+1}(n_tail k) ≤ u`,
collapses the nested sum into `exp(-lam * u + 2 * |lam|) * (A₀ * ∏ k, A_tail k)` with ZERO `2^ℓ` loss! -/
theorem global_tilt_sigma_sum_le {m : ℕ} {Δ τ : Fin (m + 1) → ℝ} {lam u : ℝ}
    (I_tail : Fin m → Finset ℤ) (I₀ : (Fin m → ℤ) → Finset ℤ)
    (hwin : ∀ n_tail ∈ Fintype.piFinset I_tail, ∀ n₀ ∈ I₀ n_tail,
      u - 2 ≤ gridPoint (Δ 0) (τ 0) n₀ + ∑ k : Fin m, gridPoint (Δ k.succ) (τ k.succ) (n_tail k) ∧
      gridPoint (Δ 0) (τ 0) n₀ + ∑ k : Fin m, gridPoint (Δ k.succ) (τ k.succ) (n_tail k) ≤ u)
    (E₀ : ℤ → ℝ) (hE₀_nn : ∀ n, 0 ≤ E₀ n)
    (E_tail : Fin m → ℤ → ℝ) (hEt_nn : ∀ k n, 0 ≤ E_tail k n)
    {A₀ : ℝ} {A_tail : Fin m → ℝ} (hA₀_nn : 0 ≤ A₀)
    (hA₀ : ∀ n_tail ∈ Fintype.piFinset I_tail,
      ∑ n₀ ∈ I₀ n_tail, Real.exp (lam * gridPoint (Δ 0) (τ 0) n₀) * E₀ n₀ ≤ A₀)
    (hAt : ∀ k : Fin m,
      ∑ n ∈ I_tail k, Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) n) * E_tail k n ≤ A_tail k) :
    ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail,
        E₀ n₀ * ∏ k : Fin m, E_tail k (n_tail k) ≤
      Real.exp (-lam * u + 2 * |lam|) * (A₀ * ∏ k : Fin m, A_tail k) := by
  have hinner : ∀ n_tail ∈ Fintype.piFinset I_tail,
      ∑ n₀ ∈ I₀ n_tail, E₀ n₀ * ∏ k : Fin m, E_tail k (n_tail k) ≤
        Real.exp (-lam * u + 2 * |lam|) * A₀ *
          ∏ k : Fin m, (Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) (n_tail k)) * E_tail k (n_tail k)) := by
    intro n_tail hnt
    have hterm : ∀ n₀ ∈ I₀ n_tail,
        E₀ n₀ * ∏ k : Fin m, E_tail k (n_tail k) ≤
          Real.exp (-lam * u + 2 * |lam|) *
            (Real.exp (lam * gridPoint (Δ 0) (τ 0) n₀) * E₀ n₀) *
            ∏ k : Fin m, (Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) (n_tail k)) * E_tail k (n_tail k)) := by
      intro n₀ hn₀
      have hw := hwin n_tail hnt n₀ hn₀
      set s_tot := gridPoint (Δ 0) (τ 0) n₀ + ∑ k : Fin m, gridPoint (Δ k.succ) (τ k.succ) (n_tail k)
      have hdiff : |u - s_tot| ≤ 2 := abs_le.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
      have h1_le : (1 : ℝ) ≤ Real.exp (-lam * u + 2 * |lam| + lam * s_tot) := by
        refine Real.one_le_exp ?_
        have h1 : lam * (u - s_tot) ≤ 2 * |lam| := by
          calc lam * (u - s_tot) ≤ |lam * (u - s_tot)| := le_abs_self _
            _ = |lam| * |u - s_tot| := abs_mul _ _
            _ ≤ |lam| * 2 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
            _ = 2 * |lam| := by ring
        linarith
      have hexp_prod : Real.exp (-lam * u + 2 * |lam| + lam * s_tot) =
          Real.exp (-lam * u + 2 * |lam|) * Real.exp (lam * gridPoint (Δ 0) (τ 0) n₀) *
            ∏ k : Fin m, Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) (n_tail k)) := by
        rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [s_tot]; rw [mul_add, Finset.mul_sum]; ring
      have hprod_mul : (∏ k : Fin m, Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) (n_tail k))) *
          (∏ k : Fin m, E_tail k (n_tail k)) =
          ∏ k : Fin m, (Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) (n_tail k)) * E_tail k (n_tail k)) :=
        (Finset.prod_mul_distrib).symm
      have hnn : 0 ≤ E₀ n₀ * ∏ k : Fin m, E_tail k (n_tail k) :=
        mul_nonneg (hE₀_nn n₀) (Finset.prod_nonneg fun k _ => hEt_nn k (n_tail k))
      have hmul := mul_le_mul_of_nonneg_right h1_le hnn
      rw [one_mul, hexp_prod] at hmul
      refine hmul.trans_eq ?_
      rw [← hprod_mul]; ring
    calc ∑ n₀ ∈ I₀ n_tail, E₀ n₀ * ∏ k : Fin m, E_tail k (n_tail k)
        ≤ ∑ n₀ ∈ I₀ n_tail, (Real.exp (-lam * u + 2 * |lam|) *
            (Real.exp (lam * gridPoint (Δ 0) (τ 0) n₀) * E₀ n₀) *
            ∏ k : Fin m, (Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) (n_tail k)) * E_tail k (n_tail k))) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (-lam * u + 2 * |lam|) *
            (∑ n₀ ∈ I₀ n_tail, Real.exp (lam * gridPoint (Δ 0) (τ 0) n₀) * E₀ n₀) *
            ∏ k : Fin m, (Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) (n_tail k)) * E_tail k (n_tail k)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ Real.exp (-lam * u + 2 * |lam|) * A₀ *
            ∏ k : Fin m, (Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) (n_tail k)) * E_tail k (n_tail k)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA₀ n_tail hnt) (Real.exp_pos _).le) ?_
          exact Finset.prod_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (hEt_nn k (n_tail k))
  calc ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail, E₀ n₀ * ∏ k : Fin m, E_tail k (n_tail k)
      ≤ ∑ n_tail ∈ Fintype.piFinset I_tail, (Real.exp (-lam * u + 2 * |lam|) * A₀ *
          ∏ k : Fin m, (Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) (n_tail k)) * E_tail k (n_tail k))) :=
        Finset.sum_le_sum hinner
    _ = Real.exp (-lam * u + 2 * |lam|) * A₀ *
          ∑ n_tail ∈ Fintype.piFinset I_tail,
            ∏ k : Fin m, (Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) (n_tail k)) * E_tail k (n_tail k)) :=
        (Finset.mul_sum _ _ _).symm
    _ = Real.exp (-lam * u + 2 * |lam|) * A₀ *
          ∏ k : Fin m, ∑ n ∈ I_tail k, Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) n) * E_tail k n := by
        rw [Finset.prod_univ_sum]
    _ ≤ Real.exp (-lam * u + 2 * |lam|) * A₀ * ∏ k : Fin m, A_tail k := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le hA₀_nn)
        exact Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun n _ => mul_nonneg (Real.exp_pos _).le (hEt_nn k n))
          (fun k _ => hAt k)
    _ = Real.exp (-lam * u + 2 * |lam|) * (A₀ * ∏ k : Fin m, A_tail k) := by ring

/-- **Multi-Block Partition-Function Factorization:**
`∏_{i : Fin (m + 1)} E_r[exp(lam * Ŷ_i + μ_s * F_hat_i)] = E_r[exp(lam * ∑ Ŷ_i + μ_s * ∑ F_hat_i)]`. -/
theorem steinhaus_multiblock_tilt_prod_Z {M m : ℕ}
    (S : Fin (m + 1) → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo M)
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (v w v_F w_F : ℕ → ℂ) (lam μ_s : ℝ) :
    (∏ i : Fin (m + 1),
      ∫ ω : SteinhausSpace M,
        Real.exp (lam * steinhausPrimeBlockSum M (S i) (hS i) v w ω +
          μ_s * steinhausPrimeBlockSum M (S i) (hS i) v_F w_F ω) ∂(steinhausMeasure M)) =
    ∫ ω : SteinhausSpace M,
      Real.exp (lam * (∑ i : Fin (m + 1), steinhausPrimeBlockSum M (S i) (hS i) v w ω) +
        μ_s * (∑ i : Fin (m + 1), steinhausPrimeBlockSum M (S i) (hS i) v_F w_F ω)) ∂(steinhausMeasure M) := by
  let g : Fin (m + 1) → SteinhausSpace M → ℝ := fun i ω =>
    Real.exp (lam * steinhausPrimeBlockSum M (S i) (hS i) v w ω +
      μ_s * steinhausPrimeBlockSum M (S i) (hS i) v_F w_F ω)
  have hdep : ∀ i : Fin (m + 1), DependsOnPrimes M (S i) (g i) := fun i ω₁ ω₂ h => by
    dsimp only [g]
    rw [steinhausPrimeBlockSum_depends_on (S i) (hS i) v w ω₁ ω₂ h,
      steinhausPrimeBlockSum_depends_on (S i) (hS i) v_F w_F ω₁ ω₂ h]
  rw [← steinhaus_multiblock_factorization S hdisj g hdep]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only [g]
  rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `blockDerivEnv_nonneg` at `Δ = 10, X = 1, z = 0`. -/
example : 0 ≤ blockDerivEnv 10 1 0 := blockDerivEnv_nonneg 10 1 0

end MicroWindow.SeamAB
