/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.Prop32BlockParams
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Block-1 & Tail-Block Tilted Grid Sum Bounds

100% pure-Mathlib single-block tilted grid sum bounds shared by **Proposition 3.2** (`μ_s = 0`)
and **Proposition 3.3 / Seam (a)** (`μ_s = ±μ`) (`this-series`, Wave 2A-2):
1. `poly_mul_exp_neg_sq_le`: `A * x⁴² * exp(-(1/2) x²) ≤ x⁻²` for `A ≥ 1, x ≥ 1000 A`.
2. `block1_bump_and_deriv_bounds`: Block-1 bump & derivative tilted grid sum bounds
   (`10000 * exp(8 |lam| + 1) * σ⁻¹ * Z₁` and `10⁸ Δ₁¹² exp(8 |lam| + 1) σ⁻¹ Z₁`).
3. `tail_block_bump_and_deriv_bounds`: Tail-block (`i ≥ 2`) bump & derivative tilted grid sum
   bounds (`exp(2 (|lam| + 1) c_i⁻¹) * Z_i` and `4000 c_i¹² * Z_i`, ZERO `2^ℓ` loss!).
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

/-! ## 1. Elementary Exponential Decay & Variance Helpers -/

lemma poly_mul_exp_neg_sq_le {A x : ℝ} (hA : 1 ≤ A) (hx : 1000 * A ≤ x) :
    A * x ^ 42 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ x ^ (-(2 : ℤ)) := by
  have hx_pos : 0 < x := by linarith
  have h1 : A * x ^ 44 ≤ Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
    have h45 : x ^ 45 ≤ Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
      have hsub : x ≤ ((1 / 2 : ℝ) * x ^ 2) / 45 := by nlinarith
      have he1 : x ≤ Real.exp (((1 / 2 : ℝ) * x ^ 2) / 45) := by
        linarith [Real.add_one_le_exp (((1 / 2 : ℝ) * x ^ 2) / 45)]
      have hpow := pow_le_pow_left₀ hx_pos.le he1 45
      rw [← Real.exp_nat_mul] at hpow
      refine hpow.trans_eq ?_; congr 1; push_cast; ring
    have hA_x : A ≤ x := by linarith
    have h44 : A * x ^ 44 ≤ x ^ 45 := by
      rw [show x ^ 45 = x * x ^ 44 by ring]
      exact mul_le_mul_of_nonneg_right hA_x (pow_nonneg hx_pos.le 44)
    exact h44.trans h45
  rw [zpow_neg, zpow_ofNat, show -(1 / 2 : ℝ) * x ^ 2 = -((1 / 2 : ℝ) * x ^ 2) by ring, Real.exp_neg]
  calc A * x ^ 42 * (Real.exp ((1 / 2 : ℝ) * x ^ 2))⁻¹
      ≤ A * x ^ 42 * (A * x ^ 44)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) (by positivity)
    _ = (x ^ 2)⁻¹ := by field_simp [hx_pos.ne', (by linarith : A ≠ 0)]

lemma inv_sum_pow_le_four_blockVar (S : Finset ℕ) (v w : ℕ → ℂ) :
    ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2 ≤ 4 * blockVar S v w := by
  unfold blockVar
  have hrew : (4 : ℝ) * ((1 / 2 : ℝ) * ∑ p ∈ S, (‖v p‖ ^ 2 + ‖w p‖ ^ 2)) =
      ∑ p ∈ S, 2 * (‖v p‖ ^ 2 + ‖w p‖ ^ 2) := by
    rw [← Finset.mul_sum]; ring
  rw [hrew]
  refine Finset.sum_le_sum fun p _ => ?_
  nlinarith [sq_nonneg (‖v p‖ - ‖w p‖)]

/-! ## 2. Block-1 Tilted Grid Sum Bounds -/

private lemma block1_tail_exp_le {Δ₁ X₁ lam R₀ W₁ WF₁ cross₁ : ℝ}
    (hΔ₁ : (10 ^ 23 : ℝ) ≤ Δ₁) (hX₁ : X₁ = 200 * Δ₁ ^ 10)
    (hlamR : |lam| * R₀ ≤ (1 / 4 : ℝ) * Δ₁ ^ 2) (hR0 : 0 ≤ R₀) (hR0_le : R₀ ≤ Δ₁)
    (hW₁_nn : 0 ≤ W₁) (hW₁ : W₁ ≤ Δ₁) (hWF : WF₁ ≤ Δ₁ ^ 10) (hcross : cross₁ ≤ (1 / 4 : ℝ) * Δ₁ ^ 2) :
    |lam| * R₀ + (4 * Real.pi * Δ₁ ^ 8 + WF₁ +
      (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) * R₀ - (4 * Real.pi * Δ₁ ^ 8) * (X₁ - 1) +
      (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) ^ 2 * W₁ + cross₁) ≤
      -(1 / 2 : ℝ) * Δ₁ ^ 2 := by
  have hΔ_pos : 0 < Δ₁ := by linarith
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d4]
  have hX1_m1 : 199 * Δ₁ ^ 10 ≤ X₁ - 1 := by
    rw [hX₁]; have : (1 : ℝ) ≤ Δ₁ ^ 10 := one_le_pow₀ (by linarith); linarith
  have hneg : 2000 * Δ₁ ^ 18 ≤ (4 * Real.pi * Δ₁ ^ 8) * (X₁ - 1) := by
    have h1 : 12 * Δ₁ ^ 8 ≤ 4 * Real.pi * Δ₁ ^ 8 := by
      have h3 : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hΔ_pos.le 8)
    have h2 := mul_le_mul h1 hX1_m1 (by positivity) (by positivity)
    linarith [show 12 * Δ₁ ^ 8 * (199 * Δ₁ ^ 10) = 2388 * Δ₁ ^ 18 by ring, pow_pos hΔ_pos 18]
  have h8 : 4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8 ≤ 32 * Δ₁ ^ 8 :=
    by linarith [mul_le_mul_of_nonneg_right hpi (pow_nonneg hΔ_pos.le 8)]
  have hpos1 : (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) ^ 2 * W₁ ≤ 1024 * Δ₁ ^ 17 := by
    have hsq := pow_le_pow_left₀ (by positivity) h8 2
    have hm := mul_le_mul hsq hW₁ hW₁_nn (by positivity)
    linarith [show (32 * Δ₁ ^ 8) ^ 2 * Δ₁ = 1024 * Δ₁ ^ 17 by ring]
  have hpos2 : (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) * R₀ ≤ 32 * Δ₁ ^ 9 := by
    have hm := mul_le_mul h8 hR0_le hR0 (by positivity)
    linarith [show 32 * Δ₁ ^ 8 * Δ₁ = 32 * Δ₁ ^ 9 by ring]
  have h4pi : 4 * Real.pi * Δ₁ ^ 8 ≤ 16 * Δ₁ ^ 8 :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hΔ_pos.le 8)
  have h17_18 : Δ₁ ^ 17 * 10 ^ 23 ≤ Δ₁ ^ 18 := by
    rw [show Δ₁ ^ 18 = Δ₁ ^ 17 * Δ₁ by ring]
    exact mul_le_mul_of_nonneg_left hΔ₁ (pow_nonneg hΔ_pos.le 17)
  have h10_17 : Δ₁ ^ 10 ≤ Δ₁ ^ 17 := pow_le_pow_right₀ (by linarith) (by omega)
  have h9_17 : Δ₁ ^ 9 ≤ Δ₁ ^ 17 := pow_le_pow_right₀ (by linarith) (by omega)
  have h8_17 : Δ₁ ^ 8 ≤ Δ₁ ^ 17 := pow_le_pow_right₀ (by linarith) (by omega)
  have h2_17 : Δ₁ ^ 2 ≤ Δ₁ ^ 17 := pow_le_pow_right₀ (by linarith) (by omega)
  have h17_pos : 0 ≤ Δ₁ ^ 17 := pow_nonneg hΔ_pos.le 17
  linarith

/-- Block-1 bump & derivative tilted grid sum bounds under a uniform threshold on `Δ₁ = C₁' L₂`. -/
lemma block1_bump_and_deriv_bounds {M : ℕ} {T δ C1' τ lam μ_s σ₁ σ a_win R_0 : ℝ} {j : ℕ}
    (hS1 : S_block 1 T ⊆ primesUpTo M) (v_F w_F : ℕ → ℂ)
    (hC1' : 1000 ≤ C1') (hL2 : (10 ^ 20 : ℝ) ≤ L_2 T)
    (hσ₁ : 0 < σ₁) (hσ : 0 < σ) (hσ_cmp : σ ≤ 4 * σ₁) (hσ_le_L2 : σ ≤ L_2 T)
    (hvar1 : σ₁ ^ 2 ≤ blockVar (S_block 1 T) (v_x (T_j j T) δ) (w_x (T_j j T) δ))
    (hvar1_ub : blockVar (S_block 1 T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) ≤ L_2 T)
    (hnorm4 : ∀ p ∈ S_block 1 T, ‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖ ≤ 4)
    (hlam_le : |lam| ≤ C1') (hR0 : 0 ≤ R_0) (hR0_le : R_0 ≤ C1' * L_2 T)
    (hsmall : ∀ p ∈ S_block 1 T, |μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ 1 / 2)
    (hcross : 4 * |lam| * |μ_s| *
      ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) ≤
      (1 / 4 : ℝ) * (Δ_blk C1' 1 T) ^ 2)
    (hWF : μ_s ^ 2 * ∑ p ∈ S_block 1 T, (‖v_F p‖ + ‖w_F p‖) ^ 2 ≤ (Δ_blk C1' 1 T) ^ 10)
    (ha_win : |a_win| + 2 ≤ R_0) :
    let Δ₁ := Δ_blk C1' 1 T
    let X₁ := X_blk C1' 1 T
    let Ŷ₁ := steinhausPrimeBlockSum M (S_block 1 T) hS1 (v_x (T_j j T) δ) (w_x (T_j j T) δ)
    let F₁ := steinhausPrimeBlockSum M (S_block 1 T) hS1 v_F w_F
    let Z₁ := ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ₁ ω + μ_s * F₁ ω) ∂(steinhausMeasure M)
    let I₀ := block1Grid Δ₁ τ a_win
    (∑ n ∈ I₀, Real.exp (lam * gridPoint Δ₁ τ n) *
        (∫ ω, Real.exp (μ_s * F₁ ω) * (bfhBumpSq Δ₁ X₁).eval (Ŷ₁ ω - gridPoint Δ₁ τ n) ∂(steinhausMeasure M)) ≤
      (10000 * Real.exp (8 * |lam| + 1) * σ⁻¹) * Z₁) ∧
    (∑ n ∈ I₀, Real.exp (lam * gridPoint Δ₁ τ n) *
        (∫ ω, Real.exp (μ_s * F₁ ω) * blockDerivEnv Δ₁ X₁ (Ŷ₁ ω - gridPoint Δ₁ τ n) ∂(steinhausMeasure M)) ≤
      (10 ^ 8 * Δ₁ ^ 12 * Real.exp (8 * |lam| + 1) * σ⁻¹) * Z₁) := by
  intro Δ₁ X₁ Ŷ₁ F₁ Z₁ I₀
  have hΔ₁_eq : Δ₁ = C1' * L_2 T := by simp [Δ₁, Δ_blk]
  have hX₁_eq : X₁ = 200 * Δ₁ ^ 10 := by simp [X₁, X_blk, hΔ₁_eq]
  have hΔ₁_huge : (10 ^ 23 : ℝ) ≤ Δ₁ := by rw [hΔ₁_eq]; nlinarith
  have hΔ₁_10 : 10 ≤ Δ₁ := by linarith
  have hX₁_1 : 1 ≤ X₁ := by rw [hX₁_eq]; have : (1 : ℝ) ≤ Δ₁ ^ 10 := one_le_pow₀ (by linarith); linarith
  have hZ₁_nn : 0 ≤ Z₁ := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  have hI₀_win : ∀ n ∈ I₀, gridPoint Δ₁ τ n ∈ Set.Icc (a_win - 2) a_win :=
    fun n hn => (Finset.mem_filter.mp hn).2
  have hI₀_bdd : ∀ n ∈ I₀, |gridPoint Δ₁ τ n| ≤ R_0 := fun n hn => by
    have hm := hI₀_win n hn
    have ha := abs_le.mp (show |a_win| ≤ R_0 - 2 by linarith)
    exact abs_le.mpr ⟨by linarith [hm.1, ha.1], by linarith [hm.2, ha.2]⟩
  have hI₀_card : (I₀.card : ℝ) ≤ 3 * Δ₁ := block1Grid_card_le hΔ₁_10
  have hW₁_le : ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2 ≤ Δ₁ := by
    have h1 : ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2 ≤ 4 * L_2 T :=
      (inv_sum_pow_le_four_blockVar (S_block 1 T) (v_x (T_j j T) δ) (w_x (T_j j T) δ)).trans
        (by linarith only [hvar1_ub])
    rw [hΔ₁_eq]; nlinarith only [h1, hC1', hL2]
  have hd₁_le : ((bfhBumpPoly Δ₁ X₁).natDegree : ℝ) ≤ 40000 * Δ₁ ^ 22 := by
    have h := bfhBumpPoly_natDegree_le hΔ₁_10 hX₁_1
    refine h.trans ?_; rw [hX₁_eq]; linarith [show 200 * (200 * Δ₁ ^ 10) * Δ₁ ^ 12 = 40000 * Δ₁ ^ 22 by ring]
  have hlamR : |lam| * R_0 ≤ (1 / 4 : ℝ) * Δ₁ ^ 2 := by
    have h1 : |lam| * R_0 ≤ C1' * (C1' * L_2 T) := mul_le_mul hlam_le hR0_le hR0 (by linarith)
    rw [hΔ₁_eq]; nlinarith
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d4]
  have ha_tail_nn : (0 : ℝ) ≤ 4 * Real.pi * Δ₁ ^ 8 := by positivity
  have htail_exp := block1_tail_exp_le hΔ₁_huge hX₁_eq hlamR hR0 (hR0_le.trans_eq hΔ₁_eq.symm)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hW₁_le hWF hcross
  have hE_bump_le : Real.exp (|lam| * R_0) *
      (Real.exp (-Δ₁ ^ 2) * Real.exp (4 * |lam| * |μ_s| *
          ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖)) +
        8 * Δ₁ ^ 32 * Real.exp (μ_s ^ 2 * (∑ p ∈ S_block 1 T, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
          (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) * R_0 - (4 * Real.pi * Δ₁ ^ 8) * (2 * X₁) +
          (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) ^ 2 *
            (∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2) +
          4 * |lam| * |μ_s| * ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖))) ≤
      2 * Δ₁ ^ (-(2 : ℤ)) := by
    rw [mul_add, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
      mul_left_comm (Real.exp (|lam| * R_0)) (8 * Δ₁ ^ 32), ← Real.exp_add]
    have h1 : Real.exp (|lam| * R_0 + -Δ₁ ^ 2 + 4 * |lam| * |μ_s| *
        ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖)) ≤
        Δ₁ ^ (-(2 : ℤ)) := by
      have he := Real.exp_le_exp.mpr (show |lam| * R_0 + -Δ₁ ^ 2 + 4 * |lam| * |μ_s| *
          ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) ≤
          -(1 / 2 : ℝ) * Δ₁ ^ 2 by linarith)
      have hp := poly_mul_exp_neg_sq_le (A := 1) (x := Δ₁) le_rfl (by linarith)
      have h42 : (1 : ℝ) ≤ Δ₁ ^ 42 := one_le_pow₀ (by linarith)
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * Δ₁ ^ 2)]
    have h2 : 8 * Δ₁ ^ 32 * Real.exp (|lam| * R_0 + (μ_s ^ 2 * (∑ p ∈ S_block 1 T, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
        (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) * R_0 - (4 * Real.pi * Δ₁ ^ 8) * (2 * X₁) +
        (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) ^ 2 *
          (∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2) +
        4 * |lam| * |μ_s| * ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖))) ≤
        Δ₁ ^ (-(2 : ℤ)) := by
      have hexp_le : |lam| * R_0 + (μ_s ^ 2 * (∑ p ∈ S_block 1 T, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
          (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) * R_0 - (4 * Real.pi * Δ₁ ^ 8) * (2 * X₁) +
          (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) ^ 2 *
            (∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2) +
          4 * |lam| * |μ_s| * ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖)) ≤
          -(1 / 2 : ℝ) * Δ₁ ^ 2 := by
        have hX2 : (4 * Real.pi * Δ₁ ^ 8) * (X₁ - 1) ≤ (4 * Real.pi * Δ₁ ^ 8) * (2 * X₁) :=
          mul_le_mul_of_nonneg_left (by linarith only [hX₁_1]) ha_tail_nn
        linarith only [htail_exp, ha_tail_nn, hX2]
      have h32 : 8 * Δ₁ ^ 32 ≤ 8 * Δ₁ ^ 42 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by norm_num)
      exact (mul_le_mul h32 (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)).trans
        (poly_mul_exp_neg_sq_le (A := 8) (x := Δ₁) (by norm_num) (by linarith))
    linarith
  have hE_deriv_le : Real.exp (|lam| * R_0) *
      (100 * ((bfhBumpPoly Δ₁ X₁).natDegree : ℝ) * Δ₁ ^ 8 * Real.exp (-Δ₁ ^ 2) *
          Real.exp (4 * |lam| * |μ_s| * ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖)) +
        32 * Real.pi * Δ₁ ^ 40 * Real.exp (4 * Real.pi * Δ₁ ^ 8 +
          μ_s ^ 2 * (∑ p ∈ S_block 1 T, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
          (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) * R_0 - (4 * Real.pi * Δ₁ ^ 8) * (X₁ - 1) +
          (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) ^ 2 *
            (∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2) +
          4 * |lam| * |μ_s| * ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖))) ≤
      2 * Δ₁ ^ (-(2 : ℤ)) := by
    rw [mul_add]
    have h1 : Real.exp (|lam| * R_0) * (100 * ((bfhBumpPoly Δ₁ X₁).natDegree : ℝ) * Δ₁ ^ 8 * Real.exp (-Δ₁ ^ 2) *
        Real.exp (4 * |lam| * |μ_s| * ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖))) ≤
        Δ₁ ^ (-(2 : ℤ)) := by
      have hrew : Real.exp (|lam| * R_0) * (100 * ((bfhBumpPoly Δ₁ X₁).natDegree : ℝ) * Δ₁ ^ 8 * Real.exp (-Δ₁ ^ 2) *
          Real.exp (4 * |lam| * |μ_s| * ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖))) =
          100 * ((bfhBumpPoly Δ₁ X₁).natDegree : ℝ) * Δ₁ ^ 8 *
            Real.exp (|lam| * R_0 + -Δ₁ ^ 2 + 4 * |lam| * |μ_s| *
              ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖)) := by
        rw [Real.exp_add, Real.exp_add]; set C := ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖); ring
      rw [hrew]
      have hpre : 100 * ((bfhBumpPoly Δ₁ X₁).natDegree : ℝ) * Δ₁ ^ 8 ≤ (4 * 10 ^ 6 : ℝ) * Δ₁ ^ 42 := by
        have h30 : Δ₁ ^ 30 ≤ Δ₁ ^ 42 := pow_le_pow_right₀ (by linarith) (by omega)
        have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₁_le (by norm_num : (0 : ℝ) ≤ 100))
          (pow_nonneg (by linarith only [hΔ₁_10] : (0 : ℝ) ≤ Δ₁) 8)
        linarith only [h1', h30, show 100 * (40000 * Δ₁ ^ 22) * Δ₁ ^ 8 = (4 * 10 ^ 6 : ℝ) * Δ₁ ^ 30 by ring]
      exact (mul_le_mul hpre (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)).trans
        (poly_mul_exp_neg_sq_le (A := 4 * 10 ^ 6) (x := Δ₁) (by norm_num) (by linarith))
    have h2 : Real.exp (|lam| * R_0) * (32 * Real.pi * Δ₁ ^ 40 * Real.exp (4 * Real.pi * Δ₁ ^ 8 +
        μ_s ^ 2 * (∑ p ∈ S_block 1 T, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
        (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) * R_0 - (4 * Real.pi * Δ₁ ^ 8) * (X₁ - 1) +
        (4 * Real.pi * Δ₁ ^ 8 + 4 * Real.pi * Δ₁ ^ 8) ^ 2 *
          (∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2) +
        4 * |lam| * |μ_s| * ∑ p ∈ S_block 1 T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖))) ≤
        Δ₁ ^ (-(2 : ℤ)) := by
      rw [mul_left_comm (Real.exp (|lam| * R_0)) (32 * Real.pi * Δ₁ ^ 40), ← Real.exp_add]
      have hpre : 32 * Real.pi * Δ₁ ^ 40 ≤ 128 * Δ₁ ^ 42 := by
        have h40 : Δ₁ ^ 40 ≤ Δ₁ ^ 42 := pow_le_pow_right₀ (by linarith) (by omega)
        have hm := mul_le_mul_of_nonneg_right (by linarith : 32 * Real.pi ≤ 128) (pow_nonneg (by linarith : (0 : ℝ) ≤ Δ₁) 40)
        linarith
      exact (mul_le_mul hpre (Real.exp_le_exp.mpr htail_exp) (Real.exp_pos _).le (by positivity)).trans
        (poly_mul_exp_neg_sq_le (A := 128) (x := Δ₁) (by norm_num) (by linarith))
    linarith
  have hh_bdd : ∀ p ∈ S_block 1 T, |lam| * (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) +
      |μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ 4 * |lam| + 1 / 2 := fun p hp => by
    have h1 := mul_le_mul_of_nonneg_left (hnorm4 p hp) (abs_nonneg lam); linarith [hsmall p hp]
  have hcard_err : (I₀.card : ℝ) * (2 * Δ₁ ^ (-(2 : ℤ))) ≤ σ⁻¹ := by
    have h1 : (I₀.card : ℝ) * (2 * Δ₁ ^ (-(2 : ℤ))) ≤ (3 * Δ₁) * (2 * (Δ₁ ^ 2)⁻¹) := by
      rw [zpow_neg, zpow_ofNat]; exact mul_le_mul_of_nonneg_right hI₀_card (by positivity)
    have h2 : (3 * Δ₁) * (2 * (Δ₁ ^ 2)⁻¹) = 6 / Δ₁ := by field_simp [(by linarith : Δ₁ ≠ 0)]; ring
    have h3 : 6 / Δ₁ ≤ σ⁻¹ := by rw [div_le_iff₀ (by linarith only [hΔ₁_10]), inv_mul_eq_div, le_div_iff₀ hσ, hΔ₁_eq]; nlinarith only [hC1', hL2, hσ_le_L2, hσ]
    linarith only [h1, h2, h3]
  have hexp_lam_Δ : Real.exp (2 * |lam| * Δ₁⁻¹) ≤ 2 := by
    have h1 : 2 * |lam| * Δ₁⁻¹ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ (by linarith only [hΔ₁_10]), hΔ₁_eq]; nlinarith only [hlam_le, hC1', hL2]
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.exp_le_exp.mpr h1).trans (by nlinarith only [hsq, Real.exp_one_lt_d9, Real.exp_pos (1 / 2)])
  have hexp_lam_Δ1 : Real.exp (|lam| * Δ₁⁻¹) ≤ 2 :=
    (Real.exp_le_exp.mpr (by nlinarith only [abs_nonneg lam, inv_nonneg.mpr (by linarith only [hΔ₁_10] : (0 : ℝ) ≤ Δ₁)])).trans hexp_lam_Δ
  have h15e : 1 + 5 * Real.exp (-Δ₁ ^ 2 / 2) ≤ 2 := by
    have h1 : (5 : ℝ) ≤ Real.exp (Δ₁ ^ 2 / 2) := by nlinarith only [Real.add_one_le_exp (Δ₁ ^ 2 / 2), hΔ₁_10]
    have h2 : Real.exp (-Δ₁ ^ 2 / 2) ≤ 1 / 5 := by
      rw [show -Δ₁ ^ 2 / 2 = -(Δ₁ ^ 2 / 2) by ring, Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h1
    linarith
  have hσ1_inv : σ₁⁻¹ ≤ 4 * σ⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hσ₁ hσ]; linarith only [hσ_cmp]
  have hconst_pi : (Real.pi ^ 2 / 2) * max 1 (2 * (4 : ℝ)) * Real.sqrt Real.pi ≤ 128 := by
    have hsq : Real.sqrt Real.pi ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [hpi]
    have hmax : max (1 : ℝ) (2 * 4) = 8 := by norm_num
    rw [hmax]; nlinarith only [hsq, hpi, Real.pi_pos]
  have hH_eq : 2 * (4 * |lam| + 1 / 2) = 8 * |lam| + 1 := by ring
  refine ⟨?_, ?_⟩
  · have hb := block1_local_grid_sum_bump_le (S_block 1 T) hS1 (v_x (T_j j T) δ) (w_x (T_j j T) δ) v_F w_F
      (B_max := 4) (H_max := 4 * |lam| + 1 / 2) (a_tail := 4 * Real.pi * Δ₁ ^ 8) (E_err := 2 * Δ₁ ^ (-(2 : ℤ)))
      hΔ₁_10 hX₁_1 (by norm_num) hσ₁ ha_tail_nn hnorm4 hh_bdd hvar1 I₀ hI₀_win hI₀_bdd hsmall hE_bump_le
    dsimp only at hb
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hZ₁_nn)
    rw [hH_eq]
    have hterm1 : (1 + 5 * Real.exp (-Δ₁ ^ 2 / 2)) * Real.exp (2 * |lam| * Δ₁⁻¹) *
        (4 * ((Real.pi ^ 2 / 2) * max 1 (2 * 4) * Real.sqrt Real.pi * Real.exp (8 * |lam| + 1) * σ₁⁻¹)) ≤
        2 * 2 * (4 * (128 * Real.exp (8 * |lam| + 1) * (4 * σ⁻¹))) := by
      have hA := mul_le_mul h15e hexp_lam_Δ (Real.exp_pos _).le (by norm_num)
      have hB := mul_le_mul (mul_le_mul_of_nonneg_right hconst_pi (Real.exp_pos (8 * |lam| + 1)).le) hσ1_inv (inv_nonneg.mpr hσ₁.le) (by positivity)
      exact mul_le_mul hA (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity) (by norm_num)
    have h1_le_e : (1 : ℝ) ≤ Real.exp (8 * |lam| + 1) := Real.one_le_exp (by linarith only [abs_nonneg lam])
    nlinarith only [hterm1, hcard_err, h1_le_e, inv_pos.mpr hσ]
  · have hd := block1_local_grid_sum_deriv_le (S_block 1 T) hS1 (v_x (T_j j T) δ) (w_x (T_j j T) δ) v_F w_F
      (B_max := 4) (H_max := 4 * |lam| + 1 / 2) (a_tail := 4 * Real.pi * Δ₁ ^ 8) (E_deriv := 2 * Δ₁ ^ (-(2 : ℤ)))
      hΔ₁_10 (by norm_num) hσ₁ ha_tail_nn hnorm4 hh_bdd hvar1 I₀ hI₀_win hI₀_bdd hsmall hE_deriv_le
    dsimp only at hd
    refine hd.trans (mul_le_mul_of_nonneg_right ?_ hZ₁_nn)
    rw [hH_eq]
    have hB := mul_le_mul (mul_le_mul_of_nonneg_right hconst_pi (Real.exp_pos (8 * |lam| + 1)).le) hσ1_inv (inv_nonneg.mpr hσ₁.le) (by positivity)
    have hA : 6400 * Δ₁ ^ 12 * Real.exp (2 * |lam| * Δ₁⁻¹) ≤ 12800 * Δ₁ ^ 12 := by
      nlinarith only [hexp_lam_Δ, pow_nonneg (by linarith only [hΔ₁_10] : (0 : ℝ) ≤ Δ₁) 12]
    have hterm1 := mul_le_mul hA hB (by positivity) (by positivity)
    have h1_le_e : (1 : ℝ) ≤ Δ₁ ^ 12 * Real.exp (8 * |lam| + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hΔ₁_10])) (Real.one_le_exp (by linarith only [abs_nonneg lam]))
    nlinarith only [hterm1, hcard_err, h1_le_e, inv_pos.mpr hσ]

/-! ## 3. Tail-Block (`i ≥ 2`) Tilted Grid Sum Bounds -/

private lemma tail_exp_le {ci zi X_i lam logc W_i WF_i cross_i : ℝ}
    (hci : 10 ^ 7 * (1 + logc + |lam|) ^ 2 ≤ ci) (hlogc : 0 ≤ logc)
    (hX_eq : X_i = 200 * (1 + zi ^ 2) * ci ^ 9)
    (hlamR : |lam| * (10 * ci + 1) ≤ (1 / 4 : ℝ) * ci ^ 2)
    (hWi_nn : 0 ≤ W_i) (hWi : W_i ≤ 30000 * (1 + logc) ^ 2 * (1 + zi ^ 2))
    (hWF : WF_i ≤ ci ^ 10) (hcross : cross_i ≤ (1 / 4 : ℝ) * ci ^ 2) :
    |lam| * (10 * ci + 1) + (4 * Real.pi * ci ^ 8 + WF_i +
      (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) * (10 * ci + 1) - (4 * Real.pi * ci ^ 8) * (X_i - 1) +
      (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) ^ 2 * W_i + cross_i) ≤
      -(1 / 2 : ℝ) * ci ^ 2 := by
  have h1c : (1 : ℝ) ≤ (1 + logc + |lam|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg lam])
  have hci_huge : (10 ^ 7 : ℝ) ≤ ci := by nlinarith
  have hci_pos : 0 < ci := by linarith
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d4]
  have h1z : (1 : ℝ) ≤ 1 + zi ^ 2 := by linarith [sq_nonneg zi]
  have hXm1 : 199 * (1 + zi ^ 2) * ci ^ 9 ≤ X_i - 1 := by
    rw [hX_eq]; have : (1 : ℝ) ≤ (1 + zi ^ 2) * ci ^ 9 := one_le_mul_of_one_le_of_one_le h1z (one_le_pow₀ (by linarith))
    linarith
  have hneg : 2000 * (1 + zi ^ 2) * ci ^ 17 ≤ (4 * Real.pi * ci ^ 8) * (X_i - 1) := by
    have h1 : 12 * ci ^ 8 ≤ 4 * Real.pi * ci ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (pow_nonneg hci_pos.le 8)
    have h2 := mul_le_mul h1 hXm1 (by positivity) (by positivity)
    linarith [show 12 * ci ^ 8 * (199 * (1 + zi ^ 2) * ci ^ 9) = 2388 * (1 + zi ^ 2) * ci ^ 17 by ring,
      mul_nonneg (show 0 ≤ 1 + zi ^ 2 by linarith) (pow_nonneg hci_pos.le 17)]
  have h8 : 4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8 ≤ 32 * ci ^ 8 :=
    by linarith [mul_le_mul_of_nonneg_right hpi (pow_nonneg hci_pos.le 8)]
  have hpos1 : (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) ^ 2 * W_i ≤ 100 * (1 + zi ^ 2) * ci ^ 17 := by
    have hsq := pow_le_pow_left₀ (by positivity) h8 2
    have hm := mul_le_mul hsq hWi hWi_nn (by positivity)
    have hlogc_le : (1 + logc) ^ 2 ≤ (1 + logc + |lam|) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg lam]) 2
    have h30 : (32 : ℝ) ^ 2 * 30000 * (1 + logc) ^ 2 ≤ 100 * ci := by nlinarith
    have h16 := mul_le_mul_of_nonneg_right h30 (mul_nonneg (show 0 ≤ 1 + zi ^ 2 by linarith) (pow_nonneg hci_pos.le 16))
    linarith [hm, show (32 * ci ^ 8) ^ 2 * (30000 * (1 + logc) ^ 2 * (1 + zi ^ 2)) =
      (32 : ℝ) ^ 2 * 30000 * (1 + logc) ^ 2 * ((1 + zi ^ 2) * ci ^ 16) by ring,
      show 100 * ci * ((1 + zi ^ 2) * ci ^ 16) = 100 * (1 + zi ^ 2) * ci ^ 17 by ring]
  have hpos2 : (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) * (10 * ci + 1) ≤ 400 * ci ^ 9 := by
    have hm := mul_le_mul h8 (by linarith : 10 * ci + 1 ≤ 11 * ci) (by linarith) (by positivity)
    linarith [show 32 * ci ^ 8 * (11 * ci) = 352 * ci ^ 9 by ring, pow_nonneg hci_pos.le 9]
  have h4pi : 4 * Real.pi * ci ^ 8 ≤ 16 * ci ^ 8 :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hci_pos.le 8)
  have h10_17 : ci ^ 10 ≤ ci ^ 17 := pow_le_pow_right₀ (by linarith) (by omega)
  have h9_17 : ci ^ 9 ≤ ci ^ 17 := pow_le_pow_right₀ (by linarith) (by omega)
  have h8_17 : ci ^ 8 ≤ ci ^ 17 := pow_le_pow_right₀ (by linarith) (by omega)
  have h2_17 : ci ^ 2 ≤ ci ^ 17 := pow_le_pow_right₀ (by linarith) (by omega)
  have h17_z : ci ^ 17 ≤ (1 + zi ^ 2) * ci ^ 17 := le_mul_of_one_le_left (pow_nonneg hci_pos.le 17) h1z
  have h17_pos : 0 ≤ (1 + zi ^ 2) * ci ^ 17 := mul_nonneg (by linarith) (pow_nonneg hci_pos.le 17)
  linarith

private lemma tail_E_bump_and_deriv_le {ci X_i d_i lam W_i WF_i cross_i : ℝ}
    (hci_huge : (10 ^ 7 : ℝ) ≤ ci) (hX1 : 1 ≤ X_i)
    (hd_le : d_i ≤ (4 * 10 ^ 6 : ℝ) * ci ^ 25)
    (hlamR : |lam| * (10 * ci + 1) ≤ (1 / 4 : ℝ) * ci ^ 2)
    (hcross : cross_i ≤ (1 / 4 : ℝ) * ci ^ 2)
    (htail_exp : |lam| * (10 * ci + 1) + (4 * Real.pi * ci ^ 8 + WF_i +
      (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) * (10 * ci + 1) - (4 * Real.pi * ci ^ 8) * (X_i - 1) +
      (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) ^ 2 * W_i + cross_i) ≤
      -(1 / 2 : ℝ) * ci ^ 2) :
    (Real.exp (|lam| * (10 * ci + 1)) *
      (Real.exp (-ci ^ 2) * Real.exp cross_i +
        8 * ci ^ 32 * Real.exp (WF_i +
          (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) * (10 * ci + 1) - (4 * Real.pi * ci ^ 8) * (2 * X_i) +
          (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) ^ 2 * W_i + cross_i)) ≤
      2 * ci ^ (-(4 : ℤ))) ∧
    (Real.exp (|lam| * (10 * ci + 1)) *
      (100 * d_i * ci ^ 8 * Real.exp (-ci ^ 2) * Real.exp cross_i +
        32 * Real.pi * ci ^ 40 * Real.exp (4 * Real.pi * ci ^ 8 + WF_i +
          (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) * (10 * ci + 1) - (4 * Real.pi * ci ^ 8) * (X_i - 1) +
          (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) ^ 2 * W_i + cross_i)) ≤
      2 * ci ^ (-(2 : ℤ))) := by
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d4]
  have ha_nn : (0 : ℝ) ≤ 4 * Real.pi * ci ^ 8 := by positivity
  have hci_pos : 0 < ci := by linarith only [hci_huge]
  have hci4 : ci ^ (-(2 : ℤ)) / ci ^ 2 = ci ^ (-(4 : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, div_eq_mul_inv, ← mul_inv, ← pow_add]
  refine ⟨?_, ?_⟩
  · rw [mul_add, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
      mul_left_comm (Real.exp (|lam| * (10 * ci + 1))) (8 * ci ^ 32), ← Real.exp_add]
    have h1 : Real.exp (|lam| * (10 * ci + 1) + -ci ^ 2 + cross_i) ≤ ci ^ (-(4 : ℤ)) := by
      have hp := poly_mul_exp_neg_sq_le (A := 1) (x := ci) le_rfl (by linarith only [hci_huge])
      have h42 : ci ^ 2 ≤ ci ^ 42 := pow_le_pow_right₀ (by linarith only [hci_huge]) (by omega)
      have he := Real.exp_le_exp.mpr (show |lam| * (10 * ci + 1) + -ci ^ 2 + cross_i ≤ -(1 / 2 : ℝ) * ci ^ 2 by
        linarith only [hlamR, hcross])
      rw [← hci4, le_div_iff₀ (pow_pos hci_pos 2)]
      nlinarith only [hp, h42, he, Real.exp_pos (-(1 / 2 : ℝ) * ci ^ 2)]
    have h2 : 8 * ci ^ 32 * Real.exp (|lam| * (10 * ci + 1) + (WF_i +
        (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) * (10 * ci + 1) - (4 * Real.pi * ci ^ 8) * (2 * X_i) +
        (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) ^ 2 * W_i + cross_i)) ≤ ci ^ (-(4 : ℤ)) := by
      have hX2 : (4 * Real.pi * ci ^ 8) * (X_i - 1) ≤ (4 * Real.pi * ci ^ 8) * (2 * X_i) :=
        mul_le_mul_of_nonneg_left (by linarith only [hX1]) ha_nn
      have hexp_le : |lam| * (10 * ci + 1) + (WF_i +
          (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) * (10 * ci + 1) - (4 * Real.pi * ci ^ 8) * (2 * X_i) +
          (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) ^ 2 * W_i + cross_i) ≤ -(1 / 2 : ℝ) * ci ^ 2 := by
        linarith only [htail_exp, ha_nn, hX2]
      have hp := poly_mul_exp_neg_sq_le (A := 8) (x := ci) (by norm_num) (by linarith only [hci_huge])
      rw [← hci4, le_div_iff₀ (pow_pos hci_pos 2)]
      have h34 : 8 * ci ^ 32 * ci ^ 2 ≤ 8 * ci ^ 42 := by
        rw [show 8 * ci ^ 32 * ci ^ 2 = 8 * ci ^ 34 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hci_huge]) (by omega)) (by norm_num)
      calc 8 * ci ^ 32 * Real.exp _ * ci ^ 2 = (8 * ci ^ 32 * ci ^ 2) * Real.exp _ := by ring
        _ ≤ (8 * ci ^ 42) * Real.exp (-(1 / 2 : ℝ) * ci ^ 2) :=
            mul_le_mul h34 (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)
        _ ≤ _ := hp
    linarith only [h1, h2]
  · rw [mul_add]
    have h1 : Real.exp (|lam| * (10 * ci + 1)) * (100 * d_i * ci ^ 8 * Real.exp (-ci ^ 2) * Real.exp cross_i) ≤
        ci ^ (-(2 : ℤ)) := by
      have hrew : Real.exp (|lam| * (10 * ci + 1)) * (100 * d_i * ci ^ 8 * Real.exp (-ci ^ 2) * Real.exp cross_i) =
          100 * d_i * ci ^ 8 * Real.exp (|lam| * (10 * ci + 1) + -ci ^ 2 + cross_i) := by
        rw [Real.exp_add, Real.exp_add]; ring
      rw [hrew]
      have hpre : 100 * d_i * ci ^ 8 ≤ (4 * 10 ^ 8 : ℝ) * ci ^ 42 := by
        have h33 : ci ^ 33 ≤ ci ^ 42 := pow_le_pow_right₀ (by linarith only [hci_huge]) (by omega)
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (by norm_num : (0 : ℝ) ≤ 100))
          (pow_nonneg hci_pos.le 8)
        linarith only [hm, h33, show 100 * ((4 * 10 ^ 6 : ℝ) * ci ^ 25) * ci ^ 8 = (4 * 10 ^ 8 : ℝ) * ci ^ 33 by ring]
      have h46 : (4 * 10 ^ 8 : ℝ) * ci ^ 44 ≤ Real.exp ((1 / 2 : ℝ) * ci ^ 2) := by
        have hsub : ci ≤ ((1 / 2 : ℝ) * ci ^ 2) / 46 := by nlinarith only [hci_huge]
        have he1 : ci ≤ Real.exp (((1 / 2 : ℝ) * ci ^ 2) / 46) := by
          linarith only [hsub, Real.add_one_le_exp (((1 / 2 : ℝ) * ci ^ 2) / 46)]
        have hpow := pow_le_pow_left₀ hci_pos.le he1 46
        rw [← Real.exp_nat_mul] at hpow
        have h46e : ci ^ 46 ≤ Real.exp ((1 / 2 : ℝ) * ci ^ 2) := hpow.trans_eq (by congr 1; push_cast; ring)
        have h4e8_c2 : (4 * 10 ^ 8 : ℝ) ≤ ci ^ 2 := by nlinarith only [hci_huge]
        have hm := mul_le_mul_of_nonneg_right h4e8_c2 (pow_nonneg hci_pos.le 44)
        linarith only [hm, h46e, show ci ^ 2 * ci ^ 44 = ci ^ 46 by ring]
      have h4e8 : (4 * 10 ^ 8 : ℝ) * ci ^ 42 * Real.exp (-(1 / 2 : ℝ) * ci ^ 2) ≤ ci ^ (-(2 : ℤ)) := by
        rw [zpow_neg, zpow_ofNat, show -(1 / 2 : ℝ) * ci ^ 2 = -((1 / 2 : ℝ) * ci ^ 2) by ring, Real.exp_neg]
        calc (4 * 10 ^ 8 : ℝ) * ci ^ 42 * (Real.exp ((1 / 2 : ℝ) * ci ^ 2))⁻¹
            ≤ (4 * 10 ^ 8 : ℝ) * ci ^ 42 * ((4 * 10 ^ 8 : ℝ) * ci ^ 44)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h46) (by positivity)
          _ = (ci ^ 2)⁻¹ := by field_simp [hci_pos.ne']
      exact (mul_le_mul hpre (Real.exp_le_exp.mpr (by linarith only [hlamR, hcross])) (Real.exp_pos _).le (by positivity)).trans h4e8
    have h2 : Real.exp (|lam| * (10 * ci + 1)) * (32 * Real.pi * ci ^ 40 * Real.exp (4 * Real.pi * ci ^ 8 + WF_i +
        (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) * (10 * ci + 1) - (4 * Real.pi * ci ^ 8) * (X_i - 1) +
        (4 * Real.pi * ci ^ 8 + 4 * Real.pi * ci ^ 8) ^ 2 * W_i + cross_i)) ≤ ci ^ (-(2 : ℤ)) := by
      rw [mul_left_comm (Real.exp (|lam| * (10 * ci + 1))) (32 * Real.pi * ci ^ 40), ← Real.exp_add]
      have hpre : 32 * Real.pi * ci ^ 40 ≤ 128 * ci ^ 42 := by
        have h40 : ci ^ 40 ≤ ci ^ 42 := pow_le_pow_right₀ (by linarith only [hci_huge]) (by omega)
        have hm := mul_le_mul_of_nonneg_right (by linarith only [hpi] : 32 * Real.pi ≤ 128) (pow_nonneg hci_pos.le 40)
        linarith only [hm, h40]
      exact (mul_le_mul hpre (Real.exp_le_exp.mpr htail_exp) (Real.exp_pos _).le (by positivity)).trans
        (poly_mul_exp_neg_sq_le (A := 128) (x := ci) (by norm_num) (by linarith only [hci_huge]))
    linarith only [h1, h2]

private lemma tail_bump_and_deriv_prefactors_le {ci lam logc card : ℝ}
    (hci : 10 ^ 7 * (1 + logc + |lam|) ^ 2 ≤ ci) (hlogc : 0 ≤ logc)
    (hcard : card ≤ 36 * ci ^ 2) :
    ((1 + 5 * Real.exp (-ci ^ 2 / 2)) * Real.exp (2 * |lam| * ci⁻¹) + card * (2 * ci ^ (-(4 : ℤ))) ≤
      Real.exp (2 * (|lam| + 1) * ci⁻¹)) ∧
    (1600 * ci ^ 12 * Real.exp (2 * |lam| * ci⁻¹) + card * (2 * ci ^ (-(2 : ℤ))) ≤ 4000 * ci ^ 12) := by
  have h1c : (1 : ℝ) ≤ (1 + logc + |lam|) ^ 2 := one_le_pow₀ (by linarith only [hlogc, abs_nonneg lam])
  have hci_huge : (10 ^ 7 : ℝ) ≤ ci := by nlinarith only [hci, h1c]
  have hci_pos : 0 < ci := by linarith only [hci_huge]
  have hsq1 : |lam| ≤ (1 + logc + |lam|) ^ 2 := by nlinarith only [hlogc, abs_nonneg lam]
  have h2lam : 2 * |lam| * ci⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_le_iff₀ hci_pos]; linarith only [hsq1, hci, hci_huge]
  have he2 : Real.exp (2 * |lam| * ci⁻¹) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.exp_le_exp.mpr h2lam).trans (by nlinarith only [hsq, Real.exp_one_lt_d9, Real.exp_pos (1 / 2)])
  refine ⟨?_, ?_⟩
  · have hcard_e : card * (2 * ci ^ (-(4 : ℤ))) ≤ ci⁻¹ := by
      have h1 : card * (2 * ci ^ (-(4 : ℤ))) ≤ 36 * ci ^ 2 * (2 * (ci ^ 4)⁻¹) := by
        rw [zpow_neg, zpow_ofNat]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
      have h2 : 36 * ci ^ 2 * (2 * (ci ^ 4)⁻¹) = 72 / ci ^ 2 := by field_simp [hci_pos.ne']; ring
      have h3 : 72 / ci ^ 2 ≤ ci⁻¹ := by
        rw [div_le_iff₀ (pow_pos hci_pos 2), inv_mul_eq_div, le_div_iff₀ hci_pos]; nlinarith only [hci_huge]
      linarith only [h1, h2, h3]
    have h5e : 5 * Real.exp (-ci ^ 2 / 2) ≤ (1 / 2 : ℝ) * ci⁻¹ := by
      have h1 : 10 * ci ≤ Real.exp (ci ^ 2 / 2) := by nlinarith only [Real.add_one_le_exp (ci ^ 2 / 2), hci_huge]
      rw [show -ci ^ 2 / 2 = -(ci ^ 2 / 2) by ring, Real.exp_neg]
      calc 5 * (Real.exp (ci ^ 2 / 2))⁻¹ ≤ 5 * (10 * ci)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) (by norm_num)
        _ = (1 / 2 : ℝ) * ci⁻¹ := by field_simp [hci_pos.ne']; ring
    have hcomb : (1 + 5 * Real.exp (-ci ^ 2 / 2)) * Real.exp (2 * |lam| * ci⁻¹) + card * (2 * ci ^ (-(4 : ℤ))) ≤
        Real.exp (2 * |lam| * ci⁻¹) + 2 * ci⁻¹ := by
      have hm := mul_le_mul h5e he2 (Real.exp_pos _).le (by positivity); linarith only [hm, hcard_e]
    have hge1 : (1 : ℝ) ≤ Real.exp (2 * |lam| * ci⁻¹) := Real.one_le_exp (by positivity)
    have h1 : 1 + 2 * ci⁻¹ ≤ Real.exp (2 * ci⁻¹) := by linarith only [Real.add_one_le_exp (2 * ci⁻¹)]
    calc _ ≤ Real.exp (2 * |lam| * ci⁻¹) + 2 * ci⁻¹ := hcomb
      _ ≤ Real.exp (2 * |lam| * ci⁻¹) * (1 + 2 * ci⁻¹) := by nlinarith only [hge1, inv_pos.mpr hci_pos]
      _ ≤ Real.exp (2 * |lam| * ci⁻¹) * Real.exp (2 * ci⁻¹) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (2 * (|lam| + 1) * ci⁻¹) := by rw [← Real.exp_add]; congr 1; ring
  · have hcard_e : card * (2 * ci ^ (-(2 : ℤ))) ≤ 72 := by
      have h1 : card * (2 * ci ^ (-(2 : ℤ))) ≤ 36 * ci ^ 2 * (2 * (ci ^ 2)⁻¹) := by
        rw [zpow_neg, zpow_ofNat]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
      have h2 : 36 * ci ^ 2 * (2 * (ci ^ 2)⁻¹) = 72 := by field_simp [hci_pos.ne']; ring
      linarith only [h1, h2]
    have h12 : (1 : ℝ) ≤ ci ^ 12 := one_le_pow₀ (by linarith only [hci_huge])
    nlinarith only [hcard_e, he2, h12, pow_nonneg hci_pos.le 12]

/-- Tail-block (`i ≥ 2`) bump & derivative tilted grid sum bounds (ZERO `2^ℓ` loss!). -/
lemma tail_block_bump_and_deriv_bounds {M : ℕ} {c T δ C1' τ lam μ_s : ℝ} {i j : ℕ}
    (hc : 0 < c) (hi : 2 ≤ i) (hij : i ≤ j) (hT : 1 < T) (hL2 : 0 < L_2 T)
    (hT1 : Real.exp 4 ≤ T_j 1 T) (hβi_le1 : β_j i T ≤ 1) (hδ_lb : c / L_T T ≤ δ)
    (hSi : S_block i T ⊆ primesUpTo M) (v_F w_F : ℕ → ℂ)
    (hci : 10 ^ 7 * (1 + |Real.log (1 / c)| + |lam|) ^ 2 ≤ c_bfh i T)
    (hsmall : ∀ p ∈ S_block i T, |μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ 1 / 2)
    (hcross : 4 * |lam| * |μ_s| *
      ∑ p ∈ S_block i T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) ≤
      (1 / 4 : ℝ) * (c_bfh i T) ^ 2)
    (hWF : μ_s ^ 2 * ∑ p ∈ S_block i T, (‖v_F p‖ + ‖w_F p‖) ^ 2 ≤ (c_bfh i T) ^ 10) :
    let Δ_i := Δ_blk C1' i T
    let X_i := X_blk C1' i T
    let Ŷ_i := steinhausPrimeBlockSum M (S_block i T) hSi (v_x (T_j j T) δ) (w_x (T_j j T) δ)
    let F_i := steinhausPrimeBlockSum M (S_block i T) hSi v_F w_F
    let Z_i := ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ_i ω + μ_s * F_i ω) ∂(steinhausMeasure M)
    let I_i := tailGrid Δ_i τ (10 * c_bfh i T)
    (∑ n ∈ I_i, Real.exp (lam * gridPoint Δ_i τ n) *
        (∫ ω, Real.exp (μ_s * F_i ω) * (bfhBumpSq Δ_i X_i).eval (Ŷ_i ω - gridPoint Δ_i τ n) ∂(steinhausMeasure M)) ≤
      Real.exp (2 * (|lam| + 1) * (c_bfh i T)⁻¹) * Z_i) ∧
    (∑ n ∈ I_i, Real.exp (lam * gridPoint Δ_i τ n) *
        (∫ ω, Real.exp (μ_s * F_i ω) * blockDerivEnv Δ_i X_i (Ŷ_i ω - gridPoint Δ_i τ n) ∂(steinhausMeasure M)) ≤
      (4000 * (c_bfh i T) ^ 12) * Z_i) := by
  intro Δ_i X_i Ŷ_i F_i Z_i I_i
  have hi1 : i ≠ 1 := by omega
  have hΔ_eq : Δ_i = c_bfh i T := by simp [Δ_i, Δ_blk, hi1]
  have hX_eq : X_i = 200 * (1 + (z_bfh i T) ^ 2) * (c_bfh i T) ^ 9 := by simp [X_i, X_blk, hi1]
  have hci_huge : (10 ^ 7 : ℝ) ≤ c_bfh i T := by
    have : (1 : ℝ) ≤ (1 + |Real.log (1 / c)| + |lam|) ^ 2 :=
      one_le_pow₀ (by linarith [abs_nonneg (Real.log (1 / c)), abs_nonneg lam])
    nlinarith
  have hΔ10 : 10 ≤ Δ_i := by rw [hΔ_eq]; linarith
  have hX1 : 1 ≤ X_i := by
    rw [hX_eq]; have h1 : (1 : ℝ) ≤ (c_bfh i T) ^ 9 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 1 + (z_bfh i T) ^ 2 := by linarith [sq_nonneg (z_bfh i T)]
    nlinarith
  have hZ_nn : 0 ≤ Z_i := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  have hIi_bdd : ∀ n ∈ I_i, |gridPoint Δ_i τ n| ≤ 10 * c_bfh i T + 1 :=
    fun n hn => (Finset.mem_filter.mp hn).2
  have hIi_card : (I_i.card : ℝ) ≤ 36 * (c_bfh i T) ^ 2 := by
    have h1 := tailGrid_card_le (Δ_k := Δ_i) (τ := τ) (R_k := 10 * c_bfh i T) hΔ10 (by linarith)
    refine h1.trans ?_; rw [hΔ_eq]; nlinarith
  have hWi := tail_block_W_sum_le hc hi hij hT hL2 hT1 hβi_le1 hδ_lb
  have hWi_simp : ∑ p ∈ S_block i T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2 ≤
      30000 * (1 + |Real.log (1 / c)|) ^ 2 * (1 + (z_bfh i T) ^ 2) := by
    have h1 : (28 + 3 * |Real.log (1 / c)| + 3 * z_bfh i T) ^ 2 ≤
        3 * ((28 + 3 * |Real.log (1 / c)|) ^ 2 + (3 * z_bfh i T) ^ 2) := by
      nlinarith [sq_nonneg (28 + 3 * |Real.log (1 / c)| - 3 * z_bfh i T)]
    have h2 : (28 + 3 * |Real.log (1 / c)|) ^ 2 ≤ 1000 * (1 + |Real.log (1 / c)|) ^ 2 := by
      nlinarith [abs_nonneg (Real.log (1 / c))]
    have h3 : (3 * z_bfh i T) ^ 2 ≤ 1000 * (1 + |Real.log (1 / c)|) ^ 2 * (z_bfh i T) ^ 2 := by
      have : (1 : ℝ) ≤ (1 + |Real.log (1 / c)|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg (Real.log (1 / c))])
      nlinarith [sq_nonneg (z_bfh i T)]
    nlinarith
  have hz_le_c4 : 1 + (z_bfh i T) ^ 2 ≤ 100 * (c_bfh i T) ^ 4 := by
    rw [z_bfh_eq_90_log_c i hL2]
    have hlog : Real.log (c_bfh i T) ≤ c_bfh i T := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < c_bfh i T)]
    have hsq : (Real.log (c_bfh i T)) ^ 2 ≤ (c_bfh i T) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
    have h1000 : (1000 : ℝ) ^ 2 ≤ (c_bfh i T) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have hpow4 : (c_bfh i T) ^ 2 * 1000 ^ 2 ≤ (c_bfh i T) ^ 4 := by
      rw [show (c_bfh i T) ^ 4 = (c_bfh i T) ^ 2 * (c_bfh i T) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left h1000 (sq_nonneg _)
    have hc2 : (1 : ℝ) ≤ (c_bfh i T) ^ 2 := one_le_pow₀ (by linarith)
    norm_num at hpow4
    linarith [show (90 * Real.log (c_bfh i T)) ^ 2 = 8100 * (Real.log (c_bfh i T)) ^ 2 by ring]
  have hd_le : ((bfhBumpPoly Δ_i X_i).natDegree : ℝ) ≤ (4 * 10 ^ 6 : ℝ) * (c_bfh i T) ^ 25 := by
    have h := bfhBumpPoly_natDegree_le hΔ10 hX1
    refine h.trans ?_; rw [hΔ_eq, hX_eq]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_le_c4 (by norm_num : (0 : ℝ) ≤ 40000))
      (pow_nonneg (by linarith : (0 : ℝ) ≤ c_bfh i T) 21)
    linarith [show 200 * (200 * (1 + (z_bfh i T) ^ 2) * (c_bfh i T) ^ 9) * (c_bfh i T) ^ 12 =
      40000 * (1 + (z_bfh i T) ^ 2) * (c_bfh i T) ^ 21 by ring,
      show 40000 * (100 * (c_bfh i T) ^ 4) * (c_bfh i T) ^ 21 = (4 * 10 ^ 6 : ℝ) * (c_bfh i T) ^ 25 by ring]
  have hlamR : |lam| * (10 * c_bfh i T + 1) ≤ (1 / 4 : ℝ) * (c_bfh i T) ^ 2 := by
    have h1 : |lam| ≤ (1 + |Real.log (1 / c)| + |lam|) ^ 2 := by nlinarith only [abs_nonneg (Real.log (1 / c)), abs_nonneg lam]
    have h2 : |lam| ≤ (1 / 100 : ℝ) * c_bfh i T := by linarith only [h1, hci, hci_huge]
    nlinarith only [h2, hci_huge, abs_nonneg lam]
  have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d4]
  have ha_nn : (0 : ℝ) ≤ 4 * Real.pi * Δ_i ^ 8 := by positivity
  have htail_exp : |lam| * (10 * c_bfh i T + 1) + (4 * Real.pi * Δ_i ^ 8 +
      μ_s ^ 2 * (∑ p ∈ S_block i T, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
      (4 * Real.pi * Δ_i ^ 8 + 4 * Real.pi * Δ_i ^ 8) * (10 * c_bfh i T + 1) - (4 * Real.pi * Δ_i ^ 8) * (X_i - 1) +
      (4 * Real.pi * Δ_i ^ 8 + 4 * Real.pi * Δ_i ^ 8) ^ 2 *
        (∑ p ∈ S_block i T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2) +
      4 * |lam| * |μ_s| * ∑ p ∈ S_block i T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖)) ≤
      -(1 / 2 : ℝ) * (c_bfh i T) ^ 2 := by
    rw [hΔ_eq]
    exact tail_exp_le hci (abs_nonneg _) hX_eq hlamR (Finset.sum_nonneg fun _ _ => sq_nonneg _) hWi_simp hWF hcross
  have hE_pair := tail_E_bump_and_deriv_le (ci := c_bfh i T) (X_i := X_i)
    (d_i := ((bfhBumpPoly Δ_i X_i).natDegree : ℝ)) (lam := lam)
    (W_i := ∑ p ∈ S_block i T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 2)
    (WF_i := μ_s ^ 2 * (∑ p ∈ S_block i T, (‖v_F p‖ + ‖w_F p‖) ^ 2))
    (cross_i := 4 * |lam| * |μ_s| * ∑ p ∈ S_block i T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖))
    hci_huge hX1 hd_le hlamR hcross (by simpa only [hΔ_eq] using htail_exp)
  have hpref := tail_bump_and_deriv_prefactors_le hci (abs_nonneg _) hIi_card
  refine ⟨?_, ?_⟩
  · have hb := block_tail_grid_sum_bump_le (S_block i T) hSi (v_x (T_j j T) δ) (w_x (T_j j T) δ) v_F w_F
      (R_u := 10 * c_bfh i T + 1) (a_tail := 4 * Real.pi * Δ_i ^ 8) (E_err := 2 * (c_bfh i T) ^ (-(4 : ℤ)))
      hΔ10 hX1 ha_nn I_i hIi_bdd hsmall (by simpa only [hΔ_eq] using hE_pair.1)
    dsimp only at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by simpa only [hΔ_eq] using hpref.1) hZ_nn)
  · have hd := block_tail_grid_sum_deriv_le (S_block i T) hSi (v_x (T_j j T) δ) (w_x (T_j j T) δ) v_F w_F
      (R_u := 10 * c_bfh i T + 1) (a_tail := 4 * Real.pi * Δ_i ^ 8) (E_deriv := 2 * (c_bfh i T) ^ (-(2 : ℤ)))
      hΔ10 ha_nn I_i hIi_bdd hsmall (by simpa only [hΔ_eq] using hE_pair.2)
    dsimp only at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (by simpa only [hΔ_eq] using hpref.2) hZ_nn)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `inv_sum_pow_le_four_blockVar` on `{2}` with `v = 1, w = 1`. -/
example :
    ∑ _p ∈ ({2} : Finset ℕ), (‖(1 : ℂ)‖ + ‖(1 : ℂ)‖) ^ 2 ≤
      4 * blockVar ({2} : Finset ℕ) (fun _ => 1) (fun _ => 1) :=
  inv_sum_pow_le_four_blockVar {2} (fun _ => 1) (fun _ => 1)

end MicroWindow.SeamAB
