/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.SeamACumulant
import MicroWindow.SeamAB.Prop32RatShift
import Mathlib.Tactic

/-!
# companion Seam (a) — Rational Shift Bound for `H = F^q · ∏ D_i(Y_i - u_i)` (`SeamARatShift`)

100% pure-Mathlib discrete RH `ratShift` bound for **Proposition 3.3 / Seam (a)** (`S01` §2
step 2, `(2.9)`, `this-series`, Wave 2A-2), consuming
`F141MicroWindow.moment_to_exp_and_split_identity` (parts 1–3) and `primeBlock_flip_diff_bound`:
1. `abs_pow_sub_pow_le`: algebraic `|(y + h)^{2q} - (y - h)^{2q}| ≤ 4 q |h| (|y| + |h|)^{2q - 1}`.
2. `seam_a_ratDiag_le_exp_sum`: `ratDiag ≤ (2q / (e μ))^{2q} (∏ Eb_+ + ∏ Eb_-)`.
3. `seam_a_corr_k1_block_le`: single-prime `k = 1` symmetrized product-split bound yielding the
   exact `e² μ ‖v_F p‖ (∏ Eb_+ + ∏ Eb_-)` + `e ‖v_j p‖ (Ed_+ ∏_{i≠r} Eb_+ + Ed_- ∏_{i≠r} Eb_-)` pieces.
4. `seam_a_ratShift_pointwise_bound`: full `|ratShift X₁ X₂ c_H|` bound ready to feed directly
   into `multiscale_sigma_grid_collapse` at `μ_s = ±μ`!
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open MicroWindow.Core
open MicroWindow.RationalMVT
open MicroWindow.SeamC
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 1. Algebraic Power-Difference Bound & `ratDiag` Moment-to-Exponential Bound -/

private lemma norm_fourier_k1 (k : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier k x‖ = 1 := by
  have h1 : ((‖fourier k x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← fourier_neg, ← fourier_add]; simp
  have h2 : ‖fourier k x‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (fourier k x)]

/-- Purely algebraic difference bound: for `q ≥ 1` and all `y, h ∈ ℝ`,
`|(y + h)^{2q} - (y - h)^{2q}| ≤ 4 q |h| (|y| + |h|)^{2q - 1}`. -/
lemma abs_pow_sub_pow_le (y h : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    |(y + h) ^ (2 * q) - (y - h) ^ (2 * q)| ≤ 4 * (q : ℝ) * |h| * (|y| + |h|) ^ (2 * q - 1) := by
  have hfac : (y + h) ^ (2 * q) - (y - h) ^ (2 * q) =
      ((y + h) - (y - h)) * ∑ k ∈ Finset.range (2 * q), (y + h) ^ k * (y - h) ^ (2 * q - 1 - k) := by
    rw [mul_comm ((y + h) - (y - h))]; exact (geom_sum₂_mul (y + h) (y - h) (2 * q)).symm
  rw [hfac, show (y + h) - (y - h) = 2 * h by ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum_le : |∑ k ∈ Finset.range (2 * q), (y + h) ^ k * (y - h) ^ (2 * q - 1 - k)| ≤
      (2 * (q : ℝ)) * (|y| + |h|) ^ (2 * q - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ k ∈ Finset.range (2 * q),
        |(y + h) ^ k * (y - h) ^ (2 * q - 1 - k)| ≤ (|y| + |h|) ^ (2 * q - 1) := fun k hk => by
      have hlt : k < 2 * q := Finset.mem_range.mp hk
      rw [abs_mul, abs_pow, abs_pow]
      have h1 : |y + h| ^ k ≤ (|y| + |h|) ^ k := pow_le_pow_left₀ (abs_nonneg _) (abs_add_le y h) k
      have h2 : |y - h| ^ (2 * q - 1 - k) ≤ (|y| + |h|) ^ (2 * q - 1 - k) :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_sub y h) _
      refine (mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) (by positivity)).trans_eq ?_
      rw [← pow_add, show k + (2 * q - 1 - k) = 2 * q - 1 by omega]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * |h| by positivity)
  linarith only [hmul, show 2 * |h| * (2 * (q : ℝ) * (|y| + |h|) ^ (2 * q - 1)) =
    4 * (q : ℝ) * |h| * (|y| + |h|) ^ (2 * q - 1) by ring]

/-- Pointwise norm-squared identity for `F^q · ∏ D_i(Y_i - u_i)`. -/
lemma norm_sq_prod_Fpow_blockBumps {ι : Type*} [Fintype ι] {α : Type*}
    (F : α → ℝ) (q : ℕ) (Y : ι → α → ℝ) (u Δ X : ι → ℝ) (a : α) :
    ‖(((F a : ℝ) : ℂ) ^ q) * ∏ i : ι, (((bfhBumpPoly (Δ i) (X i)).eval (Y i a - u i) : ℝ) : ℂ)‖ ^ 2 =
      (F a) ^ (2 * q) * ∏ i : ι, (bfhBumpSq (Δ i) (X i)).eval (Y i a - u i) := by
  rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, ← pow_mul, mul_comm q 2, pow_mul, sq_abs, ← pow_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, bfhBumpSq_eval]

/-- **Moment-to-Exponential Bound on `ratDiag` for `H = F^q · ∏ D_i(Y_i - u_i)`:**
Factors over the `ℓ` disjoint blocks `S i` into `Eb_+` and `Eb_-`. -/
theorem seam_a_ratDiag_le_exp_sum {ℓ M X₁ X₂ q : ℕ}
    (hM : max X₁ X₂ ≤ M) (c_H : ℕ × ℕ → ℂ) (hq : 1 ≤ q) {μ : ℝ} (hμ : 0 < μ)
    (S : Fin ℓ → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo M)
    (hdisj : ∀ i₁ i₂ : Fin ℓ, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂))
    (v w v_F w_F : ℕ → ℂ) (u Δ X : Fin ℓ → ℝ)
    (hH_norm_sq : ∀ ω : SteinhausSpace M,
      ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 =
        (∑ i : Fin ℓ, steinhausPrimeBlockSum M (S i) (hS i) v_F w_F ω) ^ (2 * q) *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hS i) v w ω - u i)) :
    let Ŷ : Fin ℓ → SteinhausSpace M → ℝ := fun i => steinhausPrimeBlockSum M (S i) (hS i) v w
    let F_i : Fin ℓ → SteinhausSpace M → ℝ := fun i => steinhausPrimeBlockSum M (S i) (hS i) v_F w_F
    let Eb_pos : Fin ℓ → ℝ := fun i =>
      ∫ ω : SteinhausSpace M, Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i) ∂(steinhausMeasure M)
    let Eb_neg : Fin ℓ → ℝ := fun i =>
      ∫ ω : SteinhausSpace M, Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i) ∂(steinhausMeasure M)
    ratDiag X₁ X₂ c_H ≤
      ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) * (∏ i : Fin ℓ, Eb_pos i + ∏ i : Fin ℓ, Eb_neg i) := by
  intro Ŷ F_i Eb_pos Eb_neg
  rw [← steinhaus_second_moment hM c_H]
  set C_mom : ℝ := ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q)
  have hC_nn : 0 ≤ C_mom := by positivity
  have hpt : ∀ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 ≤
      C_mom * (∏ i : Fin ℓ, (Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) +
        ∏ i : Fin ℓ, (Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i))) := fun ω => by
    rw [hH_norm_sq ω]
    have hpow : (∑ i : Fin ℓ, F_i i ω) ^ (2 * q) ≤
        C_mom * (Real.exp (μ * ∑ i : Fin ℓ, F_i i ω) + Real.exp ((-μ) * ∑ i : Fin ℓ, F_i i ω)) := by
      have h1 : (∑ i : Fin ℓ, F_i i ω) ^ (2 * q) = |∑ i : Fin ℓ, F_i i ω| ^ (2 * q) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [h1]
      have h2 := moment_to_exp_and_split_identity.1 |∑ i : Fin ℓ, F_i i ω| μ q (abs_nonneg _) hμ hq
      have h3 : Real.exp (μ * |∑ i : Fin ℓ, F_i i ω|) ≤
          Real.exp (μ * ∑ i : Fin ℓ, F_i i ω) + Real.exp ((-μ) * ∑ i : Fin ℓ, F_i i ω) := by
        rcases le_or_gt 0 (∑ i : Fin ℓ, F_i i ω) with h | h
        · rw [abs_of_nonneg h]; linarith only [Real.exp_pos ((-μ) * ∑ i : Fin ℓ, F_i i ω)]
        · rw [abs_of_neg h, show μ * -(∑ i : Fin ℓ, F_i i ω) = (-μ) * ∑ i : Fin ℓ, F_i i ω by ring]
          linarith only [Real.exp_pos (μ * ∑ i : Fin ℓ, F_i i ω)]
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hC_nn)
    have hprod_pos : Real.exp (μ * ∑ i : Fin ℓ, F_i i ω) * ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i) =
        ∏ i : Fin ℓ, (Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) := by
      rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    have hprod_neg : Real.exp ((-μ) * ∑ i : Fin ℓ, F_i i ω) * ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i) =
        ∏ i : Fin ℓ, (Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) := by
      rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    have hmul := mul_le_mul_of_nonneg_right hpow
      (Finset.prod_nonneg (s := Finset.univ) fun (i : Fin ℓ) _ => bfhBumpSq_nonneg (Δ i) (X i) (Ŷ i ω - u i))
    refine hmul.trans_eq ?_; rw [mul_assoc, add_mul, hprod_pos, hprod_neg]
  have hint_lhs : Integrable (fun ω => ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2) (steinhausMeasure M) := by
    have hcont : Continuous (fun ω => (∑ i : Fin ℓ, F_i i ω) ^ (2 * q) *
        ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) :=
      ((continuous_finset_sum_ab _ _ fun i _ => continuous_steinhausPrimeBlockSum (S i) (hS i) v_F w_F).pow _).mul
        (continuous_finset_prod_ab _ _ fun i _ => ((bfhBumpSq (Δ i) (X i)).continuous.comp
          ((continuous_steinhausPrimeBlockSum (S i) (hS i) v w).sub continuous_const)))
    have hfun : (fun ω => ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2) = fun ω =>
        (∑ i : Fin ℓ, F_i i ω) ^ (2 * q) * ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i) := funext hH_norm_sq
    rw [hfun]; exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_pos : Integrable (fun ω => ∏ i : Fin ℓ, (Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)))
      (steinhausMeasure M) :=
    (continuous_finset_prod_ab _ _ fun i _ => (Real.continuous_exp.comp (continuous_const.mul
      (continuous_steinhausPrimeBlockSum (S i) (hS i) v_F w_F))).mul ((bfhBumpSq (Δ i) (X i)).continuous.comp
        ((continuous_steinhausPrimeBlockSum (S i) (hS i) v w).sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_neg : Integrable (fun ω => ∏ i : Fin ℓ, (Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)))
      (steinhausMeasure M) :=
    (continuous_finset_prod_ab _ _ fun i _ => (Real.continuous_exp.comp (continuous_const.mul
      (continuous_steinhausPrimeBlockSum (S i) (hS i) v_F w_F))).mul ((bfhBumpSq (Δ i) (X i)).continuous.comp
        ((continuous_steinhausPrimeBlockSum (S i) (hS i) v w).sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le : ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 ∂(steinhausMeasure M) ≤
      C_mom * ((∫ ω : SteinhausSpace M, ∏ i : Fin ℓ, (Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) ∂(steinhausMeasure M)) +
        (∫ ω : SteinhausSpace M, ∏ i : Fin ℓ, (Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) ∂(steinhausMeasure M))) := by
    have h1 := MeasureTheory.integral_mono hint_lhs ((hint_pos.add hint_neg).const_mul C_mom) hpt
    have h2 : ∫ ω : SteinhausSpace M, C_mom *
        (∏ i : Fin ℓ, (Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) +
          ∏ i : Fin ℓ, (Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)))
        ∂(steinhausMeasure M) =
        C_mom * ((∫ ω : SteinhausSpace M, ∏ i : Fin ℓ, (Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) ∂(steinhausMeasure M)) +
          (∫ ω : SteinhausSpace M, ∏ i : Fin ℓ, (Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) ∂(steinhausMeasure M))) := by
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint_pos hint_neg]
    exact h1.trans_eq h2
  have hfact_pos : ∫ ω, ∏ i : Fin ℓ, (Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) ∂(steinhausMeasure M) =
      ∏ i : Fin ℓ, Eb_pos i :=
    steinhaus_multiblock_factorization S hdisj
      (fun i ω => Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i))
      (fun i ω₁ ω₂ h => by
        dsimp only [F_i, Ŷ]
        rw [steinhausPrimeBlockSum_depends_on (S i) (hS i) v_F w_F ω₁ ω₂ h,
          steinhausPrimeBlockSum_depends_on (S i) (hS i) v w ω₁ ω₂ h])
  have hfact_neg : ∫ ω, ∏ i : Fin ℓ, (Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) ∂(steinhausMeasure M) =
      ∏ i : Fin ℓ, Eb_neg i :=
    steinhaus_multiblock_factorization S hdisj
      (fun i ω => Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i))
      (fun i ω₁ ω₂ h => by
        dsimp only [F_i, Ŷ]
        rw [steinhausPrimeBlockSum_depends_on (S i) (hS i) v_F w_F ω₁ ω₂ h,
          steinhausPrimeBlockSum_depends_on (S i) (hS i) v w ω₁ ω₂ h])
  rwa [hfact_pos, hfact_neg] at hint_le

/-! ## 2. Single-Prime `k = 1` Symmetrized Product-Split Bound (`S01` `(2.9)`) -/

/-- Half-period shift bound for ONE prime `p ∈ S r` (`p > P₀`) on `SteinhausSpace M`,
consuming `moment_to_exp_and_split_identity` (parts 1–3) and `primeBlock_flip_diff_bound`! -/
theorem seam_a_corr_k1_block_le {ℓ M q : ℕ} (hq : 1 ≤ q) {μ : ℝ} (hμ : 0 < μ)
    (S : Fin ℓ → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo M)
    (hdisj : ∀ i₁ i₂ : Fin ℓ, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂))
    (v w v_F w_F : ℕ → ℂ) (u Δ X : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hX : ∀ i, 1 ≤ X i)
    {r : Fin ℓ} {p : {q : ℕ // q ∈ primesUpTo M}} (hpS : p.1 ∈ S r)
    (hv_small : 2 * ‖v p.1‖ ≤ (Δ r) ^ (-(4 : ℤ)))
    (hμF_small : μ * ‖v_F p.1‖ ≤ 1 / 2) :
    let Ŷ : Fin ℓ → SteinhausSpace M → ℝ := fun i => steinhausPrimeBlockSum M (S i) (hS i) v w
    let F_i : Fin ℓ → SteinhausSpace M → ℝ := fun i => steinhausPrimeBlockSum M (S i) (hS i) v_F w_F
    let Eb_pos : Fin ℓ → ℝ := fun i =>
      ∫ ω : SteinhausSpace M, Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i) ∂(steinhausMeasure M)
    let Eb_neg : Fin ℓ → ℝ := fun i =>
      ∫ ω : SteinhausSpace M, Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i) ∂(steinhausMeasure M)
    let Ed_pos : Fin ℓ → ℝ := fun i =>
      ∫ ω : SteinhausSpace M, Real.exp (μ * F_i i ω) * blockDerivEnv (Δ i) (X i) (Ŷ i ω - u i) ∂(steinhausMeasure M)
    let Ed_neg : Fin ℓ → ℝ := fun i =>
      ∫ ω : SteinhausSpace M, Real.exp ((-μ) * F_i i ω) * blockDerivEnv (Δ i) (X i) (Ŷ i ω - u i) ∂(steinhausMeasure M)
    |∫ ω : SteinhausSpace M,
        ((∑ i : Fin ℓ, F_i i ω) ^ (2 * q) * ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) *
          (fourier (1 : ℤ) (ω p)).re ∂(steinhausMeasure M)| ≤
      ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) *
        (Real.exp 2 * μ * ‖v_F p.1‖ * (∏ i : Fin ℓ, Eb_pos i + ∏ i : Fin ℓ, Eb_neg i) +
          Real.exp 1 * ‖v p.1‖ *
            ((∏ i ∈ Finset.univ.erase r, Eb_pos i) * Ed_pos r +
              (∏ i ∈ Finset.univ.erase r, Eb_neg i) * Ed_neg r)) := by
  intro Ŷ F_i Eb_pos Eb_neg Ed_pos Ed_neg
  let P := {q : ℕ // q ∈ primesUpTo M}
  let flip : SteinhausSpace M → SteinhausSpace M := fun ω => Function.update ω p (ω p + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
  have hflip_cont : Continuous flip := continuous_pi fun q => by
    dsimp only [flip]
    by_cases h : q = p
    · subst h; simp only [Function.update_self]; exact (continuous_apply q).add continuous_const
    · simp only [Function.update_of_ne h]; exact continuous_apply q
  have hflip_mp : MeasurePreserving flip (steinhausMeasure M) (steinhausMeasure M) := by
    let φ : P → AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := fun q x =>
      if q = p then x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else x
    have hφ_mp : ∀ q : P, MeasurePreserving (φ q) (@AddCircle.haarAddCircle (1 : ℝ) _) (@AddCircle.haarAddCircle (1 : ℝ) _) := fun q => by
      dsimp only [φ]; split_ifs
      · exact MeasureTheory.measurePreserving_add_right _ _
      · exact MeasurePreserving.id _
    have hpi := MeasureTheory.measurePreserving_pi _ _ hφ_mp
    have hfun : (fun ω : SteinhausSpace M => fun q => φ q (ω q)) = flip := by
      ext ω q; dsimp only [φ, flip]
      by_cases h : q = p
      · subst h; simp [Function.update_self]
      · simp [h]
    rw [← hfun]; exact hpi
  have hflip_invol : ∀ ω, flip (flip ω) = ω := fun ω => by
    ext q; dsimp only [flip]
    by_cases h : q = p
    · subst h; rw [Function.update_self, Function.update_self, add_assoc, ← QuotientAddGroup.mk_add]
      norm_num
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  have hflip_other : ∀ (i : Fin ℓ), i ≠ r → ∀ ω, Ŷ i (flip ω) = Ŷ i ω ∧ F_i i (flip ω) = F_i i ω := fun i hir ω => by
    have hnot : p.1 ∉ S i := fun hmem => Finset.disjoint_left.mp (hdisj i r hir) hmem hpS
    have hcoord : ∀ q : P, q.1 ∈ S i → flip ω q = ω q := fun q hq => by
      dsimp only [flip]
      have hne : q ≠ p := fun heq => hnot (heq ▸ hq)
      rw [Function.update_of_ne hne]
    exact ⟨steinhausPrimeBlockSum_depends_on (S i) (hS i) v w (flip ω) ω hcoord,
      steinhausPrimeBlockSum_depends_on (S i) (hS i) v_F w_F (flip ω) ω hcoord⟩
  have hflip_Fr : ∀ ω, ∃ y h_p : ℝ,
      ∑ i : Fin ℓ, F_i i ω = y + h_p ∧ ∑ i : Fin ℓ, F_i i (flip ω) = y - h_p ∧ |h_p| ≤ ‖v_F p.1‖ := fun ω => by
    set h_p : ℝ := (v_F p.1 * fourier (1 : ℤ) (ω p)).re
    set y : ℝ := (∑ i : Fin ℓ, F_i i ω) - h_p
    refine ⟨y, h_p, by ring, ?_, ?_⟩
    · have hsum_diff : (∑ i : Fin ℓ, F_i i (flip ω)) - (∑ i : Fin ℓ, F_i i ω) = -2 * h_p := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r (fun i _ hir => by rw [(hflip_other i hir ω).2, sub_self])
          (fun hr => absurd (Finset.mem_univ r) hr)]
        unfold F_i steinhausPrimeBlockSum
        rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨p.1, hpS⟩
          (fun q _ hqne => by
            have hne : (⟨q.1, hS r q.2⟩ : P) ≠ p := fun h => hqne (Subtype.ext (congrArg (fun x : P => x.1) h))
            dsimp only [flip]; rw [Function.update_of_ne hne, sub_self])
          (fun hp => absurd (Finset.mem_attach _ _) hp)]
        dsimp only [flip]
        have hpeq : (⟨p.1, hS r hpS⟩ : P) = p := Subtype.ext rfl
        rw [hpeq, Function.update_self, fourier_one_add_half', fourier_two_add_half]
        have hre : (v_F p.1 * -fourier (1 : ℤ) (ω p) + w_F p.1 * fourier (2 : ℤ) (ω p)).re -
            (v_F p.1 * fourier (1 : ℤ) (ω p) + w_F p.1 * fourier (2 : ℤ) (ω p)).re =
            -2 * (v_F p.1 * fourier (1 : ℤ) (ω p)).re := by
          rw [mul_neg, Complex.add_re, Complex.add_re, Complex.neg_re]; ring
        exact hre
      dsimp only [y]; linarith only [hsum_diff]
    · calc |h_p| ≤ ‖v_F p.1 * fourier (1 : ℤ) (ω p)‖ := Complex.abs_re_le_norm _
        _ = ‖v_F p.1‖ := by rw [norm_mul, norm_fourier_k1, mul_one]
  have hflip_Yr : ∀ ω, |Ŷ r (flip ω) - Ŷ r ω| ≤ 2 * ‖v p.1‖ := fun ω => by
    unfold Ŷ steinhausPrimeBlockSum
    rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨p.1, hpS⟩
      (fun q _ hqne => by
        have hne : (⟨q.1, hS r q.2⟩ : P) ≠ p := fun h => hqne (Subtype.ext (congrArg (fun x : P => x.1) h))
        dsimp only [flip]; rw [Function.update_of_ne hne, sub_self])
      (fun hp => absurd (Finset.mem_attach _ _) hp)]
    dsimp only [flip]
    have hpeq : (⟨p.1, hS r hpS⟩ : P) = p := Subtype.ext rfl
    rw [hpeq, Function.update_self, fourier_one_add_half', fourier_two_add_half]
    have hre : (v p.1 * -fourier (1 : ℤ) (ω p) + w p.1 * fourier (2 : ℤ) (ω p)).re -
        (v p.1 * fourier (1 : ℤ) (ω p) + w p.1 * fourier (2 : ℤ) (ω p)).re =
        -2 * (v p.1 * fourier (1 : ℤ) (ω p)).re := by
      rw [mul_neg, Complex.add_re, Complex.add_re, Complex.neg_re]; ring
    rw [hre, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |(v p.1 * fourier (1 : ℤ) (ω p)).re| ≤ ‖v p.1‖ := by
      calc _ ≤ ‖v p.1 * fourier (1 : ℤ) (ω p)‖ := Complex.abs_re_le_norm _
        _ = ‖v p.1‖ := by rw [norm_mul, norm_fourier_k1, mul_one]
    linarith only [h1]
  -- Symmetrize the integral under `ω ↦ flip ω`
  let A_fn : SteinhausSpace M → ℝ := fun ω => (∑ i : Fin ℓ, F_i i ω) ^ (2 * q)
  let B_fn : SteinhausSpace M → ℝ := fun ω => (bfhBumpSq (Δ r) (X r)).eval (Ŷ r ω - u r)
  let Rest : SteinhausSpace M → ℝ := fun ω => ∏ i ∈ Finset.univ.erase r, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)
  have hRest_flip : ∀ ω, Rest (flip ω) = Rest ω := fun ω =>
    Finset.prod_congr rfl fun i hi => by rw [(hflip_other i (Finset.mem_erase.mp hi).1 ω).1]
  have hRest_nn : ∀ ω, 0 ≤ Rest ω := fun ω => Finset.prod_nonneg fun _ _ => bfhBumpSq_nonneg _ _ _
  have hF_prod : ∀ ω, ((∑ i : Fin ℓ, F_i i ω) ^ (2 * q) * ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) =
      Rest ω * (A_fn ω * B_fn ω) := fun ω => by
    dsimp only [A_fn, B_fn, Rest]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]; ring
  have hcos_flip : ∀ ω : SteinhausSpace M, (fourier (1 : ℤ) (flip ω p)).re = -(fourier (1 : ℤ) (ω p)).re := fun ω => by
    dsimp only [flip]; rw [Function.update_self, fourier_one_add_half', Complex.neg_re]
  have hcos_bdd : ∀ ω : SteinhausSpace M, |(fourier (1 : ℤ) (ω p)).re| ≤ 1 := fun ω => by
    calc |(fourier (1 : ℤ) (ω p)).re| ≤ ‖fourier (1 : ℤ) (ω p)‖ := Complex.abs_re_le_norm _
      _ = 1 := norm_fourier_k1 1 (ω p)
  let integrand : SteinhausSpace M → ℝ := fun ω => Rest ω * (A_fn ω * B_fn ω) * (fourier (1 : ℤ) (ω p)).re
  have hcont_int : Continuous integrand := by
    have h1 : Continuous Rest := continuous_finset_prod_ab _ _ fun i _ =>
      (bfhBumpSq (Δ i) (X i)).continuous.comp ((continuous_steinhausPrimeBlockSum (S i) (hS i) v w).sub continuous_const)
    have h2 : Continuous A_fn := (continuous_finset_sum_ab _ _ fun i _ => continuous_steinhausPrimeBlockSum (S i) (hS i) v_F w_F).pow _
    have h3 : Continuous B_fn := (bfhBumpSq (Δ r) (X r)).continuous.comp ((continuous_steinhausPrimeBlockSum (S r) (hS r) v w).sub continuous_const)
    have h4 : Continuous (fun ω : SteinhausSpace M => (fourier (1 : ℤ) (ω p)).re) :=
      Complex.continuous_re.comp ((fourier (1 : ℤ)).continuous.comp (continuous_apply p))
    exact (h1.mul (h2.mul h3)).mul h4
  have hint : Integrable integrand (steinhausMeasure M) :=
    hcont_int.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_flip : Integrable (fun ω => integrand (flip ω)) (steinhausMeasure M) :=
    (hcont_int.comp hflip_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let eFlip : MeasurableEquiv (SteinhausSpace M) (SteinhausSpace M) :=
    { toFun := flip, invFun := flip, left_inv := hflip_invol, right_inv := hflip_invol,
      measurable_toFun := hflip_cont.measurable, measurable_invFun := hflip_cont.measurable }
  have hsym_eq : ∫ ω, integrand ω ∂(steinhausMeasure M) =
      (1 / 2 : ℝ) * ∫ ω, Rest ω * (A_fn ω * B_fn ω - A_fn (flip ω) * B_fn (flip ω)) * (fourier (1 : ℤ) (ω p)).re
        ∂(steinhausMeasure M) := by
    have hcomp : ∫ ω, integrand (flip ω) ∂(steinhausMeasure M) = ∫ ω, integrand ω ∂(steinhausMeasure M) :=
      hflip_mp.integral_comp eFlip.measurableEmbedding integrand
    have hadd : ∫ ω, (integrand ω + integrand (flip ω)) ∂(steinhausMeasure M) =
        2 * ∫ ω, integrand ω ∂(steinhausMeasure M) := by
      rw [MeasureTheory.integral_add hint hint_flip, hcomp]; ring
    have hpt_add : ∀ ω, integrand ω + integrand (flip ω) =
        Rest ω * (A_fn ω * B_fn ω - A_fn (flip ω) * B_fn (flip ω)) * (fourier (1 : ℤ) (ω p)).re := fun ω => by
      dsimp only [integrand]; rw [hRest_flip ω, hcos_flip ω]; ring
    simp_rw [hpt_add] at hadd; linarith only [hadd]
  simp_rw [hF_prod]
  change |∫ ω, integrand ω ∂(steinhausMeasure M)| ≤ _
  rw [hsym_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  -- Pointwise split bound via `moment_to_exp_and_split_identity` (1–3) + `primeBlock_flip_diff_bound`
  set C_mom : ℝ := ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q)
  have hC_nn : 0 ≤ C_mom := by positivity
  let G_exp : SteinhausSpace M → ℝ := fun ω =>
    Real.exp (μ * ∑ i : Fin ℓ, F_i i ω) + Real.exp ((-μ) * ∑ i : Fin ℓ, F_i i ω)
  have hG_nn : ∀ ω, 0 ≤ G_exp ω := fun ω => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hpt_split : ∀ ω,
      |Rest ω * (A_fn ω * B_fn ω - A_fn (flip ω) * B_fn (flip ω)) * (fourier (1 : ℤ) (ω p)).re| ≤
      C_mom * (Real.exp 2 * μ * ‖v_F p.1‖ * Rest ω * (G_exp ω * B_fn ω + G_exp (flip ω) * B_fn (flip ω)) +
        2 * Real.exp 1 * ‖v p.1‖ * Rest ω * G_exp ω * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r)) := fun ω => by
    obtain ⟨y, h_p, hFp, hFm, hhp⟩ := hflip_Fr ω
    have hsplit := moment_to_exp_and_split_identity.2.2.1 (A_fn ω) (A_fn (flip ω)) (B_fn ω) (B_fn (flip ω))
    have hA_nn : ∀ ω', 0 ≤ A_fn ω' := fun ω' => by dsimp only [A_fn]; rw [pow_mul]; positivity
    have htri : |A_fn ω * B_fn ω - A_fn (flip ω) * B_fn (flip ω)| ≤
        |A_fn ω - A_fn (flip ω)| * ((B_fn ω + B_fn (flip ω)) / 2) +
        ((A_fn ω + A_fn (flip ω)) / 2) * |B_fn ω - B_fn (flip ω)| := by
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg (add_nonneg (bfhBumpSq_nonneg _ _ _) (bfhBumpSq_nonneg _ _ _)) (by norm_num)),
        abs_of_nonneg (div_nonneg (add_nonneg (hA_nn ω) (hA_nn (flip ω))) (by norm_num))]
    have ht_exp_p : Real.exp (μ * (|y| + |h_p|)) ≤ Real.exp 1 * G_exp ω := by
      have hle : |y| + |h_p| ≤ |y + h_p| + 2 * |h_p| := by
        have h1 : |y| - |h_p| ≤ |y + h_p| := by
          have := abs_add_le (y + h_p) (-h_p); rw [add_neg_cancel_right, abs_neg] at this; linarith only [this]
        linarith only [h1]
      have h2μ : μ * (2 * |h_p|) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hhp hμ.le; linarith only [this, hμF_small]
      have h1 : Real.exp (μ * (|y| + |h_p|)) ≤ Real.exp 1 * Real.exp (μ * |y + h_p|) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hm := mul_le_mul_of_nonneg_left hle hμ.le; linarith only [hm, h2μ]
      have h2 : Real.exp (μ * |y + h_p|) ≤ G_exp ω := by
        dsimp only [G_exp]; rw [hFp]
        rcases le_or_gt 0 (y + h_p) with h | h
        · rw [abs_of_nonneg h]; linarith only [Real.exp_pos ((-μ) * (y + h_p))]
        · rw [abs_of_neg h, show μ * -(y + h_p) = (-μ) * (y + h_p) by ring]
          linarith only [Real.exp_pos (μ * (y + h_p))]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le)
    have ht_exp_m : Real.exp (μ * (|y| + |h_p|)) ≤ Real.exp 1 * G_exp (flip ω) := by
      have hle : |y| + |h_p| ≤ |y - h_p| + 2 * |h_p| := by
        have h1 : |y| - |h_p| ≤ |y - h_p| := by
          have := abs_add_le (y - h_p) h_p; rw [sub_add_cancel] at this; linarith only [this]
        linarith only [h1]
      have h2μ : μ * (2 * |h_p|) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hhp hμ.le; linarith only [this, hμF_small]
      have h1 : Real.exp (μ * (|y| + |h_p|)) ≤ Real.exp 1 * Real.exp (μ * |y - h_p|) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hm := mul_le_mul_of_nonneg_left hle hμ.le; linarith only [hm, h2μ]
      have h2 : Real.exp (μ * |y - h_p|) ≤ G_exp (flip ω) := by
        dsimp only [G_exp]; rw [hFm]
        rcases le_or_gt 0 (y - h_p) with h | h
        · rw [abs_of_nonneg h]; linarith only [Real.exp_pos ((-μ) * (y - h_p))]
        · rw [abs_of_neg h, show μ * -(y - h_p) = (-μ) * (y - h_p) by ring]
          linarith only [Real.exp_pos (μ * (y - h_p))]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le)
    have hterm1 : |A_fn ω - A_fn (flip ω)| * ((B_fn ω + B_fn (flip ω)) / 2) ≤
        C_mom * (Real.exp 2 * μ * ‖v_F p.1‖ * (G_exp ω * B_fn ω + G_exp (flip ω) * B_fn (flip ω))) := by
      have hd1 : |A_fn ω - A_fn (flip ω)| ≤ 4 * (q : ℝ) * |h_p| * (|y| + |h_p|) ^ (2 * q - 1) := by
        dsimp only [A_fn]; rw [hFp, hFm]; exact abs_pow_sub_pow_le y h_p hq
      have hd2 := moment_to_exp_and_split_identity.2.1 (|y| + |h_p|) |h_p| μ q (by positivity) (abs_nonneg _) hμ hq
      have hd3 : |A_fn ω - A_fn (flip ω)| ≤ 2 * Real.exp 1 * μ * ‖v_F p.1‖ * C_mom * Real.exp (μ * (|y| + |h_p|)) :=
        (hd1.trans hd2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhp (by positivity)) hC_nn) (Real.exp_pos _).le)
      have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      have hBp : |A_fn ω - A_fn (flip ω)| * (B_fn ω / 2) ≤
          C_mom * (Real.exp 2 * μ * ‖v_F p.1‖ * (G_exp ω * B_fn ω)) := by
        have h1 := mul_le_mul_of_nonneg_right
          (hd3.trans (mul_le_mul_of_nonneg_left ht_exp_p (show 0 ≤ 2 * Real.exp 1 * μ * ‖v_F p.1‖ * C_mom by positivity)))
          (show (0 : ℝ) ≤ B_fn ω / 2 from div_nonneg (bfhBumpSq_nonneg (Δ r) (X r) (Ŷ r ω - u r)) (by norm_num))
        refine h1.trans_eq ?_; rw [← he2]; ring
      have hBm : |A_fn ω - A_fn (flip ω)| * (B_fn (flip ω) / 2) ≤
          C_mom * (Real.exp 2 * μ * ‖v_F p.1‖ * (G_exp (flip ω) * B_fn (flip ω))) := by
        have h1 := mul_le_mul_of_nonneg_right
          (hd3.trans (mul_le_mul_of_nonneg_left ht_exp_m (show 0 ≤ 2 * Real.exp 1 * μ * ‖v_F p.1‖ * C_mom by positivity)))
          (show (0 : ℝ) ≤ B_fn (flip ω) / 2 from div_nonneg (bfhBumpSq_nonneg (Δ r) (X r) (Ŷ r (flip ω) - u r)) (by norm_num))
        refine h1.trans_eq ?_; rw [← he2]; ring
      have hadd := add_le_add hBp hBm
      linarith only [hadd, show |A_fn ω - A_fn (flip ω)| * ((B_fn ω + B_fn (flip ω)) / 2) =
        |A_fn ω - A_fn (flip ω)| * (B_fn ω / 2) + |A_fn ω - A_fn (flip ω)| * (B_fn (flip ω) / 2) by ring,
        show C_mom * (Real.exp 2 * μ * ‖v_F p.1‖ * (G_exp ω * B_fn ω)) +
          C_mom * (Real.exp 2 * μ * ‖v_F p.1‖ * (G_exp (flip ω) * B_fn (flip ω))) =
          C_mom * (Real.exp 2 * μ * ‖v_F p.1‖ * (G_exp ω * B_fn ω + G_exp (flip ω) * B_fn (flip ω))) by ring]
    have hterm2 : ((A_fn ω + A_fn (flip ω)) / 2) * |B_fn ω - B_fn (flip ω)| ≤
        C_mom * (2 * Real.exp 1 * ‖v p.1‖ * G_exp ω * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r)) := by
      have hAp : A_fn ω ≤ (|y| + |h_p|) ^ (2 * q) := by
        dsimp only [A_fn]; rw [hFp, pow_mul, ← sq_abs, ← pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le y h_p) (2 * q)
      have hAm : A_fn (flip ω) ≤ (|y| + |h_p|) ^ (2 * q) := by
        dsimp only [A_fn]; rw [hFm, pow_mul, ← sq_abs, ← pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub y h_p) (2 * q)
      have hA_avg : (A_fn ω + A_fn (flip ω)) / 2 ≤ C_mom * (Real.exp 1 * G_exp ω) := by
        have h1 : (A_fn ω + A_fn (flip ω)) / 2 ≤ (|y| + |h_p|) ^ (2 * q) := by linarith only [hAp, hAm]
        exact h1.trans ((moment_to_exp_and_split_identity.1 (|y| + |h_p|) μ q (by positivity) hμ hq).trans
          (mul_le_mul_of_nonneg_left ht_exp_p hC_nn))
      have hB_diff : |B_fn ω - B_fn (flip ω)| ≤ 2 * ‖v p.1‖ * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r) := by
        have hflip_eq : flip ω = (fun q => if q = ⟨p.1, hS r hpS⟩ then ω q + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else ω q) := by
          ext q; dsimp only [flip]
          have hpeq : (⟨p.1, hS r hpS⟩ : P) = p := Subtype.ext rfl
          rw [hpeq]
          by_cases h : q = p
          · subst h; simp [Function.update_self]
          · simp [h]
        have h1 := primeBlock_flip_diff_bound (S r) (hS r) v w hpS (hΔ r) (hX r) hv_small (u r) ω
        dsimp only at h1; rw [← hflip_eq] at h1
        have hΔ48 : (2 : ℝ) * ((bfhBumpPoly (Δ r) (X r)).natDegree : ℝ) * (Δ r) ^ 4 * Real.exp (-(Δ r) ^ 2) ≤
            100 * ((bfhBumpPoly (Δ r) (X r)).natDegree : ℝ) * (Δ r) ^ 8 * Real.exp (-(Δ r) ^ 2) := by
          have hΔ1 : (1 : ℝ) ≤ (Δ r) ^ 4 := one_le_pow₀ (by linarith only [hΔ r])
          have h48 : (Δ r) ^ 4 ≤ (Δ r) ^ 8 := by nlinarith [pow_nonneg (by linarith only [hΔ r] : (0 : ℝ) ≤ Δ r) 4]
          have hnn : 0 ≤ ((bfhBumpPoly (Δ r) (X r)).natDegree : ℝ) * Real.exp (-(Δ r) ^ 2) := by positivity
          nlinarith
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        unfold blockDerivEnv; linarith
      exact (mul_le_mul hA_avg hB_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [abs_mul, abs_mul, abs_of_nonneg (hRest_nn ω)]
    have h1 := mul_le_mul_of_nonneg_left (hcos_bdd ω)
      (mul_nonneg (hRest_nn ω) (abs_nonneg (A_fn ω * B_fn ω - A_fn (flip ω) * B_fn (flip ω))))
    rw [mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hterm1 hterm2)) (hRest_nn ω)
    exact (h1.trans h2).trans_eq (by ring)
  -- Integrate the pointwise bound and factor over disjoint blocks
  have hcont_G : Continuous G_exp :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum_ab Finset.univ
        (fun i : Fin ℓ => steinhausPrimeBlockSum M (S i) (hS i) v_F w_F)
        fun i _ => continuous_steinhausPrimeBlockSum (S i) (hS i) v_F w_F))).add
      (Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum_ab Finset.univ
        (fun i : Fin ℓ => steinhausPrimeBlockSum M (S i) (hS i) v_F w_F)
        fun i _ => continuous_steinhausPrimeBlockSum (S i) (hS i) v_F w_F)))
  have hcont_Rest : Continuous Rest := continuous_finset_prod_ab _ _ fun i _ =>
    (bfhBumpSq (Δ i) (X i)).continuous.comp ((continuous_steinhausPrimeBlockSum (S i) (hS i) v w).sub continuous_const)
  have hcont_B : Continuous B_fn :=
    (bfhBumpSq (Δ r) (X r)).continuous.comp ((continuous_steinhausPrimeBlockSum (S r) (hS r) v w).sub continuous_const)
  have hint_t1p : Integrable (fun ω => Rest ω * (G_exp ω * B_fn ω)) (steinhausMeasure M) :=
    (hcont_Rest.mul (hcont_G.mul hcont_B)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_t1m : Integrable (fun ω => Rest ω * (G_exp (flip ω) * B_fn (flip ω))) (steinhausMeasure M) := by
    have hfun : (fun ω => Rest ω * (G_exp (flip ω) * B_fn (flip ω))) = fun ω => (fun x => Rest x * (G_exp x * B_fn x)) (flip ω) := by
      ext ω; dsimp only; rw [hRest_flip ω]
    rw [hfun]
    exact ((hcont_Rest.mul (hcont_G.mul hcont_B)).comp hflip_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmeas_d : Measurable (fun ω => blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r)) := by
    have hcont_d : Continuous (fun ω => Ŷ r ω - u r) :=
      (continuous_steinhausPrimeBlockSum (S r) (hS r) v w).sub continuous_const
    unfold blockDerivEnv
    exact ((measurable_const.ite (hcont_d.measurable measurableSet_Icc) measurable_const).add measurable_const).add
      ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hcont_d.measurable.abs.add measurable_const)))).ite
        (hcont_d.measurable (measurableSet_lt measurable_const measurable_abs)) measurable_const)
  have hint_t2 : Integrable (fun ω => Rest ω * G_exp ω * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r)) (steinhausMeasure M) := by
    have hcont_d : Continuous (fun ω => Ŷ r ω - u r) :=
      (continuous_steinhausPrimeBlockSum (S r) (hS r) v w).sub continuous_const
    have hbdd_R : ∃ C, ∀ ω, |Rest ω * G_exp ω| ≤ C := by
      obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ (hcont_Rest.mul hcont_G).continuousOn
      exact ⟨C, fun ω => hC ω (Set.mem_univ ω)⟩
    obtain ⟨CR, hCR⟩ := hbdd_R
    have hcont_exp : Continuous (fun ω => Real.exp (4 * Real.pi * (Δ r) ^ 8 * (|Ŷ r ω - u r| + 1))) :=
      Real.continuous_exp.comp (continuous_const.mul (hcont_d.abs.add continuous_const))
    have hdom : Integrable (fun ω => |CR| * (800 * (Δ r) ^ 12 +
        100 * ((bfhBumpPoly (Δ r) (X r)).natDegree : ℝ) * (Δ r) ^ 8 * Real.exp (-(Δ r) ^ 2) +
        16 * Real.pi * (Δ r) ^ 40 * Real.exp (4 * Real.pi * (Δ r) ^ 8 * (|Ŷ r ω - u r| + 1)))) (steinhausMeasure M) :=
      (continuous_const.mul (continuous_const.add (continuous_const.mul hcont_exp))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine hdom.mono' (((hcont_Rest.mul hcont_G).measurable.mul hmeas_d).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (blockDerivEnv_nonneg _ _ _)]
    have hCR_le : |Rest ω * G_exp ω| ≤ |CR| := (hCR ω).trans (le_abs_self CR)
    have hΔr_pos : 0 < Δ r := by linarith only [hΔ r]
    have hd_le : blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r) ≤ 800 * (Δ r) ^ 12 +
        100 * ((bfhBumpPoly (Δ r) (X r)).natDegree : ℝ) * (Δ r) ^ 8 * Real.exp (-(Δ r) ^ 2) +
        16 * Real.pi * (Δ r) ^ 40 * Real.exp (4 * Real.pi * (Δ r) ^ 8 * (|Ŷ r ω - u r| + 1)) := by
      unfold blockDerivEnv
      have h1 : (if Ŷ r ω - u r ∈ Set.Icc (-3 * (Δ r) ^ (-4 : ℤ)) ((Δ r)⁻¹ + 3 * (Δ r) ^ (-4 : ℤ)) then 800 * (Δ r) ^ 12 else 0) ≤
          800 * (Δ r) ^ 12 := by split_ifs <;> [exact le_rfl; exact mul_nonneg (by norm_num) (pow_nonneg hΔr_pos.le 12)]
      have h3 : (if X r - 1 < |Ŷ r ω - u r| then 16 * Real.pi * (Δ r) ^ 40 * Real.exp (4 * Real.pi * (Δ r) ^ 8 * (|Ŷ r ω - u r| + 1)) else 0) ≤
          16 * Real.pi * (Δ r) ^ 40 * Real.exp (4 * Real.pi * (Δ r) ^ 8 * (|Ŷ r ω - u r| + 1)) := by
        split_ifs <;> [exact le_rfl; positivity]
      linarith only [h1, h3]
    exact mul_le_mul hCR_le hd_le (blockDerivEnv_nonneg _ _ _) (abs_nonneg CR)
  have h1m_eq : ∫ ω, Rest ω * (G_exp (flip ω) * B_fn (flip ω)) ∂(steinhausMeasure M) =
      ∫ ω, Rest ω * (G_exp ω * B_fn ω) ∂(steinhausMeasure M) := by
    have hfun : (fun ω => Rest ω * (G_exp (flip ω) * B_fn (flip ω))) = fun ω => (fun x => Rest x * (G_exp x * B_fn x)) (flip ω) := by
      ext ω; dsimp only; rw [hRest_flip ω]
    rw [hfun]; exact hflip_mp.integral_comp eFlip.measurableEmbedding (fun x => Rest x * (G_exp x * B_fn x))
  have hfact_t1 : ∫ ω, Rest ω * (G_exp ω * B_fn ω) ∂(steinhausMeasure M) =
      ∏ i : Fin ℓ, Eb_pos i + ∏ i : Fin ℓ, Eb_neg i := by
    have hrew : ∀ ω, Rest ω * (G_exp ω * B_fn ω) =
        ∏ i : Fin ℓ, (Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) +
        ∏ i : Fin ℓ, (Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) := fun ω => by
      have hprod_B : Rest ω * B_fn ω = ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i) := by
        dsimp only [Rest, B_fn]
        rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun i => (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) (Finset.mem_univ r)]
      have hrearr : Rest ω * (G_exp ω * B_fn ω) = G_exp ω * (Rest ω * B_fn ω) := by ring
      rw [hrearr, hprod_B]; dsimp only [G_exp]; rw [add_mul]
      congr 1 <;> [rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib];
        rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]]
    simp_rw [hrew]
    have hp_int : Integrable (fun ω => ∏ i : Fin ℓ, (Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i))) (steinhausMeasure M) :=
      (continuous_finset_prod_ab _ _ fun i _ => (Real.continuous_exp.comp (continuous_const.mul (continuous_steinhausPrimeBlockSum (S i) (hS i) v_F w_F))).mul
        ((bfhBumpSq (Δ i) (X i)).continuous.comp ((continuous_steinhausPrimeBlockSum (S i) (hS i) v w).sub continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hn_int : Integrable (fun ω => ∏ i : Fin ℓ, (Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i))) (steinhausMeasure M) :=
      (continuous_finset_prod_ab _ _ fun i _ => (Real.continuous_exp.comp (continuous_const.mul (continuous_steinhausPrimeBlockSum (S i) (hS i) v_F w_F))).mul
        ((bfhBumpSq (Δ i) (X i)).continuous.comp ((continuous_steinhausPrimeBlockSum (S i) (hS i) v w).sub continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_add hp_int hn_int]
    congr 1
    · exact steinhaus_multiblock_factorization S hdisj
        (fun i ω => Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i))
        (fun i ω₁ ω₂ h => by dsimp only [F_i, Ŷ]; rw [steinhausPrimeBlockSum_depends_on (S i) (hS i) v_F w_F ω₁ ω₂ h, steinhausPrimeBlockSum_depends_on (S i) (hS i) v w ω₁ ω₂ h])
    · exact steinhaus_multiblock_factorization S hdisj
        (fun i ω => Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i))
        (fun i ω₁ ω₂ h => by dsimp only [F_i, Ŷ]; rw [steinhausPrimeBlockSum_depends_on (S i) (hS i) v_F w_F ω₁ ω₂ h, steinhausPrimeBlockSum_depends_on (S i) (hS i) v w ω₁ ω₂ h])
  have hfact_t2 : ∫ ω, Rest ω * G_exp ω * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r) ∂(steinhausMeasure M) =
      (∏ i ∈ Finset.univ.erase r, Eb_pos i) * Ed_pos r + (∏ i ∈ Finset.univ.erase r, Eb_neg i) * Ed_neg r := by
    let g_p : Fin ℓ → SteinhausSpace M → ℝ := fun i ω =>
      if i = r then Real.exp (μ * F_i i ω) * blockDerivEnv (Δ i) (X i) (Ŷ i ω - u i)
      else Real.exp (μ * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)
    let g_n : Fin ℓ → SteinhausSpace M → ℝ := fun i ω =>
      if i = r then Real.exp ((-μ) * F_i i ω) * blockDerivEnv (Δ i) (X i) (Ŷ i ω - u i)
      else Real.exp ((-μ) * F_i i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)
    have hrew : ∀ ω, Rest ω * G_exp ω * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r) =
        ∏ i : Fin ℓ, g_p i ω + ∏ i : Fin ℓ, g_n i ω := fun ω => by
      have hp_eq : ∏ i : Fin ℓ, g_p i ω = Rest ω * Real.exp (μ * ∑ i : Fin ℓ, F_i i ω) * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        have h1 : g_p r ω = Real.exp (μ * F_i r ω) * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r) := by simp [g_p]
        have h2 : ∏ i ∈ Finset.univ.erase r, g_p i ω =
            (∏ i ∈ Finset.univ.erase r, Real.exp (μ * F_i i ω)) * Rest ω := by
          dsimp only [Rest]; rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i hi => by simp [g_p, (Finset.mem_erase.mp hi).1]
        rw [h1, h2, Finset.mul_sum, Real.exp_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]; ring
      have hn_eq : ∏ i : Fin ℓ, g_n i ω = Rest ω * Real.exp ((-μ) * ∑ i : Fin ℓ, F_i i ω) * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        have h1 : g_n r ω = Real.exp ((-μ) * F_i r ω) * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r) := by simp [g_n]
        have h2 : ∏ i ∈ Finset.univ.erase r, g_n i ω =
            (∏ i ∈ Finset.univ.erase r, Real.exp ((-μ) * F_i i ω)) * Rest ω := by
          dsimp only [Rest]; rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i hi => by simp [g_n, (Finset.mem_erase.mp hi).1]
        rw [h1, h2, Finset.mul_sum, Real.exp_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]; ring
      rw [hp_eq, hn_eq]; dsimp only [G_exp]; ring
    have hint_gp : Integrable (fun ω => ∏ i : Fin ℓ, g_p i ω) (steinhausMeasure M) := by
      refine hint_t2.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
      · have h_meas : ∀ i : Fin ℓ, Measurable (g_p i) := fun i => by
          dsimp only [g_p]; split_ifs with hi
          · subst hi
            exact (Real.continuous_exp.comp (continuous_const.mul (continuous_steinhausPrimeBlockSum (S i) (hS i) v_F w_F))).measurable.mul hmeas_d
          · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_steinhausPrimeBlockSum (S i) (hS i) v_F w_F))).mul
              ((bfhBumpSq (Δ i) (X i)).continuous.comp ((continuous_steinhausPrimeBlockSum (S i) (hS i) v w).sub continuous_const))).measurable
        exact (Finset.measurable_prod Finset.univ fun i _ => h_meas i).aestronglyMeasurable
      · have hnn : 0 ≤ ∏ i : Fin ℓ, g_p i ω := Finset.prod_nonneg fun i _ => by
          dsimp only [g_p]; split_ifs <;> [exact mul_nonneg (Real.exp_pos _).le (blockDerivEnv_nonneg _ _ _);
            exact mul_nonneg (Real.exp_pos _).le (bfhBumpSq_nonneg _ _ _)]
        have hnn2 : 0 ≤ ∏ i : Fin ℓ, g_n i ω := Finset.prod_nonneg fun i _ => by
          dsimp only [g_n]; split_ifs <;> [exact mul_nonneg (Real.exp_pos _).le (blockDerivEnv_nonneg _ _ _);
            exact mul_nonneg (Real.exp_pos _).le (bfhBumpSq_nonneg _ _ _)]
        rw [Real.norm_of_nonneg hnn, hrew ω]
        linarith only [hnn2]
    have hint_gn : Integrable (fun ω => ∏ i : Fin ℓ, g_n i ω) (steinhausMeasure M) := by
      have heq : (fun ω => ∏ i : Fin ℓ, g_n i ω) = fun ω => Rest ω * G_exp ω * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r) - ∏ i : Fin ℓ, g_p i ω := by
        ext ω; linarith only [hrew ω]
      rw [heq]; exact hint_t2.sub hint_gp
    simp_rw [hrew]; rw [MeasureTheory.integral_add hint_gp hint_gn]
    have hfp := steinhaus_multiblock_factorization S hdisj g_p (fun i ω₁ ω₂ h => by
        dsimp only [g_p, F_i, Ŷ]; split_ifs <;>
          rw [steinhausPrimeBlockSum_depends_on (S i) (hS i) v_F w_F ω₁ ω₂ h,
            steinhausPrimeBlockSum_depends_on (S i) (hS i) v w ω₁ ω₂ h])
    have hfn := steinhaus_multiblock_factorization S hdisj g_n (fun i ω₁ ω₂ h => by
        dsimp only [g_n, F_i, Ŷ]; split_ifs <;>
          rw [steinhausPrimeBlockSum_depends_on (S i) (hS i) v_F w_F ω₁ ω₂ h,
            steinhausPrimeBlockSum_depends_on (S i) (hS i) v w ω₁ ω₂ h])
    rw [hfp, hfn, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have hp1 : (∫ ω, g_p r ω ∂(steinhausMeasure M)) = Ed_pos r := by simp [g_p, Ed_pos]
    have hn1 : (∫ ω, g_n r ω ∂(steinhausMeasure M)) = Ed_neg r := by simp [g_n, Ed_neg]
    have hp2 : ∏ i ∈ Finset.univ.erase r, ∫ ω, g_p i ω ∂(steinhausMeasure M) = ∏ i ∈ Finset.univ.erase r, Eb_pos i :=
      Finset.prod_congr rfl fun i hi => by simp [g_p, (Finset.mem_erase.mp hi).1, Eb_pos]
    have hn2 : ∏ i ∈ Finset.univ.erase r, ∫ ω, g_n i ω ∂(steinhausMeasure M) = ∏ i ∈ Finset.univ.erase r, Eb_neg i :=
      Finset.prod_congr rfl fun i hi => by simp [g_n, (Finset.mem_erase.mp hi).1, Eb_neg]
    rw [hp1, hn1, hp2, hn2]; ring
  -- Combine integral inequalities
  have hint_t1s : Integrable (fun ω => Rest ω * (G_exp ω * B_fn ω) + Rest ω * (G_exp (flip ω) * B_fn (flip ω))) (steinhausMeasure M) :=
    hint_t1p.add hint_t1m
  have hint_r1 : Integrable (fun ω => (Real.exp 2 * μ * ‖v_F p.1‖) * (Rest ω * (G_exp ω * B_fn ω) + Rest ω * (G_exp (flip ω) * B_fn (flip ω)))) (steinhausMeasure M) :=
    hint_t1s.const_mul _
  have hint_r2 : Integrable (fun ω => (2 * Real.exp 1 * ‖v p.1‖) * (Rest ω * G_exp ω * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r))) (steinhausMeasure M) :=
    hint_t2.const_mul _
  have hint_rhs : Integrable (fun ω => C_mom * (Real.exp 2 * μ * ‖v_F p.1‖ * Rest ω * (G_exp ω * B_fn ω + G_exp (flip ω) * B_fn (flip ω)) +
      2 * Real.exp 1 * ‖v p.1‖ * Rest ω * G_exp ω * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r))) (steinhausMeasure M) :=
    ((hint_r1.add hint_r2).const_mul C_mom).congr (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring)
  have hint_lhs_abs : Integrable (fun ω => |Rest ω * (A_fn ω * B_fn ω - A_fn (flip ω) * B_fn (flip ω)) * (fourier (1 : ℤ) (ω p)).re|) (steinhausMeasure M) :=
    ((hint.add hint_flip).abs).congr (Filter.Eventually.of_forall fun ω => by
      dsimp only [Pi.add_apply, integrand]; rw [hRest_flip ω, hcos_flip ω]; congr 1; ring)
  have hint_abs := (MeasureTheory.abs_integral_le_integral_abs).trans
    (MeasureTheory.integral_mono hint_lhs_abs hint_rhs hpt_split)
  have hrhs_eval : ∫ ω, C_mom * (Real.exp 2 * μ * ‖v_F p.1‖ * Rest ω * (G_exp ω * B_fn ω + G_exp (flip ω) * B_fn (flip ω)) +
      2 * Real.exp 1 * ‖v p.1‖ * Rest ω * G_exp ω * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r)) ∂(steinhausMeasure M) =
      2 * (C_mom * (Real.exp 2 * μ * ‖v_F p.1‖ * (∏ i : Fin ℓ, Eb_pos i + ∏ i : Fin ℓ, Eb_neg i) +
        Real.exp 1 * ‖v p.1‖ * ((∏ i ∈ Finset.univ.erase r, Eb_pos i) * Ed_pos r +
          (∏ i ∈ Finset.univ.erase r, Eb_neg i) * Ed_neg r))) := by
    have hrew : (fun ω => C_mom * (Real.exp 2 * μ * ‖v_F p.1‖ * Rest ω * (G_exp ω * B_fn ω + G_exp (flip ω) * B_fn (flip ω)) +
        2 * Real.exp 1 * ‖v p.1‖ * Rest ω * G_exp ω * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r))) =
        fun ω => C_mom * ((Real.exp 2 * μ * ‖v_F p.1‖) * (Rest ω * (G_exp ω * B_fn ω) + Rest ω * (G_exp (flip ω) * B_fn (flip ω))) +
          (2 * Real.exp 1 * ‖v p.1‖) * (Rest ω * G_exp ω * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u r))) := by ext ω; ring
    rw [hrew, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hint_r1 hint_r2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add hint_t1p hint_t1m, h1m_eq, hfact_t1, hfact_t2]
    ring
  rw [hrhs_eval] at hint_abs
  linarith only [hint_abs]


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `abs_pow_sub_pow_le` at `y = 2, h = 1, q = 1`. -/
example : |((2 : ℝ) + 1) ^ (2 * 1) - ((2 : ℝ) - 1) ^ (2 * 1)| ≤
    4 * (1 : ℝ) * |(1 : ℝ)| * (|(2 : ℝ)| + |(1 : ℝ)|) ^ (2 * 1 - 1) :=
  abs_pow_sub_pow_le 2 1 le_rfl

end MicroWindow.SeamAB
