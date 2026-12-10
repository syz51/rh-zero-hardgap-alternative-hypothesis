/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Localization.LocalizedProp51Aux
import MicroWindow.RationalMVT.RatLG_Expand
import Mathlib.Tactic

/-!
# companion Localization — Single-Block Gaussian Bounds & Localized Multi-Block `ratShift` Bound

100% pure-Mathlib single-block tilted Gaussian bounds and complete prime-power shift decomposition
for Proposition 3.2 (`S01` Prop. 2.2) (`this-series`, Wave 2A-1):
1. `blockLocalGaussian`, `blockBumpUpper`, `blockDerivUpper`: explicit Gaussian local small-ball
   and Hoeffding-tail envelopes for a single prime block.
2. `single_block_gaussian_bump_bound`: `E_r[P(Ŷ - u)] ≤ blockBumpUpper`.
3. `single_block_gaussian_deriv_bound`: `|E_r[P(Ŷ - u) Re(e(ω_p))]| ≤ ‖v p‖ * blockDerivUpper`.
4. `norm_sq_prod_Q_bumps`: `‖Q̂ * ∏_i D_i(Ŷ_i - u_i)‖² = ‖Q̂‖² * ∏_i P_i(Ŷ_i - u_i)`.
5. `ratShift_localized_product_bound`: complete `ratShift` decomposition (`k ≥ 2`, `k = 1` small
   primes `p ≤ P₀`, `k = 1` homogeneous/disjoint vanishing, `k = 1` large block primes
   `p ∈ S_m, p > P₀` via `steinhaus_multiblock_tilt_factorization` + Lemma 3.1 MVT).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT

namespace MicroWindow.Localization

noncomputable section

/-! ## 1. Single-Block Gaussian Bump & Prime-Shift Derivative Bounds -/

/-- Explicit tilted Gaussian local small-ball factor for a single prime block `S` at target `u`. -/
def blockLocalGaussian (S : Finset ℕ) (v : ℕ → ℂ) (B_max σ u : ℝ) : ℝ :=
  (Real.pi ^ 2 * max 1 (2 * B_max) * Real.sqrt Real.pi) *
    Real.exp (2 + |u / σ ^ 2| + |u / σ ^ 2| ^ 3 / 2 * (∑ p ∈ S, ‖v p‖ ^ 3)) *
    σ⁻¹ * Real.exp (-u ^ 2 / (2 * σ ^ 2))

/-- Explicit single-block bump upper bound (active tilted Gaussian + off-support + Hoeffding tail). -/
def blockBumpUpper (S : Finset ℕ) (v : ℕ → ℂ) (Δ X B_max σ u a : ℝ) : ℝ :=
  (1 + 5 * Real.exp (-Δ ^ 2 / 2)) * blockLocalGaussian S v B_max σ u +
    Real.exp (-Δ ^ 2) +
    8 * Δ ^ 32 * Real.exp ((4 * Real.pi * Δ ^ 8 + a) * |u| - a * (2 * X) +
      (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * (2 * σ ^ 2))

/-- Explicit single-block derivative upper bound from Lemma 3.1 + tilted Gaussian + Hoeffding tail. -/
def blockDerivUpper (S : Finset ℕ) (v : ℕ → ℂ) (Δ X B_max σ u a : ℝ) : ℝ :=
  800 * Δ ^ 12 * blockLocalGaussian S v B_max σ u +
    2 * ((bfhBumpPoly Δ X).natDegree : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
    32 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
      Real.exp ((4 * Real.pi * Δ ^ 8 + a) * |u| - a * (X - 1) +
        (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * (2 * σ ^ 2))

lemma blockLocalGaussian_nonneg (S : Finset ℕ) (v : ℕ → ℂ) (B_max : ℝ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    0 ≤ blockLocalGaussian S v B_max σ u := by
  unfold blockLocalGaussian
  have hmax : (0 : ℝ) ≤ max 1 (2 * B_max) := le_trans zero_le_one (le_max_left _ _)
  positivity

lemma blockBumpUpper_nonneg (S : Finset ℕ) (v : ℕ → ℂ) {Δ X B_max σ : ℝ}
    (hΔ : 10 ≤ Δ) (hσ : 0 < σ) (u a : ℝ) :
    0 ≤ blockBumpUpper S v Δ X B_max σ u a := by
  unfold blockBumpUpper
  have h1 := blockLocalGaussian_nonneg S v B_max hσ u
  have hΔ0 : 0 ≤ Δ := by linarith
  positivity

lemma blockDerivUpper_nonneg (S : Finset ℕ) (v : ℕ → ℂ) {Δ X B_max σ : ℝ}
    (hΔ : 10 ≤ Δ) (hσ : 0 < σ) (u a : ℝ) :
    0 ≤ blockDerivUpper S v Δ X B_max σ u a := by
  unfold blockDerivUpper
  have h1 := blockLocalGaussian_nonneg S v B_max hσ u
  have hΔ0 : 0 ≤ Δ := by linarith
  positivity

private lemma delta_inv_bounds {Δ : ℝ} (hΔ : 10 ≤ Δ) :
    Δ ^ (-4 : ℤ) ≤ 1 / 10000 ∧ Δ⁻¹ ≤ 1 / 10 := by
  refine ⟨?_, by rw [one_div]; exact inv_anti₀ (by norm_num) hΔ⟩
  rw [zpow_neg]; norm_cast
  have h1 : (10000 : ℝ) ≤ Δ ^ 4 := by
    have : (10 : ℝ) ^ 4 ≤ Δ ^ 4 := pow_le_pow_left₀ (by norm_num) hΔ 4
    linarith [show (10 : ℝ) ^ 4 = 10000 by norm_num]
  rw [one_div]; exact inv_anti₀ (by norm_num) h1

private lemma single_block_window_le_gaussian {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v : ℕ → ℂ) {c₁ c₂ B_max σ u : ℝ} (hc₁ : -1 ≤ c₁) (hc₂ : c₂ ≤ 1)
    (hBmax : 0 < B_max) (hσ : 0 < σ) (hbdd : ∀ p ∈ S, ‖v p‖ ≤ B_max)
    (hvar : σ ^ 2 = (1 / 2 : ℝ) * ∑ p ∈ S, ‖v p‖ ^ 2) (hlam : |u / σ ^ 2| * B_max ≤ 1) :
    ∫ ω : SteinhausSpace M,
        (if steinhausPrimeRealSum M S hS v ω - u ∈ Set.Icc c₁ c₂ then (1 : ℝ) else 0)
        ∂(steinhausMeasure M) ≤ blockLocalGaussian S v B_max σ u := by
  have hŶ_cont := continuous_steinhausPrimeRealSum S hS v
  have hm1 : MeasurableSet {ω : SteinhausSpace M |
      steinhausPrimeRealSum M S hS v ω - u ∈ Set.Icc c₁ c₂} :=
    measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
  have hI1 : Integrable (fun ω : SteinhausSpace M =>
      if steinhausPrimeRealSum M S hS v ω - u ∈ Set.Icc c₁ c₂ then (1 : ℝ) else 0)
      (steinhausMeasure M) :=
    ((integrable_const (1 : ℝ)).indicator hm1).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hm2 : MeasurableSet {ω : SteinhausSpace M |
      steinhausPrimeRealSum M S hS v ω ∈ Set.Icc (u - ((1 : ℕ) : ℝ)) (u + ((1 : ℕ) : ℝ))} :=
    measurableSet_Icc.preimage hŶ_cont.measurable
  have hI2 : Integrable (fun ω : SteinhausSpace M =>
      if steinhausPrimeRealSum M S hS v ω ∈ Set.Icc (u - ((1 : ℕ) : ℝ)) (u + ((1 : ℕ) : ℝ))
        then (1 : ℝ) else 0) (steinhausMeasure M) :=
    ((integrable_const (1 : ℝ)).indicator hm2).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hpt : ∀ ω : SteinhausSpace M,
      (if steinhausPrimeRealSum M S hS v ω - u ∈ Set.Icc c₁ c₂ then (1 : ℝ) else 0) ≤
      (if steinhausPrimeRealSum M S hS v ω ∈ Set.Icc (u - ((1 : ℕ) : ℝ)) (u + ((1 : ℕ) : ℝ))
        then (1 : ℝ) else 0) := fun ω => by
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; rw [Nat.cast_one]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · exact zero_le_one
    · exact le_rfl
  have hmono := MeasureTheory.integral_mono hI1 hI2 hpt
  have hgauss := steinhaus_tilted_gaussian_local_bound S hS v hBmax hσ hbdd hvar hlam (m := 1) le_rfl
  refine hmono.trans (hgauss.trans_eq ?_)
  unfold blockLocalGaussian; simp only [Nat.cast_one, mul_one]; ring

/-- **Single-Block Tilted Gaussian Bump Expectation Bound:**
Combines `steinhaus_bump_expect_le`, `steinhaus_tilted_gaussian_local_bound` (at `m = 1`),
and `steinhaus_exp_tail_bound` for any `Δ ≥ 10, X ≥ 1, a ≥ 0`. -/
theorem single_block_gaussian_bump_bound {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v : ℕ → ℂ) {Δ X B_max σ u a : ℝ}
    (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) (hBmax : 0 < B_max) (hσ : 0 < σ) (ha : 0 ≤ a)
    (hbdd : ∀ p ∈ S, ‖v p‖ ≤ B_max)
    (hvar : σ ^ 2 = (1 / 2 : ℝ) * ∑ p ∈ S, ‖v p‖ ^ 2)
    (hlam : |u / σ ^ 2| * B_max ≤ 1) :
    ∫ ω : SteinhausSpace M,
        (bfhBumpSq Δ X).eval (steinhausPrimeRealSum M S hS v ω - u) ∂(steinhausMeasure M) ≤
      blockBumpUpper S v Δ X B_max σ u a := by
  have hbump := steinhaus_bump_expect_le S hS v hΔ hX u
  obtain ⟨hΔ4_le, hΔinv_le⟩ := delta_inv_bounds hΔ
  have hwin_sub := single_block_window_le_gaussian S hS v
    (c₁ := -Δ ^ (-4 : ℤ)) (c₂ := Δ⁻¹ + Δ ^ (-4 : ℤ)) (by linarith) (by linarith)
    hBmax hσ hbdd hvar hlam
  have htail := steinhaus_exp_tail_bound S hS v u (2 * X) (lam0 := 4 * Real.pi * Δ ^ 8) ha
  have hV_eq : ∑ p ∈ S, ‖v p‖ ^ 2 = 2 * σ ^ 2 := by linarith
  rw [hV_eq] at htail
  have h1_mul := mul_le_mul_of_nonneg_left hwin_sub (by positivity : 0 ≤ 1 + 5 * Real.exp (-Δ ^ 2 / 2))
  have h3_mul := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 4 * Δ ^ 32)
  unfold blockBumpUpper
  linarith

/-- **Single-Block Tilted Gaussian Prime-Shift Derivative Bound:**
Combines `prime_shift_block_mvt_bound`, `steinhaus_tilted_gaussian_local_bound` (at `m = 1`),
and `steinhaus_exp_tail_bound` for any `p ∈ S` with `2 ‖v p‖ ≤ Δ⁻⁴`. -/
theorem single_block_gaussian_deriv_bound {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v : ℕ → ℂ) {p : ℕ} (hp : p ∈ S) {Δ X B_max σ u a : ℝ}
    (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) (hBmax : 0 < B_max) (hσ : 0 < σ) (ha : 0 ≤ a)
    (hstep : 2 * ‖v p‖ ≤ Δ ^ (-4 : ℤ))
    (hbdd : ∀ q ∈ S, ‖v q‖ ≤ B_max)
    (hvar : σ ^ 2 = (1 / 2 : ℝ) * ∑ q ∈ S, ‖v q‖ ^ 2)
    (hlam : |u / σ ^ 2| * B_max ≤ 1) :
    |∫ ω : SteinhausSpace M,
        (bfhBumpSq Δ X).eval (steinhausPrimeRealSum M S hS v ω - u) *
          (fourier (1 : ℤ) (ω ⟨p, hS hp⟩)).re ∂(steinhausMeasure M)| ≤
      ‖v p‖ * blockDerivUpper S v Δ X B_max σ u a := by
  have hmvt := prime_shift_block_mvt_bound S hS v hp hΔ hX hstep u
  obtain ⟨hΔ4_le, hΔinv_le⟩ := delta_inv_bounds hΔ
  have hwin_sub := single_block_window_le_gaussian S hS v
    (c₁ := -3 * Δ ^ (-4 : ℤ)) (c₂ := Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) (by linarith) (by linarith)
    hBmax hσ hbdd hvar hlam
  have htail_pull :
      ∫ ω : SteinhausSpace M,
          (if X - 1 < |steinhausPrimeRealSum M S hS v ω - u|
            then Real.exp (4 * Real.pi * Δ ^ 8 * (|steinhausPrimeRealSum M S hS v ω - u| + 1)) else 0)
          ∂(steinhausMeasure M) =
      Real.exp (4 * Real.pi * Δ ^ 8) *
        ∫ ω : SteinhausSpace M,
          (if X - 1 < |steinhausPrimeRealSum M S hS v ω - u|
            then Real.exp (4 * Real.pi * Δ ^ 8 * |steinhausPrimeRealSum M S hS v ω - u|) else 0)
          ∂(steinhausMeasure M) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    split_ifs
    · rw [← Real.exp_add]; congr 1; ring
    · ring
  have htail := steinhaus_exp_tail_bound S hS v u (X - 1) (lam0 := 4 * Real.pi * Δ ^ 8) ha
  have hV_eq : ∑ q ∈ S, ‖v q‖ ^ 2 = 2 * σ ^ 2 := by linarith
  rw [hV_eq] at htail
  have htail2 :
      ∫ ω : SteinhausSpace M,
          (if X - 1 < |steinhausPrimeRealSum M S hS v ω - u|
            then Real.exp (4 * Real.pi * Δ ^ 8 * (|steinhausPrimeRealSum M S hS v ω - u| + 1)) else 0)
          ∂(steinhausMeasure M) ≤
        Real.exp (4 * Real.pi * Δ ^ 8) *
          (2 * Real.exp ((4 * Real.pi * Δ ^ 8 + a) * |u| - a * (X - 1) +
            (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * (2 * σ ^ 2))) := by
    rw [htail_pull]
    exact mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
  refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h1 := mul_le_mul_of_nonneg_left hwin_sub (by positivity : 0 ≤ 800 * Δ ^ 12)
  have h3 := mul_le_mul_of_nonneg_left htail2 (by positivity : 0 ≤ 16 * Real.pi * Δ ^ 40)
  unfold blockDerivUpper
  linarith

/-! ## 2. Complete Prime-Power Shift Bound for Localized Multi-Block Products -/

lemma norm_sq_prod_Q_bumps {ℓ M X_Q : ℕ} (q : ℕ → ℂ)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (v : Fin ℓ → ℕ → ℂ) (u Δ X : Fin ℓ → ℝ) (ω : SteinhausSpace M) :
    ‖steinhausDirichletPoly M X_Q q ω *
        ∏ i : Fin ℓ, (((bfhBumpPoly (Δ i) (X i)).eval
          (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) : ℝ) : ℂ)‖ ^ 2 =
      ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
        ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
          (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) := by
  rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold bfhBumpSq; rw [Polynomial.eval_pow]

private lemma norm_fourier_int (k : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier k x‖ = 1 := by
  have h1 : ((‖fourier k x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← fourier_neg, ← fourier_add]; simp
  have h2 : ‖fourier k x‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (fourier k x)]

private lemma corr_k1_eq_zero_of_outside_blocks {ℓ M X_Q q₀ : ℕ} (hXQM : X_Q ≤ M)
    (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (hhomQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
    (hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (v : Fin ℓ → ℕ → ℂ) (u Δ X : Fin ℓ → ℝ)
    {p : ℕ} (hpM : p ∈ primesUpTo M) (hout : ∀ m : Fin ℓ, p ∉ S m) :
    ∫ ω : SteinhausSpace M,
        (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i)) *
        (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re ∂(steinhausMeasure M) = 0 := by
  by_cases hpQ : p ∈ S_Q
  · have hrew : (fun ω : SteinhausSpace M =>
        (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i)) *
        (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re) =
        fun ω => (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 * (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re) *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) := by ext ω; ring
    rw [hrew, steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
      (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 * (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re)
      (fun ω₁ ω₂ h => by
        have hQeq : ‖steinhausDirichletPoly M X_Q q ω₁‖ ^ 2 = ‖steinhausDirichletPoly M X_Q q ω₂‖ ^ 2 :=
          steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ ω₁ ω₂ h
        dsimp only; rw [hQeq, h ⟨p, hpM⟩ hpQ])
      (fun i ω => (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i))
      (fun i ω₁ ω₂ h => by
        dsimp only; rw [steinhausPrimeRealSum_depends_on (S i) (hSM i) (v i) ω₁ ω₂ h]),
      homog_prime_shift_eq_zero hXQM q hhomQ hpM, zero_mul]
  · have hdisj_p : Disjoint (S_Q ∪ Finset.univ.biUnion S) {p} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_biUnion]
      push Not; exact ⟨hpQ, fun m _ => hout m⟩
    have hdepH : DependsOnPrimes M (S_Q ∪ Finset.univ.biUnion S)
        (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i)) := fun ω₁ ω₂ h => by
      have hQeq : ‖steinhausDirichletPoly M X_Q q ω₁‖ ^ 2 = ‖steinhausDirichletPoly M X_Q q ω₂‖ ^ 2 :=
        steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ ω₁ ω₂
          (fun q hq => h q (Finset.mem_union_left _ hq))
      dsimp only; rw [hQeq]
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      rw [steinhausPrimeRealSum_depends_on (S i) (hSM i) (v i) ω₁ ω₂
        (fun q hq => h q (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩)))]
    have hdep_f : DependsOnPrimes M {p} (fun ω => (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re) :=
      fun ω₁ ω₂ h => by dsimp only; rw [h ⟨p, hpM⟩ (Finset.mem_singleton_self _)]
    rw [steinhaus_integral_mul_of_disjoint_support hdisj_p hdepH hdep_f]
    have hmean0 : ∫ ω : SteinhausSpace M, (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re ∂(steinhausMeasure M) = 0 := by
      have hprod : ∀ ω : SteinhausSpace M, (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re =
          ∏ q : {q : ℕ // q ∈ primesUpTo M},
            (if q = ⟨p, hpM⟩ then (fourier (1 : ℤ) (ω q)).re else (1 : ℝ)) := fun ω => by
        rw [Finset.prod_eq_single ⟨p, hpM⟩]
        · simp
        · intro q _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hprod]
      unfold steinhausMeasure
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (q : {q : ℕ // q ∈ primesUpTo M}) (x : AddCircle (1 : ℝ)) =>
          if q = ⟨p, hpM⟩ then (fourier (1 : ℤ) x).re else (1 : ℝ))]
      rw [Finset.prod_eq_single ⟨p, hpM⟩]
      · simp only [↓reduceIte]
        have h1 := (haar_fourier_re_mean_and_var 1).1
        simpa only [one_mul] using h1
      · intro q _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmean0, mul_zero]

private lemma corr_k1_in_block_bound {ℓ M X_Q : ℕ}
    (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
    (hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (v : Fin ℓ → ℕ → ℂ) (u Δ X B_max σ a : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hX : ∀ i, 1 ≤ X i)
    (hBmax : ∀ i, 0 < B_max i) (hσ : ∀ i, 0 < σ i) (ha : ∀ i, 0 ≤ a i)
    (hbdd : ∀ i, ∀ p ∈ S i, ‖v i p‖ ≤ B_max i)
    (hvar : ∀ i, (σ i) ^ 2 = (1 / 2 : ℝ) * ∑ p ∈ S i, ‖v i p‖ ^ 2)
    (hlam : ∀ i, |u i / (σ i) ^ 2| * B_max i ≤ 1)
    {m : Fin ℓ} {p : ℕ} (hpS : p ∈ S m) (hstep : 2 * ‖v m p‖ ≤ (Δ m) ^ (-4 : ℤ)) :
    let E_Q := ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)
    |∫ ω : SteinhausSpace M,
        (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i)) *
        (fourier (1 : ℤ) (ω ⟨p, hSM m hpS⟩)).re ∂(steinhausMeasure M)| ≤
      E_Q * (∏ i ∈ Finset.univ.erase m,
          blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i)) *
        (‖v m p‖ * blockDerivUpper (S m) (v m) (Δ m) (X m) (B_max m) (σ m) (u m) (a m)) := by
  intro E_Q
  let hpM : p ∈ primesUpTo M := hSM m hpS
  have hEQ_nn : 0 ≤ E_Q := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hEP_nn : ∀ i : Fin ℓ, 0 ≤ ∫ ω, (bfhBumpSq (Δ i) (X i)).eval
      (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) ∂(steinhausMeasure M) := fun i =>
    MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _
  have hEP_le : ∀ i : Fin ℓ, ∫ ω, (bfhBumpSq (Δ i) (X i)).eval
      (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) ∂(steinhausMeasure M) ≤
      blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i) := fun i =>
    single_block_gaussian_bump_bound (S i) (hSM i) (v i) (hΔ i) (hX i) (hBmax i) (hσ i) (ha i)
      (hbdd i) (hvar i) (hlam i)
  have hrew : (fun ω : SteinhausSpace M =>
      (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
        ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
          (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i)) *
      (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re) =
      fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
        ∏ i : Fin ℓ, (if i = m then
          (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) *
            (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re
        else (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i)) := by
    ext ω
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have her : ∏ i ∈ Finset.univ.erase m,
          (if i = m then
            (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) *
              (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re
          else (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i)) =
        ∏ i ∈ Finset.univ.erase m,
          (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) :=
      Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [her]; simp only [↓reduceIte]; ring
  rw [hrew, steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
    (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2)
    (steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ)
    (fun i ω => if i = m then
      (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) *
        (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re
    else (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i))
    (fun i ω₁ ω₂ h => by
      dsimp only
      split_ifs with him
      · subst him; rw [steinhausPrimeRealSum_depends_on (S i) (hSM i) (v i) ω₁ ω₂ h, h ⟨p, hpM⟩ hpS]
      · rw [steinhausPrimeRealSum_depends_on (S i) (hSM i) (v i) ω₁ ω₂ h])]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
  have her2 : ∏ i ∈ Finset.univ.erase m,
        ∫ ω, (if i = m then
          (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) *
            (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re
        else (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i))
        ∂(steinhausMeasure M) =
      ∏ i ∈ Finset.univ.erase m, ∫ ω, (bfhBumpSq (Δ i) (X i)).eval
        (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) ∂(steinhausMeasure M) :=
    Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
  rw [her2]; simp only [↓reduceIte]
  rw [abs_mul, abs_mul, abs_of_nonneg hEQ_nn,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => hEP_nn i)]
  have hderiv := single_block_gaussian_deriv_bound (S m) (hSM m) (v m) hpS
    (hΔ m) (hX m) (hBmax m) (hσ m) (ha m) hstep (hbdd m) (hvar m) (hlam m)
  have hprod_le := Finset.prod_le_prod₀ (s := Finset.univ.erase m)
    (fun i _ => hEP_nn i) fun i _ => hEP_le i
  calc E_Q * (|∫ ω, (bfhBumpSq (Δ m) (X m)).eval
            (steinhausPrimeRealSum M (S m) (hSM m) (v m) ω - u m) *
            (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re ∂(steinhausMeasure M)| *
          ∏ i ∈ Finset.univ.erase m, ∫ ω, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) ∂(steinhausMeasure M))
      ≤ E_Q * ((‖v m p‖ * blockDerivUpper (S m) (v m) (Δ m) (X m) (B_max m) (σ m) (u m) (a m)) *
          ∏ i ∈ Finset.univ.erase m,
            blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hderiv hprod_le
          (Finset.prod_nonneg fun i _ => hEP_nn i) (mul_nonneg (norm_nonneg _)
            (blockDerivUpper_nonneg (S m) (v m) (hΔ m) (hσ m) (u m) (a m)))) hEQ_nn
    _ = E_Q * (∏ i ∈ Finset.univ.erase m,
            blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i)) *
          (‖v m p‖ * blockDerivUpper (S m) (v m) (Δ m) (X m) (B_max m) (σ m) (u m) (a m)) := by ring

/-- **Complete `ratShift` Bound for Localized Multi-Block Products (`ratShift_localized_product_bound`):**
Splits `ratShift X₁ X₂ c_H` into `k ≥ 2`, `k = 1, p ≤ P₀`, `k = 1, p > P₀, p ∉ ⋃ S_i` (`= 0`),
and `k = 1, p ∈ S_m, p > P₀` (Lemma 3.1 MVT + multi-block factorization). -/
theorem ratShift_localized_product_bound {ℓ M X_Q q₀ P₀ : ℕ}
    (hXQ : 1 ≤ X_Q) (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (hhomQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
    (B : Fin ℓ → ℕ) (hB : ∀ i, 1 ≤ B i) (hBM : ∀ i, B i ≤ M)
    (S : Fin ℓ → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo (B i))
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
    (hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (v : Fin ℓ → ℕ → ℂ) (u Δ X B_max σ a : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hX : ∀ i, 1 ≤ X i)
    (hBmax : ∀ i, 0 < B_max i) (hσ : ∀ i, 0 < σ i) (ha : ∀ i, 0 ≤ a i)
    (hbdd : ∀ i, ∀ p ∈ S i, ‖v i p‖ ≤ B_max i)
    (hvar : ∀ i, (σ i) ^ 2 = (1 / 2 : ℝ) * ∑ p ∈ S i, ‖v i p‖ ^ 2)
    (hlam : ∀ i, |u i / (σ i) ^ 2| * B_max i ≤ 1)
    (hstep : ∀ i, ∀ p ∈ S i, P₀ < p → 2 * ‖v i p‖ ≤ (Δ i) ^ (-4 : ℤ))
    (c_H : ℕ × ℕ → ℂ)
    (hM_big : max (X_Q * ∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree)
        (∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree) ≤ M)
    (hcH_st : ∀ ω : SteinhausSpace M,
      steinhausDirichletPoly M X_Q q ω *
        (∏ i : Fin ℓ, (((bfhBumpPoly (Δ i) (X i)).eval
          (steinhausPrimeRealSum M (S i) (fun _ hp => mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS i hp)).2⟩)
            (v i) ω - u i) : ℝ) : ℂ)) =
      steinhausRatPoly M (X_Q * ∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree)
        (∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree) c_H ω) :
    let N_prod := ∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree
    let X₁ := X_Q * N_prod
    let X₂ := N_prod
    let E_Q := ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)
    |ratShift X₁ X₂ c_H| ≤
      (1280 * Real.log (2 * (max X₁ X₂ : ℝ)) +
        ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) *
        (E_Q * ∏ i : Fin ℓ, blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i)) +
      E_Q * ∑ m : Fin ℓ,
        (∏ i ∈ Finset.univ.erase m,
          blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i)) *
        (∑ p ∈ (S m).filter (fun p => P₀ < p),
          (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖) *
        blockDerivUpper (S m) (v m) (Δ m) (X m) (B_max m) (σ m) (u m) (a m) := by
  intro N_prod X₁ X₂ E_Q
  let hSM : ∀ i, S i ⊆ primesUpTo M := fun i _ hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS i hp)).2⟩
  let U : Fin ℓ → ℝ := fun i => blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i)
  let W : Fin ℓ → ℝ := fun i => blockDerivUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i)
  have hN_pos : 1 ≤ N_prod := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (hB i)
  have hX₁_pos : 1 ≤ X₁ := Nat.mul_pos hXQ hN_pos
  have hmax_pos : 1 ≤ max X₁ X₂ := le_trans hX₁_pos (le_max_left _ _)
  have hXQM : X_Q ≤ M := (Nat.le_mul_of_pos_right X_Q hN_pos).trans ((le_max_left _ _).trans hM_big)
  have hEQ_nn : 0 ≤ E_Q := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hU_nn : ∀ i, 0 ≤ U i := fun i => blockBumpUpper_nonneg (S i) (v i) (hΔ i) (hσ i) (u i) (a i)
  have hW_nn : ∀ i, 0 ≤ W i := fun i => blockDerivUpper_nonneg (S i) (v i) (hΔ i) (hσ i) (u i) (a i)
  have hH_norm_sq : ∀ ω : SteinhausSpace M,
      ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 =
        ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) := fun ω => by
    rw [← hcH_st ω]; exact norm_sq_prod_Q_bumps q S hSM v u Δ X ω
  have hEH_le : ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 ∂(steinhausMeasure M) ≤
      E_Q * ∏ i : Fin ℓ, U i := by
    simp_rw [hH_norm_sq]
    rw [steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
      (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2)
      (steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ)
      (fun i ω => (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i))
      (fun i ω₁ ω₂ h => by dsimp only; rw [steinhausPrimeRealSum_depends_on (S i) (hSM i) (v i) ω₁ ω₂ h])]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _)
        fun i _ => single_block_gaussian_bump_bound (S i) (hSM i) (v i) (hΔ i) (hX i)
          (hBmax i) (hσ i) (ha i) (hbdd i) (hvar i) (hlam i)) hEQ_nn
  rw [ratShift_eq_steinhaus_sum hM_big c_H]
  let corr : {p : ℕ // p ∈ primesUpTo (max X₁ X₂)} → ℕ → ℝ := fun p k =>
    ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
      (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
        ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩)).re
      ∂(steinhausMeasure M)
  have hcorr_triv : ∀ (p : {p : ℕ // p ∈ primesUpTo (max X₁ X₂)}) (k : ℕ),
      |corr p k| ≤ E_Q * ∏ i : Fin ℓ, U i := fun p k => by
    have hnorm_eq : ∀ ω : SteinhausSpace M,
        ‖‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
          (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩)).re‖ ≤
        ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 := fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _)
        ((Complex.abs_re_le_norm _).trans_eq (norm_fourier_int (k : ℤ) _))
    have hint1 : Integrable (fun ω : SteinhausSpace M =>
        ‖‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
          (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩)).re‖)
        (steinhausMeasure M) :=
      (((continuous_steinhausRatPoly M X₁ X₂ c_H).norm.pow 2).mul
        (Complex.continuous_re.comp ((fourier (k : ℤ)).continuous.comp
          (continuous_apply (⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩ : {q : ℕ // q ∈ primesUpTo M}))))).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω : SteinhausSpace M => ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2)
        (steinhausMeasure M) :=
      ((continuous_steinhausRatPoly M X₁ X₂ c_H).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact ((MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hint1 hint2 hnorm_eq)).trans hEH_le
  have hsplit_p : ∀ p : {p : ℕ // p ∈ primesUpTo (max X₁ X₂)},
      |∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)),
          (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * corr p k| ≤
        (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| +
        (∑ k ∈ Finset.Icc 2 (Nat.log p.1 (X₁ * X₂)),
          Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * (E_Q * ∏ i : Fin ℓ, U i) := fun p => by
    have hp_pr := (mem_primesUpTo.mp p.2).2
    have hlog_nn : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    have hp_le : p.1 ≤ X₁ * X₂ := (mem_primesUpTo.mp p.2).1.trans
      (max_le (Nat.le_mul_of_pos_right X₁ hN_pos) (Nat.le_mul_of_pos_left X₂ hX₁_pos))
    have h1_le_log : 1 ≤ Nat.log p.1 (X₁ * X₂) :=
      Nat.le_log_of_pow_le hp_pr.one_lt (by simpa using hp_le)
    have hIcc_split : Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)) =
        insert 1 (Finset.Icc 2 (Nat.log p.1 (X₁ * X₂))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_split, Finset.sum_insert (by simp)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
        show (p.1 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt (p.1 : ℝ) by rw [Nat.cast_one, Real.sqrt_eq_rpow]]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
      exact mul_le_mul_of_nonneg_left (hcorr_triv p k)
        (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hsum_tri : |∑ p ∈ (primesUpTo (max X₁ X₂)).attach,
        ∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)),
          (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * corr p k| ≤
      (∑ p ∈ (primesUpTo (max X₁ X₂)).attach,
        (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) +
      (1280 * Real.log (2 * (max X₁ X₂ : ℝ))) * (E_Q * ∏ i : Fin ℓ, U i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => hsplit_p p).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hattach_eq := Finset.sum_attach (primesUpTo (max X₁ X₂))
      (fun p => ∑ k ∈ Finset.Icc 2 (Nat.log p (X₁ * X₂)), Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2))
    rw [hattach_eq]
    have hge2 := prime_shift_k_ge_two_sum_bound hmax_pos (X₁ * X₂)
    rw [Nat.cast_max] at hge2
    have hmul := mul_le_mul_of_nonneg_right hge2
      (mul_nonneg hEQ_nn (Finset.prod_nonneg (s := Finset.univ) fun i _ => hU_nn i))
    linarith
  let Pset := (primesUpTo (max X₁ X₂)).attach
  have hpart : ∑ p ∈ Pset, (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| =
      (∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) +
      (∑ p ∈ Pset.filter (fun p => P₀ < p.1), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) := by
    have h := (Finset.sum_filter_add_sum_filter_not Pset (fun p => p.1 ≤ P₀)
      (fun p => (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|)).symm
    rw [h]; congr 2; ext p; simp [not_le]
  have hsmall : ∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀),
        (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
      (∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * (E_Q * ∏ i : Fin ℓ, U i) := by
    have h1 : ∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀),
          (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
        (∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) *
          (E_Q * ∏ i : Fin ℓ, U i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcorr_triv p 1)
        (div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp p.2).2.one_lt.le))
          (Real.sqrt_nonneg _))
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hEQ_nn (Finset.prod_nonneg fun i _ => hU_nn i)))
    have himg : ∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ) =
        ∑ q ∈ (Pset.filter (fun p => p.1 ≤ P₀)).image Subtype.val, Real.log (q : ℝ) / Real.sqrt (q : ℝ) :=
      (Finset.sum_image (f := fun q : ℕ => Real.log (q : ℝ) / Real.sqrt (q : ℝ))
        (g := Subtype.val) fun _ _ _ _ h => Subtype.ext h).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hq).2.one_lt.le)) (Real.sqrt_nonneg _)
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact mem_primesUpTo.mpr ⟨(Finset.mem_filter.mp hp).2, (mem_primesUpTo.mp p.2).2⟩
  have hlarge : ∑ p ∈ Pset.filter (fun p => P₀ < p.1),
        (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
      E_Q * ∑ m : Fin ℓ, (∏ i ∈ Finset.univ.erase m, U i) *
        (∑ p ∈ (S m).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖) * W m := by
    calc ∑ p ∈ Pset.filter (fun p => P₀ < p.1), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|
        ≤ ∑ p ∈ Pset.filter (fun p => P₀ < p.1), ∑ m : Fin ℓ, (if p.1 ∈ S m then
            (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) *
              (E_Q * (∏ i ∈ Finset.univ.erase m, U i) * (‖v m p.1‖ * W m)) else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP0 : P₀ < p.1 := (Finset.mem_filter.mp hp).2
          have hnn : 0 ≤ Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp p.2).2.one_lt.le))
              (Real.sqrt_nonneg _)
          by_cases hex : ∃ m : Fin ℓ, p.1 ∈ S m
          · obtain ⟨m, hm⟩ := hex
            have hbd_m : |corr p 1| ≤ E_Q * (∏ i ∈ Finset.univ.erase m, U i) * (‖v m p.1‖ * W m) := by
              dsimp only [corr]; simp_rw [hH_norm_sq, Nat.cast_one]
              exact corr_k1_in_block_bound q S_Q hsuppQ S hSM hdisjQ hdisjS v u Δ X B_max σ a
                hΔ hX hBmax hσ ha hbdd hvar hlam hm (hstep m p.1 hm hpP0)
            have hsingle := Finset.single_le_sum (s := Finset.univ)
              (f := fun m' : Fin ℓ => if p.1 ∈ S m' then
                (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) *
                  (E_Q * (∏ i ∈ Finset.univ.erase m', U i) * (‖v m' p.1‖ * W m')) else 0)
              (fun m' _ => by
                split_ifs
                · exact mul_nonneg hnn (mul_nonneg (mul_nonneg hEQ_nn
                    (Finset.prod_nonneg fun i _ => hU_nn i)) (mul_nonneg (norm_nonneg _) (hW_nn m')))
                · exact le_rfl)
              (Finset.mem_univ m)
            simp only [hm, ↓reduceIte] at hsingle
            exact (mul_le_mul_of_nonneg_left hbd_m hnn).trans hsingle
          · push Not at hex
            have hzero : corr p 1 = 0 := by
              dsimp only [corr]; simp_rw [hH_norm_sq, Nat.cast_one]
              exact corr_k1_eq_zero_of_outside_blocks hXQM q S_Q hsuppQ hhomQ S hSM hdisjQ hdisjS
                v u Δ X (mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp p.2).1.trans hM_big,
                  (mem_primesUpTo.mp p.2).2⟩) hex
            rw [hzero, abs_zero, mul_zero]
            exact Finset.sum_nonneg fun m' _ => by simp [hex m']
      _ = ∑ m : Fin ℓ, ∑ p ∈ Pset.filter (fun p => P₀ < p.1), (if p.1 ∈ S m then
            (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) *
              (E_Q * (∏ i ∈ Finset.univ.erase m, U i) * (‖v m p.1‖ * W m)) else 0) := Finset.sum_comm
      _ ≤ E_Q * ∑ m : Fin ℓ, (∏ i ∈ Finset.univ.erase m, U i) *
            (∑ p ∈ (S m).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖) * W m := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m _ => ?_
          set Cm : ℝ := E_Q * (∏ i ∈ Finset.univ.erase m, U i) * W m
          have hCm_nn : 0 ≤ Cm := mul_nonneg (mul_nonneg hEQ_nn (Finset.prod_nonneg fun i _ => hU_nn i)) (hW_nn m)
          have hterm_eq : ∀ p ∈ Pset.filter (fun p => P₀ < p.1),
              (if p.1 ∈ S m then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) *
                (E_Q * (∏ i ∈ Finset.univ.erase m, U i) * (‖v m p.1‖ * W m)) else 0) =
              Cm * (if p.1 ∈ S m then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * ‖v m p.1‖ else 0) :=
            fun p _ => by split_ifs <;> dsimp only [Cm] <;> ring
          rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
          have hsub_sum : ∑ p ∈ Pset.filter (fun p => P₀ < p.1),
                (if p.1 ∈ S m then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * ‖v m p.1‖ else 0) ≤
              ∑ q ∈ (S m).filter (fun q => P₀ < q),
                (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * ‖v m q‖ := by
            rw [← Finset.sum_filter]
            have himg := (Finset.sum_image (s := (Pset.filter (fun p => P₀ < p.1)).filter (fun p => p.1 ∈ S m))
              (f := fun q : ℕ => (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * ‖v m q‖)
              (g := Subtype.val) fun _ _ _ _ h => Subtype.ext h).symm
            rw [himg]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ =>
              mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp (hS m (Finset.mem_filter.mp hq).1)).2.one_lt.le))
                (Real.sqrt_nonneg _)) (norm_nonneg _)
            intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
          calc Cm * ∑ p ∈ Pset.filter (fun p => P₀ < p.1),
                (if p.1 ∈ S m then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * ‖v m p.1‖ else 0)
              ≤ Cm * ∑ q ∈ (S m).filter (fun q => P₀ < q),
                (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * ‖v m q‖ :=
                mul_le_mul_of_nonneg_left hsub_sum hCm_nn
            _ = E_Q * ((∏ i ∈ Finset.univ.erase m, U i) *
                (∑ q ∈ (S m).filter (fun q => P₀ < q), (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * ‖v m q‖) * W m) := by
                dsimp only [Cm]; ring
  change |∑ p ∈ (primesUpTo (max X₁ X₂)).attach,
      ∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)),
        (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * corr p k| ≤ _
  linarith [hsum_tri, hpart, hsmall, hlarge]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `single_block_gaussian_bump_bound` instantiated on a genuine 1-prime block
`S = {2}`, `v 2 = 1`, `Δ = 10`, `X = 1`, `σ = 1 / √2`, `u = 0`, `a = 1`. -/
example :
    ∫ ω : SteinhausSpace 2,
        (bfhBumpSq 10 1).eval (steinhausPrimeRealSum 2 {2}
          (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
          (fun _ => 1) ω - 0) ∂(steinhausMeasure 2) ≤
      blockBumpUpper {2} (fun _ => 1) 10 1 1 (Real.sqrt (1 / 2)) 0 1 :=
  single_block_gaussian_bump_bound {2}
    (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
    (fun _ => 1) le_rfl le_rfl one_pos (Real.sqrt_pos.mpr (by norm_num)) zero_le_one
    (fun _ _ => by simp)
    (by rw [Real.sq_sqrt (by norm_num)]; simp)
    (by simp)

end MicroWindow.Localization
