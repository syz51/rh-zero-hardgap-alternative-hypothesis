/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.SeamAK1Flip
import Mathlib.Tactic

/-!
# companion Seam (a) — Master Pointwise `|ratShift|` Bound (`SeamARatShift`)

100% pure-Mathlib discrete RH `ratShift` bound for **Proposition 3.3 / Seam (a)** (`S01` §2
step 2, `(2.9)`, `this-series`, Wave 2A-2): aggregates `seam_a_corr_k1_block_le` over
all primes `p > P₀` and combines with `prime_shift_k_ge_two_sum_bound` and
`sum_small_primes_log_div_sqrt_le`.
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

/-! ## 3. Full Pointwise `|ratShift|` Bound for Seam (a) -/

/-- **Master Seam (a) `ratShift` Bound (`S01` §2 step 2):**
Bounds `|ratShift X₁ X₂ c_H|` for `H = F^q · ∏ D_i(Y_i - u_i)` directly in terms of
`Eb_pos`, `Eb_neg`, `Ed_pos`, `Ed_neg` — ready for `multiscale_sigma_grid_collapse` at `μ_s = ±μ`! -/
theorem seam_a_ratShift_pointwise_bound {ℓ M X₁ X₂ q : ℕ}
    (hM : max X₁ X₂ ≤ M) (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) (c_H : ℕ × ℕ → ℂ)
    (hq : 1 ≤ q) {μ : ℝ} (hμ : 0 < μ)
    (S : Fin ℓ → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo M)
    (hdisj : ∀ i₁ i₂ : Fin ℓ, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂))
    (v w v_F w_F : ℕ → ℂ) (u Δ X : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hX : ∀ i, 1 ≤ X i)
    (hH_norm_sq : ∀ ω : SteinhausSpace M,
      ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 =
        (∑ i : Fin ℓ, steinhausPrimeBlockSum M (S i) (hS i) v_F w_F ω) ^ (2 * q) *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hS i) v w ω - u i))
    (P₀ : ℕ)
    (hv_small : ∀ (i : Fin ℓ) (p : ℕ), p ∈ S i → P₀ < p → 2 * ‖v p‖ ≤ (Δ i) ^ (-(4 : ℤ)))
    (hμF_small : ∀ (i : Fin ℓ) (p : ℕ), p ∈ S i → P₀ < p → μ * ‖v_F p‖ ≤ 1 / 2) :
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
    |ratShift X₁ X₂ c_H| ≤
      (1280 * Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ)) +
        2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ))) * ratDiag X₁ X₂ c_H +
      ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) *
        (Real.exp 2 * μ * (∑ r : Fin ℓ, ∑ p ∈ S r, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖) *
            (∏ i : Fin ℓ, Eb_pos i + ∏ i : Fin ℓ, Eb_neg i) +
          Real.exp 1 * ∑ r : Fin ℓ,
            (∑ p ∈ S r, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v p‖) *
              ((∏ i ∈ Finset.univ.erase r, Eb_pos i) * Ed_pos r +
                (∏ i ∈ Finset.univ.erase r, Eb_neg i) * Ed_neg r)) := by
  intro Ŷ F_i Eb_pos Eb_neg Ed_pos Ed_neg
  rw [ratShift_eq_steinhaus_sum hM c_H]
  set M₀ := max X₁ X₂
  have hmax_pos : 1 ≤ M₀ := le_max_of_le_left hX₁
  have hdiag_nn : 0 ≤ ratDiag X₁ X₂ c_H := ratDiag_nonneg X₁ X₂ c_H
  set corr : {p : ℕ // p ∈ primesUpTo M₀} → ℕ → ℝ := fun p k =>
    ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
      (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
        ⟨(mem_primesUpTo.mp p.2).1.trans hM, (mem_primesUpTo.mp p.2).2⟩⟩)).re
      ∂(steinhausMeasure M)
  have hcorr_triv : ∀ p k, |corr p k| ≤ ratDiag X₁ X₂ c_H := fun p k => by
    have hnorm_eq : ∀ ω : SteinhausSpace M,
        ‖‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
          (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM, (mem_primesUpTo.mp p.2).2⟩⟩)).re‖ ≤
        ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 := fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _)
        ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))
    have hint1 : Integrable (fun ω : SteinhausSpace M =>
        ‖‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
          (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM, (mem_primesUpTo.mp p.2).2⟩⟩)).re‖) (steinhausMeasure M) :=
      (((continuous_steinhausRatPoly M X₁ X₂ c_H).norm.pow 2).mul
        (Complex.continuous_re.comp ((fourier (k : ℤ)).continuous.comp
          (continuous_apply (⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM, (mem_primesUpTo.mp p.2).2⟩⟩ :
              {q : ℕ // q ∈ primesUpTo M}))))).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω : SteinhausSpace M => ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2) (steinhausMeasure M) :=
      ((continuous_steinhausRatPoly M X₁ X₂ c_H).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact ((MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hint1 hint2 hnorm_eq)).trans_eq (steinhaus_second_moment hM c_H)
  have hsplit_p : ∀ p : {p : ℕ // p ∈ primesUpTo M₀},
      |∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)),
          (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * corr p k| ≤
        (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| +
        (∑ k ∈ Finset.Icc 2 (Nat.log p.1 (X₁ * X₂)),
          Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * ratDiag X₁ X₂ c_H := fun p => by
    have hp_pr := (mem_primesUpTo.mp p.2).2
    have hlog_nn : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    have hp_le : p.1 ≤ X₁ * X₂ := (mem_primesUpTo.mp p.2).1.trans
      (max_le (Nat.le_mul_of_pos_right X₁ hX₂) (Nat.le_mul_of_pos_left X₂ hX₁))
    have h1_le_log : 1 ≤ Nat.log p.1 (X₁ * X₂) := Nat.le_log_of_pow_le hp_pr.one_lt (by simpa using hp_le)
    have hIcc_split : Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)) = insert 1 (Finset.Icc 2 (Nat.log p.1 (X₁ * X₂))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_split, Finset.sum_insert (by simp)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
        show (p.1 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt (p.1 : ℝ) by rw [Nat.cast_one, Real.sqrt_eq_rpow]]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
      exact mul_le_mul_of_nonneg_left (hcorr_triv p k) (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  set Pset := (primesUpTo M₀).attach
  have hsum_tri : |∑ p ∈ Pset, ∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)),
        (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * corr p k| ≤
      (∑ p ∈ Pset, (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) +
      (1280 * Real.log (2 * (M₀ : ℝ))) * ratDiag X₁ X₂ c_H := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => hsplit_p p).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_attach (primesUpTo M₀)
      (fun p => ∑ k ∈ Finset.Icc 2 (Nat.log p (X₁ * X₂)), Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2))]
    have hge2 := prime_shift_k_ge_two_sum_bound hmax_pos (X₁ * X₂)
    linarith only [mul_le_mul_of_nonneg_right hge2 hdiag_nn]
  have hpart : ∑ p ∈ Pset, (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| =
      (∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) +
      (∑ p ∈ Pset.filter (fun p => P₀ < p.1), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) := by
    have h1 := Finset.sum_filter_add_sum_filter_not Pset (fun p : {p : ℕ // p ∈ primesUpTo M₀} => p.1 ≤ P₀)
      (fun p => (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|)
    simpa only [not_le] using h1.symm
  have hsmall : ∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
      (2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ))) * ratDiag X₁ X₂ c_H := by
    have h1 : ∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
        (∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * ratDiag X₁ X₂ c_H := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcorr_triv p 1)
        (div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp p.2).2.one_lt.le)) (Real.sqrt_nonneg _))
    have h2 : ∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ) ≤
        2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ)) := by
      rw [(Finset.sum_image (s := Pset.filter (fun p => p.1 ≤ P₀))
        (f := fun q : ℕ => Real.log (q : ℝ) / Real.sqrt (q : ℝ)) (g := Subtype.val)
        (fun _ _ _ _ h => Subtype.ext h)).symm]
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hq).2.one_lt.le)) (Real.sqrt_nonneg _)).trans
        (sum_small_primes_log_div_sqrt_le P₀)
      intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact mem_primesUpTo.mpr ⟨(Finset.mem_filter.mp hp).2, (mem_primesUpTo.mp p.2).2⟩
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hdiag_nn)
  set C_mom : ℝ := ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q)
  have hC_nn : 0 ≤ C_mom := by positivity
  have hEb_nn : ∀ i, 0 ≤ Eb_pos i ∧ 0 ≤ Eb_neg i := fun i =>
    ⟨MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (bfhBumpSq_nonneg _ _ _),
     MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (bfhBumpSq_nonneg _ _ _)⟩
  have hEd_nn : ∀ i, 0 ≤ Ed_pos i ∧ 0 ≤ Ed_neg i := fun i =>
    ⟨MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (blockDerivEnv_nonneg _ _ _),
     MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (blockDerivEnv_nonneg _ _ _)⟩
  have hcorr_out : ∀ p : {p : ℕ // p ∈ primesUpTo M₀}, (∀ r : Fin ℓ, p.1 ∉ S r) → corr p 1 = 0 := fun p hout => by
    dsimp only [corr]; simp_rw [hH_norm_sq]
    set U := Finset.univ.biUnion S
    have hpU : p.1 ∉ U := by simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]; exact hout
    have hdisjU : Disjoint U ({p.1} : Finset ℕ) := Finset.disjoint_singleton_right.mpr hpU
    have hdepH : DependsOnPrimes M U (fun ω => (∑ i : Fin ℓ, F_i i ω) ^ (2 * q) *
        ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) := fun ω₁ ω₂ h => by
      have hblk : ∀ i : Fin ℓ, F_i i ω₁ = F_i i ω₂ ∧ Ŷ i ω₁ = Ŷ i ω₂ := fun i =>
        ⟨steinhausPrimeBlockSum_depends_on (S i) (hS i) v_F w_F ω₁ ω₂
            (fun q hq => h q (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩)),
         steinhausPrimeBlockSum_depends_on (S i) (hS i) v w ω₁ ω₂
            (fun q hq => h q (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩))⟩
      dsimp only
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun i _ => (hblk i).1
      · exact Finset.prod_congr rfl fun i _ => by rw [(hblk i).2]
    set pM : {q : ℕ // q ∈ primesUpTo M} := ⟨p.1, mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp p.2).1.trans hM, (mem_primesUpTo.mp p.2).2⟩⟩
    have hdepP : DependsOnPrimes M ({p.1} : Finset ℕ) (fun ω => (fourier (1 : ℤ) (ω pM)).re) :=
      fun ω₁ ω₂ h => by dsimp only; rw [h pM (Finset.mem_singleton_self p.1)]
    have hcast1 : ((1 : ℕ) : ℤ) = (1 : ℤ) := Nat.cast_one
    simp_rw [hcast1]
    rw [steinhaus_integral_mul_of_disjoint_support hdisjU hdepH hdepP]
    have hzero : ∫ ω : SteinhausSpace M, (fourier (1 : ℤ) (ω pM)).re ∂(steinhausMeasure M) = 0 := by
      have heval : MeasurePreserving (fun ω : SteinhausSpace M => ω pM) (steinhausMeasure M) (@AddCircle.haarAddCircle (1 : ℝ) _) :=
        MeasureTheory.measurePreserving_eval (fun _ => @AddCircle.haarAddCircle (1 : ℝ) _) pM
      have hmap : ∫ ω : SteinhausSpace M, (fourier (1 : ℤ) (ω pM)).re ∂(steinhausMeasure M) =
          ∫ x : AddCircle (1 : ℝ), (fourier (1 : ℤ) x).re ∂(@AddCircle.haarAddCircle (1 : ℝ) _) := by
        rw [← heval.map_eq, MeasureTheory.integral_map (f := fun x : AddCircle (1 : ℝ) => (fourier (1 : ℤ) x).re)
          heval.measurable.aemeasurable
          (Complex.continuous_re.comp (fourier (1 : ℤ)).continuous).aestronglyMeasurable]
      rw [hmap]
      have hre := Complex.reCLM.integral_comp_comm ((fourier (1 : ℤ)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) (μ := @AddCircle.haarAddCircle (1 : ℝ) _))
      change (∫ x : AddCircle (1 : ℝ), (fourier (1 : ℤ) x).re ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) = 0
      rw [show (∫ x, (fourier (1 : ℤ) x).re ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) =
          (∫ x, (fourier (1 : ℤ) x : ℂ) ∂(@AddCircle.haarAddCircle (1 : ℝ) _)).re from hre,
        integral_fourier_haarAddCircle]
      simp
    rw [hzero, mul_zero]
  have hlarge : ∑ p ∈ Pset.filter (fun p => P₀ < p.1), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
      C_mom * (Real.exp 2 * μ * (∑ r : Fin ℓ, ∑ p ∈ S r, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖) *
          (∏ i : Fin ℓ, Eb_pos i + ∏ i : Fin ℓ, Eb_neg i) +
        Real.exp 1 * ∑ r : Fin ℓ, (∑ p ∈ S r, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v p‖) *
          ((∏ i ∈ Finset.univ.erase r, Eb_pos i) * Ed_pos r + (∏ i ∈ Finset.univ.erase r, Eb_neg i) * Ed_neg r)) := by
    let term_r : Fin ℓ → ℕ → ℝ := fun r q =>
      C_mom * (Real.exp 2 * μ * ((Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * ‖v_F q‖) *
          (∏ i : Fin ℓ, Eb_pos i + ∏ i : Fin ℓ, Eb_neg i) +
        Real.exp 1 * ((Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * ‖v q‖) *
          ((∏ i ∈ Finset.univ.erase r, Eb_pos i) * Ed_pos r + (∏ i ∈ Finset.univ.erase r, Eb_neg i) * Ed_neg r))
    have hterm_nn : ∀ r q, 1 ≤ q → 0 ≤ term_r r q := fun r q hq1 => by
      have h1 : 0 ≤ Real.log (q : ℝ) / Real.sqrt (q : ℝ) := div_nonneg (Real.log_nonneg (by exact_mod_cast hq1)) (Real.sqrt_nonneg _)
      have h2 : 0 ≤ ∏ i : Fin ℓ, Eb_pos i + ∏ i : Fin ℓ, Eb_neg i :=
        add_nonneg (Finset.prod_nonneg fun i _ => (hEb_nn i).1) (Finset.prod_nonneg fun i _ => (hEb_nn i).2)
      have h3 : 0 ≤ (∏ i ∈ Finset.univ.erase r, Eb_pos i) * Ed_pos r + (∏ i ∈ Finset.univ.erase r, Eb_neg i) * Ed_neg r :=
        add_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => (hEb_nn i).1) (hEd_nn r).1)
          (mul_nonneg (Finset.prod_nonneg fun i _ => (hEb_nn i).2) (hEd_nn r).2)
      dsimp only [term_r]; positivity
    calc ∑ p ∈ Pset.filter (fun p => P₀ < p.1), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|
        ≤ ∑ p ∈ Pset.filter (fun p => P₀ < p.1), ∑ r : Fin ℓ, if p.1 ∈ S r then term_r r p.1 else 0 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP₀ : P₀ < p.1 := (Finset.mem_filter.mp hp).2
          have hlog_nn : 0 ≤ Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp p.2).2.one_lt.le)) (Real.sqrt_nonneg _)
          by_cases hex : ∃ r : Fin ℓ, p.1 ∈ S r
          · obtain ⟨r, hr⟩ := hex
            set pM : {q : ℕ // q ∈ primesUpTo M} := ⟨p.1, mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp p.2).1.trans hM, (mem_primesUpTo.mp p.2).2⟩⟩
            have hbd := seam_a_corr_k1_block_le hq hμ S hS hdisj v w v_F w_F u Δ X hΔ hX
              (r := r) (p := pM) hr (hv_small r p.1 hr hpP₀) (hμF_small r p.1 hr hpP₀)
            have hcorr_eq : corr p 1 = ∫ ω : SteinhausSpace M,
                ((∑ i : Fin ℓ, F_i i ω) ^ (2 * q) * ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) *
                  (fourier (1 : ℤ) (ω pM)).re ∂(steinhausMeasure M) := by
              dsimp only [corr]; simp_rw [hH_norm_sq, Nat.cast_one]; rfl
            rw [hcorr_eq]
            have hmul : (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) *
                |∫ ω : SteinhausSpace M,
                  ((∑ i : Fin ℓ, F_i i ω) ^ (2 * q) * ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u i)) *
                    (fourier (1 : ℤ) (ω pM)).re ∂(steinhausMeasure M)| ≤ term_r r p.1 :=
              (mul_le_mul_of_nonneg_left hbd hlog_nn).trans_eq (by dsimp only [term_r, C_mom, pM]; ring)
            refine hmul.trans ?_
            have hsingle : (if p.1 ∈ S r then term_r r p.1 else 0) ≤ ∑ r' : Fin ℓ, if p.1 ∈ S r' then term_r r' p.1 else 0 :=
              Finset.single_le_sum (f := fun r' : Fin ℓ => if p.1 ∈ S r' then term_r r' p.1 else 0)
                (fun r' _ => by split_ifs <;> [exact hterm_nn r' p.1 (mem_primesUpTo.mp p.2).2.one_le; exact le_rfl])
                (Finset.mem_univ r)
            simpa only [hr, ↓reduceIte] using hsingle
          · push Not at hex
            rw [hcorr_out p hex, abs_zero, mul_zero]
            exact Finset.sum_nonneg fun r' _ => by simp [hex r']
      _ = ∑ r : Fin ℓ, ∑ p ∈ Pset.filter (fun p => P₀ < p.1), if p.1 ∈ S r then term_r r p.1 else 0 := Finset.sum_comm
      _ ≤ ∑ r : Fin ℓ, ∑ q ∈ S r, term_r r q := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [← Finset.sum_filter,
            (Finset.sum_image (s := (Pset.filter (fun p => P₀ < p.1)).filter (fun p => p.1 ∈ S r))
              (f := term_r r) (g := Subtype.val) fun _ _ _ _ h => Subtype.ext h).symm]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ =>
            hterm_nn r q (mem_primesUpTo.mp (hS r hq)).2.one_le
          intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          exact (Finset.mem_filter.mp hp).2
      _ = C_mom * (Real.exp 2 * μ * (∑ r : Fin ℓ, ∑ p ∈ S r, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖) *
            (∏ i : Fin ℓ, Eb_pos i + ∏ i : Fin ℓ, Eb_neg i) +
          Real.exp 1 * ∑ r : Fin ℓ, (∑ p ∈ S r, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v p‖) *
            ((∏ i ∈ Finset.univ.erase r, Eb_pos i) * Ed_pos r + (∏ i ∈ Finset.univ.erase r, Eb_neg i) * Ed_neg r)) := by
          dsimp only [term_r]
          simp_rw [← Finset.mul_sum]
          congr 1
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  change |∑ p ∈ Pset, ∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)),
      (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * corr p k| ≤ _
  linarith only [hsum_tri, hpart, hsmall, hlarge,
    show (1280 * Real.log (2 * (M₀ : ℝ))) * ratDiag X₁ X₂ c_H +
      (2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ))) * ratDiag X₁ X₂ c_H =
      (1280 * Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ)) +
        2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ))) * ratDiag X₁ X₂ c_H by dsimp only [M₀]; ring]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `abs_pow_sub_pow_le` at `y = 2, h = 1, q = 1`. -/
example : |((2 : ℝ) + 1) ^ (2 * 1) - ((2 : ℝ) - 1) ^ (2 * 1)| ≤
    4 * (1 : ℝ) * |(1 : ℝ)| * (|(2 : ℝ)| + |(1 : ℝ)|) ^ (2 * 1 - 1) :=
  abs_pow_sub_pow_le 2 1 le_rfl

end MicroWindow.SeamAB
