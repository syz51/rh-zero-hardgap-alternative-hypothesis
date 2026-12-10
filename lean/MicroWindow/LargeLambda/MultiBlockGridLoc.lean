/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.MultiBlockGridLocAux
import MicroWindow.SeamC.MicroCoreDefs
import Mathlib.Tactic

/-!
# companion Large-Λ — Zero-`Δ`-Loss Multi-Block Grid Localization (`MultiBlockGridLoc`)

100% pure-Mathlib (`Bucket B = 0`) multi-block Prop. 5.1 engine for `primeBlockSum S v w`
(combining prime `p^{-it}` and prime-square `p^{-2it}` terms), with **zero** factor-of-`Δ` or `2^ℓ`
loss, uniformly powering Pillar A2 (`LargeLambdaCor2`, `ℓ = 1`) and Pillar B (BFH Lemmas 6.1, 6.2,
6.5, `1 ≤ ℓ ≤ K`):
1. `multiblockEnv`: unified tilted Gaussian + off-support/Hoeffding envelope via `sum_grid_prod_bound`
   and `steinhausPrimeBlockSum_cubic_mgf`.
2. `multiblock_grid_loc_cont`: unconditional continuous average `E_cont` bound via
   `phase_averaging_grid_cover_integral` + `rational_mv_mvt` (with the discrete RH counterpart
   `multiblock_grid_loc_disc_RH` in `MultiBlockGridLocDisc`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT
open MicroWindow.Localization
open MicroWindow.SeamC

namespace MicroWindow.LargeLambda

noncomputable section

/-- Unified multi-block tilted Gaussian + off-support/Hoeffding envelope for arbitrary
block weights `c, ε : Fin ℓ → ℝ` (used for both the main bump and each derivative block `m`). -/
def multiblockEnv {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (S : Fin ℓ → Finset ℕ) (v w : Fin ℓ → ℕ → ℂ)
    (Δ U_max c ε : Fin ℓ → ℝ) (I_blk : Fin ℓ → Finset ℤ) (B_max σ₀ σ u₀ : ℝ) : ℝ :=
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  let lam := u₀ / σ ^ 2
  let M3 := ∑ i : Fin ℓ, ∑ p ∈ S i, (‖v i p‖ + ‖w i p‖) ^ 3
  c i₀ * Real.exp (2 * |lam| + 2 * |lam| / Δ i₀ + 2 * |lam| * B_max + |lam| ^ 3 / 2 * M3) *
      blkConstBE B_max * σ₀⁻¹ * Real.exp (-u₀ ^ 2 / (2 * σ ^ 2)) *
      (∏ i ∈ Finset.univ.erase i₀,
        (c i * Real.exp (2 * |lam| / Δ i) + ((I_blk i).card : ℝ) * Real.exp (|lam| * U_max i) * ε i)) +
    ((I_blk i₀).card : ℝ) * ε i₀ *
      ∏ i ∈ Finset.univ.erase i₀, (c i + ((I_blk i).card : ℝ) * ε i)

lemma multiblockEnv_nonneg {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (S : Fin ℓ → Finset ℕ) (v w : Fin ℓ → ℕ → ℂ)
    (Δ U_max c ε : Fin ℓ → ℝ) (hc : ∀ i, 0 ≤ c i) (hε : ∀ i, 0 ≤ ε i)
    (I_blk : Fin ℓ → Finset ℤ) {B_max σ₀ : ℝ} (hσ₀ : 0 < σ₀) (σ u₀ : ℝ) :
    0 ≤ multiblockEnv hℓ S v w Δ U_max c ε I_blk B_max σ₀ σ u₀ := by
  unfold multiblockEnv
  have h1 := blkConstBE_nonneg B_max
  have h2 := hc ⟨0, by omega⟩
  have h3 := hε ⟨0, by omega⟩
  have hp1 : 0 ≤ ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
      (c i * Real.exp (2 * |u₀ / σ ^ 2| / Δ i) +
        ((I_blk i).card : ℝ) * Real.exp (|u₀ / σ ^ 2| * U_max i) * ε i) :=
    Finset.prod_nonneg fun i _ => add_nonneg (mul_nonneg (hc i) (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (hε i))
  have hp2 : 0 ≤ ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
      (c i + ((I_blk i).card : ℝ) * ε i) :=
    Finset.prod_nonneg fun i _ => add_nonneg (hc i) (mul_nonneg (Nat.cast_nonneg _) (hε i))
  positivity

private lemma prod_exp_cubic_mgf_le {ℓ M : ℕ} (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (v w : Fin ℓ → ℕ → ℂ) {B_max σ u₀ : ℝ} (hσ : 0 < σ)
    (hbdd : ∀ i, ∀ p ∈ S i, ‖v i p‖ + ‖w i p‖ ≤ B_max)
    (hvar_tot : (1 / 2 : ℝ) * ∑ i : Fin ℓ, ∑ p ∈ S i, (‖v i p‖ ^ 2 + ‖w i p‖ ^ 2) ≤ σ ^ 2)
    (hlam : |u₀ / σ ^ 2| * B_max ≤ 1) :
    let lam := u₀ / σ ^ 2
    let M3 := ∑ i : Fin ℓ, ∑ p ∈ S i, (‖v i p‖ + ‖w i p‖) ^ 3
    Real.exp (-lam * u₀) *
      (∏ i : Fin ℓ, ∫ ω : SteinhausSpace M,
        Real.exp (lam * steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω) ∂(steinhausMeasure M)) ≤
      Real.exp (|lam| ^ 3 / 2 * M3) * Real.exp (-u₀ ^ 2 / (2 * σ ^ 2)) := by
  intro lam M3
  have hprod : ∏ i : Fin ℓ, ∫ ω : SteinhausSpace M,
        Real.exp (lam * steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω) ∂(steinhausMeasure M) ≤
      Real.exp ((lam ^ 2 / 2) * σ ^ 2 + |lam| ^ 3 / 2 * M3) := by
    calc _ ≤ ∏ i : Fin ℓ, Real.exp ((lam ^ 2 / 2) * ((1 / 2 : ℝ) * ∑ p ∈ S i, (‖v i p‖ ^ 2 + ‖w i p‖ ^ 2)) +
            (|lam| ^ 3 / 2) * ∑ p ∈ S i, (‖v i p‖ + ‖w i p‖) ^ 3) :=
          Finset.prod_le_prod₀ (fun i _ => MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le)
            fun i _ => steinhausPrimeBlockSum_cubic_mgf (S i) (hSM i) (v i) (w i) (hbdd i) hlam
      _ = Real.exp (∑ i : Fin ℓ, ((lam ^ 2 / 2) * ((1 / 2 : ℝ) * ∑ p ∈ S i, (‖v i p‖ ^ 2 + ‖w i p‖ ^ 2)) +
            (|lam| ^ 3 / 2) * ∑ p ∈ S i, (‖v i p‖ + ‖w i p‖) ^ 3)) := (Real.exp_sum _ _).symm
      _ = Real.exp ((lam ^ 2 / 2) * ((1 / 2 : ℝ) * ∑ i : Fin ℓ, ∑ p ∈ S i, (‖v i p‖ ^ 2 + ‖w i p‖ ^ 2)) +
            |lam| ^ 3 / 2 * M3) := by
          congr 1; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Real.exp ((lam ^ 2 / 2) * σ ^ 2 + |lam| ^ 3 / 2 * M3) := by gcongr
  calc Real.exp (-lam * u₀) * _
      ≤ Real.exp (-lam * u₀) * Real.exp ((lam ^ 2 / 2) * σ ^ 2 + |lam| ^ 3 / 2 * M3) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (|lam| ^ 3 / 2 * M3 + (-lam * u₀ + (lam ^ 2 / 2) * σ ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (|lam| ^ 3 / 2 * M3) * Real.exp (-u₀ ^ 2 / (2 * σ ^ 2)) := by
        rw [Real.exp_add]; congr 2; dsimp only [lam]; field_simp [hσ.ne']; ring

/-- Combining `sum_grid_prod_bound` with `prod_exp_cubic_mgf_le` yields `multiblockEnv`. -/
lemma sum_grid_prod_le_multiblockEnv {ℓ M : ℕ} (hℓ : 1 ≤ ℓ)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (v w : Fin ℓ → ℕ → ℂ) (Δ c ε U_max : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hc : ∀ i, 0 ≤ c i) (hε : ∀ i, 0 ≤ ε i)
    {B_max σ₀ σ u₀ : ℝ} (hBmax : 0 < B_max) (hσ₀ : 0 < σ₀) (hσ : 0 < σ)
    (hbdd : ∀ i, ∀ p ∈ S i, ‖v i p‖ + ‖w i p‖ ≤ B_max)
    (hvar0 : σ₀ ^ 2 ≤ (1 / 2 : ℝ) * ∑ p ∈ S ⟨0, by omega⟩,
      (‖v ⟨0, by omega⟩ p‖ ^ 2 + ‖w ⟨0, by omega⟩ p‖ ^ 2))
    (hvar_tot : (1 / 2 : ℝ) * ∑ i : Fin ℓ, ∑ p ∈ S i, (‖v i p‖ ^ 2 + ‖w i p‖ ^ 2) ≤ σ ^ 2)
    (hlam : |u₀ / σ ^ 2| * B_max ≤ 1)
    (τ : ℝ) (I_blk : Fin ℓ → Finset ℤ)
    (hU : ∀ i, ∀ n ∈ I_blk i, |gridPoint (Δ i) τ n| ≤ U_max i) :
    let I_tot : Finset (Fin ℓ → ℤ) := (Fintype.piFinset I_blk).filter
      (fun n => ∑ i : Fin ℓ, gridPoint (Δ i) τ (n i) ∈ Set.Icc (u₀ - 2) (u₀ + 2))
    ∑ n ∈ I_tot, ∏ i : Fin ℓ, (c i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε i) ≤
      multiblockEnv hℓ S v w Δ U_max c ε I_blk B_max σ₀ σ u₀ := by
  intro I_tot
  set i₀ : Fin ℓ := ⟨0, by omega⟩
  set lam := u₀ / σ ^ 2
  have h1 := sum_grid_prod_bound hℓ S hSM v w Δ c ε U_max hΔ hc hε hBmax hσ₀ (hbdd i₀) hvar0 τ u₀ lam I_blk hU
  have h2 := prod_exp_cubic_mgf_le S hSM v w hσ hbdd hvar_tot hlam
  dsimp only [I_tot] at h1 ⊢
  unfold multiblockEnv
  refine h1.trans (add_le_add ?_ le_rfl)
  have hfac_nn : 0 ≤ c i₀ * Real.exp (2 * |lam| + 2 * |lam| / Δ i₀) * blkConstBE B_max *
      Real.exp (2 * |lam| * B_max) * σ₀⁻¹ := by
    have := hc i₀; have := blkConstBE_nonneg B_max; positivity
  have hrest_nn : 0 ≤ ∏ i ∈ Finset.univ.erase i₀,
      (c i * Real.exp (2 * |lam| / Δ i) + ((I_blk i).card : ℝ) * Real.exp (|lam| * U_max i) * ε i) :=
    Finset.prod_nonneg fun i _ => add_nonneg (mul_nonneg (hc i) (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (hε i))
  calc c i₀ * Real.exp (2 * |lam| + 2 * |lam| / Δ i₀) * blkConstBE B_max *
        Real.exp (2 * |lam| * B_max) * σ₀⁻¹ * Real.exp (-lam * u₀) *
        (∏ i : Fin ℓ, ∫ ω, Real.exp (lam * steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω) ∂(steinhausMeasure M)) *
        (∏ i ∈ Finset.univ.erase i₀,
          (c i * Real.exp (2 * |lam| / Δ i) + ((I_blk i).card : ℝ) * Real.exp (|lam| * U_max i) * ε i))
      = (c i₀ * Real.exp (2 * |lam| + 2 * |lam| / Δ i₀) * blkConstBE B_max *
          Real.exp (2 * |lam| * B_max) * σ₀⁻¹) *
        (Real.exp (-lam * u₀) *
          (∏ i : Fin ℓ, ∫ ω, Real.exp (lam * steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω) ∂(steinhausMeasure M))) *
        (∏ i ∈ Finset.univ.erase i₀,
          (c i * Real.exp (2 * |lam| / Δ i) + ((I_blk i).card : ℝ) * Real.exp (|lam| * U_max i) * ε i)) := by ring
    _ ≤ (c i₀ * Real.exp (2 * |lam| + 2 * |lam| / Δ i₀) * blkConstBE B_max *
          Real.exp (2 * |lam| * B_max) * σ₀⁻¹) *
        (Real.exp (|lam| ^ 3 / 2 * (∑ i : Fin ℓ, ∑ p ∈ S i, (‖v i p‖ + ‖w i p‖) ^ 3)) *
          Real.exp (-u₀ ^ 2 / (2 * σ ^ 2))) *
        (∏ i ∈ Finset.univ.erase i₀,
          (c i * Real.exp (2 * |lam| / Δ i) + ((I_blk i).card : ℝ) * Real.exp (|lam| * U_max i) * ε i)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hfac_nn) hrest_nn
    _ = _ := by
        rw [show Real.exp (2 * |lam| + 2 * |lam| / Δ i₀ + 2 * |lam| * B_max +
            |lam| ^ 3 / 2 * ∑ i : Fin ℓ, ∑ p ∈ S i, (‖v i p‖ + ‖w i p‖) ^ 3) =
          Real.exp (2 * |lam| + 2 * |lam| / Δ i₀) * Real.exp (2 * |lam| * B_max) *
            Real.exp (|lam| ^ 3 / 2 * ∑ i : Fin ℓ, ∑ p ∈ S i, (‖v i p‖ + ‖w i p‖) ^ 3) by
          rw [← Real.exp_add, ← Real.exp_add]]
        ring

private lemma norm_sq_prod_Q_blockBumps {ℓ M X_Q : ℕ} (q : ℕ → ℂ)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (v w : Fin ℓ → ℕ → ℂ) (u Δ X : Fin ℓ → ℝ) (ω : SteinhausSpace M) :
    ‖steinhausDirichletPoly M X_Q q ω *
        ∏ i : Fin ℓ, (((bfhBumpPoly (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) : ℝ) : ℂ)‖ ^ 2 =
      ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
        ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) := by
  rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  congr 1; refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; unfold bfhBumpSq; rw [Polynomial.eval_pow]

private lemma single_grid_steinhaus_expect_le {ℓ M X_Q : ℕ} (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i)) (hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (v w : Fin ℓ → ℕ → ℂ) (Δ X a U_max : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hX : ∀ i, 1 ≤ X i) (ha : ∀ i, 0 ≤ a i)
    (τ : ℝ) (n : Fin ℓ → ℤ) (hU : ∀ i, |gridPoint (Δ i) τ (n i)| ≤ U_max i) :
    let u : Fin ℓ → ℝ := fun i => gridPoint (Δ i) τ (n i)
    ∫ ω : SteinhausSpace M,
        ‖steinhausDirichletPoly M X_Q q ω *
          ∏ i : Fin ℓ, (((bfhBumpPoly (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) : ℝ) : ℂ)‖ ^ 2
        ∂(steinhausMeasure M) ≤
      (∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
      ∏ i : Fin ℓ, ((1 + 5 * Real.exp (-(Δ i) ^ 2 / 2)) *
          blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) +
        blkBumpEps (S i) (v i) (w i) (Δ i) (X i) (a i) (U_max i)) := by
  intro u
  simp_rw [norm_sq_prod_Q_blockBumps]
  rw [steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
    (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2)
    (steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ)
    (fun i ω => (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i))
    (fun i ω₁ ω₂ h => by dsimp only; rw [steinhausPrimeBlockSum_depends_on (S i) (hSM i) (v i) (w i) ω₁ ω₂ h])]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun i _ => MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _) fun i _ => ?_)
    (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
  have hb := steinhaus_block_bump_expect_le (S i) (hSM i) (v i) (w i) (hΔ i) (hX i) (ha i) (u i)
  dsimp only at hb
  have hind_eq : ∫ ω, (if steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i ∈
        Set.Icc (-(5 / 2 : ℝ) * (Δ i) ^ (-4 : ℤ)) ((Δ i)⁻¹ + (5 / 2 : ℝ) * (Δ i) ^ (-4 : ℤ))
        then (1 : ℝ) else 0) ∂(steinhausMeasure M) =
      blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) := by
    unfold blkActProb blkWideInterval
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have hiff : steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i ∈
          Set.Icc (-(5 / 2 : ℝ) * (Δ i) ^ (-4 : ℤ)) ((Δ i)⁻¹ + (5 / 2 : ℝ) * (Δ i) ^ (-4 : ℤ)) ↔
        steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω ∈
          Set.Icc (u i - (5 / 2 : ℝ) * (Δ i) ^ (-4 : ℤ)) (u i + (Δ i)⁻¹ + (5 / 2 : ℝ) * (Δ i) ^ (-4 : ℤ)) :=
      ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
    dsimp only [u] at hiff ⊢
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · rfl
  rw [hind_eq] at hb
  refine hb.trans ?_
  unfold blkBumpEps
  have hU_le := hU i
  have hcoeff_nn : 0 ≤ 4 * Real.pi * (Δ i) ^ 8 + a i := by have := hΔ i; have := ha i; positivity
  have hexp_le : Real.exp ((4 * Real.pi * (Δ i) ^ 8 + a i) * |u i| - a i * (2 * X i) +
        (4 * Real.pi * (Δ i) ^ 8 + a i) ^ 2 / 2 * ∑ p ∈ S i, (‖v i p‖ + ‖w i p‖) ^ 2) ≤
      Real.exp ((4 * Real.pi * (Δ i) ^ 8 + a i) * U_max i - a i * (2 * X i) +
        (4 * Real.pi * (Δ i) ^ 8 + a i) ^ 2 / 2 * ∑ p ∈ S i, (‖v i p‖ + ‖w i p‖) ^ 2) := by
    gcongr
  have hmul := mul_le_mul_of_nonneg_left hexp_le (by have := hΔ i; positivity : 0 ≤ 8 * (Δ i) ^ 32)
  linarith only [hmul]

/-- **Master Continuous Multi-Block Grid Localization (`multiblock_grid_loc_cont`):**
Zero-`Δ`-loss, zero-`2^ℓ`-loss continuous `E_cont` bound for `primeBlockSum S v w`. -/
theorem multiblock_grid_loc_cont {ℓ M X_Q : ℕ} (hℓ : 1 ≤ ℓ) (hXQ : 1 ≤ X_Q)
    (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (B : Fin ℓ → ℕ) (hB : ∀ i, 1 ≤ B i) (hBM : ∀ i, B i ≤ M)
    (S : Fin ℓ → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo (B i))
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i)) (hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (v w : Fin ℓ → ℕ → ℂ) (Δ X a U_max : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hX : ∀ i, 1 ≤ X i) (ha : ∀ i, 0 ≤ a i)
    (hsumΔ : ∑ i : Fin ℓ, 6 * (Δ i) ^ (-3 : ℤ) ≤ 1 / 2)
    {B_max σ₀ σ u₀ : ℝ} (hBmax : 0 < B_max) (hσ₀ : 0 < σ₀) (hσ : 0 < σ)
    (hbdd : ∀ i, ∀ p ∈ S i, ‖v i p‖ + ‖w i p‖ ≤ B_max)
    (hvar0 : σ₀ ^ 2 ≤ (1 / 2 : ℝ) * ∑ p ∈ S ⟨0, by omega⟩,
      (‖v ⟨0, by omega⟩ p‖ ^ 2 + ‖w ⟨0, by omega⟩ p‖ ^ 2))
    (hvar_tot : (1 / 2 : ℝ) * ∑ i : Fin ℓ, ∑ p ∈ S i, (‖v i p‖ ^ 2 + ‖w i p‖ ^ 2) ≤ σ ^ 2)
    (hlam : |u₀ / σ ^ 2| * B_max ≤ 1)
    (I_blk : Fin ℓ → Finset ℤ)
    (hU : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ∀ i, ∀ n ∈ I_blk i, |gridPoint (Δ i) τ n| ≤ U_max i)
    (E : Set ℝ) (hE_meas : MeasurableSet E)
    (hE_cover : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ E,
      (∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) t)) →
      ∃ n ∈ Fintype.piFinset I_blk,
        (∑ i : Fin ℓ, gridPoint (Δ i) τ (n i) ∈ Set.Icc (u₀ - 2) (u₀ + 2)) ∧
        ∀ i : Fin ℓ, primeBlockSum (S i) (v i) (w i) t - gridPoint (Δ i) τ (n i) ∈ Set.Icc 0 (Δ i)⁻¹)
    (hM_big : max (X_Q * ∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree)
        (∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree) ≤ M)
    {T : ℝ} (hT : 0 < T) :
    let N_prod := ∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree
    let X₁ := X_Q * N_prod
    let X₂ := N_prod
    let c_act : Fin ℓ → ℝ := fun i => 1 + 5 * Real.exp (-(Δ i) ^ 2 / 2)
    let ε_act : Fin ℓ → ℝ := fun i => blkBumpEps (S i) (v i) (w i) (Δ i) (X i) (a i) (U_max i)
    E_cont T (fun t => if t ∈ E then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
      4 * (1 + 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T)) *
        (∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
        multiblockEnv hℓ S v w Δ U_max c_act ε_act I_blk B_max σ₀ σ u₀ := by
  intro N_prod X₁ X₂ c_act ε_act
  let hSM : ∀ i, S i ⊆ primesUpTo M := fun i _ hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS i hp)).2⟩
  let Qfn : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2
  have hQ_cont : Continuous Qfn := by
    have hsum : Continuous (fun t : ℝ => ∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) := by
      have hgen : ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
          Continuous (fun t : ℝ => ∑ n ∈ s, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) := fun s hs => by
        induction s using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons k u _ ih =>
          simp_rw [Finset.sum_cons]
          have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by have := hs k (Finset.mem_cons_self k u); omega : k ≠ 0)
          exact (continuous_const.mul (Continuous.const_cpow
            (Complex.continuous_ofReal.neg.mul continuous_const) (Or.inl hk0))).add
            (ih fun n hn => hs n (Finset.mem_cons_of_mem hn))
      exact hgen (Finset.Icc 1 X_Q) fun n hn => (Finset.mem_Icc.mp hn).1
    exact (hsum.norm).pow 2
  let F : ℝ → ℝ := fun t => if t ∈ E then Qfn t else 0
  have hF_nn : ∀ t, 0 ≤ F t := fun t => by dsimp only [F, Qfn]; split_ifs <;> positivity
  have hF_int : IntervalIntegrable F volume T (2 * T) := by
    have hci : IntegrableOn Qfn (Set.Ioc T (2 * T)) volume := hQ_cont.integrableOn_Ioc
    have hind : IntegrableOn F (Set.Ioc T (2 * T)) volume :=
      (hci.indicator hE_meas).congr_fun (fun t _ => by simp [F, Set.indicator_apply]) measurableSet_Ioc
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hind
  have hY_cont : ∀ i, Continuous (primeBlockSum (S i) (v i) (w i)) := fun i => by
    unfold primeBlockSum
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) →
        Continuous (fun t : ℝ => ∑ p ∈ s, (v i p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) +
          w i p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)))) := fun s hs => by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons p u _ ih =>
        simp_rw [Finset.sum_cons]
        have hp1 : 1 ≤ p := hs p (Finset.mem_cons_self p u)
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
        have hp20 : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 2 (by omega : p ≠ 0))
        exact ((continuous_const.mul (Continuous.const_cpow
            (Complex.continuous_ofReal.neg.mul continuous_const) (Or.inl hp0))).add
          (continuous_const.mul (Continuous.const_cpow
            (Complex.continuous_ofReal.neg.mul continuous_const) (Or.inl hp20)))).add
          (ih fun q hq => hs q (Finset.mem_cons_of_mem hq))
    exact Complex.continuous_re.comp (hgen (S i) fun p hp => (mem_primesUpTo.mp (hS i hp)).2.one_le)
  have hcov_int : ∀ τ : ℝ, IntervalIntegrable
      (fun t => if ∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) t) then F t else 0)
      volume T (2 * T) := fun τ => by
    have hmeas : MeasurableSet {t : ℝ | ∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) t)} := by
      have hset : {t : ℝ | ∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) t)} =
          ⋂ i : Fin ℓ, ⋃ n : ℤ, {t : ℝ | primeBlockSum (S i) (v i) (w i) t - gridPoint (Δ i) τ n ∈ Set.Icc 0 (Δ i)⁻¹} := by
        ext t; simp [gridCovered]
      rw [hset]
      exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun n =>
        measurableSet_Icc.preimage ((hY_cont i).sub continuous_const).measurable
    have hci : IntegrableOn F (Set.Ioc T (2 * T)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hF_int
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      ((hci.indicator hmeas).congr_fun (fun t _ => by simp [Set.indicator_apply]) measurableSet_Ioc)
  obtain ⟨τ, hτ, hphase⟩ := phase_averaging_grid_cover_integral (by linarith : T ≤ 2 * T) F hF_nn hF_int
    hℓ Δ (fun i => by linarith [hΔ i]) hsumΔ (fun i => primeBlockSum (S i) (v i) (w i)) hcov_int
  set I_tot : Finset (Fin ℓ → ℤ) := (Fintype.piFinset I_blk).filter
    (fun n => ∑ i : Fin ℓ, gridPoint (Δ i) τ (n i) ∈ Set.Icc (u₀ - 2) (u₀ + 2))
  let G : (Fin ℓ → ℤ) → ℝ → ℝ := fun n t =>
    Qfn t * ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (primeBlockSum (S i) (v i) (w i) t - gridPoint (Δ i) τ (n i))
  have hG_cont : ∀ n, Continuous (G n) := fun n => by
    dsimp only [G]
    refine hQ_cont.mul ?_
    have hgen : ∀ s : Finset (Fin ℓ), Continuous (fun t => ∏ i ∈ s,
        (bfhBumpSq (Δ i) (X i)).eval (primeBlockSum (S i) (v i) (w i) t - gridPoint (Δ i) τ (n i))) := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons i u _ ih =>
        simp_rw [Finset.prod_cons]
        exact ((bfhBumpSq (Δ i) (X i)).continuous.comp ((hY_cont i).sub continuous_const)).mul ih
    exact hgen Finset.univ
  have hpt : ∀ t : ℝ, (if ∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) t) then F t else 0) ≤
      ∑ n ∈ I_tot, G n t := fun t => by
    by_cases hcov : ∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) t)
    · rw [ite_eq_left_iff.mpr fun h => absurd hcov h]
      by_cases htE : t ∈ E
      · dsimp only [F]; rw [ite_eq_left_iff.mpr fun h => absurd htE h]
        obtain ⟨n₀, hn₀_pi, hn₀_sum, hn₀_in⟩ := hE_cover τ hτ t htE hcov
        have hn₀_tot : n₀ ∈ I_tot := Finset.mem_filter.mpr ⟨hn₀_pi, hn₀_sum⟩
        have h1_le : 1 ≤ ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (primeBlockSum (S i) (v i) (w i) t - gridPoint (Δ i) τ (n₀ i)) := by
          rw [← Finset.prod_const_one]
          exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => bfhBumpSq_ge_one_on_support (hΔ i) (hX i) (hn₀_in i)
        calc Qfn t ≤ Qfn t * ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
              (primeBlockSum (S i) (v i) (w i) t - gridPoint (Δ i) τ (n₀ i)) :=
              le_mul_of_one_le_right (sq_nonneg _) h1_le
          _ = G n₀ t := rfl
          _ ≤ ∑ n ∈ I_tot, G n t := Finset.single_le_sum (f := fun n => G n t) (fun n _ => mul_nonneg (sq_nonneg _)
              (Finset.prod_nonneg fun i _ => bfhBumpSq_nonneg _ _ _)) hn₀_tot
      · dsimp only [F]; rw [ite_eq_right_iff.mpr fun h => absurd h htE]
        exact Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _)
          (Finset.prod_nonneg fun i _ => bfhBumpSq_nonneg _ _ _)
    · rw [ite_eq_right_iff.mpr fun h => absurd h hcov]
      exact Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _)
        (Finset.prod_nonneg fun i _ => bfhBumpSq_nonneg _ _ _)
  have hsingle : ∀ n ∈ I_tot, (1 / T) * ∫ t in T..(2 * T), G n t ≤
      (1 + 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T)) *
        (∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
        ∏ i : Fin ℓ, (c_act i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε_act i) := by
    intro n hn
    obtain ⟨c_H, hdet, hst⟩ := prod_Q_mul_blockBumps_eq_ratPoly (M := M) q B hB hBM S hS v w
      (fun i => gridPoint (Δ i) τ (n i)) (fun i => bfhBumpPoly (Δ i) (X i))
    have hX2_1 : 1 ≤ X₂ := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (Nat.one_le_pow 2 _ (hB i))
    have hX1_1 : 1 ≤ X₁ := Nat.mul_pos hXQ hX2_1
    have hG_eq : ∀ t : ℝ, G n t = ‖ratPoly X₁ X₂ c_H t‖ ^ 2 := fun t => by
      rw [← hdet t, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
      dsimp only [G, Qfn]; congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; unfold bfhBumpSq; rw [Polynomial.eval_pow]
    have hmv := (abs_le.mp (rational_mv_mvt hX1_1 hX2_1 hT c_H)).2
    have hst2 := steinhaus_second_moment hM_big c_H
    have hC2_le : ratDiag X₁ X₂ c_H ≤
        (∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
        ∏ i : Fin ℓ, (c_act i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε_act i) := by
      rw [← hst2]; simp_rw [← hst]
      exact single_grid_steinhaus_expect_le q S_Q hsuppQ S hSM hdisjQ hdisjS v w Δ X a U_max
        hΔ hX ha τ n (fun i => hU τ hτ i (n i) ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn).1) i))
    have hmv2 : (1 / T) * ∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c_H t‖ ^ 2 ≤
        (1 + 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T)) * ratDiag X₁ X₂ c_H := by
      linarith only [hmv]
    simp_rw [hG_eq]
    exact hmv2.trans ((mul_le_mul_of_nonneg_left hC2_le (by positivity)).trans_eq (by ring))
  have hE_eq : E_cont T F = (1 / T) * ∫ t in T..(2 * T), F t := by
    unfold E_cont
    rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hE_eq]
  have hint_and_sum : ∀ s : Finset (Fin ℓ → ℤ),
      IntervalIntegrable (fun t => ∑ n ∈ s, G n t) volume T (2 * T) ∧
      ∫ t in T..(2 * T), (∑ n ∈ s, G n t) = ∑ n ∈ s, ∫ t in T..(2 * T), G n t := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨intervalIntegrable_const, by simp⟩
    | cons a u _ ih =>
      have ha_int : IntervalIntegrable (G a) volume T (2 * T) := (hG_cont a).intervalIntegrable T (2 * T)
      simp_rw [Finset.sum_cons]
      exact ⟨ha_int.add ih.1, by rw [intervalIntegral.integral_add ha_int ih.1, ih.2]⟩
  obtain ⟨hint_sum, hsum_int⟩ := hint_and_sum I_tot
  have hmono := intervalIntegral.integral_mono_on (by linarith : T ≤ 2 * T) (hcov_int τ) hint_sum
    fun t _ => hpt t
  rw [hsum_int] at hmono
  have hsum_all : (1 / T) * ∑ n ∈ I_tot, ∫ t in T..(2 * T), G n t ≤
      (1 + 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T)) *
        (∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
        multiblockEnv hℓ S v w Δ U_max c_act ε_act I_blk B_max σ₀ σ u₀ := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ I_tot, (1 / T) * ∫ t in T..(2 * T), G n t
        ≤ ∑ n ∈ I_tot, ((1 + 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T)) *
            (∫ ω, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
            ∏ i : Fin ℓ, (c_act i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε_act i)) :=
          Finset.sum_le_sum hsingle
      _ = (1 + 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T)) *
            (∫ ω, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
            ∑ n ∈ I_tot, ∏ i : Fin ℓ, (c_act i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε_act i) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sum_grid_prod_le_multiblockEnv hℓ S hSM v w Δ c_act ε_act U_max hΔ
            (fun i => by dsimp only [c_act]; positivity)
            (fun i => blkBumpEps_nonneg (S i) (v i) (w i) (by linarith [hΔ i]) _ _ _)
            hBmax hσ₀ hσ hbdd hvar0 hvar_tot hlam τ I_blk (hU τ hτ))
          (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ => sq_nonneg _))
  calc (1 / T) * ∫ t in T..(2 * T), F t
      ≤ (1 / T) * (4 * ∫ t in T..(2 * T),
          (if ∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) t) then F t else 0)) :=
        mul_le_mul_of_nonneg_left hphase (by positivity)
    _ = 4 * ((1 / T) * ∫ t in T..(2 * T),
          (if ∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) t) then F t else 0)) := by ring
    _ ≤ 4 * ((1 / T) * ∑ n ∈ I_tot, ∫ t in T..(2 * T), G n t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity)) (by norm_num)
    _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hsum_all (by norm_num : (0 : ℝ) ≤ 4)
        linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `multiblockEnv_nonneg` for `ℓ = 1, S 0 = {3}, Δ 0 = 10`. -/
example :
    0 ≤ multiblockEnv (ℓ := 1) le_rfl (fun _ => {3}) (fun _ _ => 1) (fun _ _ => 0)
      (fun _ => 10) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => {0}) 1 1 1 0 :=
  multiblockEnv_nonneg le_rfl _ _ _ _ _ _ _ (fun _ => zero_le_one) (fun _ => le_rfl) _ one_pos 1 0

end MicroWindow.LargeLambda
