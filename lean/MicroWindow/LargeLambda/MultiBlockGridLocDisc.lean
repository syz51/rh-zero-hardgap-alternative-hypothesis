/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.MultiBlockGridLoc
import Mathlib.Tactic

/-!
# companion Large-Λ — Discrete RH Zero-`Δ`-Loss Multi-Block Grid Localization (`MultiBlockGridLocDisc`)
100% pure-Mathlib (`Bucket B = 0`) discrete RH zero-average (`E_disc`) partner to
`MultiBlockGridLoc.multiblock_grid_loc_cont`: `single_grid_ratShift_bound` and
`multiblock_grid_loc_disc_RH` with zero `Δ`-loss and zero `2^ℓ`-loss.
-/
set_option autoImplicit false
open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT MicroWindow.Localization MicroWindow.SeamC
namespace MicroWindow.LargeLambda
noncomputable section

private lemma blkActProb_eq_sub_ind {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) (Δ τ : ℝ) (n : ℤ) :
    ∫ ω : SteinhausSpace M,
        (if steinhausPrimeBlockSum M S hS v w ω - gridPoint Δ τ n ∈
            Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
          then (1 : ℝ) else 0) ∂(steinhausMeasure M) =
      blkActProb M S hS v w Δ τ n := by
  unfold blkActProb blkWideInterval
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hiff : steinhausPrimeBlockSum M S hS v w ω - gridPoint Δ τ n ∈
        Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) ↔
      steinhausPrimeBlockSum M S hS v w ω ∈
        Set.Icc (gridPoint Δ τ n - (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
          (gridPoint Δ τ n + Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) :=
    ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  dsimp only
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

private lemma block_bump_expect_le_blk {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) {Δ X a U_max : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) (ha : 0 ≤ a)
    (τ : ℝ) (n : ℤ) (hU : |gridPoint Δ τ n| ≤ U_max) :
    ∫ ω : SteinhausSpace M,
        (bfhBumpSq Δ X).eval (steinhausPrimeBlockSum M S hS v w ω - gridPoint Δ τ n)
        ∂(steinhausMeasure M) ≤
      (1 + 5 * Real.exp (-Δ ^ 2 / 2)) * blkActProb M S hS v w Δ τ n +
        blkBumpEps S v w Δ X a U_max := by
  have hb := steinhaus_block_bump_expect_le S hS v w hΔ hX ha (gridPoint Δ τ n)
  dsimp only at hb
  rw [blkActProb_eq_sub_ind] at hb
  refine hb.trans ?_
  unfold blkBumpEps
  have hcoeff_nn : 0 ≤ 4 * Real.pi * Δ ^ 8 + a := by positivity
  have hexp_le : Real.exp ((4 * Real.pi * Δ ^ 8 + a) * |gridPoint Δ τ n| - a * (2 * X) +
        (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) ≤
      Real.exp ((4 * Real.pi * Δ ^ 8 + a) * U_max - a * (2 * X) +
        (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) := by
    gcongr
  have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 8 * Δ ^ 32)
  linarith only [hmul]

private lemma corr_k1_zero_outside {ℓ M X_Q q₀ : ℕ} (hXQM : X_Q ≤ M)
    (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (hhomQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
    (hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (v w : Fin ℓ → ℕ → ℂ) (u Δ X : Fin ℓ → ℝ)
    {p : ℕ} (hpM : p ∈ primesUpTo M) (hnot : ∀ i : Fin ℓ, p ∉ S i) :
    ∫ ω : SteinhausSpace M,
        (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i)) *
          (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re ∂(steinhausMeasure M) = 0 := by
  let S_Q' : Finset ℕ := insert p S_Q
  have hdisjQ' : ∀ i : Fin ℓ, Disjoint S_Q' (S i) := fun i =>
    Finset.disjoint_insert_left.mpr ⟨hnot i, hdisjQ i⟩
  have hdepQ' : ∀ ω₁ ω₂ : SteinhausSpace M,
      (∀ q' : {r : ℕ // r ∈ primesUpTo M}, q'.1 ∈ S_Q' → ω₁ q' = ω₂ q') →
      ‖steinhausDirichletPoly M X_Q q ω₁‖ ^ 2 * (fourier (1 : ℤ) (ω₁ ⟨p, hpM⟩)).re =
      ‖steinhausDirichletPoly M X_Q q ω₂‖ ^ 2 * (fourier (1 : ℤ) (ω₂ ⟨p, hpM⟩)).re := fun ω₁ ω₂ h => by
    have h1 := steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ ω₁ ω₂
      (fun r hr => h r (Finset.mem_insert_of_mem hr))
    dsimp only at h1
    have h2 : ω₁ ⟨p, hpM⟩ = ω₂ ⟨p, hpM⟩ := h ⟨p, hpM⟩ (Finset.mem_insert_self p S_Q)
    rw [h1, h2]
  have hrew : (fun ω : SteinhausSpace M =>
      (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
        ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i)) *
        (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re) =
      fun ω => (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 * (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re) *
        ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) := by ext ω; ring
  rw [hrew, steinhaus_multiblock_tilt_factorization S_Q' S hdisjQ' hdisjS _ hdepQ'
    (fun i ω => (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i))
    (fun i ω₁ ω₂ h => by dsimp only; rw [steinhausPrimeBlockSum_depends_on (S i) (hSM i) (v i) (w i) ω₁ ω₂ h]),
    homog_prime_shift_eq_zero hXQM q hhomQ hpM, zero_mul]

private lemma corr_k1_in_block {ℓ M X_Q : ℕ} (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
    (hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (v w : Fin ℓ → ℕ → ℂ) (Δ X a U_max : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hX : ∀ i, 1 ≤ X i) (ha : ∀ i, 0 ≤ a i)
    (τ : ℝ) (n : Fin ℓ → ℤ) (hU : ∀ i, |gridPoint (Δ i) τ (n i)| ≤ U_max i)
    {m : Fin ℓ} {p : ℕ} (hp : p ∈ S m) (hstep : 2 * ‖v m p‖ ≤ (1 / 2 : ℝ) * (Δ m) ^ (-4 : ℤ)) :
    let c_act : Fin ℓ → ℝ := fun i => 1 + 5 * Real.exp (-(Δ i) ^ 2 / 2)
    let ε_act : Fin ℓ → ℝ := fun i => blkBumpEps (S i) (v i) (w i) (Δ i) (X i) (a i) (U_max i)
    let ε_der := blkDerivEps (S m) (v m) (w m) (Δ m) (X m) (a m) (U_max m)
    |∫ ω : SteinhausSpace M,
        (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i))) *
          (fourier (1 : ℤ) (ω ⟨p, hSM m hp⟩)).re ∂(steinhausMeasure M)| ≤
      ‖v m p‖ *
        (∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
        ∏ i : Fin ℓ,
          (Function.update c_act m (800 * (Δ m) ^ 12) i *
              blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) +
            Function.update ε_act m ε_der i) := by
  intro c_act ε_act ε_der
  let G : Fin ℓ → SteinhausSpace M → ℝ := fun i ω =>
    if h : i = m then
      (bfhBumpSq (Δ i) (X i)).eval
        (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i)) *
        (fourier (1 : ℤ) (ω ⟨p, hSM m hp⟩)).re
    else
      (bfhBumpSq (Δ i) (X i)).eval
        (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i))
  have hG_dep : ∀ i ω₁ ω₂,
      (∀ r : {r : ℕ // r ∈ primesUpTo M}, r.1 ∈ S i → ω₁ r = ω₂ r) → G i ω₁ = G i ω₂ := by
    intro i ω₁ ω₂ h
    dsimp only [G]; split_ifs with him
    · have hp_i : p ∈ S i := him ▸ hp
      have h1 := steinhausPrimeBlockSum_depends_on (S i) (hSM i) (v i) (w i) ω₁ ω₂ h
      have h2 : ω₁ ⟨p, hSM m hp⟩ = ω₂ ⟨p, hSM m hp⟩ := h ⟨p, hSM m hp⟩ hp_i
      rw [h1, h2]
    · rw [steinhausPrimeBlockSum_depends_on (S i) (hSM i) (v i) (w i) ω₁ ω₂ h]
  have hprod_eq : ∀ ω : SteinhausSpace M,
      (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
        ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i))) *
        (fourier (1 : ℤ) (ω ⟨p, hSM m hp⟩)).re =
      ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 * ∏ i : Fin ℓ, G i ω := fun ω => by
    have hsplit : ∏ i : Fin ℓ, G i ω =
        G m ω * ∏ i ∈ Finset.univ.erase m, G i ω :=
      (Finset.mul_prod_erase Finset.univ (fun i => G i ω) (Finset.mem_univ m)).symm
    have hsplit2 : ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i)) =
        (bfhBumpSq (Δ m) (X m)).eval
          (steinhausPrimeBlockSum M (S m) (hSM m) (v m) (w m) ω - gridPoint (Δ m) τ (n m)) *
        ∏ i ∈ Finset.univ.erase m, (bfhBumpSq (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i)) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)).symm
    have herase : ∏ i ∈ Finset.univ.erase m, G i ω =
        ∏ i ∈ Finset.univ.erase m, (bfhBumpSq (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i)) :=
      Finset.prod_congr rfl fun i hi => by dsimp only [G]; simp [(Finset.mem_erase.mp hi).1]
    rw [hsplit, herase, hsplit2]; dsimp only [G]; simp only [↓reduceDIte]; ring
  simp_rw [hprod_eq]
  rw [steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
    (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2)
    (steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ) G hG_dep,
    abs_mul, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _), Finset.abs_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  have hm_bd : |∫ ω, G m ω ∂(steinhausMeasure M)| ≤
      ‖v m p‖ * (800 * (Δ m) ^ 12 * blkActProb M (S m) (hSM m) (v m) (w m) (Δ m) τ (n m) + ε_der) := by
    have hGm : (fun ω => G m ω) = fun ω => (bfhBumpSq (Δ m) (X m)).eval
        (steinhausPrimeBlockSum M (S m) (hSM m) (v m) (w m) ω - gridPoint (Δ m) τ (n m)) *
        (fourier (1 : ℤ) (ω ⟨p, hSM m hp⟩)).re := by ext ω; dsimp only [G]; simp
    rw [hGm]
    have hpm := prime_shift_block_mvt_bound_sq (S m) (hSM m) (v m) (w m) hp (hΔ m) (hX m) (ha m) hstep
      (gridPoint (Δ m) τ (n m))
    dsimp only at hpm
    rw [blkActProb_eq_sub_ind] at hpm
    refine hpm.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    unfold ε_der blkDerivEps
    have hUm := hU m
    have hcoeff_nn : 0 ≤ 4 * Real.pi * (Δ m) ^ 8 + a m := by have := hΔ m; have := ha m; positivity
    have hexp_nn : 0 ≤ 32 * Real.pi * (Δ m) ^ 40 * Real.exp (4 * Real.pi * (Δ m) ^ 8) := by
      have := hΔ m; positivity
    have hle : Real.exp ((4 * Real.pi * (Δ m) ^ 8 + a m) * |gridPoint (Δ m) τ (n m)| - a m * (X m - 1) +
          (4 * Real.pi * (Δ m) ^ 8 + a m) ^ 2 / 2 * ∑ q ∈ S m, (‖v m q‖ + ‖w m q‖) ^ 2) ≤
        Real.exp ((4 * Real.pi * (Δ m) ^ 8 + a m) * U_max m - a m * (X m - 1) +
          (4 * Real.pi * (Δ m) ^ 8 + a m) ^ 2 / 2 * ∑ q ∈ S m, (‖v m q‖ + ‖w m q‖) ^ 2) := by
      gcongr
    have hmul := mul_le_mul_of_nonneg_left hle hexp_nn
    linarith only [hmul]
  have herase_bd : ∏ i ∈ Finset.univ.erase m, |∫ ω, G i ω ∂(steinhausMeasure M)| ≤
      ∏ i ∈ Finset.univ.erase m,
        (c_act i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε_act i) := by
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
    have hne : i ≠ m := (Finset.mem_erase.mp hi).1
    have hGi : (fun ω => G i ω) = fun ω => (bfhBumpSq (Δ i) (X i)).eval
        (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i)) := by
      ext ω; dsimp only [G]; simp [hne]
    rw [hGi, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _)]
    exact block_bump_expect_le_blk (S i) (hSM i) (v i) (w i) (hΔ i) (hX i) (ha i) τ (n i) (hU i)
  have hprod_upd : ∏ i : Fin ℓ,
        (Function.update c_act m (800 * (Δ m) ^ 12) i *
            blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) +
          Function.update ε_act m ε_der i) =
      (800 * (Δ m) ^ 12 * blkActProb M (S m) (hSM m) (v m) (w m) (Δ m) τ (n m) + ε_der) *
      ∏ i ∈ Finset.univ.erase m,
        (c_act i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε_act i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [(Finset.mem_erase.mp hi).1]
  rw [hprod_upd]
  have hEQ_nn : 0 ≤ ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M) :=
    MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hm_nn : 0 ≤ ‖v m p‖ * (800 * (Δ m) ^ 12 * blkActProb M (S m) (hSM m) (v m) (w m) (Δ m) τ (n m) + ε_der) := by
    have h1 := blkActProb_nonneg M (S m) (hSM m) (v m) (w m) (Δ m) τ (n m)
    have h2 : 0 ≤ ε_der := blkDerivEps_nonneg (S m) (v m) (w m) (by linarith [hΔ m]) (X m) (a m) (U_max m)
    have h3 := hΔ m; positivity
  calc (∫ ω, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
        (|∫ ω, G m ω ∂(steinhausMeasure M)| * ∏ i ∈ Finset.univ.erase m, |∫ ω, G i ω ∂(steinhausMeasure M)|)
      ≤ (∫ ω, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
          ((‖v m p‖ * (800 * (Δ m) ^ 12 * blkActProb M (S m) (hSM m) (v m) (w m) (Δ m) τ (n m) + ε_der)) *
            ∏ i ∈ Finset.univ.erase m, (c_act i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε_act i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hm_bd herase_bd
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) hm_nn) hEQ_nn
    _ = _ := by ring

private lemma single_grid_ratShift_bound {ℓ M X_Q q₀ P₀ : ℕ} (hXQ : 1 ≤ X_Q)
    (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (hhomQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
    (B : Fin ℓ → ℕ) (hB : ∀ i, 1 ≤ B i) (hBM : ∀ i, B i ≤ M)
    (S : Fin ℓ → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo (B i))
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i)) (hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (v w : Fin ℓ → ℕ → ℂ) (Δ X a U_max : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hX : ∀ i, 1 ≤ X i) (ha : ∀ i, 0 ≤ a i)
    (hstep : ∀ i, ∀ p ∈ S i, P₀ < p → 2 * ‖v i p‖ ≤ (1 / 2 : ℝ) * (Δ i) ^ (-4 : ℤ))
    (τ : ℝ) (n : Fin ℓ → ℤ) (hU : ∀ i, |gridPoint (Δ i) τ (n i)| ≤ U_max i)
    (c_H : ℕ × ℕ → ℂ)
    (hM_big : max (X_Q * ∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree)
        (∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree) ≤ M)
    (hcH_st : ∀ ω : SteinhausSpace M,
      steinhausDirichletPoly M X_Q q ω *
        (∏ i : Fin ℓ, (((bfhBumpPoly (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (fun _ hp => mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS i hp)).2⟩)
            (v i) (w i) ω - gridPoint (Δ i) τ (n i)) : ℝ) : ℂ)) =
      steinhausRatPoly M (X_Q * ∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree)
        (∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree) c_H ω) :
    let N_prod := ∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree
    let X₁ := X_Q * N_prod
    let X₂ := N_prod
    let hSM : ∀ i, S i ⊆ primesUpTo M := fun i _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS i hp)).2⟩
    let E_Q := ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)
    let c_act : Fin ℓ → ℝ := fun i => 1 + 5 * Real.exp (-(Δ i) ^ 2 / 2)
    let ε_act : Fin ℓ → ℝ := fun i => blkBumpEps (S i) (v i) (w i) (Δ i) (X i) (a i) (U_max i)
    let ε_der : Fin ℓ → ℝ := fun i => blkDerivEps (S i) (v i) (w i) (Δ i) (X i) (a i) (U_max i)
    |ratShift X₁ X₂ c_H| ≤
      (1280 * Real.log (2 * (max X₁ X₂ : ℝ)) +
        ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) *
        (E_Q * ∏ i : Fin ℓ, (c_act i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε_act i)) +
      E_Q * ∑ m : Fin ℓ,
        (∑ p ∈ (S m).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖) *
        ∏ i : Fin ℓ, (Function.update c_act m (800 * (Δ m) ^ 12) i *
            blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) +
          Function.update ε_act m (ε_der m) i) := by
  intro N_prod X₁ X₂ hSM E_Q c_act ε_act ε_der
  set U_prod : ℝ := ∏ i : Fin ℓ, (c_act i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε_act i)
  have hN_pos : 1 ≤ N_prod := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (Nat.one_le_pow 2 _ (hB i))
  have hX₁_pos : 1 ≤ X₁ := Nat.mul_pos hXQ hN_pos
  have hmax_pos : 1 ≤ max X₁ X₂ := le_trans hX₁_pos (le_max_left _ _)
  have hXQM : X_Q ≤ M := (Nat.le_mul_of_pos_right X_Q hN_pos).trans ((le_max_left _ _).trans hM_big)
  have hEQ_nn : 0 ≤ E_Q := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hU_nn : 0 ≤ U_prod := Finset.prod_nonneg fun i _ => add_nonneg
    (mul_nonneg (by positivity) (blkActProb_nonneg M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i)))
    (blkBumpEps_nonneg (S i) (v i) (w i) (by linarith [hΔ i]) (X i) (a i) (U_max i))
  have hH_norm_sq : ∀ ω : SteinhausSpace M,
      ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 =
        ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i)) := fun ω => by
    rw [← hcH_st ω, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; unfold bfhBumpSq; rw [Polynomial.eval_pow]
  have hEH_le : ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 ∂(steinhausMeasure M) ≤
      E_Q * U_prod := by
    simp_rw [hH_norm_sq]
    rw [steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
      (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2)
      (steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ)
      (fun i ω => (bfhBumpSq (Δ i) (X i)).eval
        (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i)))
      (fun i ω₁ ω₂ h => by dsimp only; rw [steinhausPrimeBlockSum_depends_on (S i) (hSM i) (v i) (w i) ω₁ ω₂ h])]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ => MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _)
      fun i _ => block_bump_expect_le_blk (S i) (hSM i) (v i) (w i) (hΔ i) (hX i) (ha i) τ (n i) (hU i)) hEQ_nn
  rw [ratShift_eq_steinhaus_sum hM_big c_H]
  let corr : {p : ℕ // p ∈ primesUpTo (max X₁ X₂)} → ℕ → ℝ := fun p k =>
    ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
      (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
        ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩)).re ∂(steinhausMeasure M)
  have hcorr_triv : ∀ (p : {p : ℕ // p ∈ primesUpTo (max X₁ X₂)}) (k : ℕ), |corr p k| ≤ E_Q * U_prod := fun p k => by
    have hnorm_eq : ∀ ω : SteinhausSpace M,
        ‖‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
          (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩)).re‖ ≤
        ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 := fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _)
        ((Complex.abs_re_le_norm _).trans_eq (norm_fourier_int' (k : ℤ) _))
    have hint1 : Integrable (fun ω : SteinhausSpace M =>
        ‖‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
          (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩)).re‖) (steinhausMeasure M) :=
      (((continuous_steinhausRatPoly M X₁ X₂ c_H).norm.pow 2).mul
        (Complex.continuous_re.comp ((fourier (k : ℤ)).continuous.comp
          (continuous_apply (⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩ : {q : ℕ // q ∈ primesUpTo M}))))).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω : SteinhausSpace M => ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2) (steinhausMeasure M) :=
      ((continuous_steinhausRatPoly M X₁ X₂ c_H).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact ((MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hint1 hint2 hnorm_eq)).trans hEH_le
  have hsplit_p : ∀ p : {p : ℕ // p ∈ primesUpTo (max X₁ X₂)},
      |∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)),
          (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * corr p k| ≤
        (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| +
        (∑ k ∈ Finset.Icc 2 (Nat.log p.1 (X₁ * X₂)),
          Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * (E_Q * U_prod) := fun p => by
    have hp_pr := (mem_primesUpTo.mp p.2).2
    have hlog_nn : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    have hp_le : p.1 ≤ X₁ * X₂ := (mem_primesUpTo.mp p.2).1.trans
      (max_le (Nat.le_mul_of_pos_right X₁ hN_pos) (Nat.le_mul_of_pos_left X₂ hX₁_pos))
    have h1_le_log : 1 ≤ Nat.log p.1 (X₁ * X₂) := Nat.le_log_of_pow_le hp_pr.one_lt (by simpa using hp_le)
    have hIcc_split : Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)) = insert 1 (Finset.Icc 2 (Nat.log p.1 (X₁ * X₂))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_split, Finset.sum_insert (by simp)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
        show (p.1 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt (p.1 : ℝ) by rw [Nat.cast_one, Real.sqrt_eq_rpow]]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
      exact mul_le_mul_of_nonneg_left (hcorr_triv p k) (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  let Pset := (primesUpTo (max X₁ X₂)).attach
  have hsum_tri : |∑ p ∈ Pset, ∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)),
        (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * corr p k| ≤
      (∑ p ∈ Pset, (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) +
      (1280 * Real.log (2 * (max X₁ X₂ : ℝ))) * (E_Q * U_prod) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => hsplit_p p).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Finset.sum_attach (primesUpTo (max X₁ X₂))
      (fun p => ∑ k ∈ Finset.Icc 2 (Nat.log p (X₁ * X₂)), Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2))]
    have hge2 := prime_shift_k_ge_two_sum_bound hmax_pos (X₁ * X₂)
    rw [Nat.cast_max] at hge2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hge2 (mul_nonneg hEQ_nn hU_nn))
  have hpart : ∑ p ∈ Pset, (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| =
      (∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) +
      (∑ p ∈ Pset.filter (fun p => P₀ < p.1), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) := by
    have h := (Finset.sum_filter_add_sum_filter_not Pset (fun p => p.1 ≤ P₀)
      (fun p => (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|)).symm
    rw [h]; congr 2; ext p; simp [not_le]
  have hsmall : ∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀),
        (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
      (∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * (E_Q * U_prod) := by
    have h1 : ∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀),
          (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
        (∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * (E_Q * U_prod) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcorr_triv p 1)
        (div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp p.2).2.one_lt.le)) (Real.sqrt_nonneg _))
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hEQ_nn hU_nn))
    have himg := (Finset.sum_image (s := Pset.filter (fun p => p.1 ≤ P₀))
      (f := fun q : ℕ => Real.log (q : ℝ) / Real.sqrt (q : ℝ)) (g := Subtype.val) fun _ _ _ _ h => Subtype.ext h).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hq).2.one_lt.le)) (Real.sqrt_nonneg _)
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact mem_primesUpTo.mpr ⟨(Finset.mem_filter.mp hp).2, (mem_primesUpTo.mp p.2).2⟩
  let D_prod : Fin ℓ → ℝ := fun m => ∏ i : Fin ℓ,
    (Function.update c_act m (800 * (Δ m) ^ 12) i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) +
      Function.update ε_act m (ε_der m) i)
  have hD_nn : ∀ m, 0 ≤ D_prod m := fun m => Finset.prod_nonneg fun i _ => by
    by_cases him : i = m
    · subst him; simp only [Function.update_self]
      have h1 := blkActProb_nonneg M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i)
      have h2 : 0 ≤ ε_der i := blkDerivEps_nonneg (S i) (v i) (w i) (by linarith [hΔ i]) (X i) (a i) (U_max i)
      have h3 := hΔ i; positivity
    · simp only [Function.update_of_ne him]
      have h1 := blkActProb_nonneg M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i)
      have h2 : 0 ≤ ε_act i := blkBumpEps_nonneg (S i) (v i) (w i) (by linarith [hΔ i]) (X i) (a i) (U_max i)
      have h3 : 0 ≤ c_act i := by dsimp only [c_act]; positivity
      positivity
  have hlarge : ∑ p ∈ Pset.filter (fun p => P₀ < p.1),
        (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
      E_Q * ∑ m : Fin ℓ, (∑ p ∈ (S m).filter (fun p => P₀ < p),
        (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖) * D_prod m := by
    calc ∑ p ∈ Pset.filter (fun p => P₀ < p.1), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|
        ≤ ∑ p ∈ Pset.filter (fun p => P₀ < p.1), ∑ m : Fin ℓ,
            (if p.1 ∈ S m then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * (‖v m p.1‖ * E_Q * D_prod m) else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP0 : P₀ < p.1 := (Finset.mem_filter.mp hp).2
          have hnn : 0 ≤ Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp p.2).2.one_lt.le)) (Real.sqrt_nonneg _)
          by_cases hex : ∃ m : Fin ℓ, p.1 ∈ S m
          · obtain ⟨m, hm⟩ := hex
            have hbd_m : |corr p 1| ≤ ‖v m p.1‖ * E_Q * D_prod m := by
              dsimp only [corr]; simp_rw [hH_norm_sq, Nat.cast_one]
              exact corr_k1_in_block q S_Q hsuppQ S hSM hdisjQ hdisjS v w Δ X a U_max hΔ hX ha τ n hU hm (hstep m p.1 hm hpP0)
            have hsingle := Finset.single_le_sum (s := Finset.univ)
              (f := fun m' : Fin ℓ => if p.1 ∈ S m' then
                (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * (‖v m' p.1‖ * E_Q * D_prod m') else 0)
              (fun m' _ => by split_ifs; exact mul_nonneg hnn (mul_nonneg (mul_nonneg (norm_nonneg _) hEQ_nn) (hD_nn m')); exact le_rfl)
              (Finset.mem_univ m)
            simp only [hm, ↓reduceIte] at hsingle
            exact (mul_le_mul_of_nonneg_left hbd_m hnn).trans hsingle
          · push Not at hex
            have hzero : corr p 1 = 0 := by
              dsimp only [corr]; simp_rw [hH_norm_sq, Nat.cast_one]
              exact corr_k1_zero_outside hXQM q S_Q hsuppQ hhomQ S hSM hdisjQ hdisjS v w
                (fun i => gridPoint (Δ i) τ (n i)) Δ X
                (mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩) hex
            rw [hzero, abs_zero, mul_zero]
            exact Finset.sum_nonneg fun m' _ => by simp [hex m']
      _ = ∑ m : Fin ℓ, ∑ p ∈ Pset.filter (fun p => P₀ < p.1),
            (if p.1 ∈ S m then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * (‖v m p.1‖ * E_Q * D_prod m) else 0) := Finset.sum_comm
      _ ≤ E_Q * ∑ m : Fin ℓ, (∑ p ∈ (S m).filter (fun p => P₀ < p),
            (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖) * D_prod m := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ => ?_
          have hterm_eq : ∀ p ∈ Pset.filter (fun p => P₀ < p.1),
              (if p.1 ∈ S m then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * (‖v m p.1‖ * E_Q * D_prod m) else 0) =
              (E_Q * D_prod m) * (if p.1 ∈ S m then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * ‖v m p.1‖ else 0) :=
            fun p _ => by split_ifs <;> ring
          rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
          have hsub_sum : ∑ p ∈ Pset.filter (fun p => P₀ < p.1),
                (if p.1 ∈ S m then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * ‖v m p.1‖ else 0) ≤
              ∑ q ∈ (S m).filter (fun q => P₀ < q), (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * ‖v m q‖ := by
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
          exact (mul_le_mul_of_nonneg_left hsub_sum (mul_nonneg hEQ_nn (hD_nn m))).trans_eq (by ring)
  linarith only [hsum_tri, hpart, hsmall, hlarge]

/-- **Master Discrete RH Multi-Block Grid Localization (`multiblock_grid_loc_disc_RH`):**
Zero-`Δ`-loss, zero-`2^ℓ`-loss discrete RH zero-average `E_disc` bound for `primeBlockSum S v w`. -/
theorem multiblock_grid_loc_disc_RH :
    ∃ C_LG T_min : ℝ, 0 < C_LG ∧ 10 ≤ T_min ∧
      (∀ T : ℝ, T_min ≤ T → (T / (8 * Real.pi)) * Real.log T ≤ (Zeta23.Ncount T (2 * T) : ℝ)) ∧
      (RiemannHypothesis → ∀ {ℓ M X_Q q₀ P₀ : ℕ} (hℓ : 1 ≤ ℓ) (_hXQ : 1 ≤ X_Q)
        (q : ℕ → ℂ) (S_Q : Finset ℕ)
        (_hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
        (_hhomQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
        (B : Fin ℓ → ℕ) (_hB : ∀ i, 1 ≤ B i) (_hBM : ∀ i, B i ≤ M)
        (S : Fin ℓ → Finset ℕ) (_hS : ∀ i, S i ⊆ primesUpTo (B i))
        (_hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
        (_hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
        (v w : Fin ℓ → ℕ → ℂ) (Δ X a U_max : Fin ℓ → ℝ)
        (_hΔ : ∀ i, 10 ≤ Δ i) (_hX : ∀ i, 1 ≤ X i) (_ha : ∀ i, 0 ≤ a i)
        (_hsumΔ : ∑ i : Fin ℓ, 6 * (Δ i) ^ (-3 : ℤ) ≤ 1 / 2)
        {B_max σ₀ σ u₀ : ℝ} (_hBmax : 0 < B_max) (_hσ₀ : 0 < σ₀) (_hσ : 0 < σ)
        (_hbdd : ∀ i, ∀ p ∈ S i, ‖v i p‖ + ‖w i p‖ ≤ B_max)
        (_hvar0 : σ₀ ^ 2 ≤ (1 / 2 : ℝ) * ∑ p ∈ S ⟨0, by omega⟩,
          (‖v ⟨0, by omega⟩ p‖ ^ 2 + ‖w ⟨0, by omega⟩ p‖ ^ 2))
        (_hvar_tot : (1 / 2 : ℝ) * ∑ i : Fin ℓ, ∑ p ∈ S i, (‖v i p‖ ^ 2 + ‖w i p‖ ^ 2) ≤ σ ^ 2)
        (_hlam : |u₀ / σ ^ 2| * B_max ≤ 1)
        (_hstep : ∀ i, ∀ p ∈ S i, P₀ < p → 2 * ‖v i p‖ ≤ (1 / 2 : ℝ) * (Δ i) ^ (-4 : ℤ))
        (I_blk : Fin ℓ → Finset ℤ)
        (_hU : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ∀ i, ∀ n ∈ I_blk i, |gridPoint (Δ i) τ n| ≤ U_max i)
        (E : Set ℝ)
        (_hE_cover : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ E,
          (∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) t)) →
          ∃ n ∈ Fintype.piFinset I_blk,
            (∑ i : Fin ℓ, gridPoint (Δ i) τ (n i) ∈ Set.Icc (u₀ - 2) (u₀ + 2)) ∧
            ∀ i : Fin ℓ, primeBlockSum (S i) (v i) (w i) t - gridPoint (Δ i) τ (n i) ∈ Set.Icc 0 (Δ i)⁻¹)
        (_hM_big : max (X_Q * ∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree)
            (∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree) ≤ M)
        {T : ℝ} (_hT : T_min ≤ T),
        let N_prod := ∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree
        let X₁ := X_Q * N_prod
        let X₂ := N_prod
        let E_Q := ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)
        let c_act : Fin ℓ → ℝ := fun i => 1 + 5 * Real.exp (-(Δ i) ^ 2 / 2)
        let ε_act : Fin ℓ → ℝ := fun i => blkBumpEps (S i) (v i) (w i) (Δ i) (X i) (a i) (U_max i)
        let ε_der : Fin ℓ → ℝ := fun i => blkDerivEps (S i) (v i) (w i) (Δ i) (X i) (a i) (U_max i)
        E_disc T (fun t => if t ∈ E then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
          4 * (1 + C_LG * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
                (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) +
              (8 / Real.log T) *
                (1280 * Real.log (2 * (max X₁ X₂ : ℝ)) +
                  ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ))) *
            E_Q * multiblockEnv hℓ S v w Δ U_max c_act ε_act I_blk B_max σ₀ σ u₀ +
          4 * (8 / Real.log T) * E_Q * ∑ m : Fin ℓ,
            (∑ p ∈ (S m).filter (fun p => P₀ < p),
              (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖) *
            multiblockEnv hℓ S v w Δ U_max
              (Function.update c_act m (800 * (Δ m) ^ 12))
              (Function.update ε_act m (ε_der m)) I_blk B_max σ₀ σ u₀) := by
  obtain ⟨C_LG, T_min, hCLG, hTmin, hN_lb, hLG⟩ := rational_lg_mvt_E0
  refine ⟨C_LG, T_min, hCLG, hTmin, hN_lb, fun hRH ℓ M X_Q q₀ P₀ hℓ hXQ q S_Q hsuppQ hhomQ B hB hBM
    S hS hdisjQ hdisjS v w Δ X a U_max hΔ hX ha hsumΔ B_max σ₀ σ u₀ hBmax hσ₀ hσ hbdd hvar0 hvar_tot
    hlam hstep I_blk hU E hE_cover hM_big T hT => ?_⟩
  intro N_prod X₁ X₂ E_Q c_act ε_act ε_der
  let hSM : ∀ i, S i ⊆ primesUpTo M := fun i _ hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS i hp)).2⟩
  have hN_pos : 1 ≤ N_prod := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (Nat.one_le_pow 2 _ (hB i))
  have hX₁_pos : 1 ≤ X₁ := Nat.mul_pos hXQ hN_pos
  have hT10 : 10 ≤ T := hTmin.trans hT
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hN_ge := hN_lb T hT
  have hN_gt0 : 0 < (Zeta23.Ncount T (2 * T) : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hfac_le : T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ)) ≤ 8 / Real.log T := by
    rw [div_le_div_iff₀ (mul_pos Real.pi_pos hN_gt0) hlogT_pos]
    have hmul := mul_le_mul_of_nonneg_left hN_ge (by positivity : 0 ≤ 8 * Real.pi)
    have hcancel : 8 * Real.pi * (T / (8 * Real.pi) * Real.log T) = T * Real.log T := by field_simp [Real.pi_ne_zero]
    linarith only [hmul, hcancel]
  set Z := (Zeta23.zerosIn_finite T (2 * T)).toFinset
  let Qfn : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2
  let wZ : ℂ → ℝ := fun ρ => (Zeta23.zeroMult ρ : ℝ) * (if ρ.im ∈ E then Qfn ρ.im else 0)
  have hwZ_nn : ∀ ρ ∈ Z, 0 ≤ wZ ρ := fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> positivity)
  obtain ⟨τ, hτ, hphase⟩ := phase_averaging_grid_cover_sum Z wZ hwZ_nn hℓ Δ
    (fun i => by linarith [hΔ i]) hsumΔ (fun i ρ => primeBlockSum (S i) (v i) (w i) ρ.im)
  set I_tot : Finset (Fin ℓ → ℤ) := (Fintype.piFinset I_blk).filter
    (fun n => ∑ i : Fin ℓ, gridPoint (Δ i) τ (n i) ∈ Set.Icc (u₀ - 2) (u₀ + 2))
  let G : (Fin ℓ → ℤ) → ℝ → ℝ := fun n t =>
    Qfn t * ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval (primeBlockSum (S i) (v i) (w i) t - gridPoint (Δ i) τ (n i))
  have hpt : ∀ ρ ∈ Z, (if ∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) ρ.im) then wZ ρ else 0) ≤
      ∑ n ∈ I_tot, (Zeta23.zeroMult ρ : ℝ) * G n ρ.im := fun ρ _ => by
    by_cases hcov : ∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) ρ.im)
    · rw [ite_eq_left_iff.mpr fun h => absurd hcov h]; dsimp only [wZ]
      by_cases htE : ρ.im ∈ E
      · rw [ite_eq_left_iff.mpr fun h => absurd htE h]
        obtain ⟨n₀, hn₀_pi, hn₀_sum, hn₀_in⟩ := hE_cover τ hτ ρ.im htE hcov
        have hn₀_tot : n₀ ∈ I_tot := Finset.mem_filter.mpr ⟨hn₀_pi, hn₀_sum⟩
        have h1_le : 1 ≤ ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (primeBlockSum (S i) (v i) (w i) ρ.im - gridPoint (Δ i) τ (n₀ i)) := by
          rw [← Finset.prod_const_one]
          exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => bfhBumpSq_ge_one_on_support (hΔ i) (hX i) (hn₀_in i)
        have hle : (Zeta23.zeroMult ρ : ℝ) * Qfn ρ.im ≤ (Zeta23.zeroMult ρ : ℝ) * G n₀ ρ.im :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) h1_le) (Nat.cast_nonneg _)
        exact hle.trans (Finset.single_le_sum (f := fun n => (Zeta23.zeroMult ρ : ℝ) * G n ρ.im)
          (fun n _ => mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => bfhBumpSq_nonneg _ _ _))) hn₀_tot)
      · rw [ite_eq_right_iff.mpr fun h => absurd h htE, mul_zero]
        exact Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => bfhBumpSq_nonneg _ _ _))
    · rw [ite_eq_right_iff.mpr fun h => absurd h hcov]
      exact Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => bfhBumpSq_nonneg _ _ _))
  set α_main : ℝ := 1 + C_LG * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) +
      (8 / Real.log T) *
        (1280 * Real.log (2 * (max X₁ X₂ : ℝ)) +
          ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ))
  have hsingle : ∀ n ∈ I_tot,
      (∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * G n ρ.im) / (Zeta23.Ncount T (2 * T) : ℝ) ≤
        α_main * E_Q * ∏ i : Fin ℓ, (c_act i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε_act i) +
        (8 / Real.log T) * E_Q * ∑ m : Fin ℓ,
          (∑ p ∈ (S m).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖) *
          ∏ i : Fin ℓ, (Function.update c_act m (800 * (Δ m) ^ 12) i *
              blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) +
            Function.update ε_act m (ε_der m) i) := fun n hn => by
    obtain ⟨c_H, hdet, hst⟩ := prod_Q_mul_blockBumps_eq_ratPoly (M := M) q B hB hBM S hS v w
      (fun i => gridPoint (Δ i) τ (n i)) (fun i => bfhBumpPoly (Δ i) (X i))
    have hG_eq : ∀ t : ℝ, G n t = ‖ratPoly X₁ X₂ c_H t‖ ^ 2 := fun t => by
      rw [← hdet t, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
      dsimp only [G, Qfn]; congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; unfold bfhBumpSq; rw [Polynomial.eval_pow]
    have hZ_eq : (∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * G n ρ.im) / (Zeta23.Ncount T (2 * T) : ℝ) =
        ratZeroAvg X₁ X₂ T c_H := by unfold ratZeroAvg; dsimp only [Z]; simp_rw [hG_eq]
    rw [hZ_eq]
    have hlg_ub := (abs_le.mp (hLG hRH X₁ X₂ T c_H hX₁_pos hN_pos hT)).2
    have hshift_term : -(T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X₁ X₂ c_H ≤
        (8 / Real.log T) * |ratShift X₁ X₂ c_H| := by
      have hpos : 0 ≤ T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ)) := by positivity
      have habs : -ratShift X₁ X₂ c_H ≤ |ratShift X₁ X₂ c_H| := neg_le_abs _
      have h1 : -(T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X₁ X₂ c_H ≤
          (T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * |ratShift X₁ X₂ c_H| := by nlinarith only [hpos, habs]
      exact h1.trans (mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _))
    have hUn : ∀ i, |gridPoint (Δ i) τ (n i)| ≤ U_max i := fun i =>
      hU τ hτ i (n i) ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn).1) i)
    have hdiag_le : ratDiag X₁ X₂ c_H ≤
        E_Q * ∏ i : Fin ℓ, (c_act i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε_act i) := by
      rw [← steinhaus_second_moment hM_big c_H]
      have hst_sq : ∀ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 =
          ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 * ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i)) := fun ω => by
        rw [← hst ω, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
        congr 1; refine Finset.prod_congr rfl fun i _ => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; unfold bfhBumpSq; rw [Polynomial.eval_pow]
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hst_sq),
        steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
          (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2)
          (steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ)
          (fun i ω => (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - gridPoint (Δ i) τ (n i)))
          (fun i ω₁ ω₂ h => by dsimp only; rw [steinhausPrimeBlockSum_depends_on (S i) (hSM i) (v i) (w i) ω₁ ω₂ h])]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun i _ => MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _)
        fun i _ => block_bump_expect_le_blk (S i) (hSM i) (v i) (w i) (hΔ i) (hX i) (ha i) τ (n i) (hUn i))
        (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
    have hshift_bd := single_grid_ratShift_bound hXQ q S_Q hsuppQ hhomQ B hB hBM S hS hdisjQ hdisjS
      v w Δ X a U_max hΔ hX ha hstep τ n hUn c_H hM_big hst
    have hLXT_nn : 0 ≤ Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T) := Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ (X₁ : ℝ) := by exact_mod_cast hX₁_pos
      have h2 : (1 : ℝ) ≤ (X₂ : ℝ) := by exact_mod_cast hN_pos
      have h12 : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by nlinarith only [h1, h2]
      nlinarith only [h12, hT10])
    have hcoeff_nn : 0 ≤ 1 + C_LG * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) := by positivity
    have hdiag_sc := mul_le_mul_of_nonneg_left hdiag_le hcoeff_nn
    have hshift_sc := mul_le_mul_of_nonneg_left hshift_bd (by positivity : 0 ≤ 8 / Real.log T)
    dsimp only [α_main]; linarith only [hlg_ub, hshift_term, hdiag_sc, hshift_sc]
  have hE_le : E_disc T (fun t => if t ∈ E then Qfn t else 0) ≤
      4 * ∑ n ∈ I_tot, (∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * G n ρ.im) / (Zeta23.Ncount T (2 * T) : ℝ) := by
    unfold E_disc
    rw [← Finset.sum_div, Finset.sum_comm, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hN_gt0.le
    exact hphase.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by norm_num))
  have hα_nn : 0 ≤ α_main := by
    have hLXT_nn : 0 ≤ Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T) := Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ (X₁ : ℝ) := by exact_mod_cast hX₁_pos
      have h2 : (1 : ℝ) ≤ (X₂ : ℝ) := by exact_mod_cast hN_pos
      have h12 : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by nlinarith only [h1, h2]
      nlinarith only [h12, hT10])
    have hmax_nn : 0 ≤ Real.log (2 * (max X₁ X₂ : ℝ)) := Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ (max X₁ X₂ : ℝ) := by exact_mod_cast le_trans hX₁_pos (le_max_left _ _)
      linarith only [h1])
    have hP0_nn : 0 ≤ ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ) :=
      Finset.sum_nonneg fun p hp => div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hp).2.one_lt.le))
        (Real.sqrt_nonneg _)
    dsimp only [α_main]; positivity
  have hEQ_nn : 0 ≤ E_Q := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hsum_all : ∑ n ∈ I_tot, (∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * G n ρ.im) / (Zeta23.Ncount T (2 * T) : ℝ) ≤
      α_main * E_Q * multiblockEnv hℓ S v w Δ U_max c_act ε_act I_blk B_max σ₀ σ u₀ +
      (8 / Real.log T) * E_Q * ∑ m : Fin ℓ,
        (∑ p ∈ (S m).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖) *
        multiblockEnv hℓ S v w Δ U_max (Function.update c_act m (800 * (Δ m) ^ 12))
          (Function.update ε_act m (ε_der m)) I_blk B_max σ₀ σ u₀ := by
    refine (Finset.sum_le_sum hsingle).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hα_nn hEQ_nn)
      exact sum_grid_prod_le_multiblockEnv hℓ S hSM v w Δ c_act ε_act U_max hΔ
        (fun i => by positivity) (fun i => blkBumpEps_nonneg (S i) (v i) (w i) (by linarith [hΔ i]) (X i) (a i) (U_max i))
        hBmax hσ₀ hσ hbdd hvar0 hvar_tot hlam τ I_blk (fun i n hn => hU τ hτ i n hn)
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (mul_nonneg (by positivity) hEQ_nn)
      rw [← Finset.mul_sum]
      have hSm_nn : 0 ≤ ∑ p ∈ (S m).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖ :=
        Finset.sum_nonneg fun p hp => mul_nonneg (div_nonneg
          (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp (hS m (Finset.mem_filter.mp hp).1)).2.one_lt.le))
          (Real.sqrt_nonneg _)) (norm_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ hSm_nn
      exact sum_grid_prod_le_multiblockEnv hℓ S hSM v w Δ
        (Function.update c_act m (800 * (Δ m) ^ 12)) (Function.update ε_act m (ε_der m)) U_max hΔ
        (fun i => by by_cases h : i = m; · subst h; simp only [Function.update_self]; have := hΔ i; positivity
                     · simp only [Function.update_of_ne h]; positivity)
        (fun i => by by_cases h : i = m
                     · subst h; simp only [Function.update_self]
                       exact blkDerivEps_nonneg (S i) (v i) (w i) (by linarith [hΔ i]) (X i) (a i) (U_max i)
                     · simp only [Function.update_of_ne h]
                       exact blkBumpEps_nonneg (S i) (v i) (w i) (by linarith [hΔ i]) (X i) (a i) (U_max i))
        hBmax hσ₀ hσ hbdd hvar0 hvar_tot hlam τ I_blk (fun i n hn => hU τ hτ i n hn)
  have h4 := hE_le.trans (mul_le_mul_of_nonneg_left hsum_all (by norm_num))
  linarith only [h4]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `multiblock_grid_loc_disc_RH` yields explicit positive `C_LG, T_min`. -/
example : ∃ C_LG T_min : ℝ, 0 < C_LG ∧ 10 ≤ T_min := by
  obtain ⟨C_LG, T_min, hC, hT, _⟩ := multiblock_grid_loc_disc_RH
  exact ⟨C_LG, T_min, hC, hT⟩

end MicroWindow.LargeLambda
