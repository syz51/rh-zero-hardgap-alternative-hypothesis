/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.GlobalTiltDerivBlock1
import MicroWindow.SeamAB.PrimeBlockCubicMGF
import MicroWindow.Localization.LocalizedProp51Shift
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Prime-Block `ratShift` Bound & Sigma-Grid Collapse for Prop. 3.2

100% pure-Mathlib `ratShift` bound and global-tilt sigma-grid collapse for `primeBlockSum`
products `H = Q * ∏ D_i(Y_i - u_i)` (`this-series`, Wave 2A-2):
1. `primeBlock_shift_mvt_le_derivEnv`: `θ_p ↦ θ_p + π` MVT + Lemma 3.1 bound
   `|E_r[P(Ŷ - u) Re(e(ω_p))]| ≤ ‖v p‖ * E_r[blockDerivEnv Δ X (Ŷ - u)]`
   (works with BOTH prime `v` and prime-square `w` harmonics via `fourier_two_add_half`!).
2. `norm_sq_prod_Q_blockBumps`: exact norm-squared factorization of `Q̂ * ∏ D_i(Ŷ_i - u_i)`.
3. `ratShift_primeBlock_pointwise_bound`: exact `ratShift X₁ X₂ c_H` bound keeping exact
   single-block expectations `E_bump i (u i)` and `E_deriv r (u r)` (NO premature single-block
   bounding, so summing over the sigma grid loses ZERO `2^ℓ` factor!).
4. `sigma_grid_bump_and_deriv_collapse`: collapses BOTH the main Steinhaus diagonal sum
   and the RH `ratShift` sum over the constrained sigma grid `Fintype.piFinset I_tail × I₀(n_tail)`
   in terms of the global partition function `Z_all = E_r[exp(lam * ∑ Ŷ_i)]`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

private lemma norm_fourier_rs (k : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier k x‖ = 1 := by
  have h1 : ((‖fourier k x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← fourier_neg, ← fourier_add]; simp
  have h2 : ‖fourier k x‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (fourier k x)]

/-! ## 1. Prime-Block Shift MVT Bound & Norm-Squared Factorization -/

/-- **Prime-Block `θ_p ↦ θ_p + π` Shift MVT Bound (`primeBlock_shift_mvt_le_derivEnv`):**
Bounds `|E_r[P(Ŷ - u) Re(e(ω_p))]| ≤ ‖v p‖ * E_r[blockDerivEnv Δ X (Ŷ - u)]` for a
`primeBlockSum` containing BOTH `v` (prime) and `w` (prime-square) harmonics. -/
theorem primeBlock_shift_mvt_le_derivEnv {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) {p : ℕ} (hp : p ∈ S) {Δ X : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X)
    (hstep : 2 * ‖v p‖ ≤ Δ ^ (-4 : ℤ)) (u : ℝ) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    |∫ ω : SteinhausSpace M,
        (bfhBumpSq Δ X).eval (Ŷ ω - u) * (fourier (1 : ℤ) (ω ⟨p, hS hp⟩)).re
        ∂(steinhausMeasure M)| ≤
      ‖v p‖ * ∫ ω : SteinhausSpace M, blockDerivEnv Δ X (Ŷ ω - u) ∂(steinhausMeasure M) := by
  intro Ŷ
  set q₀ : {q : ℕ // q ∈ primesUpTo M} := ⟨p, hS hp⟩
  let flip : SteinhausSpace M → SteinhausSpace M :=
    fun ω q => if q = q₀ then ω q + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else ω q
  have hflip_mp : MeasurePreserving flip (steinhausMeasure M) (steinhausMeasure M) := by
    unfold steinhausMeasure
    let f : {q : ℕ // q ∈ primesUpTo M} → AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
      fun q x => if q = q₀ then x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else x
    have hf : ∀ q, MeasurePreserving (f q) (@AddCircle.haarAddCircle (1 : ℝ) _)
        (@AddCircle.haarAddCircle (1 : ℝ) _) := fun q => by
      dsimp only [f]; split_ifs
      · exact MeasureTheory.measurePreserving_add_right (@AddCircle.haarAddCircle (1 : ℝ) _) _
      · exact MeasurePreserving.id _
    exact MeasureTheory.measurePreserving_pi _ _ hf
  have hflip_cont : Continuous flip := continuous_pi fun q => by
    dsimp only [flip]; split_ifs
    · exact (continuous_apply q).add continuous_const
    · exact continuous_apply q
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  let P := bfhBumpSq Δ X
  let g : SteinhausSpace M → ℝ := fun ω => P.eval (Ŷ ω - u) * (fourier (1 : ℤ) (ω q₀)).re
  have hg_cont : Continuous g :=
    (P.continuous.comp (hŶ_cont.sub continuous_const)).mul
      (Complex.continuous_re.comp ((fourier (1 : ℤ)).continuous.comp (continuous_apply q₀)))
  have hflip_int : ∫ ω, g ω ∂(steinhausMeasure M) =
      -∫ ω, P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re ∂(steinhausMeasure M) := by
    have hinv : Function.Involutive flip := fun ω => by
      ext q; dsimp only [flip]; split_ifs
      · rw [add_assoc, ← QuotientAddGroup.mk_add]; norm_num
      · rfl
    let eFlip : MeasurableEquiv (SteinhausSpace M) (SteinhausSpace M) :=
      { toFun := flip, invFun := flip, left_inv := hinv, right_inv := hinv,
        measurable_toFun := hflip_cont.measurable, measurable_invFun := hflip_cont.measurable }
    have heq := (show MeasurePreserving eFlip (steinhausMeasure M) (steinhausMeasure M) from hflip_mp).integral_comp' (g := g)
    rw [← heq]
    have hfun : (fun ω => g (flip ω)) = fun ω => -(P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re) := by
      ext ω; dsimp only [g, flip]; simp only [↓reduceIte, fourier_one_add_half', Complex.neg_re]; ring
    change ∫ ω, g (flip ω) ∂(steinhausMeasure M) = _
    rw [hfun, MeasureTheory.integral_neg]
  have hint1 : Integrable g (steinhausMeasure M) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun ω => P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re) (steinhausMeasure M) :=
    ((P.continuous.comp ((hŶ_cont.comp hflip_cont).sub continuous_const)).mul
      (Complex.continuous_re.comp ((fourier (1 : ℤ)).continuous.comp (continuous_apply q₀)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2I : 2 * ∫ ω, g ω ∂(steinhausMeasure M) =
      ∫ ω, (P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re ∂(steinhausMeasure M) := by
    have hsub := MeasureTheory.integral_sub hint1 hint2
    have hrew : (fun ω => g ω - P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re) =
        fun ω => (P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re := by
      ext ω; dsimp only [g]; ring
    rw [hrew] at hsub; rw [hsub, hflip_int]; ring
  have hint_env : Integrable (fun ω => blockDerivEnv Δ X (Ŷ ω - u)) (steinhausMeasure M) := by
    have h := integrable_exp_mul_blockDerivEnv S hS v w (fun _ => 0) (fun _ => 0) 0 Δ X u
    simpa only [zero_mul, Real.exp_zero, one_mul] using h
  have hpt : ∀ ω : SteinhausSpace M,
      ‖(P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re‖ ≤
        (2 * ‖v p‖) * blockDerivEnv Δ X (Ŷ ω - u) := fun ω => by
    rw [Real.norm_eq_abs, abs_mul]
    have hre1 : |(fourier (1 : ℤ) (ω q₀)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (norm_fourier_rs 1 _)
    have hflip_bd := primeBlock_flip_diff_bound S hS v w hp hΔ hX hstep u ω
    dsimp only at hflip_bd
    have hΔ48 : (2 : ℝ) * ((bfhBumpPoly Δ X).natDegree : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) ≤
        100 * ((bfhBumpPoly Δ X).natDegree : ℝ) * Δ ^ 8 * Real.exp (-Δ ^ 2) := by
      have hΔ1 : (1 : ℝ) ≤ Δ ^ 4 := one_le_pow₀ (by linarith)
      have h48 : Δ ^ 4 ≤ Δ ^ 8 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Δ) 4]
      have hnn : 0 ≤ ((bfhBumpPoly Δ X).natDegree : ℝ) * Real.exp (-Δ ^ 2) := by positivity
      nlinarith
    have hbd2 : |P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)| ≤ (2 * ‖v p‖) * blockDerivEnv Δ X (Ŷ ω - u) := by
      refine hflip_bd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      unfold blockDerivEnv; linarith
    exact (mul_le_of_le_one_right (abs_nonneg _) hre1).trans hbd2
  have h2_abs : 2 * |∫ ω, g ω ∂(steinhausMeasure M)| ≤
      (2 * ‖v p‖) * ∫ ω, blockDerivEnv Δ X (Ŷ ω - u) ∂(steinhausMeasure M) := by
    have h2eq : 2 * |∫ ω, g ω ∂(steinhausMeasure M)| = |2 * ∫ ω, g ω ∂(steinhausMeasure M)| := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    rw [h2eq, h2I, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hmono := MeasureTheory.integral_mono ((hint1.sub hint2).norm.congr (Filter.Eventually.of_forall fun ω => by
      dsimp only [g, Pi.sub_apply]; rw [← sub_mul])) (hint_env.const_mul (2 * ‖v p‖)) hpt
    rwa [MeasureTheory.integral_const_mul] at hmono
  linarith

/-- Exact norm-squared factorization of `Q̂ * ∏ D_i(Ŷ_i - u_i)`. -/
lemma norm_sq_prod_Q_blockBumps {ℓ M X_Q : ℕ} (q : ℕ → ℂ)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (v w : Fin ℓ → ℕ → ℂ) (u Δ X : Fin ℓ → ℝ) (ω : SteinhausSpace M) :
    ‖steinhausDirichletPoly M X_Q q ω *
      (∏ i : Fin ℓ, (((bfhBumpPoly (Δ i) (X i)).eval
        (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) : ℝ) : ℂ))‖ ^ 2 =
    ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
      ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
        (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) := by
  rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, bfhBumpSq_eval]

/-! ## 2. Exact Pointwise `ratShift` Bound for `primeBlockSum` Products -/

private lemma corr_k1_zero_outside_blockSum {ℓ M X_Q q₀ : ℕ} (hXQM : X_Q ≤ M)
    (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (hhomQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
    (hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (v w : Fin ℓ → ℕ → ℂ) (u Δ X : Fin ℓ → ℝ)
    {p : ℕ} (hpM : p ∈ primesUpTo M) (hout : ∀ m : Fin ℓ, p ∉ S m) :
    ∫ ω : SteinhausSpace M,
        (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i)) *
        (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re ∂(steinhausMeasure M) = 0 := by
  by_cases hpQ : p ∈ S_Q
  · have hrew : (fun ω : SteinhausSpace M =>
        (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i)) *
        (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re) =
        fun ω => (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 * (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re) *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) := by ext ω; ring
    rw [hrew, steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
      (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 * (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re)
      (fun ω₁ ω₂ h => by
        have hQeq : ‖steinhausDirichletPoly M X_Q q ω₁‖ ^ 2 = ‖steinhausDirichletPoly M X_Q q ω₂‖ ^ 2 :=
          steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ ω₁ ω₂ h
        dsimp only; rw [hQeq, h ⟨p, hpM⟩ hpQ])
      (fun i ω => (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i))
      (fun i ω₁ ω₂ h => by dsimp only; rw [steinhausPrimeBlockSum_depends_on (S i) (hSM i) (v i) (w i) ω₁ ω₂ h]),
      homog_prime_shift_eq_zero hXQM q hhomQ hpM, zero_mul]
  · have hdisj_p : Disjoint (S_Q ∪ Finset.univ.biUnion S) {p} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_biUnion]
      push Not; exact ⟨hpQ, fun m _ => hout m⟩
    have hdepH : DependsOnPrimes M (S_Q ∪ Finset.univ.biUnion S)
        (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i)) := fun ω₁ ω₂ h => by
      have hQeq : ‖steinhausDirichletPoly M X_Q q ω₁‖ ^ 2 = ‖steinhausDirichletPoly M X_Q q ω₂‖ ^ 2 :=
        steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ ω₁ ω₂
          (fun q hq => h q (Finset.mem_union_left _ hq))
      dsimp only; rw [hQeq]
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      rw [steinhausPrimeBlockSum_depends_on (S i) (hSM i) (v i) (w i) ω₁ ω₂
        (fun q hq => h q (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩)))]
    have hdep_f : DependsOnPrimes M {p} (fun ω => (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re) :=
      fun ω₁ ω₂ h => by dsimp only; rw [h ⟨p, hpM⟩ (Finset.mem_singleton_self _)]
    rw [steinhaus_integral_mul_of_disjoint_support hdisj_p hdepH hdep_f]
    have hmean0 : ∫ ω : SteinhausSpace M, (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re ∂(steinhausMeasure M) = 0 := by
      have hprod : ∀ ω : SteinhausSpace M, (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re =
          ∏ q : {q : ℕ // q ∈ primesUpTo M}, (if q = ⟨p, hpM⟩ then (fourier (1 : ℤ) (ω q)).re else (1 : ℝ)) :=
        fun ω => by
          rw [Finset.prod_eq_single ⟨p, hpM⟩]
          · simp
          · intro q _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hprod]; unfold steinhausMeasure
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (q : {q : ℕ // q ∈ primesUpTo M}) (x : AddCircle (1 : ℝ)) =>
          if q = ⟨p, hpM⟩ then (fourier (1 : ℤ) x).re else (1 : ℝ)),
        Finset.prod_eq_single ⟨p, hpM⟩]
      · simp only [↓reduceIte]; simpa only [one_mul] using (haar_fourier_re_mean_and_var 1).1
      · intro q _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmean0, mul_zero]

private lemma corr_k1_in_blockSum_bound {ℓ M X_Q : ℕ}
    (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
    (hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (v w : Fin ℓ → ℕ → ℂ) (u Δ X : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hX : ∀ i, 1 ≤ X i)
    {r : Fin ℓ} {p : ℕ} (hpS : p ∈ S r) (hstep : 2 * ‖v r p‖ ≤ (Δ r) ^ (-4 : ℤ)) :
    let E_Q := ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)
    let E_bump : Fin ℓ → ℝ := fun i =>
      ∫ ω : SteinhausSpace M, (bfhBumpSq (Δ i) (X i)).eval
        (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) ∂(steinhausMeasure M)
    let E_deriv : Fin ℓ → ℝ := fun i =>
      ∫ ω : SteinhausSpace M, blockDerivEnv (Δ i) (X i)
        (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) ∂(steinhausMeasure M)
    |∫ ω : SteinhausSpace M,
        (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i)) *
        (fourier (1 : ℤ) (ω ⟨p, hSM r hpS⟩)).re ∂(steinhausMeasure M)| ≤
      E_Q * (∏ i ∈ Finset.univ.erase r, E_bump i) * (‖v r p‖ * E_deriv r) := by
  intro E_Q E_bump E_deriv
  let hpM : p ∈ primesUpTo M := hSM r hpS
  have hEQ_nn : 0 ≤ E_Q := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hEb_nn : ∀ i : Fin ℓ, 0 ≤ E_bump i := fun i => MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _
  have hrew : (fun ω : SteinhausSpace M =>
      (‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
        ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i)) *
      (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re) =
      fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
        ∏ i : Fin ℓ, (if i = r then
          (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) *
            (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re
        else (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i)) := by
    ext ω
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have her : ∏ i ∈ Finset.univ.erase r, (if i = r then
          (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) *
            (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re
        else (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i)) =
        ∏ i ∈ Finset.univ.erase r, (bfhBumpSq (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) :=
      Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [her]; simp only [↓reduceIte]; ring
  rw [hrew, steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
    (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2)
    (steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ)
    (fun i ω => if i = r then
      (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) *
        (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re
    else (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i))
    (fun i ω₁ ω₂ h => by
      dsimp only; split_ifs with hir
      · subst hir; rw [steinhausPrimeBlockSum_depends_on (S i) (hSM i) (v i) (w i) ω₁ ω₂ h, h ⟨p, hpM⟩ hpS]
      · rw [steinhausPrimeBlockSum_depends_on (S i) (hSM i) (v i) (w i) ω₁ ω₂ h])]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  have her2 : ∏ i ∈ Finset.univ.erase r,
        ∫ ω, (if i = r then
          (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) *
            (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re
        else (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i))
        ∂(steinhausMeasure M) = ∏ i ∈ Finset.univ.erase r, E_bump i :=
    Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1, E_bump]
  rw [her2]; simp only [↓reduceIte]
  rw [abs_mul, abs_mul, abs_of_nonneg hEQ_nn, abs_of_nonneg (Finset.prod_nonneg fun i _ => hEb_nn i)]
  have hderiv := primeBlock_shift_mvt_le_derivEnv (S r) (hSM r) (v r) (w r) hpS (hΔ r) (hX r) hstep (u r)
  dsimp only at hderiv
  calc E_Q * (|∫ ω, (bfhBumpSq (Δ r) (X r)).eval
            (steinhausPrimeBlockSum M (S r) (hSM r) (v r) (w r) ω - u r) *
            (fourier (1 : ℤ) (ω ⟨p, hpM⟩)).re ∂(steinhausMeasure M)| *
          ∏ i ∈ Finset.univ.erase r, E_bump i)
      ≤ E_Q * ((‖v r p‖ * E_deriv r) * ∏ i ∈ Finset.univ.erase r, E_bump i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hderiv
          (Finset.prod_nonneg fun i _ => hEb_nn i)) hEQ_nn
    _ = E_Q * (∏ i ∈ Finset.univ.erase r, E_bump i) * (‖v r p‖ * E_deriv r) := by ring

/-- **Exact Pointwise `ratShift` Bound for `Q * ∏ D_i(Y_i - u_i)` (`ratShift_primeBlock_pointwise_bound`):**
Preserves exact single-block expectations `E_bump i` and `E_deriv r` so summing over the
sigma grid loses ZERO `2^ℓ` factor! -/
theorem ratShift_primeBlock_pointwise_bound {ℓ M X_Q q₀ P₀ : ℕ}
    (hXQ : 1 ≤ X_Q) (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (hhomQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
    (B : Fin ℓ → ℕ) (hB : ∀ i, 1 ≤ B i) (hBM : ∀ i, B i ≤ M)
    (S : Fin ℓ → Finset ℕ) (hS : ∀ i, S i ⊆ primesUpTo (B i))
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
    (hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
    (v w : Fin ℓ → ℕ → ℂ) (u Δ X : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hX : ∀ i, 1 ≤ X i)
    (hstep : ∀ i, ∀ p ∈ S i, P₀ < p → 2 * ‖v i p‖ ≤ (Δ i) ^ (-4 : ℤ))
    (c_H : ℕ × ℕ → ℂ)
    (hM_big : max (X_Q * ∏ i : Fin ℓ, (B i) ^ (2 * (bfhBumpPoly (Δ i) (X i)).natDegree))
        (∏ i : Fin ℓ, (B i) ^ (2 * (bfhBumpPoly (Δ i) (X i)).natDegree)) ≤ M)
    (hcH_st : ∀ ω : SteinhausSpace M,
      steinhausDirichletPoly M X_Q q ω *
        (∏ i : Fin ℓ, (((bfhBumpPoly (Δ i) (X i)).eval
          (steinhausPrimeBlockSum M (S i) (fun _ hp => mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS i hp)).2⟩)
            (v i) (w i) ω - u i) : ℝ) : ℂ)) =
      steinhausRatPoly M (X_Q * ∏ i : Fin ℓ, (B i) ^ (2 * (bfhBumpPoly (Δ i) (X i)).natDegree))
        (∏ i : Fin ℓ, (B i) ^ (2 * (bfhBumpPoly (Δ i) (X i)).natDegree)) c_H ω) :
    let hSM : ∀ i, S i ⊆ primesUpTo M := fun i _ hp =>
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS i hp)).2⟩
    let N_prod := ∏ i : Fin ℓ, (B i) ^ (2 * (bfhBumpPoly (Δ i) (X i)).natDegree)
    let X₁ := X_Q * N_prod
    let X₂ := N_prod
    let E_Q := ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)
    let E_bump : Fin ℓ → ℝ := fun i =>
      ∫ ω : SteinhausSpace M, (bfhBumpSq (Δ i) (X i)).eval
        (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) ∂(steinhausMeasure M)
    let E_deriv : Fin ℓ → ℝ := fun i =>
      ∫ ω : SteinhausSpace M, blockDerivEnv (Δ i) (X i)
        (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) ∂(steinhausMeasure M)
    ratDiag X₁ X₂ c_H = E_Q * ∏ i : Fin ℓ, E_bump i ∧
    |ratShift X₁ X₂ c_H| ≤
      (1280 * Real.log (2 * (max X₁ X₂ : ℝ)) +
        ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) *
        (E_Q * ∏ i : Fin ℓ, E_bump i) +
      E_Q * ∑ r : Fin ℓ,
        (∏ i ∈ Finset.univ.erase r, E_bump i) *
        (∑ p ∈ (S r).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v r p‖) *
        E_deriv r := by
  intro hSM N_prod X₁ X₂ E_Q E_bump E_deriv
  have hN_pos : 1 ≤ N_prod := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (hB i)
  have hX₁_pos : 1 ≤ X₁ := Nat.mul_pos hXQ hN_pos
  have hmax_pos : 1 ≤ max X₁ X₂ := le_trans hX₁_pos (le_max_left _ _)
  have hXQM : X_Q ≤ M := (Nat.le_mul_of_pos_right X_Q hN_pos).trans ((le_max_left _ _).trans hM_big)
  have hEQ_nn : 0 ≤ E_Q := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hEb_nn : ∀ i, 0 ≤ E_bump i := fun i => MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _
  have hEd_nn : ∀ i, 0 ≤ E_deriv i := fun i => MeasureTheory.integral_nonneg fun _ => blockDerivEnv_nonneg _ _ _
  have hH_norm_sq : ∀ ω : SteinhausSpace M,
      ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 =
        ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i) := fun ω => by
    rw [← hcH_st ω]; exact norm_sq_prod_Q_blockBumps q S hSM v w u Δ X ω
  have hdiag : ratDiag X₁ X₂ c_H = E_Q * ∏ i : Fin ℓ, E_bump i := by
    rw [← steinhaus_second_moment hM_big c_H]
    change ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 ∂(steinhausMeasure M) = _
    simp_rw [hH_norm_sq]
    exact steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
      (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2)
      (steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ)
      (fun i ω => (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω - u i))
      (fun i ω₁ ω₂ h => by dsimp only; rw [steinhausPrimeBlockSum_depends_on (S i) (hSM i) (v i) (w i) ω₁ ω₂ h])
  refine ⟨hdiag, ?_⟩
  rw [ratShift_eq_steinhaus_sum hM_big c_H]
  let corr : {p : ℕ // p ∈ primesUpTo (max X₁ X₂)} → ℕ → ℝ := fun p k =>
    ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
      (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
        ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩)).re
      ∂(steinhausMeasure M)
  have hEH_eq : ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 ∂(steinhausMeasure M) =
      E_Q * ∏ i : Fin ℓ, E_bump i := by rw [steinhaus_second_moment hM_big c_H, hdiag]
  have hcorr_triv : ∀ (p : {p : ℕ // p ∈ primesUpTo (max X₁ X₂)}) (k : ℕ),
      |corr p k| ≤ E_Q * ∏ i : Fin ℓ, E_bump i := fun p k => by
    have hnorm_eq : ∀ ω : SteinhausSpace M,
        ‖‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
          (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩)).re‖ ≤
        ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 := fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _)
        ((Complex.abs_re_le_norm _).trans_eq (norm_fourier_rs (k : ℤ) _))
    have hint1 : Integrable (fun ω : SteinhausSpace M =>
        ‖‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 *
          (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩)).re‖)
        (steinhausMeasure M) :=
      (((continuous_steinhausRatPoly M X₁ X₂ c_H).norm.pow 2).mul
        (Complex.continuous_re.comp ((fourier (k : ℤ)).continuous.comp
          (continuous_apply (⟨p.1, mem_primesUpTo.mpr
            ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩⟩ :
              {q : ℕ // q ∈ primesUpTo M}))))).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω : SteinhausSpace M => ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2)
        (steinhausMeasure M) :=
      ((continuous_steinhausRatPoly M X₁ X₂ c_H).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact ((MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hint1 hint2 hnorm_eq)).trans_eq hEH_eq
  have hsplit_p : ∀ p : {p : ℕ // p ∈ primesUpTo (max X₁ X₂)},
      |∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)),
          (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * corr p k| ≤
        (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| +
        (∑ k ∈ Finset.Icc 2 (Nat.log p.1 (X₁ * X₂)),
          Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * (E_Q * ∏ i : Fin ℓ, E_bump i) := fun p => by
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
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
      exact mul_le_mul_of_nonneg_left (hcorr_triv p k) (div_nonneg hlog_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hsum_tri : |∑ p ∈ (primesUpTo (max X₁ X₂)).attach,
        ∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)),
          (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * corr p k| ≤
      (∑ p ∈ (primesUpTo (max X₁ X₂)).attach, (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) +
      (1280 * Real.log (2 * (max X₁ X₂ : ℝ))) * (E_Q * ∏ i : Fin ℓ, E_bump i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => hsplit_p p).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_attach (primesUpTo (max X₁ X₂))
      (fun p => ∑ k ∈ Finset.Icc 2 (Nat.log p (X₁ * X₂)), Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2))]
    have hge2 := prime_shift_k_ge_two_sum_bound hmax_pos (X₁ * X₂)
    rw [Nat.cast_max] at hge2
    linarith [mul_le_mul_of_nonneg_right hge2 (mul_nonneg hEQ_nn (Finset.prod_nonneg (s := Finset.univ) fun i _ => hEb_nn i))]
  let Pset := (primesUpTo (max X₁ X₂)).attach
  have hpart : ∑ p ∈ Pset, (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| =
      (∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) +
      (∑ p ∈ Pset.filter (fun p => P₀ < p.1), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|) := by
    rw [← Finset.sum_filter_add_sum_filter_not Pset (fun p => p.1 ≤ P₀)]
    congr 2; ext p; simp [not_le]
  have hsmall : ∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
      (∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * (E_Q * ∏ i : Fin ℓ, E_bump i) := by
    have h1 : ∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
        (∑ p ∈ Pset.filter (fun p => p.1 ≤ P₀), Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * (E_Q * ∏ i : Fin ℓ, E_bump i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcorr_triv p 1)
        (div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp p.2).2.one_lt.le)) (Real.sqrt_nonneg _))
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hEQ_nn (Finset.prod_nonneg fun i _ => hEb_nn i)))
    rw [(Finset.sum_image (f := fun q : ℕ => Real.log (q : ℝ) / Real.sqrt (q : ℝ)) (g := Subtype.val)
      fun _ _ _ _ h => Subtype.ext h).symm]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hq).2.one_lt.le)) (Real.sqrt_nonneg _)
    intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact mem_primesUpTo.mpr ⟨(Finset.mem_filter.mp hp).2, (mem_primesUpTo.mp p.2).2⟩
  have hlarge : ∑ p ∈ Pset.filter (fun p => P₀ < p.1), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1| ≤
      E_Q * ∑ r : Fin ℓ, (∏ i ∈ Finset.univ.erase r, E_bump i) *
        (∑ p ∈ (S r).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v r p‖) * E_deriv r := by
    calc ∑ p ∈ Pset.filter (fun p => P₀ < p.1), (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * |corr p 1|
        ≤ ∑ p ∈ Pset.filter (fun p => P₀ < p.1), ∑ r : Fin ℓ, (if p.1 ∈ S r then
            (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) *
              (E_Q * (∏ i ∈ Finset.univ.erase r, E_bump i) * (‖v r p.1‖ * E_deriv r)) else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP0 : P₀ < p.1 := (Finset.mem_filter.mp hp).2
          have hnn : 0 ≤ Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp p.2).2.one_lt.le)) (Real.sqrt_nonneg _)
          by_cases hex : ∃ r : Fin ℓ, p.1 ∈ S r
          · obtain ⟨r, hr⟩ := hex
            have hbd_r : |corr p 1| ≤ E_Q * (∏ i ∈ Finset.univ.erase r, E_bump i) * (‖v r p.1‖ * E_deriv r) := by
              dsimp only [corr]; simp_rw [hH_norm_sq, Nat.cast_one]
              exact corr_k1_in_blockSum_bound q S_Q hsuppQ S hSM hdisjQ hdisjS v w u Δ X hΔ hX hr (hstep r p.1 hr hpP0)
            have hsingle := Finset.single_le_sum (s := Finset.univ)
              (f := fun r' : Fin ℓ => if p.1 ∈ S r' then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) *
                (E_Q * (∏ i ∈ Finset.univ.erase r', E_bump i) * (‖v r' p.1‖ * E_deriv r')) else 0)
              (fun r' _ => by split_ifs; exact mul_nonneg hnn (mul_nonneg (mul_nonneg hEQ_nn
                (Finset.prod_nonneg fun i _ => hEb_nn i)) (mul_nonneg (norm_nonneg _) (hEd_nn r'))); exact le_rfl)
              (Finset.mem_univ r)
            simp only [hr, ↓reduceIte] at hsingle
            exact (mul_le_mul_of_nonneg_left hbd_r hnn).trans hsingle
          · push Not at hex
            have hzero : corr p 1 = 0 := by
              dsimp only [corr]; simp_rw [hH_norm_sq, Nat.cast_one]
              exact corr_k1_zero_outside_blockSum hXQM q S_Q hsuppQ hhomQ S hSM hdisjQ hdisjS v w u Δ X
                (mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp p.2).1.trans hM_big, (mem_primesUpTo.mp p.2).2⟩) hex
            rw [hzero, abs_zero, mul_zero]
            exact Finset.sum_nonneg fun r' _ => by simp [hex r']
      _ = ∑ r : Fin ℓ, ∑ p ∈ Pset.filter (fun p => P₀ < p.1), (if p.1 ∈ S r then
            (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) *
              (E_Q * (∏ i ∈ Finset.univ.erase r, E_bump i) * (‖v r p.1‖ * E_deriv r)) else 0) := Finset.sum_comm
      _ ≤ E_Q * ∑ r : Fin ℓ, (∏ i ∈ Finset.univ.erase r, E_bump i) *
            (∑ p ∈ (S r).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v r p‖) * E_deriv r := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r _ => ?_
          set Cr : ℝ := E_Q * (∏ i ∈ Finset.univ.erase r, E_bump i) * E_deriv r
          have hCr_nn : 0 ≤ Cr := mul_nonneg (mul_nonneg hEQ_nn (Finset.prod_nonneg fun i _ => hEb_nn i)) (hEd_nn r)
          have hterm_eq : ∀ p ∈ Pset.filter (fun p => P₀ < p.1),
              (if p.1 ∈ S r then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) *
                (E_Q * (∏ i ∈ Finset.univ.erase r, E_bump i) * (‖v r p.1‖ * E_deriv r)) else 0) =
              Cr * (if p.1 ∈ S r then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * ‖v r p.1‖ else 0) :=
            fun p _ => by split_ifs <;> dsimp only [Cr] <;> ring
          rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
          have hsub_sum : ∑ p ∈ Pset.filter (fun p => P₀ < p.1),
                (if p.1 ∈ S r then (Real.log (p.1 : ℝ) / Real.sqrt (p.1 : ℝ)) * ‖v r p.1‖ else 0) ≤
              ∑ q ∈ (S r).filter (fun q => P₀ < q), (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * ‖v r q‖ := by
            rw [← Finset.sum_filter,
              (Finset.sum_image (s := (Pset.filter (fun p => P₀ < p.1)).filter (fun p => p.1 ∈ S r))
                (f := fun q : ℕ => (Real.log (q : ℝ) / Real.sqrt (q : ℝ)) * ‖v r q‖)
                (g := Subtype.val) fun _ _ _ _ h => Subtype.ext h).symm]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q hq _ =>
              mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp (hS r (Finset.mem_filter.mp hq).1)).2.one_lt.le))
                (Real.sqrt_nonneg _)) (norm_nonneg _)
            intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
          exact (mul_le_mul_of_nonneg_left hsub_sum hCr_nn).trans_eq (by dsimp only [Cr]; ring)
  change |∑ p ∈ (primesUpTo (max X₁ X₂)).attach,
      ∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)), (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) * corr p k| ≤ _
  linarith [hsum_tri, hpart, hsmall, hlarge]

/-! ## 3. Global-Tilt Sigma-Grid Collapse for Both Bump Product and Derivative Sum -/

/-- **Sigma-Grid Collapse for Multi-Block Bump Products & Derivative Sums (ZERO `2^ℓ` loss):**
Given nonnegative block functions `Eb₀, Ed₀ : ℤ → ℝ` and `Eb_t, Ed_t : Fin m → ℤ → ℝ`
satisfying global-tilt upper bounds `Ab₀, Ad₀, Ab_t, Ad_t`, collapses BOTH:
1. `∑_{n_tail, n₀} Eb₀ n₀ * ∏ k, Eb_t k (n_tail k) ≤ e^{-λ u + 2 |λ|} * Ab₀ * ∏ k, Ab_t k`,
2. `∑_{n_tail, n₀} (w₀ * Ed₀ n₀ * ∏ k, Eb_t k + ∑ r, w_t r * Eb₀ n₀ * Ed_t r * ∏_{k ≠ r} Eb_t k)
     ≤ e^{-λ u + 2 |λ|} * (w₀ * Ad₀ * ∏ k, Ab_t k + ∑ r, w_t r * Ab₀ * Ad_t r * ∏_{k ≠ r} Ab_t k)`. -/
theorem sigma_grid_bump_and_deriv_collapse {m : ℕ} {Δ τ : Fin (m + 1) → ℝ} {lam u : ℝ}
    (I_tail : Fin m → Finset ℤ) (I₀ : (Fin m → ℤ) → Finset ℤ)
    (hwin : ∀ n_tail ∈ Fintype.piFinset I_tail, ∀ n₀ ∈ I₀ n_tail,
      u - 2 ≤ gridPoint (Δ 0) (τ 0) n₀ + ∑ k : Fin m, gridPoint (Δ k.succ) (τ k.succ) (n_tail k) ∧
      gridPoint (Δ 0) (τ 0) n₀ + ∑ k : Fin m, gridPoint (Δ k.succ) (τ k.succ) (n_tail k) ≤ u)
    (Eb₀ Ed₀ : ℤ → ℝ) (hEb₀_nn : ∀ n, 0 ≤ Eb₀ n) (hEd₀_nn : ∀ n, 0 ≤ Ed₀ n)
    (Eb_t Ed_t : Fin m → ℤ → ℝ) (hEbt_nn : ∀ k n, 0 ≤ Eb_t k n) (hEdt_nn : ∀ k n, 0 ≤ Ed_t k n)
    {Ab₀ Ad₀ w₀ : ℝ} {Ab_t Ad_t w_t : Fin m → ℝ}
    (hAb₀_nn : 0 ≤ Ab₀) (hAd₀_nn : 0 ≤ Ad₀) (hw₀_nn : 0 ≤ w₀) (hwt_nn : ∀ r, 0 ≤ w_t r)
    (hAb₀ : ∀ n_tail ∈ Fintype.piFinset I_tail,
      ∑ n₀ ∈ I₀ n_tail, Real.exp (lam * gridPoint (Δ 0) (τ 0) n₀) * Eb₀ n₀ ≤ Ab₀)
    (hAd₀ : ∀ n_tail ∈ Fintype.piFinset I_tail,
      ∑ n₀ ∈ I₀ n_tail, Real.exp (lam * gridPoint (Δ 0) (τ 0) n₀) * Ed₀ n₀ ≤ Ad₀)
    (hAbt : ∀ k : Fin m,
      ∑ n ∈ I_tail k, Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) n) * Eb_t k n ≤ Ab_t k)
    (hAdt : ∀ k : Fin m,
      ∑ n ∈ I_tail k, Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) n) * Ed_t k n ≤ Ad_t k) :
    (∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail,
        Eb₀ n₀ * ∏ k : Fin m, Eb_t k (n_tail k) ≤
      Real.exp (-lam * u + 2 * |lam|) * (Ab₀ * ∏ k : Fin m, Ab_t k)) ∧
    (∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail,
        (w₀ * (Ed₀ n₀ * ∏ k : Fin m, Eb_t k (n_tail k)) +
          ∑ r : Fin m, w_t r * (Eb₀ n₀ * (Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k)))) ≤
      Real.exp (-lam * u + 2 * |lam|) *
        (w₀ * (Ad₀ * ∏ k : Fin m, Ab_t k) +
          ∑ r : Fin m, w_t r * (Ab₀ * (Ad_t r * ∏ k ∈ Finset.univ.erase r, Ab_t k)))) := by
  have h1 := global_tilt_sigma_sum_le I_tail I₀ hwin Eb₀ hEb₀_nn Eb_t hEbt_nn hAb₀_nn hAb₀ hAbt
  refine ⟨h1, ?_⟩
  have h2_0 := global_tilt_sigma_sum_le I_tail I₀ hwin Ed₀ hEd₀_nn Eb_t hEbt_nn hAd₀_nn hAd₀ hAbt
  have h2_r : ∀ r : Fin m,
      ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail,
          Eb₀ n₀ * (Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k)) ≤
        Real.exp (-lam * u + 2 * |lam|) * (Ab₀ * (Ad_t r * ∏ k ∈ Finset.univ.erase r, Ab_t k)) := fun r => by
    let Et_r : Fin m → ℤ → ℝ := fun k n => if k = r then Ed_t k n else Eb_t k n
    let At_r : Fin m → ℝ := fun k => if k = r then Ad_t k else Ab_t k
    have hEtr_nn : ∀ k n, 0 ≤ Et_r k n := fun k n => by dsimp only [Et_r]; split_ifs <;> [exact hEdt_nn k n; exact hEbt_nn k n]
    have hAtr : ∀ k, ∑ n ∈ I_tail k, Real.exp (lam * gridPoint (Δ k.succ) (τ k.succ) n) * Et_r k n ≤ At_r k := fun k => by
      dsimp only [Et_r, At_r]; split_ifs <;> [exact hAdt k; exact hAbt k]
    have hcol := global_tilt_sigma_sum_le I_tail I₀ hwin Eb₀ hEb₀_nn Et_r hEtr_nn hAb₀_nn hAb₀ hAtr
    have hprod_lhs : ∀ n_tail : Fin m → ℤ,
        ∏ k : Fin m, Et_r k (n_tail k) = Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k) := fun n_tail => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [Et_r, ↓reduceIte]; congr 1
      exact Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    have hprod_rhs : ∏ k : Fin m, At_r k = Ad_t r * ∏ k ∈ Finset.univ.erase r, Ab_t k := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [At_r, ↓reduceIte]; congr 1
      exact Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    simpa only [hprod_lhs, hprod_rhs] using hcol
  have hsplit : ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail,
        (w₀ * (Ed₀ n₀ * ∏ k : Fin m, Eb_t k (n_tail k)) +
          ∑ r : Fin m, w_t r * (Eb₀ n₀ * (Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k)))) =
      w₀ * (∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail, Ed₀ n₀ * ∏ k : Fin m, Eb_t k (n_tail k)) +
      ∑ r : Fin m, w_t r * (∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail,
        Eb₀ n₀ * (Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k))) := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have hswap : ∀ r : Fin m, ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail,
          w_t r * (Eb₀ n₀ * (Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k))) =
        w_t r * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail,
          Eb₀ n₀ * (Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k)) := fun r => by
      simp_rw [← Finset.mul_sum]
    have hinner_comm : ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail,
          ∑ r : Fin m, w_t r * (Eb₀ n₀ * (Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k))) =
        ∑ r : Fin m, ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail,
          w_t r * (Eb₀ n₀ * (Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k))) := by
      have h1' : ∀ n_tail ∈ Fintype.piFinset I_tail,
          ∑ n₀ ∈ I₀ n_tail, ∑ r : Fin m, w_t r * (Eb₀ n₀ * (Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k))) =
          ∑ r : Fin m, ∑ n₀ ∈ I₀ n_tail, w_t r * (Eb₀ n₀ * (Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k))) :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1', Finset.sum_comm]
    rw [hinner_comm]
    exact Finset.sum_congr rfl fun r _ => hswap r
  rw [hsplit]
  have hterm0 : w₀ * (∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail, Ed₀ n₀ * ∏ k : Fin m, Eb_t k (n_tail k)) ≤
      Real.exp (-lam * u + 2 * |lam|) * (w₀ * (Ad₀ * ∏ k : Fin m, Ab_t k)) := by
    have := mul_le_mul_of_nonneg_left h2_0 hw₀_nn; linarith
  have htermr : ∑ r : Fin m, w_t r * (∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ I₀ n_tail,
        Eb₀ n₀ * (Ed_t r (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_t k (n_tail k))) ≤
      Real.exp (-lam * u + 2 * |lam|) * ∑ r : Fin m, w_t r * (Ab₀ * (Ad_t r * ∏ k ∈ Finset.univ.erase r, Ab_t k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have := mul_le_mul_of_nonneg_left (h2_r r) (hwt_nn r); linarith
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `primeBlock_shift_mvt_le_derivEnv` at `S = {2}, v = 0, w = 1, Δ = 10, X = 1, u = 0`. -/
example :
    |∫ ω : SteinhausSpace 2,
        (bfhBumpSq 10 1).eval (steinhausPrimeBlockSum 2 {2}
          (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
          (fun _ => 0) (fun _ => 1) ω - 0) *
        (fourier (1 : ℤ) (ω ⟨2, mem_primesUpTo.mpr ⟨le_rfl, Nat.prime_two⟩⟩)).re ∂(steinhausMeasure 2)| ≤
      ‖(0 : ℂ)‖ * ∫ ω : SteinhausSpace 2,
        blockDerivEnv 10 1 (steinhausPrimeBlockSum 2 {2}
          (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
          (fun _ => 0) (fun _ => 1) ω - 0) ∂(steinhausMeasure 2) :=
  primeBlock_shift_mvt_le_derivEnv {2}
    (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
    (fun _ => 0) (fun _ => 1) (Finset.mem_singleton_self 2) le_rfl le_rfl (by norm_num) 0

end MicroWindow.SeamAB
