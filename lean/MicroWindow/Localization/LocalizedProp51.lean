/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Localization.LocalizedProp51Shift
import MicroWindow.RationalMVT.RatMV
import MicroWindow.RationalMVT.RatLG
import Mathlib.Tactic

/-!
# companion Localization — Proposition 3.2 (`S01` Prop. 2.2: Localized Prop. 5.1 at `a_ℓ`)

100% pure-Mathlib proof of `companion` Proposition 3.2 (`S01` Prop. 2.2) for general disjoint prime-block
sums `Y_1, ..., Y_ℓ` and ordinary (homogeneous for RH) Dirichlet polynomial `Q` on primes disjoint
from the blocks (`this-series`, Wave 2A-1):
1. `f141_prop32_localized_continuous`: unconditional continuous average `E[‖Q‖² 1_{G_ℓ(u)}]` on
   `[T, 2T]` via BFH §5 polynomial bumps, `rational_mv_mvt`, `steinhaus_second_moment`,
   `steinhaus_multiblock_tilt_factorization`, and `single_block_gaussian_bump_bound`.
2. `f141_prop32_localized_discrete_RH`: RH discrete zero average `E₀[‖Q‖² 1_{G_ℓ(u)}]` on
   `T < γ ≤ 2T` via `rational_lg_mvt_E0`, `ratShift_localized_product_bound` (homogeneity
   vanishing + Lemma 3.1 MVT + `k ≥ 2`), and `single_block_gaussian_bump_bound`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT

namespace MicroWindow.Localization

noncomputable section

/-! ## 1. Proposition 3.2 (`S01` Prop. 2.2) — Unconditional Continuous Average `E` -/

private lemma pointwise_localized_indicator_le {ℓ : ℕ} (X_Q : ℕ) (q : ℕ → ℂ)
    (S : Fin ℓ → Finset ℕ) (v : Fin ℓ → ℕ → ℂ) (u Δ X : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hX : ∀ i, 1 ≤ X i) (t : ℝ) :
    (if ∀ i : Fin ℓ, primeRealSum (S i) (v i) t ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)
      then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
    ‖(∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) *
      ∏ i : Fin ℓ, (((bfhBumpPoly (Δ i) (X i)).eval (primeRealSum (S i) (v i) t - u i) : ℝ) : ℂ)‖ ^ 2 := by
  rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  by_cases hmem : ∀ i : Fin ℓ, primeRealSum (S i) (v i) t ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)
  · simp only [hmem, implies_true, ↓reduceIte]
    have hprod_ge1 : (1 : ℝ) ≤ ∏ i : Fin ℓ,
        ‖(((bfhBumpPoly (Δ i) (X i)).eval (primeRealSum (S i) (v i) t - u i) : ℝ) : ℂ)‖ ^ 2 := by
      rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin ℓ)))]
      refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hP : ((bfhBumpPoly (Δ i) (X i)).eval (primeRealSum (S i) (v i) t - u i)) ^ 2 =
          (bfhBumpSq (Δ i) (X i)).eval (primeRealSum (S i) (v i) t - u i) := by
        unfold bfhBumpSq; rw [Polynomial.eval_pow]
      rw [hP]
      have hi := hmem i
      exact bfhBumpSq_ge_one_on_support (hΔ i) (hX i) ⟨by linarith [hi.1], by linarith [hi.2]⟩
    calc ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2
        = ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod_ge1 (sq_nonneg _)
  · simp only [hmem, ↓reduceIte]; positivity

/-- **Proposition 3.2 (`S01` Prop. 2.2 — Continuous Average `E` on `[T, 2T]`):**
Unconditional 100% pure-Mathlib localized second-moment bound combining BFH §5 polynomial bumps,
`prod_Q_mul_bumps_eq_ratPoly`, `rational_mv_mvt`, `steinhaus_second_moment`,
`steinhaus_multiblock_tilt_factorization`, and `single_block_gaussian_bump_bound`. -/
theorem f141_prop32_localized_continuous {ℓ M X_Q : ℕ}
    (hXQ : 1 ≤ X_Q) (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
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
    (hM_big : max (X_Q * ∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree)
        (∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree) ≤ M)
    {T : ℝ} (hT : 0 < T) :
    let N_prod := ∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree
    let X₁ := X_Q * N_prod
    let X₂ := N_prod
    (1 / T) * ∫ t in T..(2 * T),
        (if ∀ i : Fin ℓ, primeRealSum (S i) (v i) t ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)
          then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
      (1 + 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T)) *
        (∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
        ∏ i : Fin ℓ, blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i) := by
  intro N_prod X₁ X₂
  let hSM : ∀ i, S i ⊆ primesUpTo M := fun i _ hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS i hp)).2⟩
  obtain ⟨c_H, hcH_det, hcH_st⟩ :=
    prod_Q_mul_bumps_eq_ratPoly (M := M) q B hB hBM S hS v u (fun i => bfhBumpPoly (Δ i) (X i))
  have hN_pos : 1 ≤ N_prod := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (hB i)
  have hX₁_pos : 1 ≤ X₁ := Nat.mul_pos hXQ hN_pos
  have hpt_dom : ∀ t : ℝ,
      (if ∀ i : Fin ℓ, primeRealSum (S i) (v i) t ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)
        then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
      ‖ratPoly X₁ X₂ c_H t‖ ^ 2 := fun t => by
    rw [← hcH_det t]; exact pointwise_localized_indicator_le X_Q q S v u Δ X hΔ hX t
  have hY_cont : ∀ i : Fin ℓ, Continuous (primeRealSum (S i) (v i)) := fun i => by
    have hrew : primeRealSum (S i) (v i) = fun t =>
        (ratPoly (B i) (B i) (primeShiftCoeff (S i) (v i) 0) t).re := by
      ext t
      have h1 := primeRealSum_sub_eq_ratPoly (hB i) (hS i) (v i) 0 t
      rw [sub_zero] at h1
      simpa using congrArg Complex.re h1
    rw [hrew]; exact Complex.continuous_re.comp (continuous_ratPoly (B i) (B i) _)
  have hQ_cont : Continuous (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2) := by
    have hrew : (fun t : ℝ => ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2) =
        fun t => ‖ratPoly X_Q 1 (dirichletToRatCoeff q) t‖ ^ 2 := by
      ext t; rw [dirichletPoly_eq_ratPoly]
    rw [hrew]; exact (continuous_ratPoly X_Q 1 _).norm.pow 2
  have hmeas_G : MeasurableSet {t : ℝ | ∀ i : Fin ℓ, primeRealSum (S i) (v i) t ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)} := by
    have hset : {t : ℝ | ∀ i : Fin ℓ, primeRealSum (S i) (v i) t ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)} =
        ⋂ i : Fin ℓ, (primeRealSum (S i) (v i)) ⁻¹' Set.Icc (u i) (u i + (Δ i)⁻¹) := by ext t; simp
    rw [hset]
    exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (hY_cont i).measurable
  have hLHS_int : IntervalIntegrable (fun t : ℝ =>
      if ∀ i : Fin ℓ, primeRealSum (S i) (v i) t ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)
        then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0)
      volume T (2 * T) := by
    have hQ_int := hQ_cont.intervalIntegrable (μ := volume) T (2 * T)
    have hint_ind : IntervalIntegrable
        (Set.indicator {t : ℝ | ∀ i : Fin ℓ, primeRealSum (S i) (v i) t ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)}
          (fun t : ℝ => ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2))
        volume T (2 * T) := ⟨hQ_int.1.indicator hmeas_G, hQ_int.2.indicator hmeas_G⟩
    exact hint_ind.congr fun t _ => by simp [Set.indicator]
  have hRHS_int : IntervalIntegrable (fun t : ℝ => ‖ratPoly X₁ X₂ c_H t‖ ^ 2) volume T (2 * T) :=
    ((continuous_ratPoly X₁ X₂ c_H).norm.pow 2).intervalIntegrable T (2 * T)
  have hint_le : (1 / T) * ∫ t in T..(2 * T),
        (if ∀ i : Fin ℓ, primeRealSum (S i) (v i) t ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)
          then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
      (1 / T) * ∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c_H t‖ ^ 2 :=
    mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on (by linarith) hLHS_int hRHS_int fun t _ => hpt_dom t)
      (by positivity)
  have hmv := (abs_le.mp (rational_mv_mvt hX₁_pos hN_pos hT c_H)).2
  have hst_sq : ∀ ω : SteinhausSpace M,
      ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 =
        ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) := fun ω => by
    rw [← hcH_st ω]; exact norm_sq_prod_Q_bumps q S hSM v u Δ X ω
  have hdiag_le : ratDiag X₁ X₂ c_H ≤
      (∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
        ∏ i : Fin ℓ, blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i) := by
    rw [← steinhaus_second_moment hM_big c_H]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hst_sq)]
    rw [steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
      (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2)
      (steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ)
      (fun i ω => (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i))
      (fun i ω₁ ω₂ h => by dsimp only; rw [steinhausPrimeRealSum_depends_on (S i) (hSM i) (v i) ω₁ ω₂ h])]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _)
        fun i _ => single_block_gaussian_bump_bound (S i) (hSM i) (v i) (hΔ i) (hX i)
          (hBmax i) (hσ i) (ha i) (hbdd i) (hvar i) (hlam i))
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
  have hcoef_nn : 0 ≤ 1 + 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T) := by positivity
  calc _ ≤ (1 / T) * ∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c_H t‖ ^ 2 := hint_le
    _ ≤ (1 + 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T)) * ratDiag X₁ X₂ c_H := by linarith
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hdiag_le hcoef_nn

/-! ## 2. Proposition 3.2 (`S01` Prop. 2.2) — RH Discrete Zero Average `E₀` -/

/-- **Proposition 3.2 (`S01` Prop. 2.2 — RH Discrete Zero Average `E₀` on `T < γ ≤ 2T`):**
100% pure-Mathlib proof under `RiemannHypothesis`, assembling `rational_lg_mvt_E0`,
`prod_Q_mul_bumps_eq_ratPoly`, `steinhaus_second_moment`, `steinhaus_multiblock_tilt_factorization`,
`ratShift_localized_product_bound` (homogeneity vanishing + Lemma 3.1 MVT + `k ≥ 2`), and
`single_block_gaussian_bump_bound`. -/
theorem f141_prop32_localized_discrete_RH :
    ∃ C_LG T_min : ℝ, 0 < C_LG ∧ 10 ≤ T_min ∧
      (∀ T : ℝ, T_min ≤ T → (T / (8 * Real.pi)) * Real.log T ≤ (Zeta23.Ncount T (2 * T) : ℝ)) ∧
      (RiemannHypothesis → ∀ {ℓ M X_Q q₀ P₀ : ℕ}
        (_hXQ : 1 ≤ X_Q) (q : ℕ → ℂ) (S_Q : Finset ℕ)
        (_hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
        (_hhomQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
        (B : Fin ℓ → ℕ) (_hB : ∀ i, 1 ≤ B i) (_hBM : ∀ i, B i ≤ M)
        (S : Fin ℓ → Finset ℕ) (_hS : ∀ i, S i ⊆ primesUpTo (B i))
        (_hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
        (_hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
        (v : Fin ℓ → ℕ → ℂ) (u Δ X B_max σ a : Fin ℓ → ℝ)
        (_hΔ : ∀ i, 10 ≤ Δ i) (_hX : ∀ i, 1 ≤ X i)
        (_hBmax : ∀ i, 0 < B_max i) (_hσ : ∀ i, 0 < σ i) (_ha : ∀ i, 0 ≤ a i)
        (_hbdd : ∀ i, ∀ p ∈ S i, ‖v i p‖ ≤ B_max i)
        (_hvar : ∀ i, (σ i) ^ 2 = (1 / 2 : ℝ) * ∑ p ∈ S i, ‖v i p‖ ^ 2)
        (_hlam : ∀ i, |u i / (σ i) ^ 2| * B_max i ≤ 1)
        (_hstep : ∀ i, ∀ p ∈ S i, P₀ < p → 2 * ‖v i p‖ ≤ (Δ i) ^ (-4 : ℤ))
        (_hM_big : max (X_Q * ∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree)
            (∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree) ≤ M)
        {T : ℝ} (_hT : T_min ≤ T),
        let N_prod := ∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree
        let X₁ := X_Q * N_prod
        let X₂ := N_prod
        let E_Q := ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)
        (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
            (Zeta23.zeroMult ρ : ℝ) *
              (if ∀ i : Fin ℓ, primeRealSum (S i) (v i) ρ.im ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)
                then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I))‖ ^ 2 else 0)) /
          (Zeta23.Ncount T (2 * T) : ℝ) ≤
          (1 + C_LG * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
                (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) +
              (8 / Real.log T) *
                (1280 * Real.log (2 * (max X₁ X₂ : ℝ)) +
                  ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ))) *
            (E_Q * ∏ i : Fin ℓ, blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i)) +
          (8 / Real.log T) * E_Q * ∑ m : Fin ℓ,
            (∏ i ∈ Finset.univ.erase m,
              blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i)) *
            (∑ p ∈ (S m).filter (fun p => P₀ < p),
              (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖) *
            blockDerivUpper (S m) (v m) (Δ m) (X m) (B_max m) (σ m) (u m) (a m)) := by
  obtain ⟨C_LG, T_min, hCLG, hTmin, hN_lb, hLG⟩ := rational_lg_mvt_E0
  refine ⟨C_LG, T_min, hCLG, hTmin, hN_lb, fun hRH ℓ M X_Q q₀ P₀ hXQ q S_Q hsuppQ hhomQ B hB hBM
    S hS hdisjQ hdisjS v u Δ X B_max σ a hΔ hX hBmax hσ ha hbdd hvar hlam hstep hM_big T hT => ?_⟩
  intro N_prod X₁ X₂ E_Q
  let hSM : ∀ i, S i ⊆ primesUpTo M := fun i _ hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS i hp)).2⟩
  obtain ⟨c_H, hcH_det, hcH_st⟩ :=
    prod_Q_mul_bumps_eq_ratPoly (M := M) q B hB hBM S hS v u (fun i => bfhBumpPoly (Δ i) (X i))
  have hN_pos : 1 ≤ N_prod := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (hB i)
  have hX₁_pos : 1 ≤ X₁ := Nat.mul_pos hXQ hN_pos
  have hT10 : 10 ≤ T := hTmin.trans hT
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hN_ge := hN_lb T hT
  have hN_gt0 : 0 < (Zeta23.Ncount T (2 * T) : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
  have hE0_le :
      (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) *
            (if ∀ i : Fin ℓ, primeRealSum (S i) (v i) ρ.im ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)
              then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I))‖ ^ 2 else 0)) /
        (Zeta23.Ncount T (2 * T) : ℝ) ≤ ratZeroAvg X₁ X₂ T c_H := by
    unfold ratZeroAvg
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ρ _ => ?_) hN_gt0.le
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← hcH_det ρ.im]; exact pointwise_localized_indicator_le X_Q q S v u Δ X hΔ hX ρ.im
  have hlg_ub := (abs_le.mp (hLG hRH X₁ X₂ T c_H hX₁_pos hN_pos hT)).2
  have hfac_le : T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ)) ≤ 8 / Real.log T := by
    rw [div_le_div_iff₀ (mul_pos Real.pi_pos hN_gt0) hlogT_pos]
    have hmul := mul_le_mul_of_nonneg_left hN_ge (by positivity : 0 ≤ 8 * Real.pi)
    have hcancel : 8 * Real.pi * (T / (8 * Real.pi) * Real.log T) = T * Real.log T := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hshift_term : -(T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X₁ X₂ c_H ≤
      (8 / Real.log T) * |ratShift X₁ X₂ c_H| := by
    have h1 : -(T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X₁ X₂ c_H ≤
        (T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * |ratShift X₁ X₂ c_H| := by
      have hpos : 0 ≤ T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ)) := by positivity
      have habs : -ratShift X₁ X₂ c_H ≤ |ratShift X₁ X₂ c_H| := neg_le_abs _
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _))
  have hst_sq : ∀ ω : SteinhausSpace M,
      ‖steinhausRatPoly M X₁ X₂ c_H ω‖ ^ 2 =
        ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 *
          ∏ i : Fin ℓ, (bfhBumpSq (Δ i) (X i)).eval
            (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i) := fun ω => by
    rw [← hcH_st ω]; exact norm_sq_prod_Q_bumps q S hSM v u Δ X ω
  have hdiag_le : ratDiag X₁ X₂ c_H ≤
      E_Q * ∏ i : Fin ℓ, blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i) := by
    rw [← steinhaus_second_moment hM_big c_H]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hst_sq)]
    rw [steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisjS
      (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2)
      (steinhausDirichletPoly_norm_sq_depends_on S_Q q hsuppQ)
      (fun i ω => (bfhBumpSq (Δ i) (X i)).eval (steinhausPrimeRealSum M (S i) (hSM i) (v i) ω - u i))
      (fun i ω₁ ω₂ h => by dsimp only; rw [steinhausPrimeRealSum_depends_on (S i) (hSM i) (v i) ω₁ ω₂ h])]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _)
        fun i _ => single_block_gaussian_bump_bound (S i) (hSM i) (v i) (hΔ i) (hX i)
          (hBmax i) (hσ i) (ha i) (hbdd i) (hvar i) (hlam i))
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
  have hshift_bd := ratShift_localized_product_bound hXQ q S_Q hsuppQ hhomQ B hB hBM S hS
    hdisjQ hdisjS v u Δ X B_max σ a hΔ hX hBmax hσ ha hbdd hvar hlam hstep c_H hM_big hcH_st
  have hLXT_nn : 0 ≤ Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T) := Real.log_nonneg (by
    have h1 : (1 : ℝ) ≤ (X₁ : ℝ) := by exact_mod_cast hX₁_pos
    have h2 : (1 : ℝ) ≤ (X₂ : ℝ) := by exact_mod_cast hN_pos
    have h12 : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by nlinarith
    nlinarith)
  have hcoeff_nn : 0 ≤ 1 + C_LG * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
      (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) := by positivity
  have hdiag_scaled := mul_le_mul_of_nonneg_left hdiag_le hcoeff_nn
  have hshift_scaled := mul_le_mul_of_nonneg_left hshift_bd (by positivity : 0 ≤ 8 / Real.log T)
  linarith [hE0_le, hlg_ub, hshift_term, hdiag_scaled, hshift_scaled]

end

/-! ## Concrete Non-Vacuity Witnesses (`ℓ = 1`, `S_Q = {2}`, `S 0 = {3}`) -/

/-- Non-vacuity witness instantiating BOTH `f141_prop32_localized_continuous` (`E`) and
`f141_prop32_localized_discrete_RH` (`E₀` under `RiemannHypothesis`) on a genuine `ℓ = 1`
prime-block configuration (`S_Q = {2}`, `S 0 = {3}`, `Q(t) = 2^{-it}`, `q₀ = 1`, `P₀ = 2`,
`Δ 0 = 10`, `X 0 = 1`, `v 0 3 = 10⁻⁵`). -/
example :
    let d := (bfhBumpPoly 10 1).natDegree
    let M := max 3 (2 * 3 ^ d)
    let q : ℕ → ℂ := fun n => if n = 2 then 1 else 0
    let S : Fin 1 → Finset ℕ := fun _ => {3}
    let v : Fin 1 → ℕ → ℂ := fun _ p => if p = 3 then ((1 / 100000 : ℝ) : ℂ) else 0
    let σ : Fin 1 → ℝ := fun _ => (1 / 100000 : ℝ) / Real.sqrt 2
    let X₁ := 2 * 3 ^ d
    let X₂ := 3 ^ d
    let E_Q := ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M 2 q ω‖ ^ 2 ∂(steinhausMeasure M)
    ((1 / (100 : ℝ)) * ∫ t in (100 : ℝ)..(2 * 100),
        (if ∀ i : Fin 1, primeRealSum (S i) (v i) t ∈ Set.Icc (0 : ℝ) ((10 : ℝ)⁻¹)
          then ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
      (1 + 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / 100)) * E_Q *
        blockBumpUpper {3} (v 0) 10 1 (1 / 100000) (σ 0) 0 0) ∧
    (∃ C_LG T_min : ℝ, 0 < C_LG ∧ 10 ≤ T_min ∧ (RiemannHypothesis → ∀ T : ℝ, T_min ≤ T →
      (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) *
            (if ∀ i : Fin 1, primeRealSum (S i) (v i) ρ.im ∈ Set.Icc (0 : ℝ) ((10 : ℝ)⁻¹)
              then ‖∑ n ∈ Finset.Icc (1 : ℕ) 2, q n * ((n : ℂ) ^ (-(ρ.im : ℂ) * Complex.I))‖ ^ 2 else 0)) /
        (Zeta23.Ncount T (2 * T) : ℝ) ≤
        (1 + C_LG * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
              (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) +
            (8 / Real.log T) *
              (1280 * Real.log (2 * (max X₁ X₂ : ℝ)) +
                ∑ p ∈ primesUpTo 2, Real.log (p : ℝ) / Real.sqrt (p : ℝ))) *
          (E_Q * blockBumpUpper {3} (v 0) 10 1 (1 / 100000) (σ 0) 0 0) +
        (8 / Real.log T) * E_Q *
          (1 * (∑ p ∈ ({3} : Finset ℕ).filter (fun p => 2 < p),
            (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v 0 p‖) *
            blockDerivUpper {3} (v 0) 10 1 (1 / 100000) (σ 0) 0 0))) := by
  intro d M q S v σ X₁ X₂ E_Q
  have hsuppQ : ∀ n ∈ Finset.Icc (1 : ℕ) 2, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ ({2} : Finset ℕ) := by
    intro n _ hne p hp
    have hn : n = 2 := by by_contra h; exact hne (by simp [q, h])
    subst hn
    obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp hp_dvd)
  have hhomQ : ∀ n ∈ Finset.Icc (1 : ℕ) 2, q n ≠ 0 → n.primeFactorsList.length = 1 := by
    intro n _ hne
    have hn : n = 2 := by by_contra h; exact hne (by simp [q, h])
    subst hn; simp [Nat.primeFactorsList_prime Nat.prime_two]
  have hS : ∀ i : Fin 1, S i ⊆ primesUpTo 3 := fun _ p hp => by
    rw [Finset.mem_singleton.mp hp]
    exact mem_primesUpTo.mpr ⟨le_rfl, Nat.prime_three⟩
  have hdisjQ : ∀ i : Fin 1, Disjoint ({2} : Finset ℕ) (S i) := fun _ => by decide
  have hdisjS : Pairwise fun i j : Fin 1 => Disjoint (S i) (S j) := fun i j hij =>
    absurd (Subsingleton.elim i j) hij
  have hbdd : ∀ i : Fin 1, ∀ p ∈ S i, ‖v i p‖ ≤ (1 / 100000 : ℝ) := fun _ p hp => by
    rw [Finset.mem_singleton.mp hp]; simp [v]
  have hvar : ∀ i : Fin 1, (σ i) ^ 2 = (1 / 2 : ℝ) * ∑ p ∈ S i, ‖v i p‖ ^ 2 := fun _ => by
    simp only [σ, S, v, Finset.sum_singleton, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100000), div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hstep : ∀ i : Fin 1, ∀ p ∈ S i, 2 < p → 2 * ‖v i p‖ ≤ (10 : ℝ) ^ (-4 : ℤ) := fun _ p hp _ => by
    rw [Finset.mem_singleton.mp hp]
    simp only [v, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100000)]
    norm_num
  have hM_big : max (2 * ∏ _i : Fin 1, 3 ^ (bfhBumpPoly 10 1).natDegree)
      (∏ _i : Fin 1, 3 ^ (bfhBumpPoly 10 1).natDegree) ≤ M := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, M, d]
    exact max_le (le_max_right _ _) ((Nat.le_mul_of_pos_left _ (by norm_num)).trans (le_max_right _ _))
  have hcont := f141_prop32_localized_continuous (ℓ := 1) (M := M) (X_Q := 2) (by norm_num) q {2}
    hsuppQ (fun _ => 3) (fun _ => by norm_num) (fun _ => le_max_left _ _) S hS hdisjQ hdisjS
    v (fun _ => 0) (fun _ => 10) (fun _ => 1) (fun _ => 1 / 100000) σ (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by norm_num) (fun _ => by positivity) (fun _ => le_rfl)
    hbdd hvar (fun _ => by simp) hM_big (by norm_num : (0 : ℝ) < 100)
  obtain ⟨C_LG, T_min, hCLG, hTmin, _, hRH_thm⟩ := f141_prop32_localized_discrete_RH
  refine ⟨by simpa [X₁, X₂, d, E_Q] using hcont, ⟨C_LG, T_min, hCLG, hTmin, fun hRH T hT => ?_⟩⟩
  have hdisc := hRH_thm hRH (ℓ := 1) (M := M) (X_Q := 2) (q₀ := 1) (P₀ := 2) (by norm_num) q {2}
    hsuppQ hhomQ (fun _ => 3) (fun _ => by norm_num) (fun _ => le_max_left _ _) S hS hdisjQ hdisjS
    v (fun _ => 0) (fun _ => 10) (fun _ => 1) (fun _ => 1 / 100000) σ (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by norm_num) (fun _ => by positivity) (fun _ => le_rfl)
    hbdd hvar (fun _ => by simp) hstep hM_big hT
  simpa [X₁, X₂, d, E_Q] using hdisc

end MicroWindow.Localization
