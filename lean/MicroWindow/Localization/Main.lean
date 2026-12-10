/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Localization.BFHBumpAux
import MicroWindow.Localization.BFHBump
import MicroWindow.Localization.BFHBumpDirichlet
import MicroWindow.Localization.RieszInterp
import MicroWindow.Localization.BernsteinDeriv
import MicroWindow.Localization.GridCoverHoeffding
import MicroWindow.Localization.TiltingBerryEsseenAux
import MicroWindow.Localization.TiltingBerryEsseen
import MicroWindow.Localization.SteinhausFactorization
import MicroWindow.Localization.LocalizedProp51Aux
import MicroWindow.Localization.LocalizedProp51Shift
import MicroWindow.Localization.LocalizedProp51

/-!
# companion Wave 2A-1 — Pure-Mathlib Master Barrel (`F141Localization.Main`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input structures)
formalization of **companion Wave 2A-1** (`this-series`, `S01` Lem. 2.1 & Prop. 2.2 / `companion`
Lem. 3.1 & Prop. 3.2):
1. **BFH §5 Polynomial Indicator Bump `D_{Δ, 2X}` & `P_{Δ, 2X} = |D_{Δ, 2X}|²`** (`BFHBumpAux`,
   `BFHBump`, `BFHBumpDirichlet`): Fourier–Gaussian smoothing, degree `≤ 200 X Δ⁸`,
   `P ≥ 1` on `[0, Δ⁻¹]`, `P ≤ 1 + 5 exp(-Δ² / 2)` on `[-2X, 2X]`, `P ≤ exp(-Δ²)` off support,
   and exact deterministic/Steinhaus Dirichlet-polynomial product bridge `prod_Q_mul_bumps_eq_ratPoly`.
2. **Riesz Trigonometric Interpolation & Exact `companion` Lemma 3.1** (`RieszInterp`,
   `BernsteinDeriv`): midpoint Bernstein inequality (`midpoint_bernstein_bound`,
   `midpoint_bernstein_sSup`) and exact 3-regime derivative bound `f141_lemma31_bernstein_deriv`.
3. **Phase-Averaging Grid Cover, Hoeffding & Tilted Steinhaus Local Berry–Esseen**
   (`GridCoverHoeffding`, `TiltingBerryEsseenAux`, `TiltingBerryEsseen`): factor `≤ 4` grid cover
   for both discrete sums and continuous integrals, Hoeffding's lemma (`hoeffding_mgf_bound`,
   `steinhaus_hoeffding_mgf_bound`), cubic MGF bound, and tilted Steinhaus local small-ball /
   Gaussian bounds (`steinhaus_local_small_ball_tilted`, `steinhaus_tilted_gaussian_local_bound`).
4. **Multi-Block Tilted Factorization & Prime-Shift Reduction** (`SteinhausFactorization`,
   `LocalizedProp51Aux`, `LocalizedProp51Shift`): exported `steinhaus_multiblock_tilt_factorization`
   (shared with Wave 2A-2 `Prop. 3.3`), homogeneity vanishing `homog_prime_shift_eq_zero`,
   `k ≥ 2` prime-power sum bound, and `θ_p ↦ θ_p + π` MVT + Lemma 3.1 bound.
5. **Proposition 3.2 (`S01` Prop. 2.2 — Localized Prop. 5.1 at `a_ℓ`)** (`LocalizedProp51`):
   both unconditional continuous average `E` (`f141_prop32_localized_continuous`) and RH discrete
   zero average `E₀` (`f141_prop32_localized_discrete_RH`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory
open MicroWindow.RationalMVT

namespace MicroWindow.Localization

noncomputable section

/-- **Master Theorem for companion Wave 2A-1 (100% Pure-Mathlib, Zero external-input):**
Bundles the five core certified pillars of `F141Localization`:
1. BFH §5 polynomial indicator bump bounds (`≥ 1` on `[0, Δ⁻¹]`, `≤ 1 + 5 exp(-Δ² / 2)` on
   `[-2X, 2X]`, `≤ exp(-Δ²)` off `[-Δ⁻⁴, Δ⁻¹ + Δ⁻⁴]`),
2. Exact `companion` Lemma 3.1 (`S01` Lem. 2.1) Bernstein localized derivative bound,
3. Phase-averaging grid cover (factor `≤ 4`, discrete & continuous) + Tilted Steinhaus Gaussian
   local bound,
4. Exported multi-block Steinhaus factorization `steinhaus_multiblock_tilt_factorization`
   (shared with Wave 2A-2 `Prop. 3.3`),
5. Proposition 3.2 (`S01` Prop. 2.2) for both unconditional continuous `E` and RH discrete `E₀`. -/
theorem f141_localization_master :
    (∀ {Δ X z : ℝ}, 10 ≤ Δ → 1 ≤ X →
      (z ∈ Set.Icc 0 Δ⁻¹ → 1 ≤ (bfhBumpSq Δ X).eval z) ∧
      (|z| ≤ 2 * X → (bfhBumpSq Δ X).eval z ≤ 1 + 5 * Real.exp (-Δ ^ 2 / 2)) ∧
      (|z| ≤ 2 * X → z ∉ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) →
        (bfhBumpSq Δ X).eval z ≤ Real.exp (-Δ ^ 2))) ∧
    (∀ {Δ X : ℝ}, 10 ≤ Δ → 1 ≤ X → ∀ z : ℝ,
      let D := bfhBumpPoly Δ X
      let P := bfhBumpSq Δ X
      let d := D.natDegree
      |P.derivative.eval z| ≤
        (if z ∈ Set.Icc (-2 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 2 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) +
        (if |z| ≤ X then 2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) else 0) +
        (if X < |z| then 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) else 0)) ∧
    ((∀ {ι : Type} (Z : Finset ι) (w : ι → ℝ), (∀ z ∈ Z, 0 ≤ w z) →
        ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ (Δ : Fin ℓ → ℝ), (∀ i, 0 < Δ i) →
        (∑ i : Fin ℓ, 6 * (Δ i) ^ (-3 : ℤ) ≤ 1 / 2) → ∀ (Y : Fin ℓ → ι → ℝ),
          ∃ τ ∈ Set.Ico (0 : ℝ) 1,
            ∑ z ∈ Z, w z ≤ 4 * ∑ z ∈ Z,
              (if ∀ i : Fin ℓ, gridCovered (Δ i) τ (Y i z) then w z else 0)) ∧
      (∀ {T U : ℝ}, T ≤ U → ∀ (F : ℝ → ℝ), (∀ t, 0 ≤ F t) → IntervalIntegrable F volume T U →
        ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ (Δ : Fin ℓ → ℝ), (∀ i, 0 < Δ i) →
        (∑ i : Fin ℓ, 6 * (Δ i) ^ (-3 : ℤ) ≤ 1 / 2) → ∀ (Y : Fin ℓ → ℝ → ℝ),
        (∀ τ : ℝ, IntervalIntegrable
          (fun t => if ∀ i : Fin ℓ, gridCovered (Δ i) τ (Y i t) then F t else 0) volume T U) →
          ∃ τ ∈ Set.Ico (0 : ℝ) 1,
            ∫ t in T..U, F t ≤ 4 * ∫ t in T..U,
              (if ∀ i : Fin ℓ, gridCovered (Δ i) τ (Y i t) then F t else 0)) ∧
      (∀ {M : ℕ} (B : Finset ℕ) (hB : B ⊆ primesUpTo M) (v : ℕ → ℂ)
        {B_max σ u : ℝ}, 0 < B_max → 0 < σ → (∀ p ∈ B, ‖v p‖ ≤ B_max) →
        σ ^ 2 = (1 / 2 : ℝ) * ∑ p ∈ B, ‖v p‖ ^ 2 → |u / σ ^ 2| * B_max ≤ 1 →
        ∀ {m : ℕ}, 1 ≤ m →
          let lam := u / σ ^ 2
          let M3 := ∑ p ∈ B, ‖v p‖ ^ 3
          ∫ ω : SteinhausSpace M,
              (if steinhausPrimeRealSum M B hB v ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ))
                then (1 : ℝ) else 0) ∂(steinhausMeasure M) ≤
            (2 * (m : ℝ)) * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi) *
              Real.exp (2 + |lam| * (m : ℝ) + |lam| ^ 3 / 2 * M3) * σ⁻¹ *
              Real.exp (-u ^ 2 / (2 * σ ^ 2))) ∧
      (∀ {M ℓ : ℕ} (S_Q : Finset ℕ) (S : Fin ℓ → Finset ℕ),
        (∀ i : Fin ℓ, Disjoint S_Q (S i)) →
        (Pairwise fun i j => Disjoint (S i) (S j)) →
        ∀ (F : SteinhausSpace M → ℝ), DependsOnPrimes M S_Q F →
        ∀ (g : Fin ℓ → SteinhausSpace M → ℝ), (∀ i, DependsOnPrimes M (S i) (g i)) →
          ∫ ω : SteinhausSpace M, F ω * (∏ i : Fin ℓ, g i ω) ∂(steinhausMeasure M) =
            (∫ ω : SteinhausSpace M, F ω ∂(steinhausMeasure M)) *
              ∏ i : Fin ℓ, ∫ ω : SteinhausSpace M, g i ω ∂(steinhausMeasure M))) ∧
    (∀ {ℓ M X_Q : ℕ} (_hXQ : 1 ≤ X_Q) (q : ℕ → ℂ) (S_Q : Finset ℕ)
      (_hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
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
      (_hM_big : max (X_Q * ∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree)
          (∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree) ≤ M)
      {T : ℝ} (_hT : 0 < T),
      let N_prod := ∏ i : Fin ℓ, (B i) ^ (bfhBumpPoly (Δ i) (X i)).natDegree
      let X₁ := X_Q * N_prod
      let X₂ := N_prod
      (1 / T) * ∫ t in T..(2 * T),
          (if ∀ i : Fin ℓ, primeRealSum (S i) (v i) t ∈ Set.Icc (u i) (u i + (Δ i)⁻¹)
            then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
        (1 + 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T)) *
          (∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)) *
          ∏ i : Fin ℓ, blockBumpUpper (S i) (v i) (Δ i) (X i) (B_max i) (σ i) (u i) (a i)) ∧
    (∃ C_LG T_min : ℝ, 0 < C_LG ∧ 10 ≤ T_min ∧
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
            blockDerivUpper (S m) (v m) (Δ m) (X m) (B_max m) (σ m) (u m) (a m))) :=
  ⟨fun {_ _ _} hΔ hX => ⟨fun hz => bfhBumpSq_ge_one_on_support hΔ hX hz,
      fun hz => bfhBumpSq_le_one_add_exp hΔ hX hz,
      fun hz hoff => (bfhBumpSq_off_support_le hΔ hX hz hoff).2⟩,
   fun {_ _} hΔ hX z => f141_lemma31_bernstein_deriv hΔ hX z,
   ⟨fun {_} Z w hw {_} hℓ Δ hΔ hsum Y =>
      phase_averaging_grid_cover_sum Z w hw hℓ Δ hΔ hsum Y,
    fun {_ _} hTU F hF_nn hF_int {_} hℓ Δ hΔ hsum Y hcov_int =>
      phase_averaging_grid_cover_integral hTU F hF_nn hF_int hℓ Δ hΔ hsum Y hcov_int,
    fun {_} B hB v {_ _ _} hBmax hσ hbdd hvar hlam {_} hm =>
      steinhaus_tilted_gaussian_local_bound B hB v hBmax hσ hbdd hvar hlam hm,
    fun {_ _} S_Q S hdisjQ hdisj F hF g hg =>
      steinhaus_multiblock_tilt_factorization S_Q S hdisjQ hdisj F hF g hg⟩,
   fun {_ _ _} hXQ q S_Q hsuppQ B hB hBM S hS hdisjQ hdisjS v u Δ X B_max σ a
      hΔ hX hBmax hσ ha hbdd hvar hlam hM_big {_} hT =>
      f141_prop32_localized_continuous hXQ q S_Q hsuppQ B hB hBM S hS hdisjQ hdisjS
        v u Δ X B_max σ a hΔ hX hBmax hσ ha hbdd hvar hlam hM_big hT,
   f141_prop32_localized_discrete_RH⟩

end

/-! ## Concrete Master Non-Vacuity Witness -/

/-- Master non-vacuity witness instantiating ALL five pillars of `f141_localization_master`:
BFH §5 bump (`Δ = 10, X = 1, z = 0`), `companion` Lemma 3.1 Bernstein derivative bound,
discrete phase-averaging grid cover, and BOTH Proposition 3.2 continuous (`E`) and RH discrete
(`E₀`) bounds on a genuine `ℓ = 1` prime-block configuration (`S_Q = {2}`, `S 0 = {3}`,
`Q(t) = 2^{-it}`, `q₀ = 1`, `P₀ = 2`, `v 0 3 = 10⁻⁵`). -/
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
    1 ≤ (bfhBumpSq 10 1).eval 0 ∧
    (bfhBumpSq 10 1).eval 0 ≤ 1 + 5 * Real.exp (-(10 : ℝ) ^ 2 / 2) ∧
    |(bfhBumpSq 10 1).derivative.eval 0| ≤
      (if (0 : ℝ) ∈ Set.Icc (-2 * (10 : ℝ) ^ (-4 : ℤ)) ((10 : ℝ)⁻¹ + 2 * (10 : ℝ) ^ (-4 : ℤ))
        then 800 * (10 : ℝ) ^ 12 else 0) +
      (if |(0 : ℝ)| ≤ 1 then 2 * (d : ℝ) * (10 : ℝ) ^ 4 * Real.exp (-(10 : ℝ) ^ 2) else 0) +
      (if (1 : ℝ) < |(0 : ℝ)| then 16 * Real.pi * (10 : ℝ) ^ 40 * Real.exp (4 * Real.pi * (10 : ℝ) ^ 8 * |(0 : ℝ)|)
        else 0) ∧
    (∃ τ ∈ Set.Ico (0 : ℝ) 1,
      (1 : ℝ) ≤ 4 * (if ∀ _i : Fin 1, gridCovered 10 τ 0 then (1 : ℝ) else 0)) ∧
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
  obtain ⟨hBFH, hLem31, ⟨hGrid, _, _, _⟩, hProp32C, ⟨C_LG, T_min, hCLG, hTmin, _, hProp32RH⟩⟩ :=
    f141_localization_master
  have h0 := hBFH (Δ := 10) (X := 1) (z := 0) (by norm_num) (by norm_num)
  have hL := hLem31 (Δ := 10) (X := 1) (by norm_num) (by norm_num) 0
  have hG := hGrid (Z := ({()} : Finset Unit)) (fun _ => 1) (fun _ _ => zero_le_one)
    (ℓ := 1) le_rfl (fun _ => 10) (fun _ => by norm_num) (by norm_num) (fun _ _ => 0)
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
  have hcont := hProp32C (ℓ := 1) (M := M) (X_Q := 2) (by norm_num) q {2}
    hsuppQ (fun _ => 3) (fun _ => by norm_num) (fun _ => le_max_left _ _) S hS hdisjQ hdisjS
    v (fun _ => 0) (fun _ => 10) (fun _ => 1) (fun _ => 1 / 100000) σ (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by norm_num) (fun _ => by positivity) (fun _ => le_rfl)
    hbdd hvar (fun _ => by simp) hM_big (by norm_num : (0 : ℝ) < 100)
  refine ⟨h0.1 ⟨le_rfl, by positivity⟩, h0.2.1 (by norm_num), hL,
    by simpa using hG, by simpa [X₁, X₂, d, E_Q] using hcont,
    ⟨C_LG, T_min, hCLG, hTmin, fun hRH T hT => ?_⟩⟩
  have hdisc := hProp32RH hRH (ℓ := 1) (M := M) (X_Q := 2) (q₀ := 1) (P₀ := 2) (by norm_num) q {2}
    hsuppQ hhomQ (fun _ => 3) (fun _ => by norm_num) (fun _ => le_max_left _ _) S hS hdisjQ hdisjS
    v (fun _ => 0) (fun _ => 10) (fun _ => 1) (fun _ => 1 / 100000) σ (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by norm_num) (fun _ => by positivity) (fun _ => le_rfl)
    hbdd hvar (fun _ => by simp) hstep hM_big hT
  simpa [X₁, X₂, d, E_Q] using hdisc

end MicroWindow.Localization
