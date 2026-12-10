/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.RatDefs
import MicroWindow.RationalMVT.RatSteinhaus
import MicroWindow.RationalMVT.RatMV
import MicroWindow.RationalMVT.RatLG_Aux
import MicroWindow.RationalMVT.RatLG_Sigma24
import MicroWindow.RationalMVT.RatLG_Sigma3_Part1
import MicroWindow.RationalMVT.RatLG_Sigma3
import MicroWindow.RationalMVT.RatLG_Expand
import MicroWindow.RationalMVT.RatLG

/-!
# companion Theorem 3 — Pure-Mathlib Master Barrel (`RationalMVTMain`)

Zero-`sorry`, zero-custom-axiom, zero-external-input (`Bucket B = 0`) formalization of **Theorem 3**
(`companion` / `S01` Propositions 1.1 & 1.2, `this-series`):
1. **Unconditional Rational Montgomery–Vaughan MVT** (`rational_mv_mvt`, explicit `C_MV = 26`).
2. **Steinhaus Random Model** (`steinhaus_second_moment`, `steinhaus_prime_power_shift`,
   `ratShift_eq_steinhaus_sum`, and product reductions `dirichletPoly_mul_conj_eq_ratPoly`,
   `ratPoly_mul_ratPoly`).
3. **RH Rational Landau–Gonek MVT** (`rational_lg_mvt_Ncount`, `rational_lg_mvt_rvm`,
   `rational_lg_mvt_E0`).
-/

set_option autoImplicit false

open scoped BigOperators
open Complex Real Finset

namespace MicroWindow.RationalMVT

noncomputable section

/-- **Master Theorem 3 (`companion` Propositions 1.1 & 1.2, 100% Pure-Mathlib, Zero external-input):**
Bundles:
1. Unconditional Rational Montgomery–Vaughan MVT (`C_MV = 26`),
2. Steinhaus random second moment `E_r[|Ĥ|²] = C₂`,
3. RH Rational Landau–Gonek MVT (`Ncount` form, `10 ≤ T`),
4. RH Rational Landau–Gonek MVT (`RvM` form, `T_min ≤ T`),
5. Normalized discrete average `E₀[|H|²]` corollary (`T_min ≤ T`). -/
theorem f141_theorem3_rational_mvt :
    (∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ), 1 ≤ X₁ → 1 ≤ X₂ → 0 < T →
      |(1 / T) * (∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2) - ratDiag X₁ X₂ c| ≤
        26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T) * ratDiag X₁ X₂ c) ∧
    (∀ (M X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ), max X₁ X₂ ≤ M →
      ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 ∂(steinhausMeasure M) =
        ratDiag X₁ X₂ c) ∧
    (∃ C : ℝ, 0 < C ∧ (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
      1 ≤ X₁ → 1 ≤ X₂ → 10 ≤ T →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag X₁ X₂ c -
          (T / Real.pi) * ratShift X₁ X₂ c)| ≤
        C * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c)) ∧
    (∃ C T_min : ℝ, 0 < C ∧ 10 ≤ T_min ∧ (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
      1 ≤ X₁ → 1 ≤ X₂ → T_min ≤ T →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        (T / (2 * Real.pi) * Zeta23.ell1 T * ratDiag X₁ X₂ c -
          (T / Real.pi) * ratShift X₁ X₂ c)| ≤
        C * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c)) ∧
    (∃ C T_min : ℝ, 0 < C ∧ 10 ≤ T_min ∧
      (∀ T : ℝ, T_min ≤ T → (T / (8 * Real.pi)) * Real.log T ≤ (Zeta23.Ncount T (2 * T) : ℝ)) ∧
      (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
        1 ≤ X₁ → 1 ≤ X₂ → T_min ≤ T →
        |ratZeroAvg X₁ X₂ T c -
          (ratDiag X₁ X₂ c - (T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X₁ X₂ c)| ≤
          C * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
            (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) *
            ratDiag X₁ X₂ c)) :=
  ⟨fun _ _ _ c hX₁ hX₂ hT => rational_mv_mvt hX₁ hX₂ hT c,
   fun _ _ _ c hM => steinhaus_second_moment hM c,
   rational_lg_mvt_Ncount,
   rational_lg_mvt_rvm,
   rational_lg_mvt_E0⟩

end

/-! ## Concrete Master Non-Vacuity Witness (`X₁ = 3, X₂ = 2`, Genuine Nonzero `c`) -/

/-- Master non-vacuity witness instantiating BOTH Theorem 3(1) (Unconditional Rational MV)
and Theorem 3(2) (RH Rational Landau–Gonek) on `X₁ = 3, X₂ = 2` with genuine nonzero complex
coefficients `c (1, 1) = 1`, `c (2, 1) = 1`, `c (3, 2) = Complex.I` (`ratDiag 3 2 c > 0`). -/
example :
    let c : ℕ × ℕ → ℂ := fun r =>
      if r = (1, 1) then 1 else if r = (2, 1) then 1 else if r = (3, 2) then Complex.I else 0
    0 < ratDiag 3 2 c ∧
    |(1 / (100 : ℝ)) * (∫ t in (100 : ℝ)..(2 * 100), ‖ratPoly 3 2 c t‖ ^ 2) - ratDiag 3 2 c| ≤
      26 * (((3 : ℝ) * (2 : ℝ)) / 100) * ratDiag 3 2 c ∧
    (∃ C : ℝ, 0 < C ∧ (RiemannHypothesis →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite (100 : ℝ) (2 * 100)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly 3 2 c ρ.im‖ ^ 2) -
        ((Zeta23.Ncount (100 : ℝ) (2 * 100) : ℝ) * ratDiag 3 2 c -
          ((100 : ℝ) / Real.pi) * ratShift 3 2 c)| ≤
        C * (3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (3 : ℝ) * (2 : ℝ) * 100)) ^ ((5 : ℝ) / 2) * ratDiag 3 2 c)) := by
  intro c
  have hmem : (1, 1) ∈ ratSet 3 2 :=
    mem_ratSet.mpr ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide⟩
  have hpos : 0 < ratDiag 3 2 c := by
    have hle : ‖c (1, 1)‖ ^ 2 ≤ ratDiag 3 2 c :=
      Finset.single_le_sum (f := fun r => ‖c r‖ ^ 2) (fun _ _ => sq_nonneg _) hmem
    have h1 : ‖c (1, 1)‖ ^ 2 = 1 := by simp [c]
    linarith
  obtain ⟨hMV, _, ⟨C, hC, hLG⟩, _, _⟩ := f141_theorem3_rational_mvt
  exact ⟨hpos,
    hMV 3 2 100 c (by norm_num) (by norm_num) (by norm_num),
    ⟨C, hC, fun hRH => hLG hRH 3 2 100 c (by norm_num) (by norm_num) (by norm_num)⟩⟩

end MicroWindow.RationalMVT
