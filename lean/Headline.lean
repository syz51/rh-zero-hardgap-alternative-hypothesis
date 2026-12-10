/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import SolutionTinyBoxClumps
import SolutionParityShiftedHarper
import SolutionLipschitzSeal

/-!
# Five-Minute Referee Showcase — Table A Original Flagship Theorems (`Headline.lean`)

Zero-`sorry`, pure-Mathlib showcase of all three Table-A flagship theorems of the companion
manuscript, strictly segregated from formalized classical and external prerequisites (which live
in `ZeroHardGapAH/KnownExternalInputs.lean` and Table B of `lean/INDEX.md`).

## Modeling Conventions

Every nontrivial-zero set, multiplicity-weighted zero count, separation hypothesis, and discrete
horizontal moment on the user-facing statement surface below is stated directly in canonical
Mathlib primitives (`riemannZeta`, `deriv riemannZeta`, `analyticOrderAt`, `finsum`) with zero
custom zero-sum wrappers:
- Critical-strip nontrivial zeros in `(T₁, T₂]`:
  `{ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}`.
- Multiplicity-weighted zero count in `(T₁, T₂]`:
  `∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)`.
- Multiplicity-weighted discrete horizontal shifted moment over `(T₀, 2 T₀] ∩ S`:
  `∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀} ∩ S, ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))`.

## Table-A Exports
1. `headline_thm1_zero_hardgap_tinybox_cp_and_merged_clumps` (**Theorem 1.1**, Zero-Hard-Gap Vitali bulk excision, perforated tiny-box Cauchy–Pompeiu, and CZ merged-clump closure under RH alone);
2. `headline_thm2_chowla_free_ah_and_shifted_harper_bal16` (**Theorem 1.2**, 100% Chowla-free & Tao–Teräväinen-free rigid AH refutation + 4-regime Shifted-Harper & Gevrey-`G^σ` shell-energy closures under RH alone);
3. `headline_thm3_universal_w11_lipschitz_seal` (**Theorem 1.3**, unconditional universal `W^{1,1}` `γ* = 1/2` regularity seal with explicit constant `2 √2` and exact micro-sawtooth negative Fourier mode).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open ZeroHardGapAH.PaperDefs
open ZeroHardGapAH.Paper

namespace ZeroHardGapAH.Headline

noncomputable section

/-- **Theorem 1.1** (re-exported from `SolutionTinyBoxClumps`). -/
abbrev headline_thm1_zero_hardgap_tinybox_cp_and_merged_clumps :=
  @thm1_zero_hardgap_tinybox_cp_and_merged_clumps

/-- **Theorem 1.2** (re-exported from `SolutionParityShiftedHarper`). -/
abbrev headline_thm2_chowla_free_ah_and_shifted_harper_bal16 :=
  @thm2_chowla_free_ah_and_shifted_harper_bal16

/-- **Theorem 1.3** (re-exported from `SolutionLipschitzSeal`). -/
abbrev headline_thm3_universal_w11_lipschitz_seal :=
  @thm3_universal_w11_lipschitz_seal

end

/-! ## Concrete Non-Vacuity Witness (Preserving Genuine Quantitative Conclusions) -/

/-- Simultaneously instantiates Theorems 1.1, 1.2, and 1.3 at explicit parameters while preserving
substantive quantitative conclusions from all three Table-A flagship theorems. -/
example (hRH : RiemannHypothesis) :
    (∃ C_sub : ℝ, 0 < C_sub ∧
      ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp 10 ≤ T₀ →
        ZeroHardGapSplit (1 / 4) T₀ E → 0 < α → α ≤ 1 / 2 →
        I_neg_subset 1 α T₀ (G_bulk E T₀ 1) ≤ C_sub / α) ∧
    (ZeroHardGapStrictPureAH → False) ∧
    (0 < C_toep_cL2 ∧ C_toep_cL2 < M_sqf) ∧
    (fourierNegCoeff (-(Real.pi / 2)) (3 * Real.pi / 2) 1 (microSawtoothFn (1 / 2)) =
      (((-2 * (1 / 2 : ℝ) * Real.cos (Real.pi * (1 / 2) / 2)) /
        (Real.pi * (1 - (1 / 2 : ℝ) ^ 2)) : ℝ) : ℂ)) ∧
    (2 * Real.sqrt 2 * (1 / Real.sqrt 16) ≤
      Real.sqrt 16 *
        ‖fourierNegCoeff (-(Real.pi / (4 * 16))) (3 * Real.pi / (4 * 16)) (2 * 16)
          (microSawtoothBoundary 16 1)‖) := by
  have h1 := headline_thm1_zero_hardgap_tinybox_cp_and_merged_clumps hRH
    (δ := 1 / 4) (lam := 1) (C₀ := 2) (C₁ := 4) (C_hw := 2) (C_hv := 2) (C_disk := 2) (C_row := 5)
    (C_na_s := 2) (C_na_b := 2)
    (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := headline_thm2_chowla_free_ah_and_shifted_harper_bal16 hRH
    (δ := 1 / 4) (lam := 1) (c_α := 1) (C_α := 2) (C_h := 2) (C_w := 4) (C_na := 2) (C_r := 2)
    (σ := 2) (δ_b := 1) (C₁ := 4)
    (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
  have h3 := headline_thm3_universal_w11_lipschitz_seal
  have hrat : (1 : ℝ) / 16 ≤ 1 / (4 * Real.pi) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_lt_d2])
  exact ⟨h1.1.1.2.2, h2.1.2.1, h2.1.2.2.2,
    h3.2.2.1 (by norm_num) (by norm_num), h3.2.2.2 (by norm_num) one_pos hrat⟩

end ZeroHardGapAH.Headline
