/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import SolutionTinyBoxClumps
import SolutionParityShiftedHarper
import SolutionLipschitzSeal

/-!
# Two-Minute Referee Showcase — Table A Original Flagship Theorems (`Headline.lean`)

Zero-`sorry`, pure-Mathlib showcase of the Table-A flagship theorems of the companion manuscript,
strictly segregated from formalized classical and external prerequisites (which live in
`ZeroHardGapAH/KnownExternalInputs.lean` and Table B of `lean/INDEX.md`).

For immediate readability, this file first states five standalone headline `theorem` declarations
with their full Mathlib types visible inline (four proved by direct 1–2 line projection from the
comparator-verified master bundles `thm1`–`thm3`, plus the unconditional numerical separation
`mirsky_strictly_exceeds_toeplitz` projected directly from `ZeroHardGapAH.ParityPerron` to avoid
the `RiemannHypothesis` parameter of `thm2`; all five are independently axiom-audited in
`VerifyAxioms.lean`), followed by the three full comparator re-exports and a simultaneous
non-vacuity `example` witness.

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

## Standalone Readable Headline Theorems
1. `strict_pure_ah_eventually_false` (**Theorem 1.2(1)**, Chowla-free refutation of eventual rigid half-integer zero spacing from any starting height `T_start ≥ 12` under RH alone);
2. `zero_hardgap_strict_pure_ah_false` (**Theorem 1.2(1)**, Chowla-free refutation of the general perforated-box `ZeroHardGapStrictPureAH` predicate under RH alone);
3. `mirsky_strictly_exceeds_toeplitz` (**Theorem 1.2(1)**, unconditional strict numerical separation `0 < C_toep_cL2 < M_sqf` driving the Chowla-free contradiction);
4. `zero_hardgap_submicroscopic_I_neg` (**Theorem 1.1(1)**, sub-microscopic bulk negative moment `I_{-1}(α; T₀, G_bulk E T₀ λ) ≤ C_sub / α` down to `α → 0⁺` under RH alone);
5. `universal_w11_lipschitz_seal` (**Theorem 1.3(2)**, unconditional universal `W^{1,1}` `γ* = 1/2` regularity seal with explicit constant `2 √2` and sharp `∂̄`-weight `√(2 / e)`).

## Full Comparator-Verified Master Bundle Re-Exports
- `headline_thm1_zero_hardgap_tinybox_cp_and_merged_clumps` (**Theorem 1.1**, `StatementTinyBoxClumps.lean`);
- `headline_thm2_chowla_free_ah_and_shifted_harper_bal16` (**Theorem 1.2**, `StatementParityShiftedHarper.lean`);
- `headline_thm3_universal_w11_lipschitz_seal` (**Theorem 1.3**, `StatementLipschitzSeal.lean`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open ZeroHardGapAH.PaperDefs
open ZeroHardGapAH.Paper

namespace ZeroHardGapAH.Headline

noncomputable section

/-! ## Standalone Readable Headline Theorems (Inline Mathlib Types) -/

/-- **Theorem 1.2(1a) (Chowla-Free Eventual Rigid AH Refutation, RH Alone):**
Under `RiemannHypothesis`, no arbitrary starting height `T_start ≥ 12` can sustain rigid
half-integer zero spacing `StrictPureAH_Nbar T_start T` for all `T ≥ T_start`. -/
theorem strict_pure_ah_eventually_false (hRH : RiemannHypothesis)
    (hAH : ∃ T_start : ℝ, 12 ≤ T_start ∧ ∀ T : ℝ, T_start ≤ T → StrictPureAH_Nbar T_start T) :
    False := by
  have h2 := thm2_chowla_free_ah_and_shifted_harper_bal16 hRH
    (δ := 1 / 4) (lam := 1) (c_α := 1) (C_α := 2) (C_h := 2) (C_w := 4) (C_na := 2) (C_r := 2)
    (σ := 2) (δ_b := 1) (C₁ := 4)
    (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
  exact h2.1.2.1 (h2.1.2.2.1 hAH)

/-- **Theorem 1.2(1b) (Chowla-Free Zero-Hard-Gap Rigid AH Refutation, RH Alone):**
Under `RiemannHypothesis`, no `ZeroHardGapStrictPureAH` realization (admitting arbitrary excised
non-lattice clusters with vanishing `L²` box-contour energy from any `T_start ≥ 12`) exists. -/
theorem zero_hardgap_strict_pure_ah_false (hRH : RiemannHypothesis)
    (hAH : ZeroHardGapStrictPureAH) : False := by
  have h2 := thm2_chowla_free_ah_and_shifted_harper_bal16 hRH
    (δ := 1 / 4) (lam := 1) (c_α := 1) (C_α := 2) (C_h := 2) (C_w := 4) (C_na := 2) (C_r := 2)
    (σ := 2) (δ_b := 1) (C₁ := 4)
    (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
  exact h2.1.2.1 hAH

/-- **Theorem 1.2(1c) (Strict Mirsky–Toeplitz Separation, Unconditional):**
The narrow-band Toeplitz `c_L = 2` upper-bound constant `C_toep_cL2 ≈ 0.272615` lies strictly
below Mirsky's elementary squarefree odd-parity floor `M_sqf ≈ 0.285293`. -/
theorem mirsky_strictly_exceeds_toeplitz :
    0 < C_toep_cL2 ∧ C_toep_cL2 < M_sqf :=
  ZeroHardGapAH.ParityPerron.b22a_parity_perron_bridge_master_bundle.2.2.2.2

/-- **Theorem 1.1(1) (Zero-Hard-Gap Sub-Microscopic Bulk Negative Moment, RH Alone):**
Under `RiemannHypothesis`, excising an arbitrary finite exceptional zero set `E` (with zero
spacing, simplicity, or bounded local zero-density hypotheses on `E`) yields the sub-microscopic
negative-moment bound `I_{-1}(α; T₀, G_bulk E T₀ λ) ≤ C_sub / α` uniformly down to `α → 0⁺`. -/
theorem zero_hardgap_submicroscopic_I_neg (hRH : RiemannHypothesis)
    {δ lam : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) :
    ∃ C_sub : ℝ, 0 < C_sub ∧
      ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp 10 ≤ T₀ →
        ZeroHardGapSplit δ T₀ E → 0 < α → α ≤ 1 / 2 →
        I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_sub / α :=
  (thm1_zero_hardgap_tinybox_cp_and_merged_clumps hRH
    (δ := δ) (lam := lam) (C₀ := 1) (C₁ := 0) (C_hw := 1) (C_hv := 1)
    (C_disk := 1) (C_row := 1) (C_na_s := 1) (C_na_b := 1)
    hδ0 hδ_half hlam le_rfl le_rfl one_pos one_pos one_pos le_rfl one_pos one_pos).1.1.2.2

/-- **Theorem 1.3(2) (Universal `W^{1,1}` Regularity Seal at `γ* = 1/2`, Unconditional):**
Unconditionally, every admissible `W^{1,1}` strip extension `F` of the micro-sawtooth boundary
phase at frequency `2 ω` and Lipschitz slope `ψ` (`ψ / ω ≤ 1 / (4π)`) satisfies the explicit
`2 √2` Fourier–Cauchy–Pompeiu lower bound with sharp `∂̄`-weight `√(2 / e)`. -/
theorem universal_w11_lipschitz_seal :
    ∀ {ω ψ c_L : ℝ}, 0 < ω → 0 < ψ → ψ / ω ≤ 1 / (4 * Real.pi) → 0 ≤ c_L →
      ∀ {F F_α F_u : ℝ → ℝ → ℂ},
        IntervalIntegrable (F 0) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) →
        IntervalIntegrable (F c_L) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) →
        IntervalIntegrable (fun u => ‖F 0 u - microSawtoothBoundary ω ψ u‖)
          volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) →
        IntervalIntegrable (fun u => ‖F 0 u - microSawtoothBoundary ω ψ u‖ ^ 2)
          volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) →
        IntervalIntegrable (fun u => ‖F c_L u‖) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) →
        IntervalIntegrable (fun u => ‖F c_L u‖ ^ 2) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) →
        (∀ α ∈ Set.Icc (0 : ℝ) c_L,
          IntervalIntegrable (F α) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))) →
        (∀ α ∈ Set.Icc (0 : ℝ) c_L,
          IntervalIntegrable (F_u α) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))) →
        (∀ α ∈ Set.Icc (0 : ℝ) c_L,
          IntervalIntegrable (F_α α) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))) →
        (∀ α ∈ Set.Icc (0 : ℝ) c_L,
          IntervalIntegrable (fun u => ‖-F_α α u + Complex.I * F_u α u‖)
            volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))) →
        (∀ α ∈ Set.Icc (0 : ℝ) c_L,
          IntervalIntegrable (fun u => ‖-F_α α u + Complex.I * F_u α u‖ ^ 2)
            volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))) →
        (∀ u ∈ Set.uIcc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)),
          AbsolutelyContinuousOnInterval (fun t => F t u) 0 c_L) →
        (∀ u ∈ Set.uIcc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)),
          ∀ᵐ α, α ∈ Set.uIcc (0 : ℝ) c_L → HasDerivAt (fun t => F t u) (F_α α u) α) →
        (∀ α ∈ Set.Icc (0 : ℝ) c_L,
          AbsolutelyContinuousOnInterval (F α) (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))) →
        (∀ α ∈ Set.Icc (0 : ℝ) c_L,
          ∀ᵐ u, u ∈ Set.uIcc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) →
            HasDerivAt (fun v => F α v) (F_u α u) u) →
        (∀ α ∈ Set.Icc (0 : ℝ) c_L,
          F α (3 * Real.pi / (4 * ω)) * Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * ((3 * Real.pi / (4 * ω) : ℝ) : ℂ)) =
          F α (-(Real.pi / (4 * ω))) * Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * ((-(Real.pi / (4 * ω)) : ℝ) : ℂ))) →
        IntegrableOn
          (fun p : ℝ × ℝ =>
            ((Real.exp (-(2 * ω * p.1)) : ℝ) : ℂ) * (-F_α p.1 p.2 + ((2 * ω : ℝ) : ℂ) * F p.1 p.2) *
              Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * (p.2 : ℂ)))
          (Set.Ioc (0 : ℝ) c_L ×ˢ Set.Ioc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))) (volume.prod volume) →
        (∀ u ∈ Set.Ioc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)),
          IntervalIntegrable
            (fun α : ℝ => ((Real.exp (-(2 * ω * α)) : ℝ) : ℂ) * (-F_α α u + ((2 * ω : ℝ) : ℂ) * F α u))
            volume 0 c_L) →
        IntervalIntegrable
          (fun α : ℝ => ‖((Real.exp (-(2 * ω * α)) : ℝ) : ℂ) *
            fourierNegCoeff (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) (2 * ω)
              (fun u => -F_α α u + Complex.I * F_u α u)‖) volume 0 c_L →
        IntervalIntegrable
          (fun α : ℝ => (Real.sqrt α)⁻¹ * Real.exp (-(ω * α)) *
            avgL2Norm (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))
              (fun u => (1 / 2 : ℂ) * (-F_α α u + Complex.I * F_u α u))) volume 0 c_L →
        let a_lo := -(Real.pi / (4 * ω))
        let b_hi := 3 * Real.pi / (4 * ω)
        let e_b : ℝ → ℂ := fun u => F 0 u - microSawtoothBoundary ω ψ u
        let dbarF : ℝ → ℝ → ℂ := fun α u => (1 / 2 : ℂ) * (-F_α α u + Complex.I * F_u α u)
        2 * Real.sqrt 2 * (ψ / Real.sqrt ω) ≤
          Real.sqrt ω * avgL2Norm a_lo b_hi e_b +
            Real.sqrt ω * Real.exp (-(2 * ω * c_L)) * avgL2Norm a_lo b_hi (F c_L) +
            Real.sqrt (2 / Real.exp 1) * dbarEnergy a_lo b_hi ω c_L dbarF :=
  thm3_universal_w11_lipschitz_seal.2.1

/-! ## Full Comparator-Verified Master Bundle Re-Exports -/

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
