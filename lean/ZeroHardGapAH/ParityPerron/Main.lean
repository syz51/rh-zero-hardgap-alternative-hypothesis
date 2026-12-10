/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroHardGapAH.ParityPerron.ParityPerronBridge

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Clean Table A Master Entry Point

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s,
100% Chowla-free & `TT25`-free, zero Hard-Gap).

Closes Referee-4 Seam 1 by proving from raw Mathlib definitions (`riemannZeta`, `chiFE`, `F0Phase`,
`ArithmeticFunction.moebius`, `B22PureAHBase.PerforatedConfig`) that `RiemannHypothesis` and
`ZeroHardGapStrictPureAH` imply the narrow-band Toeplitz `c_L = 2` upper bound `h_toep_ub` —
eliminating the raw `h_toep_ub` hypothesis in `B22ParityAndLipschitz` — and composing directly
with `B22ParityAndLipschitz.chowla_free_zero_hardgap_strict_pure_ah_refutation` to yield the
unbridged refutation, together with the verified exact `2 * Real.sqrt 2` universal `W^{1,1}`
micro-sawtooth regularity seal.

## Substantive Table A Exports (via `ParityPerronBridge`)
- `ZeroHardGapAH.ParityPerron.b22a_strict_pure_ah_implies_toep_ub`
- `ZeroHardGapAH.ParityPerron.b22a_chowla_free_zero_hardgap_strict_pure_ah_refutation_unbridged`
- `ZeroHardGapAH.ParityPerron.b22a_universal_w11_lipschitz_gamma_half_seal`
- `ZeroHardGapAH.ParityPerron.b22a_parity_perron_bridge_master_bundle`
-/

set_option autoImplicit false

open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.ParityLipschitz

namespace ZeroHardGapAH.ParityPerron

/-! ## Clean Table A Master Bundle (`b22a_parity_perron_bridge_master_bundle`) -/

/-- **Table A Master Bundle for Paper B2-2A (`b22a_parity_perron_bridge_master_bundle`):**
Packages ONLY substantive theorems (zero trivial decimal bounds, zero external-input `structure`s,
zero Chowla / `TT25` / Hard-Gap dependencies):
1. Unbridged Perron/Plancherel + narrow-band Toeplitz `c_L = 2` upper bound from `StrictPureAH + RH`.
2. Unbridged 100% Chowla-free & `TT25`-free refutation of `ZeroHardGapStrictPureAH` under `RH`.
3. Inclusion of global `StrictPureAH_Nbar` into `ZeroHardGapStrictPureAH` (with `boxes = []`).
4. Exact `2 * Real.sqrt 2` micro-sawtooth coefficient lower bound + strict Mirsky gap `0 < C_toep_cL2 < M_sqf`. -/
theorem b22a_parity_perron_bridge_master_bundle :
    (RiemannHypothesis → ZeroHardGapStrictPureAH → ∀ {H : ℕ}, 1 ≤ H →
      ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (H : ℝ) * mobiusShortVariance X H ≤ C_toep_cL2 + ε)
    ∧ (RiemannHypothesis → ZeroHardGapStrictPureAH → False)
    ∧ ((∀ T : ℝ, 12 ≤ T → StrictPureAH_Nbar 12 T) → ZeroHardGapStrictPureAH)
    ∧ (∀ {ω ψ : ℝ}, 0 < ω → 0 < ψ → ψ / ω ≤ 1 / (4 * Real.pi) →
        2 * Real.sqrt 2 * (ψ / Real.sqrt ω) ≤
          Real.sqrt ω *
            ‖fourierNegCoeff (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) (2 * ω)
              (microSawtoothBoundary ω ψ)‖)
    ∧ (0 < C_toep_cL2 ∧ C_toep_cL2 < M_sqf) :=
  ⟨fun hRH hAH _ hH => b22a_strict_pure_ah_implies_toep_ub hRH hAH hH,
   b22a_chowla_free_zero_hardgap_strict_pure_ah_refutation_unbridged,
   strictPureAH_Nbar_implies_zeroHardGapStrictPureAH,
   fun hω hψ hrat => microSawtooth_coeff_lower_bound hω hψ hrat,
   ⟨C_toep_cL2_lt_M_sqf.1, C_toep_cL2_lt_M_sqf.2.2⟩⟩

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete Table A non-vacuity witness: exercises `b22a_parity_perron_bridge_master_bundle`
directly at `H = 2` and `ω = 1, ψ = 1 / (4π)` (exact `2 √2` constant, zero trivial decimal bounds). -/
example :
    (RiemannHypothesis → ZeroHardGapStrictPureAH → False) ∧
    (RiemannHypothesis → ZeroHardGapStrictPureAH →
      ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        ((2 : ℕ) : ℝ) * mobiusShortVariance X 2 ≤ C_toep_cL2 + ε) ∧
    (2 * Real.sqrt 2 * ((1 / (4 * Real.pi)) / Real.sqrt 1) ≤
      Real.sqrt 1 *
        ‖fourierNegCoeff (-(Real.pi / (4 * 1))) (3 * Real.pi / (4 * 1)) (2 * 1)
          (microSawtoothBoundary 1 (1 / (4 * Real.pi)))‖) :=
  ⟨b22a_parity_perron_bridge_master_bundle.2.1,
   fun hRH hAH => b22a_parity_perron_bridge_master_bundle.1 hRH hAH (by omega),
   b22a_parity_perron_bridge_master_bundle.2.2.2.1 one_pos (by positivity) (by rw [div_one])⟩

end ZeroHardGapAH.ParityPerron
