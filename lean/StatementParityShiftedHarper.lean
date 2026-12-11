/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PaperDefs
import Mathlib

/-!
# Proof-Free Specification — Shard 2: Chowla-Free Strict Pure AH & Shifted-Harper Smooth Drifts (`StatementParityShiftedHarper`)

Table-A proof-free specification for **Theorem 1.2** (`thm2_chowla_free_ah_and_shifted_harper_bal16`):
1. 100% Chowla-free & Tao–Teräväinen-free unbridged Zero-Hard-Gap Strict Pure AH refutation under
   `RiemannHypothesis` alone via Mirsky squarefree parity and narrow-band Toeplitz UV compression;
2. Two-sided Tao–Teräväinen shell covariance + Shifted-Harper smooth-drift, omniscient clustered,
   cross-box decoherence, and Gevrey-`G^σ` shell-energy closures wired end-to-end to
   `perfBoxShellEnergy` and `gevreyPerfStripEnergy`, plus the continuous Shifted-Harper two-point
   correlation engine.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open ZeroHardGapAH.PaperDefs

namespace ZeroHardGapAH.Paper

noncomputable section

/-- **Theorem 1.2 (Chowla-Free Rigid Zero-Hard-Gap AH Refutation and Shifted-Harper /
Gevrey Shell-Energy Closures):**
Under `RiemannHypothesis` alone (zero global hard-gap, zero simplicity on the excised set `E`):
1. **(II.1) 100% Chowla-Free & Tao–Teräväinen-Free Rigid AH Refutation:**
   Perron/Plancherel + narrow-band Toeplitz upper bound `H * mobiusShortVariance X H ≤ C_toep_cL2 + ε`,
   unbridged contradiction `ZeroHardGapStrictPureAH → False`, non-vacuity inclusion
   `(∃ T_start ≥ 12, ∀ T ≥ T_start, StrictPureAH_Nbar T_start T) → ZeroHardGapStrictPureAH`, and strict Mirsky separation
   `0 < C_toep_cL2 < M_sqf`;
2. **(II.2) Four-Regime Shifted-Harper & Gevrey-`G^σ` Shell-Energy Closures + Two-Point Engine:**
   Non-adaptive `o((β L_2 / L_T)^{1/4})`, omniscient clustered `o(L_T⁻² L_2⁻²)`, cross-box
   decoherence `r_e ≪ √(β L_2 / L_T) ⇒ η_e = o(1)`, and Gevrey-`G^σ` (`σ > 1`) drift lift
   `ψ = o(L_2 / L_3^σ)` wired end-to-end to `perfBoxShellEnergy` and `gevreyPerfStripEnergy`,
   together with the continuous Shifted-Harper two-point negative-moment engine. -/
theorem thm2_chowla_free_ah_and_shifted_harper_bal16 (hRH : RiemannHypothesis)
    {δ lam c_α C_α C_h C_w C_na C_r σ δ_b C₁ : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam)
    (hcα : 0 < c_α) (hCα : c_α ≤ C_α) (hCh : 0 < C_h) (hCw : 0 < C_w)
    (hCna : 0 < C_na) (hCr : 0 < C_r) (hσ : 1 < σ) (hδb : 1 ≤ δ_b) (hC₁ : 0 ≤ C₁) :
    -- (II.1) Unbridged 100% Chowla-free & Tao–Teräväinen-free Zero-Hard-Gap Strict Pure AH refutation
    ((ZeroHardGapStrictPureAH → ∀ {H : ℕ}, 1 ≤ H →
        ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          (H : ℝ) * mobiusShortVariance X H ≤ C_toep_cL2 + ε) ∧
      (ZeroHardGapStrictPureAH → False) ∧
      ((∃ T_start : ℝ, 12 ≤ T_start ∧ ∀ T : ℝ, T_start ≤ T → StrictPureAH_Nbar T_start T) → ZeroHardGapStrictPureAH) ∧
      (0 < C_toep_cL2 ∧ C_toep_cL2 < M_sqf)) ∧
    -- (II.2a) Four-regime Shifted-Harper & Gevrey-G^σ end-to-end perfBoxShellEnergy closures
    ((∃ β c' C' X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X_min ∧
        ∀ {η_e : ℝ → ℝ}, (∀ T, 0 ≤ η_e T) →
          Tendsto (fun T : ℝ => η_e T / (β * L_2 T / L_T T) ^ (1 / 4 : ℝ)) atTop (𝓝 0) →
          ∃ X₁ : ℝ, X_min ≤ X₁ ∧
            ∀ {X : ℝ}, X₁ ≤ X →
              ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
                (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
                ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                  ∀ {E : Finset ℝ} {α : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox},
                    ZeroHardGapSplit δ T₀ E →
                    c_α / Real.log T₀ ≤ α → α ≤ C_α / Real.log T₀ →
                    boxes.Pairwise (fun A B => A.u_hi ≤ B.u_lo) →
                    (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                      T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                      B.α = α ∧ B.u_hi - B.u_lo ≤ C_w * α ∧ boxAmp B ≤ C_h * vertWallAmp B) →
                    I_neg_subset 1 α T₀ (boxesUnion boxes) ≤
                      C_na * η_e T₀ * I_neg_subset 1 α T₀ (G_bulk E T₀ lam) →
                    (∀ Δ ∈ Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) ≤
                      C_na * (η_e T₀) ^ 2 * I_neg_two_point 1 α Δ T₀ (G_bulk E T₀ lam)) →
                    ∃ ω ∈ Set.Icc (β * L_2 T₀ / 2) (β * L_2 T₀),
                      (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
                      (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀ ∧
                      perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < shellEnergyUnweighted (Real.exp ω) T₀ ∧
                      perfBoxShellEnergySmooth θ (Real.exp ω) T₀ boxes < shellEnergySmooth (Real.exp ω) T₀) ∧
      (∃ β c' C' X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X_min ∧
        ∀ {η_e : ℝ → ℝ}, (∀ T, 0 ≤ η_e T) →
          Tendsto (fun T : ℝ => η_e T * (L_T T) ^ 2 * (L_2 T) ^ 2) atTop (𝓝 0) →
          ∃ X₁ : ℝ, X_min ≤ X₁ ∧
            ∀ {X : ℝ}, X₁ ≤ X →
              ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
                (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
                ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                  (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ ∧
                  (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
                  ∀ {E : Finset ℝ} {α : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox},
                    ZeroHardGapSplit δ T₀ E →
                    c_α / Real.log T₀ ≤ α → α ≤ C_α / Real.log T₀ →
                    boxes.Pairwise (fun A B => A.u_hi ≤ B.u_lo) →
                    (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                      T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧ B.α = α ∧ boxAmp B ≤ C_h * vertWallAmp B) →
                    boxesUnion boxes ⊆ G_bulk E T₀ lam →
                    (volume (boxesUnion boxes)).toReal / T₀ ≤ η_e T₀ →
                    perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                      shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
                    perfBoxShellEnergySmooth θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                      shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀) ∧
      (∃ β c' C' X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X_min ∧
        ∀ {η_e r_e : ℝ → ℝ}, (∀ T, 0 ≤ η_e T) → (∀ T, 0 ≤ r_e T) →
          Tendsto η_e atTop (𝓝 0) →
          (∀ᶠ T : ℝ in atTop, r_e T ≤ C_r * Real.sqrt (β * L_2 T / L_T T)) →
          ∃ X₁ : ℝ, X_min ≤ X₁ ∧
            ∀ {X : ℝ}, X₁ ≤ X →
              ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
                (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
                ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                  ∀ {E : Finset ℝ} {α : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox},
                    ZeroHardGapSplit δ T₀ E →
                    c_α / Real.log T₀ ≤ α → α ≤ C_α / Real.log T₀ →
                    boxes.Pairwise (fun A B => A.u_hi ≤ B.u_lo) →
                    (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                      T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                      B.α = α ∧ B.u_hi - B.u_lo ≤ C_w * α ∧ boxAmp B ≤ C_h * vertWallAmp B) →
                    (∀ j k : Fin boxes.length, j ≠ k →
                      let X_m := Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi)
                      ‖fejerBoxCrossOmegaAvg θ (β * L_2 T₀) T₀ (boxes.get j) (boxes.get k)‖ ≤
                        r_e T₀ * (5120 * Real.exp 16 / Real.pi ^ 2) *
                          (((X_m ^ (boxes.get j).α + 1) * (X_m ^ (boxes.get k).α + 1) *
                            (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
                            ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
                              (1 + (β * L_2 T₀) * boxGap (boxes.get j) (boxes.get k))))) →
                    I_neg_subset 1 α T₀ (boxesUnion boxes) ≤
                      C_na * η_e T₀ * I_neg_subset 1 α T₀ (G_bulk E T₀ lam) →
                    (∀ Δ ∈ Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) ≤
                      C_na * (η_e T₀) ^ 2 * I_neg_two_point 1 α Δ T₀ (G_bulk E T₀ lam)) →
                    ∃ ω ∈ Set.Icc (β * L_2 T₀ / 2) (β * L_2 T₀),
                      (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
                      (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀ ∧
                      perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < shellEnergyUnweighted (Real.exp ω) T₀ ∧
                      perfBoxShellEnergySmooth θ (Real.exp ω) T₀ boxes < shellEnergySmooth (Real.exp ω) T₀) ∧
      (∀ {ψ : ℝ → ℝ}, (∀ T : ℝ, 16 ≤ T → 0 < ψ T) →
        Tendsto (fun T : ℝ => ψ T * (L_3 T) ^ σ / L_2 T) atTop (𝓝 0) →
        ∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 32 ≤ X₀ ∧
          ∀ {X : ℝ}, X₀ ≤ X →
            ∃ E_exc : Set ℝ, MeasurableSet E_exc ∧ E_exc ⊆ Set.Icc (Real.sqrt X) X ∧
              (1 / Real.log X) * ∫ t in E_exc, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
              ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_exc →
                let ω_m : ℝ := β * Real.log (Real.log X)
                (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω_m) T₀ ∧
                (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω_m) T₀ ∧
                ∃ k : ℕ, 1 ≤ k ∧
                  let c_L' : ℝ := min (1 / 4) (gevreyStripWidth σ (ψ T₀) k)
                  let α_box : ℝ := 2 * Real.pi * δ_b / L_T T₀
                  0 < α_box ∧ α_box < c_L' ∧ c_L' ≤ 1 / 4 ∧
                  ∀ {E : Finset ℝ} {θ : ℝ → ℝ},
                    ZeroHardGapSplit δ T₀ E →
                    IsGevreyClass σ (ψ T₀) θ (Set.Icc T₀ (2 * T₀)) →
                    gevreyPerfStripEnergy k θ (Real.exp ω_m) α_box c_L' T₀ (G_bulk E T₀ lam) <
                      shellEnergyUnweighted (Real.exp ω_m) T₀ ∧
                    gevreyPerfStripEnergySmooth k θ (Real.exp ω_m) α_box c_L' T₀ (G_bulk E T₀ lam) <
                      shellEnergySmooth (Real.exp ω_m) T₀)) ∧
    -- (II.2b) Shifted-Harper two-point correlation engine across all three domains
    ((∀ {p : ℝ}, 0 < p →
        ∃ C_p : ℝ, 0 < C_p ∧
          ∀ {T₀ α Δ : ℝ} {E : Finset ℝ} {G : Set ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
            ZeroHardGapSplit δ T₀ E → MeasurableSet G → G ⊆ G_bulk E T₀ lam →
            c_α / Real.log T₀ ≤ α → α ≤ 1 / 2 → 0 < |Δ| → |Δ| ≤ 1 →
            I_neg_two_point p α Δ T₀ G ≤ C_p * pairScale p T₀ α Δ ∧
            I_neg_two_point p α Δ T₀ G ≤ C_p * α ^ (-(p ^ 2 / 2)) * (min α⁻¹ (|Δ|⁻¹)) ^ (p ^ 2 / 2)) ∧
      (∀ {p : ℝ}, 0 < p →
        ∃ C_p : ℝ, 0 < C_p ∧
          ∀ {T₀ α Δ : ℝ} {E : Finset ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
            ZeroHardGapSplit δ T₀ E → 0 ≤ α → α ≤ 1 / 2 → 0 < |Δ| → |Δ| ≤ 1 →
            I_neg_two_point p α Δ T₀ (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E) ≤ C_p * pairScale p T₀ α Δ) ∧
      (∀ {p : ℝ}, 0 < p →
        ∃ C_p : ℝ, 0 < C_p ∧
          ∀ {T₀ Δ : ℝ} {G : Set ℝ}, Real.exp 16 ≤ T₀ →
            MeasurableSet G → G ⊆ B_L_cont T₀ C₁ → 0 < |Δ| → |Δ| ≤ 1 →
            I_neg_two_point p (alpha0 T₀) Δ T₀ G ≤ C_p * pairScale p T₀ (alpha0 T₀) Δ ∧
            I_neg_two_point p (alpha0 T₀) Δ T₀ G ≤
              C_p * (alpha0 T₀) ^ (-(p ^ 2 / 2)) * (min (alpha0 T₀)⁻¹ (|Δ|⁻¹)) ^ (p ^ 2 / 2))) := by
  sorry

end

end ZeroHardGapAH.Paper
