/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.PerfBoxDefs
import ZeroHardGapAH.PerfBoxBridges.PerfBoxEnergy
import ZeroHardGapAH.PerfBoxBridges.PerfBoxFourierBase
import ZeroHardGapAH.PerfBoxBridges.PerfBoxFourierFixed
import ZeroHardGapAH.PerfBoxBridges.PerfBoxFourierOmega
import ZeroHardGapAH.PerfBoxBridges.Seam2GevreyPerfOps
import ZeroHardGapAH.PerfBoxBridges.Seam2GevreyPerfBridge
import ZeroHardGapAH.PerfBoxBridges.Seam2HalfUnitTiling
import ZeroHardGapAH.PerfBoxBridges.Seam2TwoPointBridge
import ZeroHardGapAH.PerfBoxBridges.Seam2ShiftedHarperCore
import ZeroHardGapAH.PerfBoxBridges.Seam2ShiftedHarperBridge
import ZeroHardGapAH.PerfBoxBridges.Seam3CZWallToMHor
import ZeroHardGapAH.PerfBoxBridges.Seam3SeparatedBridge
import ZeroHardGapAH.PerfBoxBridges.Seam3OmniBridge
import ZeroHardGapAH.PerfBoxBridges.Seam3NonAdaptBridge

/-!
# Perforated-Box Shell-Energy Bridge Barrel (`ZeroHardGapAH.PerfBoxBridges.Main`)

Pure-Mathlib (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero
external-input `structure`s) top-level entry point uniting the end-to-end perforated-box
shell-energy bridges under `RiemannHypothesis`, wired directly to `ZeroHardGapAH.PureAHBase`,
`ZeroHardGapAH.ShiftedHarper`, `ZeroHardGapAH.MergedClumps`, and `ZeroHardGapAH.ChowlaShell`:
1. **`b22a_shifted_harper_perfBox_end_to_end` (Shifted-Harper & Gevrey Bridge):** Direct
   `perfBoxSum ↔ I_neg_two_point ↔ shellEnergySmooth` bridges across all four zero-hard-gap regimes —
   non-adaptive `o((ω_m / L_T)^{1/4})`, omniscient clustered `o(L_T^{-2} L_2^{-2})`, cross-box
   decoherence `r_e ≪ √(β L_2 / L_T) ⇒ η_e = o(1)`, and Gevrey-`G^σ` drift lift
   `ψ = o(L_2 / (log L_2)^σ)` on `gevreyPerfStripEnergy`.
2. **`b22a_merged_clumps_perfBox_end_to_end` (Calderón–Zygmund Merged-Clump Bridge):** Direct
   CZ/Besicovitch/CCM/Roof/Wall-shift bridge (`M_hor_subset ↔ perfBoxSum`) over CZ-excised merged
   boxes across all three Theorem 1.1(3)(d) regimes — separated `L_T^{-1} e^{-C L_2^{5/6} L_3}`,
   omniscient clustered `L_T^{-2} e^{-C L_2^{4/5} L_3^{4/5}}`, and non-adaptive
   `L_T^{-1/4} e^{-C L_2^{2/3} L_3^2}` — showing `perfBoxShellEnergy → 0` and strictly
   `< shellEnergySmooth`.
3. **`b22a_perf_box_bridges_master_bundle`:** Combined export uniting both end-to-end bridges.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.ShiftedHarper
open ZeroHardGapAH.MergedClumps
open ZeroHardGapAH.ChowlaShell
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

/-- **Shifted-Harper & Gevrey Perforated-Box Master Export (`b22a_shifted_harper_perfBox_end_to_end`):**
End-to-end perforated-box and Gevrey perforated-strip closures under `RiemannHypothesis`, wired to
`ZeroHardGapAH.ChowlaShell` (`ω_m = β L_2`) across all four zero-hard-gap smooth-drift regimes on
`perfBoxShellEnergy` and `gevreyPerfStripEnergy`:
1. Non-adaptive `o((β L_2 / L_T)^{1/4})`;
2. Omniscient clustered `o(L_T^{-2} L_2^{-2})` (zero non-adaptive assumption);
3. Cross-box decoherence `r_e ≪ √(β L_2 / L_T)` ⇒ full density-1 `η_e = o(1)`;
4. Gevrey-`G^σ` (`σ > 1`) drift lift `ψ = o(L_2 / (log L_2)^σ)`. -/
theorem b22a_shifted_harper_perfBox_end_to_end (hRH : RiemannHypothesis)
    {δ lam c_α C_α C_h C_w C_na C_r σ δ_b : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam)
    (hcα : 0 < c_α) (hCα : c_α ≤ C_α) (hCh : 0 < C_h) (hCw : 0 < C_w)
    (hCna : 0 < C_na) (hCr : 0 < C_r) (hσ : 1 < σ) (hδb : 1 ≤ δ_b) :
    -- (1) Non-adaptive `o((β L_2 / L_T)^{1/4})` ⇒ `perfBoxShellEnergy < shellEnergySmooth`
    (∃ β c' C' X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X_min ∧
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
    -- (2) Omniscient clustered `o(L_T^{-2} L_2^{-2})` ⇒ unweighted & Fejér-smoothed contradiction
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
    -- (3) Cross-box decoherence `r_e ≪ √(β L_2 / L_T)` ⇒ full density-1 `η_e = o(1)`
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
    -- (4) Gevrey-`G^σ` drift lift `ψ = o(L_2 / (log L_2)^σ)` ⇒ unweighted & Fejér-smoothed contradiction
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
                    shellEnergySmooth (Real.exp ω_m) T₀) :=
  ⟨b22a_shifted_harper_nonadapt_perfBox_bridge hRH hδ0 hδ_half hlam hcα hCα hCh hCw hCna,
   b22a_shifted_harper_omni_perfBox_bridge hRH hδ0 hδ_half hlam hcα hCα hCh,
   b22a_shifted_harper_decoherence_perfBox_bridge hRH hδ0 hδ_half hlam hcα hCα hCh hCw hCna hCr,
   fun hψ_pos hψ_o => b22a_gevrey_perf_strip_tt25_bridge hRH hσ hδ0 hδ_half hlam hδb hψ_pos hψ_o⟩

/-- **Calderón–Zygmund Merged-Clump Perforated-Box Master Export (`b22a_merged_clumps_perfBox_end_to_end`):**
End-to-end Calderón–Zygmund merged-clump closures under `RiemannHypothesis`, wired to
`ZeroHardGapAH.MergedClumps` and `ZeroHardGapAH.ChowlaShell`:
1. Genuine CZ/Besicovitch/Nudge/Merge cover + `CCM` sub-unit cap (`u_R - u_L ≤ 1`) + IBP roof
   `B_L` bridge + horizontal-wall shift integral bound on `horWallAmp B`;
2. Separated regime (`L_T^{-1} e^{-C L_2^{5/6} L_3}`): `perfBoxShellEnergy → 0` and `< shellEnergySmooth`;
3. Omniscient clustered regime (`L_T^{-2} e^{-C L_2^{4/5} L_3^{4/5}}`): both direct `M_hor_subset 2` horizontal-wall `L²` sum and full `perfBoxShellEnergy → 0`, `< shellEnergySmooth`;
4. Non-adaptive regime (`L_T^{-1/4} e^{-C L_2^{2/3} L_3^2}`): both `M_hor_subset 1` diagonal energy and full `ω`-averaged `perfBoxShellEnergy → 0`, `< shellEnergySmooth`. -/
theorem b22a_merged_clumps_perfBox_end_to_end (hRH : RiemannHypothesis)
    {C₀ C₁ C_hw C_hv C_disk C_row C_na_s C_na_b : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) (hChw : 0 < C_hw) (hChv : 0 < C_hv)
    (hCdisk : 0 < C_disk) (hCrow : 1 ≤ C_row) (hCnas : 0 < C_na_s) (hCnab : 0 < C_na_b) :
    -- (1) CZ/Besicovitch merged-box cover + CCM cap (`u_R - u_L ≤ 1`) + IBP roof + `horWallAmp` shift bound
    ((∀ (Z : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ Z, 1 ≤ m γ) → ∀ {T M₀ : ℝ}, 2 * Real.pi < T → 0 < M₀ →
        ∃ boxes : List (ℝ × ℝ),
          (∀ I ∈ boxes, 1 ≤ unfoldedWidth T I.1 I.2) ∧
          boxes.Pairwise (fun a b => a.2 < b.1) ∧
          czSuperlevel Z m (alpha0 T) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
          (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T I.1 I.2) ∧
          IsBLDOutside Z m (alpha0 T) M₀ boxes) ∧
      (∃ T_ccm C_CCM : ℝ, 1000 ≤ T_ccm ∧ 0 < C_CCM ∧
        ∀ {T M₀ u_L u_R : ℝ}, T_ccm ≤ T → 12 ≤ M₀ → T ≤ u_L → u_L < u_R → u_R ≤ 2 * T →
          M₀ / 6 ≤ (Zeta23.Ncount u_L u_R : ℝ) / unfoldedWidth T u_L u_R →
          u_R - u_L ≤ 1 ∧ (Zeta23.Ncount u_L u_R : ℝ) ≤ 2 * C_CCM * (L_T T / L_2 T)) ∧
      (∃ C_rf : ℝ, 0 < C_rf ∧
        ∀ {T M₀ a_J b u : ℝ}, 1000 ≤ T → 1 ≤ M₀ → 1 ≤ a_J → C_rf / Real.pi ≤ b →
          T ≤ u → u ≤ 2 * T → (a_J + b) * alpha0 T ≤ 3 / 2 →
          (∀ x : ℝ, 0 < x → x ≤ (2 * T + 1) / (a_J * alpha0 T) →
            (Zeta23.Ncount (u - x * (a_J * alpha0 T)) (u + x * (a_J * alpha0 T)) : ℝ) ≤
              4 * M₀ * a_J * max 1 x) →
          H_roof_shift T a_J b u / b ≤ 2 * C_roof * M₀) ∧
      (∃ C_w : ℝ, 0 < C_w ∧
        ∀ {T M₀ : ℝ} {B : ExcisedBox},
          1000 ≤ T → 1 ≤ M₀ → B.Valid → B.α = alpha0 T →
          T ≤ B.u_lo → B.u_hi ≤ 2 * T →
          (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
            (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T) (u + alpha0 T)).toFinset,
              Real.pi / ((M₀ + 1) * L_T T) ≤ |u - ρ.im|) ∧
            (∀ r : ℝ, alpha0 T ≤ r → r ≤ 2 * T + 1 →
              (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T))) →
          horWallAmp B ≤
            alpha0 T * Real.exp (czWallShiftExp M₀ C_w) *
              (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ +
               ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹))) ∧
    -- (2) Separated merged-clump regime (`L_T^{-1} e^{-C_sep L_2^{5/6} L_3}`)
    (∃ β c' C' C_sep X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_sep ∧ 16 ≤ X₁ ∧
      (∀ {X : ℝ}, X₁ ≤ X →
        ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
            let M₀ : ℝ := optimalM0Star (5 / 2) T₀
            (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ ∧
            (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
            ∀ {η_e : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox} {ancLo ancHi : Fin boxes.length → ℂ},
              0 ≤ η_e → η_e ≤ (L_T T₀) ^ (-(1 : ℝ)) * Real.exp (-C_sep * (L_2 T₀) ^ (5 / 6 : ℝ) * L_3 T₀) →
              (boxes.length : ℝ) ≤ η_e * T₀ * L_T T₀ →
              boxes.Pairwise (fun A B => A.u_hi < B.u_lo) →
              (∀ j : Fin boxes.length,
                ∑ k : Fin boxes.length, (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤ C_row) →
              (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                B.α = alpha0 T₀ ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                1 ≤ unfoldedWidth T₀ B.u_lo B.u_hi ∧ boxAmp B ≤ C_hw * horWallAmp B ∧
                (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
                  (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
                    Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ∧
                  (∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
                    (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T₀)))) →
              (∀ j, ancLo j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹) →
              (∀ j, ancHi j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) →
              perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
                Real.exp (-(C_sep / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀) ∧
              perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
              perfBoxShellEnergySmooth θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_sep / 4) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T)) atTop (𝓝 0)) ∧
    -- (3) Omniscient clustered merged-clump regime (pure `M_hor_subset 2`, zero `B_L_cont`)
    (∃ β c' C' C_omni X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_omni ∧ 16 ≤ X₁ ∧
      (∀ {X : ℝ}, X₁ ≤ X →
        ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
            let M₀ : ℝ := optimalM0Star 2 T₀
            (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ ∧
            (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
            ∀ {η_e : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox} {ancLo ancHi : Fin boxes.length → ℂ},
              0 ≤ η_e → η_e ≤ (L_T T₀) ^ (-(2 : ℝ)) * Real.exp (-C_omni * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) →
              (boxes.length : ℝ) ≤ η_e * T₀ * L_T T₀ →
              boxes.Pairwise (fun A B => A.u_hi < B.u_lo) →
              (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                B.α = alpha0 T₀ ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                1 ≤ unfoldedWidth T₀ B.u_lo B.u_hi ∧ boxAmp B ≤ C_hw * horWallAmp B ∧
                (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
                  (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
                    Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ∧
                  (∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
                    (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T₀)))) →
              (∀ j, ancLo j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹) →
              (∀ j, ancHi j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) →
              (1 / T₀) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2 ≤
                Real.exp (-(C_omni / 8) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) ∧
              (η_e ≤ (L_T T₀) ^ (-(4 : ℝ)) * Real.exp (-C_omni * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) →
                perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
                  Real.exp (-(C_omni / 8) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) ∧
                perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                  shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
                perfBoxShellEnergySmooth θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                  shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀)) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_omni / 8) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) atTop (𝓝 0)) ∧
    -- (4) Non-adaptive merged-clump regime (`L_T^{-1/4} e^{-C_na L_2^{2/3} L_3^2}`)
    (∃ β c' C' C_na X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_na ∧ 16 ≤ X₁ ∧
      (∀ {X : ℝ}, X₁ ≤ X →
        ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
            let M₀ : ℝ := optimalM0Star 1 T₀
            ∀ {η_e : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox} {ancLo ancHi : Fin boxes.length → ℂ},
              0 ≤ η_e → η_e ≤ (L_T T₀) ^ (-(1 / 4 : ℝ)) * Real.exp (-C_na * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) →
              boxes.Pairwise (fun A B => A.u_hi < B.u_lo) →
              (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                B.α = alpha0 T₀ ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                1 ≤ unfoldedWidth T₀ B.u_lo B.u_hi ∧
                B.u_hi - B.u_lo ≤ 1 / (β * L_2 T₀) ∧
                boxAmp B ≤ C_hw * horWallAmp B ∧
                boxAmp B ≤ C_hv * Real.exp (czWallShiftExp M₀ (Classical.choose (cz_box_horWallAmp_shift_bound hRH))) * vertWallAmp B ∧
                (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
                  (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
                    Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ∧
                  (∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
                    (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T₀)))) →
              (∀ j, ancLo j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹) →
              (∀ j, ancHi j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) →
              M_hor_subset 1 T₀ (alpha0 T₀) {ρ : ℂ | ∃ j : Fin boxes.length, ρ = ancLo j ∨ ρ = ancHi j} ≤
                C_na_s * η_e * M_hor_subset 1 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) →
              (∀ Δ ∈ Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 (alpha0 T₀) Δ T₀ (boxesUnion boxes) ≤
                C_na_b * η_e ^ 2 * I_neg_two_point 1 (alpha0 T₀) Δ T₀ (B_L_cont T₀ C₁)) →
              ∃ ω ∈ Set.Icc (β * L_2 T₀ / 2) (β * L_2 T₀),
                (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
                (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀ ∧
                perfBoxShellEnergy θ (Real.exp ω) T₀ boxes ≤
                  Real.exp (-(C_na / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) ∧
                perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < shellEnergyUnweighted (Real.exp ω) T₀ ∧
                perfBoxShellEnergySmooth θ (Real.exp ω) T₀ boxes < shellEnergySmooth (Real.exp ω) T₀) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_na / 4) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ))) atTop (𝓝 0)) := by
  have hcz : ∀ (Z : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ Z, 1 ≤ m γ) → ∀ {T M₀ : ℝ}, 2 * Real.pi < T → 0 < M₀ →
      ∃ boxes : List (ℝ × ℝ),
        (∀ I ∈ boxes, 1 ≤ unfoldedWidth T I.1 I.2) ∧
        boxes.Pairwise (fun a b => a.2 < b.1) ∧
        czSuperlevel Z m (alpha0 T) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
        (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T I.1 I.2) ∧
        IsBLDOutside Z m (alpha0 T) M₀ boxes := fun Z m hm {_ _} hT hM₀ => by
    obtain ⟨b, _, _, _, hW1, hP, hcov, _, hpr, hBLD, _⟩ := cz_besicovitch_nudge_merge_theorem Z m hm hT hM₀
    exact ⟨b, hW1, hP, hcov, fun I hI => (hpr I hI).1, hBLD⟩
  obtain ⟨T_ccm, C_CCM, hTccm, hCCM, hccm_all⟩ := ccm_merged_clump_cap
  have hccm : ∃ T_ccm C_CCM : ℝ, 1000 ≤ T_ccm ∧ 0 < C_CCM ∧
      ∀ {T M₀ u_L u_R : ℝ}, T_ccm ≤ T → 12 ≤ M₀ → T ≤ u_L → u_L < u_R → u_R ≤ 2 * T →
        M₀ / 6 ≤ (Zeta23.Ncount u_L u_R : ℝ) / unfoldedWidth T u_L u_R →
        u_R - u_L ≤ 1 ∧ (Zeta23.Ncount u_L u_R : ℝ) ≤ 2 * C_CCM * (L_T T / L_2 T) :=
    ⟨T_ccm, C_CCM, hTccm, hCCM, fun hT hM huL huLR huR hρ =>
      ⟨(hccm_all hRH hT hM huL huLR huR hρ).1, (hccm_all hRH hT hM huL huLR huR hρ).2.2.1⟩⟩
  have hroof := (chowla_free_strict_pure_ah_merged_clump_closure hRH (δ := 1 / 4) (lam := 1)
    (by norm_num) (by norm_num) one_pos hC₀).1
  exact ⟨⟨hcz, hccm, hroof, cz_box_horWallAmp_shift_bound hRH⟩,
    b22a_merged_clumps_separated_perfBox_bridge hRH hC₀ hChw hCdisk hCrow,
    b22a_merged_clumps_omni_perfBox_bridge hRH hC₀ hChw hCdisk,
    b22a_merged_clumps_nonadapt_perfBox_bridge hRH hC₀ hC₁ hChw hChv hCdisk hCnas hCnab⟩

/-- **Master Perforated-Box Bridge Bundle (`b22a_perf_box_bridges_master_bundle`):**
Unites both `b22a_shifted_harper_perfBox_end_to_end` (Shifted-Harper / Gevrey) and
`b22a_merged_clumps_perfBox_end_to_end` (Calderón–Zygmund merged clumps) into a single
pure-Mathlib capstone export under `RiemannHypothesis`. -/
theorem b22a_perf_box_bridges_master_bundle (hRH : RiemannHypothesis)
    {δ lam c_α C_α C_h C_w C_na C_r σ δ_b C₀ C₁ C_hw C_hv C_disk C_row C_na_s C_na_b : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam)
    (hcα : 0 < c_α) (hCα : c_α ≤ C_α) (hCh : 0 < C_h) (hCw : 0 < C_w)
    (hCna : 0 < C_na) (hCr : 0 < C_r) (hσ : 1 < σ) (hδb : 1 ≤ δ_b)
    (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) (hChw : 0 < C_hw) (hChv : 0 < C_hv)
    (hCdisk : 0 < C_disk) (hCrow : 1 ≤ C_row) (hCnas : 0 < C_na_s) (hCnab : 0 < C_na_b) :
    (
    -- (1) Non-adaptive `o((β L_2 / L_T)^{1/4})` ⇒ `perfBoxShellEnergy < shellEnergySmooth`
    (∃ β c' C' X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X_min ∧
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
    -- (2) Omniscient clustered `o(L_T^{-2} L_2^{-2})` ⇒ unweighted & Fejér-smoothed contradiction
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
    -- (3) Cross-box decoherence `r_e ≪ √(β L_2 / L_T)` ⇒ full density-1 `η_e = o(1)`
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
    -- (4) Gevrey-`G^σ` drift lift `ψ = o(L_2 / (log L_2)^σ)` ⇒ unweighted & Fejér-smoothed contradiction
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
    (
    -- (1) CZ/Besicovitch merged-box cover + CCM cap (`u_R - u_L ≤ 1`) + IBP roof + `horWallAmp` shift bound
    ((∀ (Z : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ Z, 1 ≤ m γ) → ∀ {T M₀ : ℝ}, 2 * Real.pi < T → 0 < M₀ →
        ∃ boxes : List (ℝ × ℝ),
          (∀ I ∈ boxes, 1 ≤ unfoldedWidth T I.1 I.2) ∧
          boxes.Pairwise (fun a b => a.2 < b.1) ∧
          czSuperlevel Z m (alpha0 T) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
          (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T I.1 I.2) ∧
          IsBLDOutside Z m (alpha0 T) M₀ boxes) ∧
      (∃ T_ccm C_CCM : ℝ, 1000 ≤ T_ccm ∧ 0 < C_CCM ∧
        ∀ {T M₀ u_L u_R : ℝ}, T_ccm ≤ T → 12 ≤ M₀ → T ≤ u_L → u_L < u_R → u_R ≤ 2 * T →
          M₀ / 6 ≤ (Zeta23.Ncount u_L u_R : ℝ) / unfoldedWidth T u_L u_R →
          u_R - u_L ≤ 1 ∧ (Zeta23.Ncount u_L u_R : ℝ) ≤ 2 * C_CCM * (L_T T / L_2 T)) ∧
      (∃ C_rf : ℝ, 0 < C_rf ∧
        ∀ {T M₀ a_J b u : ℝ}, 1000 ≤ T → 1 ≤ M₀ → 1 ≤ a_J → C_rf / Real.pi ≤ b →
          T ≤ u → u ≤ 2 * T → (a_J + b) * alpha0 T ≤ 3 / 2 →
          (∀ x : ℝ, 0 < x → x ≤ (2 * T + 1) / (a_J * alpha0 T) →
            (Zeta23.Ncount (u - x * (a_J * alpha0 T)) (u + x * (a_J * alpha0 T)) : ℝ) ≤
              4 * M₀ * a_J * max 1 x) →
          H_roof_shift T a_J b u / b ≤ 2 * C_roof * M₀) ∧
      (∃ C_w : ℝ, 0 < C_w ∧
        ∀ {T M₀ : ℝ} {B : ExcisedBox},
          1000 ≤ T → 1 ≤ M₀ → B.Valid → B.α = alpha0 T →
          T ≤ B.u_lo → B.u_hi ≤ 2 * T →
          (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
            (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T) (u + alpha0 T)).toFinset,
              Real.pi / ((M₀ + 1) * L_T T) ≤ |u - ρ.im|) ∧
            (∀ r : ℝ, alpha0 T ≤ r → r ≤ 2 * T + 1 →
              (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T))) →
          horWallAmp B ≤
            alpha0 T * Real.exp (czWallShiftExp M₀ C_w) *
              (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ +
               ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹))) ∧
    -- (2) Separated merged-clump regime (`L_T^{-1} e^{-C_sep L_2^{5/6} L_3}`)
    (∃ β c' C' C_sep X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_sep ∧ 16 ≤ X₁ ∧
      (∀ {X : ℝ}, X₁ ≤ X →
        ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
            let M₀ : ℝ := optimalM0Star (5 / 2) T₀
            (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ ∧
            (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
            ∀ {η_e : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox} {ancLo ancHi : Fin boxes.length → ℂ},
              0 ≤ η_e → η_e ≤ (L_T T₀) ^ (-(1 : ℝ)) * Real.exp (-C_sep * (L_2 T₀) ^ (5 / 6 : ℝ) * L_3 T₀) →
              (boxes.length : ℝ) ≤ η_e * T₀ * L_T T₀ →
              boxes.Pairwise (fun A B => A.u_hi < B.u_lo) →
              (∀ j : Fin boxes.length,
                ∑ k : Fin boxes.length, (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤ C_row) →
              (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                B.α = alpha0 T₀ ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                1 ≤ unfoldedWidth T₀ B.u_lo B.u_hi ∧ boxAmp B ≤ C_hw * horWallAmp B ∧
                (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
                  (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
                    Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ∧
                  (∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
                    (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T₀)))) →
              (∀ j, ancLo j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹) →
              (∀ j, ancHi j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) →
              perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
                Real.exp (-(C_sep / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀) ∧
              perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
              perfBoxShellEnergySmooth θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_sep / 4) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T)) atTop (𝓝 0)) ∧
    -- (3) Omniscient clustered merged-clump regime (pure `M_hor_subset 2`, zero `B_L_cont`)
    (∃ β c' C' C_omni X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_omni ∧ 16 ≤ X₁ ∧
      (∀ {X : ℝ}, X₁ ≤ X →
        ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
            let M₀ : ℝ := optimalM0Star 2 T₀
            (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ ∧
            (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
            ∀ {η_e : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox} {ancLo ancHi : Fin boxes.length → ℂ},
              0 ≤ η_e → η_e ≤ (L_T T₀) ^ (-(2 : ℝ)) * Real.exp (-C_omni * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) →
              (boxes.length : ℝ) ≤ η_e * T₀ * L_T T₀ →
              boxes.Pairwise (fun A B => A.u_hi < B.u_lo) →
              (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                B.α = alpha0 T₀ ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                1 ≤ unfoldedWidth T₀ B.u_lo B.u_hi ∧ boxAmp B ≤ C_hw * horWallAmp B ∧
                (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
                  (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
                    Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ∧
                  (∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
                    (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T₀)))) →
              (∀ j, ancLo j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹) →
              (∀ j, ancHi j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) →
              (1 / T₀) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2 ≤
                Real.exp (-(C_omni / 8) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) ∧
              (η_e ≤ (L_T T₀) ^ (-(4 : ℝ)) * Real.exp (-C_omni * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) →
                perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
                  Real.exp (-(C_omni / 8) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) ∧
                perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                  shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
                perfBoxShellEnergySmooth θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                  shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀)) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_omni / 8) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) atTop (𝓝 0)) ∧
    -- (4) Non-adaptive merged-clump regime (`L_T^{-1/4} e^{-C_na L_2^{2/3} L_3^2}`)
    (∃ β c' C' C_na X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_na ∧ 16 ≤ X₁ ∧
      (∀ {X : ℝ}, X₁ ≤ X →
        ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
            let M₀ : ℝ := optimalM0Star 1 T₀
            ∀ {η_e : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox} {ancLo ancHi : Fin boxes.length → ℂ},
              0 ≤ η_e → η_e ≤ (L_T T₀) ^ (-(1 / 4 : ℝ)) * Real.exp (-C_na * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) →
              boxes.Pairwise (fun A B => A.u_hi < B.u_lo) →
              (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                B.α = alpha0 T₀ ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                1 ≤ unfoldedWidth T₀ B.u_lo B.u_hi ∧
                B.u_hi - B.u_lo ≤ 1 / (β * L_2 T₀) ∧
                boxAmp B ≤ C_hw * horWallAmp B ∧
                boxAmp B ≤ C_hv * Real.exp (czWallShiftExp M₀ (Classical.choose (cz_box_horWallAmp_shift_bound hRH))) * vertWallAmp B ∧
                (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
                  (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
                    Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ∧
                  (∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
                    (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T₀)))) →
              (∀ j, ancLo j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹) →
              (∀ j, ancHi j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) →
              M_hor_subset 1 T₀ (alpha0 T₀) {ρ : ℂ | ∃ j : Fin boxes.length, ρ = ancLo j ∨ ρ = ancHi j} ≤
                C_na_s * η_e * M_hor_subset 1 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) →
              (∀ Δ ∈ Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 (alpha0 T₀) Δ T₀ (boxesUnion boxes) ≤
                C_na_b * η_e ^ 2 * I_neg_two_point 1 (alpha0 T₀) Δ T₀ (B_L_cont T₀ C₁)) →
              ∃ ω ∈ Set.Icc (β * L_2 T₀ / 2) (β * L_2 T₀),
                (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
                (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀ ∧
                perfBoxShellEnergy θ (Real.exp ω) T₀ boxes ≤
                  Real.exp (-(C_na / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) ∧
                perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < shellEnergyUnweighted (Real.exp ω) T₀ ∧
                perfBoxShellEnergySmooth θ (Real.exp ω) T₀ boxes < shellEnergySmooth (Real.exp ω) T₀) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_na / 4) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ))) atTop (𝓝 0))) :=
  ⟨b22a_shifted_harper_perfBox_end_to_end hRH hδ0 hδ_half hlam hcα hCα hCh hCw hCna hCr hσ hδb,
   b22a_merged_clumps_perfBox_end_to_end hRH hC₀ hC₁ hChw hChv hCdisk hCrow hCnas hCnab⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `b22a_perf_box_bridges_master_bundle` instantiates cleanly across both
the Shifted-Harper/Gevrey and Calderón–Zygmund merged-clump bridges under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    (∃ β c' C' X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X_min) ∧
    (∃ β c' C' C_sep X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_sep ∧ 16 ≤ X₁) := by
  have hM := b22a_perf_box_bridges_master_bundle hRH
    (δ := 1 / 4) (lam := 1) (c_α := 1) (C_α := 2) (C_h := 2) (C_w := 2) (C_na := 2) (C_r := 2)
    (σ := 2) (δ_b := 1) (C₀ := 200) (C₁ := 4) (C_hw := 2) (C_hv := 2) (C_disk := 2) (C_row := 5)
    (C_na_s := 2) (C_na_b := 2)
    (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨β₁, c₁, C₁, X₁, a1, a2, a3, a4, _⟩ := hM.1.1
  obtain ⟨β₂, c₂, C₂, Cs, X₂, b1, b2, b3, b4, b5, _⟩ := hM.2.2.1
  exact ⟨⟨β₁, c₁, C₁, X₁, a1, a2, a3, a4⟩, ⟨β₂, c₂, C₂, Cs, X₂, b1, b2, b3, b4, b5⟩⟩

end ZeroHardGapAH.PerfBoxBridges
