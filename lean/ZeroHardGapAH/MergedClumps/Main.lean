/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import ZeroHardGapAH.MergedClumps.CZBesicovitchCore
import ZeroHardGapAH.MergedClumps.CZBesicovitchCover
import ZeroHardGapAH.MergedClumps.RoofIBPBound
import ZeroHardGapAH.MergedClumps.HorizontalWallsAndCCM
import ZeroHardGapAH.MergedClumps.MergedClumpHadamard
import ZeroHardGapAH.MergedClumps.AdicBinsAndFixedM0
import ZeroHardGapAH.MergedClumps.UniformGrowingHarperCore
import ZeroHardGapAH.MergedClumps.UniformGrowingHarper
import ZeroHardGapAH.MergedClumps.ZeroPowerLoss
import ZeroHardGapAH.MergedClumps.TopSliverCZExcision
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (`785-1` / `this-series`) — Master Barrel (`ZeroHardGapAH.MergedClumps.Main`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions) formalization of **Merged Zero-`BLD`
Clumps (`785` Theorems 1A–1B) and Micro-Polish A Top-Sliver CZ-Excision** for Paper B2-2 Unified
(`this-series`), ready for Table A consumption by Wave 3 (`B22UnifiedMain`, `this-series`)
and direct import by downstream `815` (`B22ShiftedHarper`) and `858` (`B22OmniB1r3Sqrt2`):

1. **Pillar 1 (`785` Theorem 1A — CZ/Besicovitch Roof, Hadamard Vertical Shift & Fixed-`M₀` Closure):**
   - `CZBesicovitchCore` & `CZBesicovitchCover`: 1D Besicovitch covering (overlap `≤ 2`, `LP1 = 1/2`),
     gap nudge (`≤ 2π/L_T`, `dist ≥ π/((M₀+1) L_T)`), connected-component merge (`W̃_J ≤ 3 ∑ W_i`,
     `ρ_J ≥ M₀/6` `LP2 = 1/6`, `m_J^{(E)} ≥ (1/2) m_J`, boundary density `≤ 2 M₀`, `BLD(M₀)` outside).
   - `RoofIBPBound` & `HorizontalWallsAndCCM`: exact `C_roof = 2 + π/2`, Stieltjes IBP roof bound
     `H_roof_shift ≤ (2 C_roof M₀ - π) b + C_rf`, horizontal-wall shift to `2π/L_T` at cost
     `exp(O(M₀ log M₀))` with `(π/L_T)`-disk overlap `≤ 3`, and `CCM` cap `m_J ≤ 2 C_CCM (L_T / L_2)` (`LP8 = 1`).
   - `MergedClumpHadamard` & `AdicBinsAndFixedM0`: Hadamard vertical shift on `Ĩ_J` (`c0_had = 1 + log(π√2)`),
     100% unconditional Hardy–Littlewood `k = 1` second moment, `(1 + ε)`-adic `(m_J, W̃_J)`-bins
     (`≤ (3/ε)² L_2²`), Event A (`F141Main`) + Event B (`HL`/general-`k` incl. Ingham `LP9 = 4/5`),
     certified `LP6`/`LP7`, and fixed-`M₀` closure `L_T^{-(2+δ)}`, `L_T^{-(1+δ)}`, `L_T^{-(1/4+δ)}`.
2. **Pillar 2 (`785` Theorem 1B — `companion`-Fused Zero Power Loss & Chowla-Free Strict Pure `AH` Closure):**
   - `UniformGrowingHarper`: uniform growing-`(C₁, k)` `companion` optimal-`λ` Harper engine for all
     `k ∈ [1/2, K_max]` and `C₁ ∈ [2, L_2 T / 4]`.
   - `F153ZeroPowerLoss`: minimax LP `γ^*(p) = 2p/(2p+1) ∈ {2/3, 3/4, 4/5, 5/6}`, zero-power-loss
     omni `L_T^{-2} exp(-C L_2^{4/5} L_3^{4/5})`, separated `L_T^{-1} exp(-C L_2^{5/6} L_3)`, and
     non-adaptive `L_T^{-1/4} exp(-C L_2^{2/3} L_3^2)` merged-clump closure, plus the 100%
     Chowla-free / `TT25`-free Strict Pure `AH` merged-clump closure composed with
     `B22ParityAndLipschitz.Main` and `B22PureAHBase.Main`.
3. **Pillar 3 (Micro-Polish A — Top-Sliver `[L_2 - 11 L_3, L_2]` CZ-Excision Helper):**
   - `TopSliverCZExcision`: `M₀ = (L_3 T)^{1/5}`, `p = 1 + u/(2 L_2 T)`, exact Hölder identity,
     and `121 (L_3 T)² exp(O(L_3^{3/5} L_4^8) - (1/2) L_3 T) → 0` at `u = (√2 + o(1)) √(L_2 L_3)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptHarper
open ZeroHardGapAH.ParityLipschitz
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.MergedClumps

noncomputable section

/-- **Master Pure-Mathlib Bundle (`b22_merged_clumps_master_bundle`):**
Exports ALL THREE substantive pure-Mathlib pillars of `ZeroHardGapAH.MergedClumps` (`this-series`)
wired directly to genuine `B25MultiscaleBulk`, `B25OptLambdaHarper`, `F141Main`, `B22PureAHBase`,
and `B22ParityAndLipschitz` observables under `RiemannHypothesis`, ready for Table A consumption
by Wave 3 (`B22UnifiedMain`, `this-series`):
1. **Pillar 1 (`785` Thm. 1A):** CZ/Besicovitch/Nudge/Merge cover + exact `C_roof = 2 + π/2` IBP
   roof + wall shift + `CCM` cap + Hadamard vertical shift + unconditional `HL` `k = 1` + `(1+ε)`-adic
   bins + certified `LP6`/`LP7`/`LP9` + fixed-`M₀` merged-clump closure (`L_T^{-(2+δ)}`,
   `L_T^{-(1+δ)}`, `L_T^{-(1/4+δ)}`);
2. **Pillar 2 (`785` Thm. 1B):** minimax LP `γ^*(p) ∈ {2/3, 3/4, 4/5, 5/6}` + `companion`-fused
   zero-power-loss merged-clump closure (omni `L_T^{-2} e^{-C L_2^{4/5} L_3^{4/5}}`, separated
   `L_T^{-1} e^{-C L_2^{5/6} L_3}`, non-adaptive `L_T^{-1/4} e^{-C L_2^{2/3} L_3^2}`) + 100%
   Chowla-free / `TT25`-free Strict Pure `AH` merged-clump closure;
3. **Pillar 3 (Micro-Polish A):** top-sliver `[L_2 - 11 L_3, L_2]` CZ-excision + Hölder helper at
   `M₀ = L_3^{1/5}`, `p = 1 + u/(2 L_2)` giving `121 L_3² exp(O(L_3^{3/5} L_4^8) - (1/2) L_3) → 0`. -/
theorem b22_merged_clumps_master_bundle (hRH : RiemannHypothesis) {δ lam C₀ : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) (hC₀ : 1 ≤ C₀) :
    -- === PILLAR 1: `785` Theorem 1A (CZ/Besicovitch Cover, Roof, Walls, CCM, Hadamard, Adic Bins, Fixed-M₀) ===
    -- (1a) CZ/Besicovitch/Nudge/Merge cover, exact C_roof = 2 + π/2, IBP roof, wall shift, & CCM cap
    ((∀ (Z : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ Z, 1 ≤ m γ) → ∀ {T M₀ : ℝ}, 2 * Real.pi < T → 0 < M₀ →
        ∃ (boxes rawComps : List (ℝ × ℝ)),
          rawComps.Pairwise (fun a b => a.2 ≤ b.1) ∧
          (∀ u : ℝ, u ∈ czSuperlevel Z m (alpha0 T) M₀ ↔ ∃ C ∈ rawComps, C.1 < u ∧ u < C.2) ∧
          (∀ I ∈ boxes, 1 ≤ unfoldedWidth T I.1 I.2) ∧
          boxes.Pairwise (fun a b => a.2 < b.1) ∧
          czSuperlevel Z m (alpha0 T) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
          (boxes.map (fun I => unfoldedWidth T I.1 I.2)).sum ≤
            3 * (rawComps.map (fun C => unfoldedWidth T C.1 C.2)).sum ∧
          (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T I.1 I.2) ∧
          IsBLDOutside Z m (alpha0 T) M₀ boxes) ∧
      (3570796 / 1000000 : ℝ) < C_roof ∧ C_roof < 3570797 / 1000000 ∧
      (∀ t : ℝ, 0 < t → C_roof_fn t < C_roof) ∧
      (∃ C_rf : ℝ, 0 < C_rf ∧
        ∀ {T M₀ a_J b u : ℝ}, 1000 ≤ T → 1 ≤ M₀ → 1 ≤ a_J → 0 < b →
          T ≤ u → u ≤ 2 * T → (a_J + b) * alpha0 T ≤ 3 / 2 →
          (∀ x : ℝ, 0 < x → x ≤ (2 * T + 1) / (a_J * alpha0 T) →
            (Zeta23.Ncount (u - x * (a_J * alpha0 T)) (u + x * (a_J * alpha0 T)) : ℝ) ≤
              4 * M₀ * a_J * max 1 x) →
          H_roof_shift T a_J b u ≤ (2 * C_roof * M₀ - Real.pi) * b + C_rf) ∧
      (∃ C_w : ℝ, 0 < C_w ∧
        ∀ {T M₀ u α : ℝ}, 1000 ≤ T → 1 ≤ M₀ → T ≤ u → u ≤ 2 * T → 0 < α → α ≤ alpha0 T →
          (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T) (u + alpha0 T)).toFinset,
            Real.pi / ((M₀ + 1) * L_T T) ≤ |u - ρ.im|) →
          (∀ r : ℝ, alpha0 T ≤ r → r ≤ 2 * T + 1 →
            (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T)) →
          Real.log (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) ≤
            2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w) ∧
      (∃ T_ccm C_CCM : ℝ, 1000 ≤ T_ccm ∧ 0 < C_CCM ∧
        ∀ {T M₀ u_L u_R : ℝ}, T_ccm ≤ T → 12 ≤ M₀ → T ≤ u_L → u_L < u_R → u_R ≤ 2 * T →
          let W_J : ℝ := unfoldedWidth T u_L u_R
          let m_J : ℝ := (Zeta23.Ncount u_L u_R : ℝ)
          M₀ / 6 ≤ m_J / W_J →
          u_R - u_L ≤ 1 ∧ m_J ≤ 2 * C_CCM * (L_T T / L_2 T))) ∧
    -- (1b) Hadamard vertical shift, unconditional HL k=1, LP6/LP7/LP9, Adic Bins, Event A+B, & Fixed-M₀ closure
    ((∀ {T u_L u_R u : ℝ}, 1000 ≤ T → T ≤ u_L → u_L < u_R → u_R ≤ 2 * T →
        let W_J : ℝ := unfoldedWidth T u_L u_R
        let m_J : ℝ := (Zeta23.Ncount u_L u_R : ℝ)
        let ρ_J : ℝ := m_J / W_J
        Real.pi < ρ_J → 2 * m_J / L_T T ≤ 3 / 2 → u ∈ Set.Icc u_L u_R →
        m_J * Real.log ρ_J - c0_had * m_J + Real.pi * W_J +
          (m_J / 2) * Real.log (1 + Real.pi ^ 2 / ρ_J ^ 2) - 1 ≤
          Real.log (‖riemannZeta (((1 / 2 + 2 * m_J / L_T T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                    ‖riemannZeta (((1 / 2 + 2 * Real.pi * W_J / L_T T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖)) ∧
      (∀ {T σ : ℝ}, 10 ≤ T → 0 ≤ σ → σ ≤ 2 →
        (1 / T) * ∫ t in T..(2 * T),
          ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ 350 * Real.log T) ∧
      (4 / 15 : ℝ) < mergedClumpSlope 200 1 2 ∧
      (181 / 300 : ℝ) < mergedClumpSlope 500 1 2 ∧
      (2 * (2 : ℝ) / (2 * (2 : ℝ) + 1) = 4 / 5) ∧
      (∃ M₀ C_1 K_Har T₀ : ℝ, 500 ≤ M₀ ∧ 0 < C_1 ∧ 0 < K_Har ∧ 1000 ≤ T₀ ∧
        0 < mergedClumpSlope M₀ 1 2 ∧ fixedM0PowerLoss M₀ 1 2 < δ / 2 ∧
        (∀ {T ε : ℝ}, T₀ ≤ T → 0 < ε → ε ≤ 1 →
          let B : ℕ := adicBinIndex ε (L_T T)
          let bins : Finset (ℕ × ℕ) := Finset.range (B + 1) ×ˢ Finset.range (B + 1)
          (bins.card : ℝ) ≤ (3 / ε) ^ 2 * (L_2 T) ^ 2 ∧
          ∀ {m_J W_J : ℝ}, 1 ≤ m_J → m_J ≤ L_T T → 1 ≤ W_J → W_J ≤ L_T T →
            (adicBinIndex ε m_J, adicBinIndex ε W_J) ∈ bins ∧
            (1 + ε) ^ adicBinIndex ε m_J ≤ m_J ∧ m_J ≤ (1 + ε) ^ (adicBinIndex ε m_J + 1) ∧
            (1 + ε) ^ adicBinIndex ε W_J ≤ W_J ∧ W_J ≤ (1 + ε) ^ (adicBinIndex ε W_J + 1)) ∧
        (∀ {T u_L u_R : ℝ} {S : Set ℝ}, T₀ ≤ T → T ≤ u_L → u_L < u_R → u_R ≤ 2 * T →
          let W_J : ℝ := unfoldedWidth T u_L u_R
          let m_J : ℝ := (Zeta23.Ncount u_L u_R : ℝ)
          let ρ_J : ℝ := m_J / W_J
          1 ≤ W_J → M₀ / 6 ≤ ρ_J → 2 * m_J / L_T T ≤ 3 / 2 → 2 * Real.pi * W_J / L_T T ≤ 1 / 2 →
          MeasurableSet S → S ⊆ Set.Icc u_L u_R →
          (MeasureTheory.volume S).toReal / T ≤
            Real.exp (-(2 / 3 : ℝ) * (m_J * Real.log ρ_J - c0_had * m_J + Real.pi * W_J - 1)) *
              (C_1 * (2 * Real.pi * W_J / L_T T) ^ (-(1 / 4 : ℝ)) + 350 * Real.log T)) ∧
        (∀ {T : ℝ}, T₀ ≤ T →
          M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤ K_Har * T * (L_T T) ^ (5 : ℝ) ∧
          (∀ {η_e : ℝ}, 0 ≤ η_e → η_e ≤ (L_T T) ^ (-(2 + δ)) →
            (M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) /
              (T * (L_T T) ^ (3 - fixedM0PowerLoss M₀ 1 2))) * η_e ≤ K_Har * (L_T T) ^ (-(δ / 2))) ∧
          M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤ K_Har * T * (L_T T) ^ (29 / 4 : ℝ) ∧
          (∀ {η_e : ℝ}, 0 ≤ η_e → η_e ≤ (L_T T) ^ (-(1 + δ)) →
            (M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) /
              (T * (L_T T) ^ (25 / 4 - fixedM0PowerLoss M₀ 1 2))) * η_e ≤ K_Har * (L_T T) ^ (-(δ / 2))) ∧
          M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤ K_Har * T * (L_T T) ^ (2 : ℝ) ∧
          (∀ {η_e : ℝ}, 0 ≤ η_e → η_e ≤ (L_T T) ^ (-(1 / 4 + δ)) →
            (M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) /
              (T * (L_T T) ^ (7 / 4 - fixedM0PowerLoss M₀ 1 2))) * η_e ≤ K_Har * (L_T T) ^ (-(δ / 2)))) ∧
        Tendsto (fun T : ℝ => K_Har * (L_T T) ^ (-(δ / 2))) atTop (𝓝 0))) ∧
    -- === PILLAR 2: `785` Theorem 1B (companion Fused Perron × Harper Zero Power Loss & Chowla-Free Strict Pure AH) ===
    ((gammaStar 1 = 2 / 3 ∧ gammaStar (3 / 2) = 3 / 4 ∧ gammaStar 2 = 4 / 5 ∧ gammaStar (5 / 2) = 5 / 6) ∧
      (∃ C_omni C_sep C_na T₀ : ℝ, 0 < C_omni ∧ 0 < C_sep ∧ 0 < C_na ∧ 1000 ≤ T₀ ∧
        (∀ {T : ℝ}, T₀ ≤ T →
          Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 2 T * Real.log (optimalM0Star 2 T))) *
            M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 2 T)) ≤
            Real.exp ((C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) * T * (L_T T) ^ (5 : ℝ) ∧
          (∀ {η_e : ℝ}, 0 ≤ η_e →
            η_e ≤ (L_T T) ^ (-(2 : ℝ)) * Real.exp (-C_omni * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) →
            (Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 2 T * Real.log (optimalM0Star 2 T))) *
              M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 2 T)) /
                (T * (L_T T) ^ (3 : ℝ))) * η_e ≤
              Real.exp (-(C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) ∧
          Real.exp (4 * Real.pi * L_2 T / (optimalM0Star (5 / 2) T * Real.log (optimalM0Star (5 / 2) T))) *
            M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star (5 / 2) T)) ≤
            Real.exp ((C_sep / 2) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T) * T * (L_T T) ^ (29 / 4 : ℝ) ∧
          (∀ {η_e : ℝ}, 0 ≤ η_e →
            η_e ≤ (L_T T) ^ (-(1 : ℝ)) * Real.exp (-C_sep * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T) →
            (Real.exp (4 * Real.pi * L_2 T / (optimalM0Star (5 / 2) T * Real.log (optimalM0Star (5 / 2) T))) *
              M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star (5 / 2) T)) /
                (T * (L_T T) ^ (25 / 4 : ℝ))) * η_e ≤
              Real.exp (-(C_sep / 2) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T)) ∧
          Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 1 T * Real.log (optimalM0Star 1 T))) *
            M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 1 T)) ≤
            Real.exp ((C_na / 2) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) * T * (L_T T) ^ (2 : ℝ) ∧
          (∀ {η_e : ℝ}, 0 ≤ η_e →
            η_e ≤ (L_T T) ^ (-(1 / 4 : ℝ)) * Real.exp (-C_na * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) →
            (Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 1 T * Real.log (optimalM0Star 1 T))) *
              M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 1 T)) /
                (T * (L_T T) ^ (7 / 4 : ℝ))) * η_e ≤
              Real.exp (-(C_na / 2) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)))) ∧
        Tendsto (fun T : ℝ => Real.exp (-(C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) atTop (𝓝 0) ∧
        Tendsto (fun T : ℝ => Real.exp (-(C_sep / 2) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T)) atTop (𝓝 0) ∧
        Tendsto (fun T : ℝ => Real.exp (-(C_na / 2) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ))) atTop (𝓝 0)) ∧
      (∃ C_rf : ℝ, 0 < C_rf ∧
        ∀ {T M₀ a_J b u : ℝ}, 1000 ≤ T → 1 ≤ M₀ → 1 ≤ a_J → C_rf / Real.pi ≤ b →
          T ≤ u → u ≤ 2 * T → (a_J + b) * alpha0 T ≤ 3 / 2 →
          (∀ x : ℝ, 0 < x → x ≤ (2 * T + 1) / (a_J * alpha0 T) →
            (Zeta23.Ncount (u - x * (a_J * alpha0 T)) (u + x * (a_J * alpha0 T)) : ℝ) ≤
              4 * M₀ * a_J * max 1 x) →
          H_roof_shift T a_J b u / b ≤ 2 * C_roof * M₀) ∧
      (∃ C_sub : ℝ, 0 < C_sub ∧
        ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp 10 ≤ T₀ →
          ZeroHardGapSplit δ T₀ E → 0 < α → α ≤ 1 / 2 →
          I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_sub / α) ∧
      (0 < C_toep_cL2 ∧ C_toep_cL2 < M_sqf ∧
        (∀ {H : ℕ}, Squarefree H → 1 ≤ H →
          (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
            (H : ℝ) * mobiusShortVariance X H ≤ C_toep_cL2 + ε) → False))) ∧
    -- === PILLAR 3: Micro-Polish A Top-Sliver `[L_2 - 11 L_3, L_2]` CZ-Excision Helper ===
    (∃ A_sliv T₀ : ℝ, 0 < A_sliv ∧ 1000 ≤ T₀ ∧
      (∀ {T u : ℝ}, T₀ ≤ T →
        Real.sqrt 2 * Real.sqrt (L_2 T * L_3 T) ≤ u →
        u ≤ 2 * Real.sqrt (L_2 T * L_3 T) →
        let p : ℝ := topSliverHolderExp T u
        let M₀ : ℝ := topSliverM0 T
        M_hor_subset p T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤
          Real.exp (A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) * T * (L_T T) ^ (1 + p ^ 2) ∧
        J_neg_subset p T (B_L T C₀ (2 * C_roof * M₀)) ≤
          C₀ ^ p * Real.exp (A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8) * T * (L_T T) ^ ((p - 1) ^ 2) ∧
        (topSliverWidth T) ^ 2 *
          Real.exp (A_sliv * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / p) * (u ^ 2 / (4 * L_2 T))) ≤
          121 * (L_3 T) ^ 2 *
            Real.exp ((A_sliv + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T)) ∧
      Tendsto (fun T : ℝ =>
        121 * (L_3 T) ^ 2 *
          Real.exp ((A_sliv + 1) * (L_3 T) ^ (3 / 5 : ℝ) * (L_4 T) ^ 8 - (1 / 2 : ℝ) * L_3 T))
        atTop (𝓝 0)) := by
  have hcz : ∀ (Z : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ Z, 1 ≤ m γ) → ∀ {T M₀ : ℝ}, 2 * Real.pi < T → 0 < M₀ →
      ∃ (boxes rawComps : List (ℝ × ℝ)),
        rawComps.Pairwise (fun a b => a.2 ≤ b.1) ∧
        (∀ u : ℝ, u ∈ czSuperlevel Z m (alpha0 T) M₀ ↔ ∃ C ∈ rawComps, C.1 < u ∧ u < C.2) ∧
        (∀ I ∈ boxes, 1 ≤ unfoldedWidth T I.1 I.2) ∧
        boxes.Pairwise (fun a b => a.2 < b.1) ∧
        czSuperlevel Z m (alpha0 T) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
        (boxes.map (fun I => unfoldedWidth T I.1 I.2)).sum ≤
          3 * (rawComps.map (fun C => unfoldedWidth T C.1 C.2)).sum ∧
        (∀ I ∈ boxes, M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T I.1 I.2) ∧
        IsBLDOutside Z m (alpha0 T) M₀ boxes := fun Z m hm {_ _} hT hM₀ => by
    obtain ⟨b, rc, hrcP, hrcC, hW1, hP, hcov, hsum, hpr, hBLD, _⟩ :=
      cz_besicovitch_nudge_merge_theorem Z m hm hT hM₀
    exact ⟨b, rc, hrcP, hrcC, hW1, hP, hcov, hsum, fun I hI => (hpr I hI).1, hBLD⟩
  obtain ⟨hCr_lt, _, _, hCr_lo, hCr_hi⟩ := C_roof_strict_anti_and_bounds
  obtain ⟨C_rf, hCrf, hrf⟩ := roof_ibp_hadamard_bound
  obtain ⟨C_w, hCw, hwall⟩ := horizontal_wall_shift_bound
  obtain ⟨T_ccm, C_CCM, hTccm, hCCCM, hccm⟩ := ccm_merged_clump_cap
  obtain ⟨hLP6, hLP7, hLP9, _⟩ := merged_clump_slope_LP6_LP7_LP9_and_power_loss_tendsto_zero
  have h1A := thm1A_fixed_M0_merged_clump_closure hRH hδ0 hC₀
  have h1B := thm1B_f153_zero_power_loss_merged_clumps hRH hC₀
  obtain ⟨hbridge, _, hbulk, hpar⟩ := chowla_free_strict_pure_ah_merged_clump_closure hRH hδ0 hδ_half hlam hC₀
  obtain ⟨A_sliv, T_sl, hAsliv, hTsl, hsliv, htend_sl⟩ := micro_polish_A_top_sliver_cz_excision hRH hC₀
  refine ⟨⟨hcz, hCr_lo, hCr_hi, hCr_lt,
           ⟨C_rf, hCrf, fun h1 h2 h3 h4 h5 h6 h7 h8 => (hrf h1 h2 h3 h4 h5 h6 h7 h8).1⟩,
           ⟨C_w, hCw, fun h1 h2 h3 h4 h5 h6 h7 h8 => hwall hRH h1 h2 h3 h4 h5 h6 h7 h8⟩,
           ⟨T_ccm, C_CCM, hTccm, hCCCM, fun h1 h2 h3 h4 h5 h6 =>
             ⟨(hccm hRH h1 h2 h3 h4 h5 h6).1, (hccm hRH h1 h2 h3 h4 h5 h6).2.2.1⟩⟩⟩,
          ⟨fun {_ _ _ u} h1 h2 h3 h4 h5 h6 h7 => merged_clump_hadamard_vertical_shift hRH h1 h2 h3 h4 h5 h6 u h7,
           fun h1 h2 h3 => hardy_littlewood_second_moment_le h1 h2 h3,
           hLP6, hLP7, hLP9, h1A⟩,
          ⟨f153_minimax_LP3_LP4_LP5_LP10.2.2.1, h1B, hbridge, hbulk, ⟨hpar.1, hpar.2.1, hpar.2.2.1⟩⟩,
          ⟨A_sliv, T_sl, hAsliv, hTsl, fun h1 h2 h3 =>
            ⟨(hsliv h1 h2 h3).2.2.2.2.2.1, (hsliv h1 h2 h3).2.2.2.2.2.2.1, (hsliv h1 h2 h3).2.2.2.2.2.2.2⟩,
           htend_sl⟩⟩

end

/-! ## Master Concrete Non-Vacuity Witness -/

/-- Master concrete witness exercising `b22_merged_clumps_master_bundle` at `δ = 1/4, lam = 1, C₀ = 200`
under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    ((3570796 / 1000000 : ℝ) < C_roof ∧ C_roof < 3570797 / 1000000) ∧
    (4 / 15 : ℝ) < mergedClumpSlope 200 1 2 ∧
    gammaStar 2 = 4 / 5 ∧
    (0 < C_toep_cL2 ∧ C_toep_cL2 < M_sqf) ∧
    (∃ A_sliv T₀ : ℝ, 0 < A_sliv ∧ 1000 ≤ T₀) := by
  have hM := b22_merged_clumps_master_bundle hRH (δ := 1 / 4) (lam := 1) (C₀ := 200)
    (by norm_num) (by norm_num) one_pos (by norm_num)
  obtain ⟨A_sliv, T₀, hA, hT, _⟩ := hM.2.2.2
  exact ⟨⟨hM.1.2.1, hM.1.2.2.1⟩, hM.2.1.2.2.1, hM.2.2.1.1.2.2.1,
         ⟨hM.2.2.1.2.2.2.2.1, hM.2.2.1.2.2.2.2.2.1⟩, ⟨A_sliv, T₀, hA, hT⟩⟩

end ZeroHardGapAH.MergedClumps
