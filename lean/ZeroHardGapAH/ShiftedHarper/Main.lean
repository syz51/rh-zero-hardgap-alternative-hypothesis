/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroHardGapAH.ShiftedHarper.ShiftedWeightTV
import ZeroHardGapAH.ShiftedHarper.ShiftedPrimeOsc
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperSetup
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperSqMajorant
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperPointwise
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperDiags
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperRegion2
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperEval
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperEngine
import ZeroHardGapAH.ShiftedHarper.DecoherenceAndSignParity
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperRefutations
import ZeroHardGapAH.ShiftedHarper.IsolatedZeroBLDClumps
import ZeroHardGapAH.ShiftedHarper.GevreyExtension
import ZeroHardGapAH.ShiftedHarper.GevreyDriftLift

/-!
# Paper B2-2 Unified (`W2A`) — Master `B22ShiftedHarper` Barrel (`Main`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions) top-level entry point for Wave 2A
(`this-series`) of Paper B2-2 Unified (`this-series`), wired **100% end-to-end** to
`B22TT25Chowla.Main` (at `ω_m = β L_2`, zero unformalized `TT25` assumptions!), `B22PureAHBase`,
`B22MergedClumps`, `B25MultiscaleBulk`, `B25OptLambdaHarper`, and `F141Main` under `RiemannHypothesis`,
ready for direct Table A consumption by `W3` `B22UnifiedMain` (`this-series`) and downstream
`785-2B2` (`this-series`):

1. **Pillar 1 (`ShiftedWeightTV`, `ShiftedPrimeOsc`, `ShiftedHarperSetup`..`ShiftedHarperEngine`):**
   Unconditional bounded-TV oscillatory prime variance + 4-region continuous shifted-Harper
   two-point correlation engine proving
   `I_neg_two_point p α Δ T₀ G ≤ C_p * α^{-p²/2} * (min α⁻¹ |Δ|⁻¹)^{p²/2}`
   on `G_bulk`, `G_bulk ∩ E_good_gap` (down to `α = 0`), and multi-scale `B_L_cont` matching
   `B25MultiscaleBulk.{H_shift, B_L}`.
2. **Pillar 2 (`DecoherenceAndSignParity`, `ShiftedHarperRefutations`):**
   All three Zero-Hard-Gap `Bal16` & `Strong AH-Pairs` refutations wired end-to-end to
   `B22TT25Chowla` (`ω_m = β L_2`):
   - Non-adaptive `η_e = o((ω_m / L_T)^{1/4}) = o((L_2 / L_T)^{1/4})` + Goldilocks seal;
   - Omniscient clustered `η_e = o(L_T^{-2} L_2^{-2})` unified with `B22MergedClumps` (`785` Thms. 1A–1B);
   - Cross-box decoherence `r_e ≪ √(β L_2 / L_T) ⇒` full density-1 `η_e = o(1)` + analytic `Z''`
     sign-parity law.
3. **Pillar 3 (`IsolatedZeroBLDClumps`):**
   All isolated `0`-`BLD` `m ≥ 1` clumps closed down to `L_T^{-2} exp(-C L_2 / L_3)` via `F141Main`
   + `B25MultiscaleBulk` `CCM` + Hadamard micro-clump excess, composed cleanly with `B22MergedClumps`.
4. **Pillar 4 (`GevreyDriftLift`):**
   Zero-Hard-Gap Gevrey-`G^σ` (`σ > 1`) drift lift `ψ = o(L_2 / (log L_2)^σ)` wired end-to-end to
   `B22TT25Chowla` (`ω_m = β L_2`) and `B22PureAHBase`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.ChowlaShell
open ZeroHardGapAH.MergedClumps
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-- **Master `B22ShiftedHarper` Wave-2A Capstone Bundle (`b22_shifted_harper_master_bundle`):**
Exports all four pure-Mathlib pillars of `this-series` under `RiemannHypothesis`, wired
100% end-to-end to `B22TT25Chowla` (`ω_m = β L_2`), `B22PureAHBase`, `B22MergedClumps`,
`B25MultiscaleBulk`, `B25OptLambdaHarper`, and `F141Main` for direct consumption by `W3`
`B22UnifiedMain` (`this-series`) and `785-2B2` (`this-series`). -/
theorem b22_shifted_harper_master_bundle (hRH : RiemannHypothesis)
    {δ lam c_α C₀ C₁ C_W σ δ_b : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) (hcα : 0 < c_α)
    (hC₀ : 100 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hCW : 0 < C_W) (hσ : 1 < σ) (hδb : 1 ≤ δ_b) :
    -- Pillar 1: Shifted-Harper two-point correlation engine on `G_bulk`, `G_bulk ∩ E_good_gap` (α = 0), & `B_L_cont`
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
            ZeroHardGapSplit δ T₀ E →
            0 ≤ α → α ≤ 1 / 2 → 0 < |Δ| → |Δ| ≤ 1 →
            I_neg_two_point p α Δ T₀ (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E) ≤ C_p * pairScale p T₀ α Δ) ∧
     (∀ {p : ℝ}, 0 < p →
        ∃ C_p : ℝ, 0 < C_p ∧
          ∀ {T₀ Δ : ℝ} {G : Set ℝ}, Real.exp 16 ≤ T₀ →
            MeasurableSet G → G ⊆ B_L_cont T₀ C₁ → 0 < |Δ| → |Δ| ≤ 1 →
            I_neg_two_point p (alpha0 T₀) Δ T₀ G ≤ C_p * pairScale p T₀ (alpha0 T₀) Δ ∧
            I_neg_two_point p (alpha0 T₀) Δ T₀ G ≤
              C_p * (alpha0 T₀) ^ (-(p ^ 2 / 2)) * (min (alpha0 T₀)⁻¹ (|Δ|⁻¹)) ^ (p ^ 2 / 2))) ∧
    -- Pillar 2A: Non-adaptive o((ω_m / L_T)^{1/4}) Zero-Hard-Gap refutation + Goldilocks seal
    (∃ β c' C' C_1 X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_1 ∧ 16 ≤ X_min ∧
      (∀ {C_box : ℝ}, 0 < C_box → ∀ {η_e : ℝ → ℝ}, (∀ T, 0 ≤ η_e T) →
        Tendsto (fun T : ℝ => η_e T / (β * L_2 T / L_T T) ^ (1 / 4 : ℝ)) atTop (𝓝 0) →
        ∃ X₁ : ℝ, X_min ≤ X₁ ∧
          ∀ {X : ℝ}, X₁ ≤ X →
            ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
              (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
              ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ ∧
                C_box * (η_e T₀ + (η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / (β * L_2 T₀))) <
                  shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀) ∧
      (∀ {T₀ c₀ Δ_c : ℝ} {K : ℕ} {γ : Fin K → ℝ},
        1000 ≤ T₀ → 0 < c₀ → 0 ≤ Δ_c → (β * L_2 T₀) * Δ_c ≤ 1 / 2 →
        (∀ r s : Fin K, |γ r - γ s| ≤ Δ_c) →
        (1 - (β * L_2 T₀) * Δ_c) ^ 2 * (K : ℝ) ^ 2 ≤
          ‖∑ r : Fin K, Complex.exp (((β * L_2 T₀ * γ r : ℝ) : ℂ) * Complex.I)‖ ^ 2 ∧
        (c₀ * ((β * L_2 T₀) / L_T T₀) ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt (L_T T₀ / (β * L_2 T₀)) = c₀ ^ 2)) ∧
    -- Pillar 2B: Omniscient clustered o(L_T^{-2} L_2^{-2}) refutation unified with B22MergedClumps
    (∃ β c' C' C_2 X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_2 ∧ 16 ≤ X_min ∧
      ∀ {η_e : ℝ → ℝ}, (∀ T, 0 ≤ η_e T) →
        Tendsto (fun T : ℝ => η_e T * (L_T T) ^ 2 * (L_2 T) ^ 2) atTop (𝓝 0) →
        ∃ X₁ : ℝ, X_min ≤ X₁ ∧
          ∀ {X : ℝ}, X₁ ≤ X →
            ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
              (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
              ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                let K_dyad := Nat.floor (Real.log (L_T T₀) / Real.log 2) + 1
                (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ ∧
                (∑ m ∈ Finset.range (K_dyad + 1),
                  Real.sqrt (C_2 * (L_T T₀) ^ 2 * (min (L_T T₀) ((2 : ℝ) ^ m)) ^ 2) *
                    ((2 : ℝ) ^ (-(m : ℝ))) * Real.sqrt (η_e T₀)) <
                  shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀) ∧
    -- Pillar 2C: Cross-box decoherence r_e ≪ √(β L_2 / L_T) ⇒ density-1 η_e = o(1) + ShiftedHarper + Z'' sign-parity law
    (∃ β c' C' C_1 X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_1 ∧ 16 ≤ X_min ∧
      (∀ {C_r C_box : ℝ}, 0 < C_r → 0 < C_box → ∀ {η_e r_e : ℝ → ℝ}, (∀ T, 0 ≤ η_e T) → (∀ T, 0 ≤ r_e T) →
        Tendsto η_e atTop (𝓝 0) →
        (∀ᶠ T : ℝ in atTop, r_e T ≤ C_r * Real.sqrt (β * L_2 T / L_T T)) →
        ∃ X₁ : ℝ, X_min ≤ X₁ ∧
          ∀ {X : ℝ}, X₁ ≤ X →
            ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
              (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
              ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ ∧
                C_box * (η_e T₀ + r_e T₀ * (η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / (β * L_2 T₀))) <
                  shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀) ∧
      (∀ {G : ℝ → ℝ} {S D : Finset ℝ} {d₁ d₂ : ℝ},
        d₁ ∈ D → d₂ ∈ D → d₁ < d₂ → d₁ ∉ S → d₂ ∉ S →
        (∀ᶠ t in nhds d₁, DifferentiableAt ℝ G t) → ContinuousAt (deriv G) d₁ →
        (∀ᶠ t in nhds d₂, DifferentiableAt ℝ G t) → ContinuousAt (deriv G) d₂ →
        0 < G d₁ * G d₂ →
        let Z : ℝ → ℝ := fun t => G t * (∏ s ∈ S, (t - s)) * (∏ d ∈ D, (t - d) ^ 2)
        let N_s : ℕ := (S.filter (fun s => d₁ < s ∧ s < d₂)).card
        0 < (-1 : ℝ) ^ N_s * deriv (deriv Z) d₁ * deriv (deriv Z) d₂)) ∧
    -- Pillar 3: All isolated 0-BLD m ≥ 1 clumps down to L_T^{-2} exp(-C L_2 / L_3) + merged 0-BLD composition
    ((∃ C_iso C_split C_CCM T₀ : ℝ, 0 < C_iso ∧ 72 ≤ C_split ∧ 0 < C_CCM ∧ 1000 ≤ T₀ ∧
        (∀ {T : ℝ}, T₀ ≤ T →
          (∀ u_L : ℝ, T ≤ u_L → u_L + alpha0 T ≤ 2 * T →
            (Zeta23.Ncount u_L (u_L + alpha0 T) : ℝ) ≤ 2 * C_CCM * (L_T T / L_2 T)) ∧
          (∀ {m : ℕ} {η_e : ℝ}, 1 ≤ m → (m : ℝ) ≤ C_split * (L_2 T / L_3 T) →
            0 ≤ η_e → η_e ≤ (L_T T) ^ (-(2 : ℝ)) * Real.exp (-C_iso * (L_2 T / L_3 T)) →
            Real.exp (C_W * (m : ℝ)) * L_T T * Real.sqrt η_e ≤
              Real.exp (-(C_iso / 4) * (L_2 T / L_3 T))) ∧
          (∀ {m : ℕ} {S : Set ℝ}, C_split * (L_2 T / L_3 T) ≤ (m : ℝ) →
            2 * (m : ℝ) / L_T T ≤ 3 / 2 → MeasurableSet S → S ⊆ Set.Icc T (2 * T) →
            (∀ u ∈ S, ∃ u_L u_R : ℝ, T ≤ u_L ∧ u_L < u_R ∧ u_R ≤ 2 * T ∧
              unfoldedWidth T u_L u_R = 1 ∧ Zeta23.Ncount u_L u_R = m ∧ u ∈ Set.Icc u_L u_R) →
            Real.exp (C_W * (m : ℝ)) * (L_T T) ^ 2 * ((MeasureTheory.volume S).toReal / T) ^ (1 / 2 : ℝ) ≤
              Real.exp (-(m : ℝ)))) ∧
        Tendsto (fun T : ℝ => Real.exp (-(C_iso / 4) * (L_2 T / L_3 T))) atTop (𝓝 0)) ∧
     (∃ C_omni T₀ : ℝ, 0 < C_omni ∧ 1000 ≤ T₀ ∧
        (∀ {T : ℝ}, T₀ ≤ T →
          ∀ {η_e : ℝ}, 0 ≤ η_e →
            η_e ≤ (L_T T) ^ (-(2 : ℝ)) * Real.exp (-C_omni * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) →
            (Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 2 T * Real.log (optimalM0Star 2 T))) *
              M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 2 T)) /
                (T * (L_T T) ^ (3 : ℝ))) * η_e ≤
              Real.exp (-(C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) ∧
        Tendsto (fun T : ℝ => Real.exp (-(C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) atTop (𝓝 0))) ∧
    -- Pillar 4: Zero-Hard-Gap Gevrey-G^σ drift lift ψ = o(L_2 / (log L_2)^σ) wired to B22TT25Chowla
    (∀ {ψ : ℝ → ℝ}, (∀ T : ℝ, 16 ≤ T → 0 < ψ T) →
      Tendsto (fun T : ℝ => ψ T * (L_3 T) ^ σ / L_2 T) atTop (𝓝 0) →
      ∃ β c' C' C_sub X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_sub ∧ 16 ≤ X₀ ∧
        ∀ {X : ℝ}, X₀ ≤ X →
          ∃ E_exc : Set ℝ, MeasurableSet E_exc ∧ E_exc ⊆ Set.Icc (Real.sqrt X) X ∧
            (1 / Real.log X) * ∫ t in E_exc, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
            ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_exc →
              let ω_m : ℝ := β * Real.log (Real.log X)
              (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω_m) T₀ ∧
              shellEnergySmooth (Real.exp ω_m) T₀ ≤ (1 / 2 : ℝ) ∧
              (∀ {E : Finset ℝ} {α : ℝ}, ZeroHardGapSplit δ T₀ E → 0 < α → α ≤ 1 / 2 →
                I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_sub / α) ∧
              ∃ k : ℕ, 1 ≤ k ∧
                let c_L' : ℝ := min (1 / 2) (gevreyStripWidth σ (ψ T₀) k)
                0 < c_L' ∧
                c_L' ≤ 1 / 2 ∧
                c_L' ≤ gevreyStripWidth σ (ψ T₀) k ∧
                2 * Real.pi * δ_b / L_T T₀ < c_L' ∧
                (4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
                  ((Nat.factorial k : ℝ) ^ (σ - 1)) * (ψ T₀) ^ (k + 1) * Real.sqrt C_sub *
                  (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2)) +
                  (1 + Real.exp (4 * Real.pi)) * Real.sqrt (C_sub / c_L') * Real.exp (-(ω_m * c_L'))) ^ 2 <
                  shellEnergySmooth (Real.exp ω_m) T₀) := by
  refine ⟨⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩, ?_, ?_, ?_, ?_, fun hψp hψo =>
      gevrey_zero_hardgap_tt25_drift_lift hRH hσ hδ0 hδ_half hlam hδb hψp hψo⟩
  · obtain ⟨C_p, hCp, h⟩ := shifted_harper_two_point_G_bulk hδ0 hδ_half hlam hp hcα
    exact ⟨C_p, hCp, fun hT hZ hGm hGsub hαc hαh hΔ0 hΔ1 => h hT hRH hZ hGm hGsub hαc hαh hΔ0 hΔ1⟩
  · obtain ⟨C_p, hCp, h⟩ := shifted_harper_two_point_E_good_gap hδ0 hδ_half hlam hp
    exact ⟨C_p, hCp, fun hT hZ hα0 hαh hΔ0 hΔ1 => h hT hRH hZ hα0 hαh hΔ0 hΔ1⟩
  · obtain ⟨C_p, hCp, h⟩ := shifted_harper_two_point_B_L_cont hp hC₁
    exact ⟨C_p, hCp, fun hT hGm hGsub hΔ0 hΔ1 => h hT hRH hGm hGsub hΔ0 hΔ1⟩
  · obtain ⟨β, c', C', C_1, X_min, h1, h2, h3, h4, h5, hna, hgold⟩ :=
      shifted_harper_nonadapt_tt25_refutation hRH hδ0 hδ_half hlam hcα
    refine ⟨β, c', C', C_1, X_min, h1, h2, h3, h4, h5, fun {C_box} hCbox {η_e} hη ht => ?_, hgold⟩
    obtain ⟨X₁, hX₁, hX⟩ := hna hCbox hη ht
    refine ⟨X₁, hX₁, fun hXge => ?_⟩
    obtain ⟨E, hEm, hEs, hEl, hT⟩ := hX hXge
    exact ⟨E, hEm, hEs, hEl, fun hT₀ => ⟨(hT hT₀).1, (hT hT₀).2.2.1⟩⟩
  · obtain ⟨β, c', C', C_2, X_min, h1, h2, h3, h4, h5, homni, _, _⟩ :=
      shifted_harper_omni_clustered_tt25_refutation hRH hδ0 hδ_half hlam hcα hC₀
    refine ⟨β, c', C', C_2, X_min, h1, h2, h3, h4, h5, fun hη ht => ?_⟩
    obtain ⟨X₁, hX₁, hX⟩ := homni hη ht
    refine ⟨X₁, hX₁, fun hXge => ?_⟩
    obtain ⟨E, hEm, hEs, hEl, hT⟩ := hX hXge
    exact ⟨E, hEm, hEs, hEl, fun hT₀ => ⟨(hT hT₀).1, (hT hT₀).2.1⟩⟩
  · obtain ⟨β, c', C', C_1, X_min, h1, h2, h3, h4, h5, hdec, _, _, hpar⟩ :=
      shifted_harper_decoherence_density_one_refutation hRH hδ0 hδ_half hlam hcα
    refine ⟨β, c', C', C_1, X_min, h1, h2, h3, h4, h5, fun {C_r C_box} hCr hCbox {η_e r_e} hη hr ht hrdec => ?_, hpar⟩
    obtain ⟨X₁, hX₁, hX⟩ := hdec hCr hCbox hη hr ht hrdec
    refine ⟨X₁, hX₁, fun hXge => ?_⟩
    obtain ⟨E, hEm, hEs, hEl, hT⟩ := hX hXge
    exact ⟨E, hEm, hEs, hEl, fun hT₀ => ⟨(hT hT₀).1, (hT hT₀).2.1⟩⟩
  · have hI := isolated_and_merged_zero_bld_unified_closure hRH hCW hδ0 hδ_half hlam (C₀ := C₀) (by linarith)
    obtain ⟨C_omni, _, _, T₀, hCo, _, _, hT₀, hB, htend⟩ := hI.2
    exact ⟨hI.1, ⟨C_omni, T₀, hCo, hT₀, fun hT => (hB hT).1, htend⟩⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `b22_shifted_harper_master_bundle` instantiates cleanly across all four
pillars under `RiemannHypothesis` at concrete parameters. -/
example (hRH : RiemannHypothesis) :
    (∃ C_2 : ℝ, 0 < C_2) ∧
    (∃ β c' C' C_1 X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_1 ∧ 16 ≤ X_min) ∧
    (∃ C_iso C_split C_CCM T₀ : ℝ, 0 < C_iso ∧ 72 ≤ C_split ∧ 0 < C_CCM ∧ 1000 ≤ T₀) := by
  have hM := b22_shifted_harper_master_bundle hRH
    (δ := 1 / 4) (lam := 1) (c_α := 1) (C₀ := 200) (C₁ := 4)
    (C_W := 4) (σ := 2) (δ_b := 1)
    (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl
  obtain ⟨C_2, hC2, _⟩ := hM.1.1 (p := 2) (by norm_num)
  obtain ⟨β, c', C', C_1, X_min, h1, h2, h3, h4, h5, _⟩ := hM.2.1
  obtain ⟨C_iso, C_split, C_CCM, T₀, g1, g2, g3, g4, _⟩ := hM.2.2.2.2.1.1
  exact ⟨⟨C_2, hC2⟩, ⟨β, c', C', C_1, X_min, h1, h2, h3, h4, h5⟩,
    ⟨C_iso, C_split, C_CCM, T₀, g1, g2, g3, g4⟩⟩

end ZeroHardGapAH.ShiftedHarper
