/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Main.BridgeDefs
import MicroWindow.Main.Range2Assembly
import MicroWindow.Main.HeadlineTheorems
import MicroWindow.Main.SubcriticalMoments
import MicroWindow.Main.LayerBDischarge
import MicroWindow.Localization.Main
import MicroWindow.RationalMVT.Main
import MicroWindow.SeamC.Main
import MicroWindow.SeamAB.Main
import MicroWindow.LargeLambda.Main
import MicroWindow.Core
import Mathlib.Tactic

/-!
# companion Wave 2B-2 — Final `Bucket B = 0` Master Barrel (`MicroWindow.Main.Main`)

Complete 100%-pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input
structures) final assembly for **Paper B2-3 (`companion`, `this-series` / `this-series`)**,
unifying all five merged pure-Mathlib building-block libraries (`F141RationalMVT`, `F141SeamC`,
`F141Localization`, `F141SeamAB`, `F141LargeLambda`) and `F141MicroWindow`:
1. **Theorem 1 (`f141_theorem1_micro_window_cont`, `f141_theorem1_micro_window_disc`,
   `f141_theorem1_micro_window_Jhor`):** sharp RH-only `I_{-1/2}(δ, T) ≪_c δ^{-1/4}`,
   `M_{-1/2}^{hor}(T; δ) ≪_c T (log T) δ^{-1/4}`, and `J_{-1/2}^{hor}(T; δ) ≪_c T (log T) δ^{3/4}`
   across the FULL uniform micro-window `c / log T ≤ δ ≤ 1/2`.
2. **Corollary 2 (`f141_corollary2_endpoint_kappa_half_cont`,
   `f141_corollary2_endpoint_kappa_half_disc`):** closed endpoint `κ = 1/2` Gaussian large
   deviations `P_{cont,disc}(W_δ > V) ≪_{c, κ₀} (L_δ)^{-1/2} exp(-V² / L_δ)` for all
   `κ₀ ∈ (0, 1/2)` and `c / log T ≤ δ ≤ 1/2` with threshold `T_2(c)` independent of `κ₀`.
3. **Theorem 3 (`f141_theorem3_rational_mvt`):** unconditional Rational Montgomery–Vaughan MVT
   (`C_MV = 26`), Steinhaus second-moment isometry, and RH Rational Landau–Gonek MVT.
4. **Unconditional `F141MicroWindowLayerB` Discharge (`f141_micro_window_layerB_discharge`,
   `f141_micro_window_master_unconditional`):** genuine zero-proxy inhabitant of
   `F141MicroWindowLayerB` closing `this-series` at `Bucket B = 0`.
5. **Corollary 1.4 (`f141_main_v110_subcritical_bundle`, `f141_corollary4_subcritical_cont`,
   `f141_corollary4_subcritical_disc`, `f141_corollary4_subcritical_Jhor`):** `v1.1.0` subcritical
   `0 < k < 1/2` continuous and multiplicity-weighted discrete horizontal negative moments with
   `T_3(c) ≥ 100` strictly independent of `k`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open MicroWindow.Core
open MicroWindow.RationalMVT
open MicroWindow.SeamC
open MicroWindow.LargeLambda

namespace MicroWindow.Main

noncomputable section

/-- **Final `Bucket B = 0` Master Bundle (`f141_main_bucket_b_zero_bundle`):**
Simultaneously exports from 100% pure Mathlib (zero `sorry`, zero custom axioms, zero external-input
hypotheses):
1. **Theorem 1** (`I_{-1/2}`, `M_{-1/2}^{hor}`, `J_{-1/2}^{hor}`) for all `c > 0`, `c / log T ≤ δ ≤ 1/2`.
2. **Corollary 2** (continuous & discrete endpoint `κ = 1/2`, `T_2` independent of `κ₀`).
3. **Theorem 3** (Unconditional Rational MV `C_MV = 26`, Steinhaus isometry, RH Rational LG MVT).
4. **Unconditional `F141MicroWindowLayerB` Discharge** (`f141_micro_window_layerB_discharge` +
   `f141_micro_window_master_unconditional` wired to genuine raw-Mathlib ratios). -/
theorem f141_main_bucket_b_zero_bundle :
    -- 1. Theorem 1 (`I_{-1/2}`, `M_{-1/2}^{hor}`, `J_{-1/2}^{hor}`)
    (∀ {c : ℝ}, 0 < c → ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ (100 : ℝ) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        I_neg_half δ T ≤ C_1 * δ ^ (-(1 / 4 : ℝ)))) ∧
    (∀ {c : ℝ}, 0 < c → ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ (100 : ℝ) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        M_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (-(1 / 4 : ℝ)))) ∧
    (∀ {c : ℝ}, 0 < c → ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ (100 : ℝ) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
        J_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (3 / 4 : ℝ))) ∧
    -- 2. Corollary 2 (Endpoint `κ = 1/2`, `T_2` independent of `κ₀`)
    (∀ {c : ℝ}, 0 < c → ∃ T_2 : ℝ, (100 : ℝ) ≤ T_2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C_2 : ℝ, 0 < C_2 ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T_2 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
          P_cont T {t | V < W_delta δ t} ≤
            C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ))) ∧
    (∀ {c : ℝ}, 0 < c → ∃ T_2 : ℝ, (100 : ℝ) ≤ T_2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C_2 : ℝ, 0 < C_2 ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T_2 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
          P_disc T {t | V < W_delta δ t} ≤
            C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ))) ∧
    -- 3. Theorem 3 (Rational MV + Steinhaus + Rational LG)
    ((∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ), 1 ≤ X₁ → 1 ≤ X₂ → 0 < T →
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
           (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c))) ∧
    -- 4. Unconditional `F141MicroWindowLayerB` Discharge & Master Theorem
    (∀ hRH : RiemannHypothesis,
      let B := f141_micro_window_layerB_discharge hRH
      B.contMicroRatio = f141ContMicroRatio ∧
      B.discMicroRatio = f141DiscMicroRatio ∧
      B.tailContRatio = f141TailContRatio ∧
      B.tailDiscRatio = f141TailDiscRatio ∧
      B.ratMVErrRatio = f141RatMVErrRatio ∧
      B.ratLGErrRatio = f141RatLGErrRatio ∧
      (∀ c δ T : ℝ, 0 < c → B.T0 c ≤ T → c / Real.log T ≤ δ → δ ≤ 1 / 2 →
        0 < B.C_micro c ∧
        0 ≤ f141ContMicroRatio δ T ∧ f141ContMicroRatio δ T ≤ B.C_micro c ∧
        0 ≤ f141DiscMicroRatio δ T ∧ f141DiscMicroRatio δ T ≤ B.C_micro c) ∧
      (∀ c κ₀ δ T V : ℝ, 0 < c → 0 < κ₀ → κ₀ < 1 / 2 → B.T0 c ≤ T →
        c / Real.log T ≤ δ → δ ≤ 1 / 2 →
        κ₀ * Real.log (1 / δ) ≤ V → V ≤ (1 / 2 : ℝ) * Real.log (1 / δ) →
        0 < B.C_tail c κ₀ ∧
        0 ≤ f141TailContRatio δ T V ∧ f141TailContRatio δ T V ≤ B.C_tail c κ₀ ∧
        0 ≤ f141TailDiscRatio δ T V ∧ f141TailDiscRatio δ T V ≤ B.C_tail c κ₀) ∧
      (∀ X₁ X₂ T : ℝ, 1 ≤ X₁ → 1 ≤ X₂ → (10 : ℝ) ≤ T →
        0 < B.C_mv ∧ 0 < B.C_lg ∧
        0 ≤ f141RatMVErrRatio X₁ X₂ T ∧ f141RatMVErrRatio X₁ X₂ T ≤ B.C_mv ∧
        0 ≤ f141RatLGErrRatio X₁ X₂ T ∧ f141RatLGErrRatio X₁ X₂ T ≤ B.C_lg)) := by
  refine ⟨fun hc => f141_theorem1_micro_window_cont hc,
    fun hc => f141_theorem1_micro_window_disc hc,
    fun hc => f141_theorem1_micro_window_Jhor hc,
    fun hc => f141_corollary2_endpoint_kappa_half_cont hc,
    fun hc => f141_corollary2_endpoint_kappa_half_disc hc,
    ⟨RationalMVT.f141_theorem3_rational_mvt.1,
      RationalMVT.f141_theorem3_rational_mvt.2.1,
      RationalMVT.f141_theorem3_rational_mvt.2.2.1⟩,
    fun hRH => ?_⟩
  have hm := f141_micro_window_master_unconditional hRH
  exact ⟨contMicroRatio_eq hRH, discMicroRatio_eq hRH, tailContRatio_eq hRH,
    tailDiscRatio_eq hRH, ratMVErrRatio_eq hRH, ratLGErrRatio_eq hRH,
    hm.1, hm.2.1, hm.2.2⟩

/-- **Paper B2-3 `v1.1.0` Subcritical `0 < k < 1/2` Bundle (Corollary 1.4):**
Exports all three subcritical `0 < k < 1/2` RH-only continuous and discrete horizontal
moment bounds with height threshold `T_3(c)` strictly independent of `k`. -/
theorem f141_main_v110_subcritical_bundle :
    (∀ {c : ℝ}, 0 < c → ∃ T_3 : ℝ, (100 : ℝ) ≤ T_3 ∧
      ∀ {k : ℝ}, 0 < k → k < 1 / 2 → ∃ C_3 : ℝ, 0 < C_3 ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T_3 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          (1 / T) * ∫ t in T..(2 * T),
              ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
            C_3 * δ ^ (-(k ^ 2)))) ∧
    (∀ {c : ℝ}, 0 < c → ∃ T_3 : ℝ, (100 : ℝ) ≤ T_3 ∧
      ∀ {k : ℝ}, 0 < k → k < 1 / 2 → ∃ C_3 : ℝ, 0 < C_3 ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T_3 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
              (Zeta23.zeroMult ρ : ℝ) *
                ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
            C_3 * T * Real.log T * δ ^ (-(k ^ 2)))) ∧
    (∀ {c : ℝ}, 0 < c → ∃ T_3 : ℝ, (100 : ℝ) ≤ T_3 ∧
      ∀ {k : ℝ}, 0 < k → k < 1 / 2 → ∃ C_3 : ℝ, 0 < C_3 ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T_3 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          δ ^ (2 * k) * (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
              (Zeta23.zeroMult ρ : ℝ) *
                ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
            C_3 * T * Real.log T * δ ^ (2 * k - k ^ 2))) :=
  ⟨fun hc => f141_corollary4_subcritical_cont hc,
   fun hc => f141_corollary4_subcritical_disc hc,
   fun hc => f141_corollary4_subcritical_Jhor hc⟩

end

/-! ## Concrete Master Non-Vacuity Witness -/

/-- Master non-vacuity witness: exercises `f141_main_bucket_b_zero_bundle` and
`f141_main_v110_subcritical_bundle` simultaneously across Theorem 1 (`c = 1`),
Corollary 2 (`c = 1, κ₀ = 1/4`), Theorem 3 (`X₁ = 3, X₂ = 2, T = 100`),
the `F141MicroWindowLayerB` discharge, and `v1.1.0` Corollary 1.4 (`c = 1, k = 1/4`). -/
example :
    (∃ C_1 T_1 : ℝ, 0 < C_1 ∧ (100 : ℝ) ≤ T_1) ∧
    (∃ T_2 C_2 : ℝ, (100 : ℝ) ≤ T_2 ∧ 0 < C_2) ∧
    (let c : ℕ × ℕ → ℂ := fun r => if r = (1, 1) then 1 else 0
     |(1 / (100 : ℝ)) * (∫ t in (100 : ℝ)..(2 * 100), ‖ratPoly 3 2 c t‖ ^ 2) - ratDiag 3 2 c| ≤
       26 * (((3 : ℝ) * (2 : ℝ)) / 100) * ratDiag 3 2 c) ∧
    (∀ hRH : RiemannHypothesis,
      (f141_micro_window_layerB_discharge hRH).contMicroRatio = f141ContMicroRatio) ∧
    (∃ T_3 C_3 : ℝ, (100 : ℝ) ≤ T_3 ∧ 0 < C_3) := by
  have hb := f141_main_bucket_b_zero_bundle
  obtain ⟨C_1, T_1, hC1, hT1, _⟩ := hb.1 (c := 1) one_pos
  obtain ⟨T_2, hT2, hcor⟩ := hb.2.2.2.1 (c := 1) one_pos
  obtain ⟨C_2, hC2, _⟩ := hcor (κ₀ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨T_3, hT3, hsub⟩ := f141_main_v110_subcritical_bundle.2.2 (c := 1) one_pos
  obtain ⟨C_3, hC3, _⟩ := hsub (k := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨⟨C_1, T_1, hC1, hT1⟩, ⟨T_2, C_2, hT2, hC2⟩,
    hb.2.2.2.2.2.1.1 3 2 100 _ (by norm_num) (by norm_num) (by norm_num),
    fun hRH => (hb.2.2.2.2.2.2 hRH).1, ⟨T_3, C_3, hT3, hC3⟩⟩

end MicroWindow.Main
