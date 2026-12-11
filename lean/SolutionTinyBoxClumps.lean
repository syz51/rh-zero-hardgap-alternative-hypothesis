/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PaperDefs
import ZeroHardGapAH.PureAHBase.Main
import ZeroHardGapAH.PerfBoxBridges.Main
import ZeroHardGapAH.MergedClumps.Main
import Mathlib

/-!
# Verified Proof — Shard 1: Zero-Hard-Gap Tiny-Box CP & Merged Clumps (`SolutionTinyBoxClumps`)

Zero-`sorry`, pure-Mathlib proof of **Theorem 1.1** (`thm1_zero_hardgap_tinybox_cp_and_merged_clumps`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset Filter MeasureTheory Set
open ZeroHardGapAH.PaperDefs

namespace ZeroHardGapAH.Paper

noncomputable section

private lemma zerosIn_eq_raw (T₁ T₂ : ℝ) :
    Zeta23.zerosIn T₁ T₂ =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂} := by
  ext ρ
  simp [Zeta23.zerosIn, Zeta23.IsNontrivialZero, and_assoc]

private lemma finsum_Ncount_eq_cast (T₁ T₂ : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      (Zeta23.Ncount T₁ T₂ : ℝ) := by
  rw [← zerosIn_eq_raw T₁ T₂,
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Nat.cast_sum]
  rfl

private lemma zero_sep_iff_raw (T₀ M₀ u : ℝ) :
    (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
        Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ↔
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        u - alpha0 T₀ < ρ.im → ρ.im ≤ u + alpha0 T₀ →
        Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) := by
  simp only [Set.Finite.mem_toFinset, zerosIn_eq_raw, Set.mem_ofPred_eq, and_imp]

private lemma mem_zerosFinset_filter_iff_raw (T₀ : ℝ) (S : Set ℂ) (ρ : ℂ) :
    ρ ∈ (MultiscaleBulk.Bulk.zerosFinset T₀).filter (fun z => z ∈ S) ↔
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀ ∧ ρ ∈ S := by
  simp [MultiscaleBulk.Bulk.zerosFinset, zerosIn_eq_raw, Set.Finite.mem_toFinset, and_assoc]

private lemma finsum_M_hor_subset_eq (k T₀ δ : ℝ) (S : Set ℂ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀} ∩ S,
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) =
      MultiscaleBulk.Bulk.M_hor_subset k T₀ δ S := by
  have hfin : ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀} ∩ S).Finite := by
    rw [← zerosIn_eq_raw T₀ (2 * T₀)]
    exact (Zeta23.zerosIn_finite T₀ (2 * T₀)).inter_of_left S
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  unfold MultiscaleBulk.Bulk.M_hor_subset
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ρ
  simp [MultiscaleBulk.Bulk.zerosFinset, zerosIn_eq_raw, Set.Finite.mem_toFinset]

private lemma perforatedConfig_iff (M_sl : ℝ) (θ : ℝ → ℝ) :
    ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ),
      PerforatedConfig M_sl θ T₁ T₂ boxes ↔
        ZeroHardGapAH.PureAHBase.PerforatedConfig M_sl θ T₁ T₂ boxes
  | [], _, _ => Iff.rfl
  | B :: rest, _, T₂ =>
      and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
        and_congr Iff.rfl <| and_congr Iff.rfl <| perforatedConfig_iff M_sl θ rest B.u_hi T₂

private lemma perfDbarIntegral_eq (θ : ℝ → ℝ) (X₁ X₂ t η : ℝ) :
    ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ),
      perfDbarIntegral θ X₁ X₂ t η T₁ T₂ boxes =
        ZeroHardGapAH.PureAHBase.perfDbarIntegral θ X₁ X₂ t η T₁ T₂ boxes
  | [], _, _ => rfl
  | B :: rest, T₁, T₂ =>
      congrArg (dbarSlabIntegral θ X₁ X₂ t η T₁ B.u_lo +
        dbarSlabIntegral θ X₁ X₂ t B.α B.u_lo B.u_hi + ·)
        (perfDbarIntegral_eq θ X₁ X₂ t η rest B.u_hi T₂)

private lemma perfResidual_eq (θ : ℝ → ℝ) (X₁ X₂ t η : ℝ) :
    ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ),
      perfResidual θ X₁ X₂ t η T₁ T₂ boxes =
        ZeroHardGapAH.PureAHBase.perfResidual θ X₁ X₂ t η T₁ T₂ boxes
  | [], _, _ => rfl
  | B :: rest, T₁, T₂ =>
      congrArg (microStripResidual θ X₁ X₂ t η T₁ B.u_lo -
        horNeckResidual θ X₁ X₂ t η B.u_hi +
        horNeckResidual θ X₁ X₂ t η B.u_lo + ·)
        (perfResidual_eq θ X₁ X₂ t η rest B.u_hi T₂)

theorem thm1_zero_hardgap_tinybox_cp_and_merged_clumps (hRH : RiemannHypothesis)
    {δ lam C₀ C₁ C_hw C_hv C_disk C_row C_na_s C_na_b : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam)
    (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) (hChw : 0 < C_hw) (hChv : 0 < C_hv)
    (hCdisk : 0 < C_disk) (hCrow : 1 ≤ C_row) (hCnas : 0 < C_na_s) (hCnab : 0 < C_na_b) :
    -- (I.1) Zero-Hard-Gap Vitali bulk excision + perforated tiny-box Cauchy–Pompeiu ∂̄-annihilation
    (((∀ (E : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ E, 1 ≤ m γ) →
        ∀ {T η_e : ℝ}, 2 * Real.pi < T →
          totalBadMass E m ≤ η_e * (T * L_T T / (2 * Real.pi)) →
          ∃ comps : List (ℝ × ℝ),
            (∀ I ∈ comps, I.1 ≤ I.2) ∧
            comps.Pairwise (fun a b => a.2 < b.1) ∧
            (∀ u ∈ hlBadSet E m T lam, ∃ I ∈ comps, u ∈ Set.Icc I.1 I.2) ∧
            comps.length ≤ E.card ∧
            (comps.map (fun I => I.2 - I.1)).sum ≤ (3 * η_e / lam) * T ∧
            MeasureTheory.volume (hlBadSet E m T lam) ≤ ENNReal.ofReal ((3 * η_e / lam) * T)) ∧
      (∀ (E : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ E, 1 ≤ m γ) →
        ∀ {T u α Δ : ℝ}, 2 * Real.pi < T → u ∉ hlBadSet E m T lam → 0 ≤ α → 0 < Δ →
          (∑ γ ∈ E, (m γ : ℝ) *
            ((1 / 2 : ℝ) * Real.log (((α + Δ) ^ 2 + (u - γ) ^ 2) / (α ^ 2 + (u - γ) ^ 2)))) ≤
            (lam / 2) * Δ * L_T T) ∧
      (∃ C_sub : ℝ, 0 < C_sub ∧
        ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp 10 ≤ T₀ →
          ZeroHardGapSplit δ T₀ E → 0 < α → α ≤ 1 / 2 →
          I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_sub / α)) ∧
      ((∀ {M_sl X₁ X₂ t η : ℝ} {θ : ℝ → ℝ}, 0 < η → η < 1 / 8 →
        ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ),
          12 ≤ T₁ → PerforatedConfig M_sl θ T₁ T₂ boxes →
          (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, cpIntegrand θ X₁ X₂ t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) =
            (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, cpIntegrand θ X₁ X₂ t ((1 / 4 : ℂ) + (u : ℂ) * Complex.I)) -
            (Complex.I / (2 * Real.pi)) * horCutIntegral θ X₁ X₂ t η T₂ +
            (Complex.I / (2 * Real.pi)) * horCutIntegral θ X₁ X₂ t η T₁ +
            perfDbarIntegral θ X₁ X₂ t η T₁ T₂ boxes +
            perfBoxSum θ X₁ X₂ t boxes +
            perfResidual θ X₁ X₂ t η T₁ T₂ boxes) ∧
      (∀ {T₀ M_sl X₁ X₂ T₁ T₂ : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox},
        0 < T₀ → 12 ≤ T₁ → 0 < X₁ → X₁ ≤ X₂ → PerforatedConfig M_sl θ T₁ T₂ boxes →
        Tendsto (fun η : ℝ => ∫ t in T₀..(2 * T₀), ‖perfResidual θ X₁ X₂ t η T₁ T₂ boxes‖ ^ 2)
          (𝓝[>] 0) (𝓝 0)) ∧
      (∀ {H : ℂ → ℂ} {ρ₀ : ℂ}, AnalyticAt ℂ H ρ₀ →
        (∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
          ∀ d : ℝ, |d| < r → ‖pairResSum H ρ₀ d - deriv H ρ₀‖ ≤ C * d ^ 2) ∧
        ContinuousAt (pairResSum H ρ₀) 0) ∧
      (∀ {g : ℂ → ℂ} {ρ₀ : ℂ} {α h M_g : ℝ}, 0 < α → 0 < h → 0 ≤ M_g →
        ContinuousOn g (rectC (ρ₀.re - α) (ρ₀.re + α) (ρ₀.im - h) (ρ₀.im + h)) →
        (∀ s : ℂ, s.re ∈ Set.Icc (ρ₀.re - α) (ρ₀.re + α) →
                  s.im ∈ Set.Icc (ρ₀.im - h) (ρ₀.im + h) → ‖g s‖ ≤ M_g) →
        let r_w : ℝ := min α h
        ∀ d : ℝ, |d| ≤ r_w / 2 →
          ‖pairBoxContour g ρ₀ α h d - pairBoxContour g ρ₀ α h 0‖ ≤
            (4 / (3 * Real.pi)) * (2 * h + 2 * α) * M_g / r_w ^ 4 * d ^ 2))) ∧
    -- (I.2) CZ/Besicovitch merged clumps wired end-to-end to genuine perfBoxShellEnergy
    (((∃ T_ccm C_CCM : ℝ, 1000 ≤ T_ccm ∧ 0 < C_CCM ∧
        ∀ {T M₀ u_L u_R : ℝ}, T_ccm ≤ T → 12 ≤ M₀ → T ≤ u_L → u_L < u_R → u_R ≤ 2 * T →
          let N_LR : ℝ := ∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ u_L < ρ.im ∧ ρ.im ≤ u_R},
            ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
          M₀ / 6 ≤ N_LR / unfoldedWidth T u_L u_R →
          u_R - u_L ≤ 1 ∧ N_LR ≤ 2 * C_CCM * (L_T T / L_2 T)) ∧
      (∃ C_rf : ℝ, 0 < C_rf ∧
        ∀ {T M₀ a_J b u : ℝ}, 1000 ≤ T → 1 ≤ M₀ → 1 ≤ a_J → C_rf / Real.pi ≤ b →
          T ≤ u → u ≤ 2 * T → (a_J + b) * alpha0 T ≤ 3 / 2 →
          (∀ x : ℝ, 0 < x → x ≤ (2 * T + 1) / (a_J * alpha0 T) →
            (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
                u - x * (a_J * alpha0 T) < ρ.im ∧ ρ.im ≤ u + x * (a_J * alpha0 T)},
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 4 * M₀ * a_J * max 1 x) →
          H_roof_shift T a_J b u / b ≤ 2 * C_roof * M₀)) ∧
      -- Separated regime (L_T⁻¹ e^{-C_sep L_2^{5/6} L_3})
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
                    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
                      u - alpha0 T₀ < ρ.im → ρ.im ≤ u + alpha0 T₀ →
                      Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ∧
                    (∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
                      (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ u - r < ρ.im ∧ ρ.im ≤ u + r},
                        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 2 * M₀ * (r / alpha0 T₀)))) →
                (∀ j, riemannZeta (ancLo j) = 0 ∧ 0 < (ancLo j).re ∧ (ancLo j).re < 1 ∧
                  T₀ < (ancLo j).im ∧ (ancLo j).im ≤ 2 * T₀ ∧ ancLo j ∈ B_L T₀ C₀ (2 * C_roof * M₀) ∧
                  |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
                  ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
                    C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹) →
                (∀ j, riemannZeta (ancHi j) = 0 ∧ 0 < (ancHi j).re ∧ (ancHi j).re < 1 ∧
                  T₀ < (ancHi j).im ∧ (ancHi j).im ≤ 2 * T₀ ∧ ancHi j ∈ B_L T₀ C₀ (2 * C_roof * M₀) ∧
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
      -- Omniscient clustered regime (L_T⁻² e^{-C_omni L_2^{4/5} L_3^{4/5}})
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
                    (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
                      u - alpha0 T₀ < ρ.im → ρ.im ≤ u + alpha0 T₀ →
                      Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ∧
                    (∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
                      (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ u - r < ρ.im ∧ ρ.im ≤ u + r},
                        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 2 * M₀ * (r / alpha0 T₀)))) →
                (∀ j, riemannZeta (ancLo j) = 0 ∧ 0 < (ancLo j).re ∧ (ancLo j).re < 1 ∧
                  T₀ < (ancLo j).im ∧ (ancLo j).im ≤ 2 * T₀ ∧ ancLo j ∈ B_L T₀ C₀ (2 * C_roof * M₀) ∧
                  |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
                  ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
                    C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹) →
                (∀ j, riemannZeta (ancHi j) = 0 ∧ 0 < (ancHi j).re ∧ (ancHi j).re < 1 ∧
                  T₀ < (ancHi j).im ∧ (ancHi j).im ≤ 2 * T₀ ∧ ancHi j ∈ B_L T₀ C₀ (2 * C_roof * M₀) ∧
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
      -- Horizontal-wall shift constant C_w > 0 paired with non-adaptive regime (L_T^{-1/4} e^{-C_na L_2^{2/3} L_3^2})
      (∃ C_w : ℝ, 0 < C_w ∧
        (∀ {T M₀ : ℝ} {B : ExcisedBox},
          1000 ≤ T → 1 ≤ M₀ → B.Valid → B.α = alpha0 T → T ≤ B.u_lo → B.u_hi ≤ 2 * T →
          (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
            (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
              u - alpha0 T < ρ.im → ρ.im ≤ u + alpha0 T →
              Real.pi / ((M₀ + 1) * L_T T) ≤ |u - ρ.im|) ∧
            (∀ r : ℝ, alpha0 T ≤ r → r ≤ 2 * T + 1 →
              (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ u - r < ρ.im ∧ ρ.im ≤ u + r},
                ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 2 * M₀ * (r / alpha0 T))) →
          horWallAmp B ≤
            alpha0 T * Real.exp (czWallShiftExp M₀ C_w) *
              (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ +
               ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹)) ∧
        (∃ β c' C' C_na X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_na ∧ 16 ≤ X₁ ∧
          (∀ {X : ℝ}, X₁ ≤ X →
            ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
              (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
              ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                let M₀ : ℝ := optimalM0Star 1 T₀
                let zerosT₀ : Set ℂ :=
                  {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₀ < ρ.im ∧ ρ.im ≤ 2 * T₀}
                ∀ {η_e : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox} {ancLo ancHi : Fin boxes.length → ℂ},
                  0 ≤ η_e → η_e ≤ (L_T T₀) ^ (-(1 / 4 : ℝ)) * Real.exp (-C_na * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) →
                  boxes.Pairwise (fun A B => A.u_hi < B.u_lo) →
                  (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                    B.α = alpha0 T₀ ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                    1 ≤ unfoldedWidth T₀ B.u_lo B.u_hi ∧
                    B.u_hi - B.u_lo ≤ 1 / (β * L_2 T₀) ∧
                    boxAmp B ≤ C_hw * horWallAmp B ∧
                    boxAmp B ≤ C_hv * Real.exp (czWallShiftExp M₀ C_w) * vertWallAmp B ∧
                    (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
                      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
                        u - alpha0 T₀ < ρ.im → ρ.im ≤ u + alpha0 T₀ →
                        Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ∧
                      (∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
                        (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ u - r < ρ.im ∧ ρ.im ≤ u + r},
                          ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) ≤ 2 * M₀ * (r / alpha0 T₀)))) →
                  (∀ j, riemannZeta (ancLo j) = 0 ∧ 0 < (ancLo j).re ∧ (ancLo j).re < 1 ∧
                    T₀ < (ancLo j).im ∧ (ancLo j).im ≤ 2 * T₀ ∧ ancLo j ∈ B_L T₀ C₀ (2 * C_roof * M₀) ∧
                    |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
                    ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
                      C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹) →
                  (∀ j, riemannZeta (ancHi j) = 0 ∧ 0 < (ancHi j).re ∧ (ancHi j).re < 1 ∧
                    T₀ < (ancHi j).im ∧ (ancHi j).im ≤ 2 * T₀ ∧ ancHi j ∈ B_L T₀ C₀ (2 * C_roof * M₀) ∧
                    |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T₀ ∧
                    ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
                      C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) →
                  (∑ᶠ ρ ∈ zerosT₀ ∩ {ρ : ℂ | ∃ j : Fin boxes.length, ρ = ancLo j ∨ ρ = ancHi j},
                    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
                      ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 : ℝ))) ≤
                    C_na_s * η_e *
                      (∑ᶠ ρ ∈ zerosT₀ ∩ B_L T₀ C₀ (2 * C_roof * M₀),
                        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
                          ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 : ℝ))) →
                  (∀ Δ ∈ Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 (alpha0 T₀) Δ T₀ (boxesUnion boxes) ≤
                    C_na_b * η_e ^ 2 * I_neg_two_point 1 (alpha0 T₀) Δ T₀ (B_L_cont T₀ C₁)) →
                  ∃ ω ∈ Set.Icc (β * L_2 T₀ / 2) (β * L_2 T₀),
                    (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
                    (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀ ∧
                    perfBoxShellEnergy θ (Real.exp ω) T₀ boxes ≤
                      Real.exp (-(C_na / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) ∧
                    perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < shellEnergyUnweighted (Real.exp ω) T₀ ∧
                    perfBoxShellEnergySmooth θ (Real.exp ω) T₀ boxes < shellEnergySmooth (Real.exp ω) T₀) ∧
          Tendsto (fun T : ℝ => Real.exp (-(C_na / 4) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ))) atTop (𝓝 0)))) := by
  have h1b1 := ZeroHardGapAH.PureAHBase.b22_part1b_thm1_vitali_bulk_excision_bundle hRH hδ0 hδ_half hlam
  have h1b2 := ZeroHardGapAH.PureAHBase.b22_part1b_thm2_perforated_cp_bundle hRH
  have hs3 := ZeroHardGapAH.PerfBoxBridges.b22a_merged_clumps_perfBox_end_to_end hRH hC₀ hC₁ hChw hChv hCdisk hCrow hCnas hCnab
  obtain ⟨⟨_, hccm, hroof, _⟩, hsep, homni, hna⟩ := hs3
  have hhor := ZeroHardGapAH.PerfBoxBridges.cz_box_horWallAmp_shift_bound hRH
  refine ⟨⟨⟨h1b1.2.1, h1b1.2.2.1, h1b1.2.2.2.2.2.1⟩,
    ⟨fun hη0 hη8 boxes T₁ T₂ hT₁ hcfg => by
        rw [perfDbarIntegral_eq, perfResidual_eq]
        exact h1b2.1 hη0 hη8 boxes T₁ T₂ hT₁ ((perforatedConfig_iff _ _ _ _ _).mp hcfg),
      fun hT₀ hT₁ hX₁ hX₁₂ hcfg => by
        simpa only [perfResidual_eq] using
          h1b2.2.1 hT₀ hT₁ hX₁ hX₁₂ ((perforatedConfig_iff _ _ _ _ _).mp hcfg),
      h1b2.2.2.2.1, h1b2.2.2.2.2.1⟩⟩, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · obtain ⟨T_ccm, C_CCM, hT, hC, hbd⟩ := hccm
    refine ⟨T_ccm, C_CCM, hT, hC, fun hT' hM huL huLR huR hρ => ?_⟩
    simp only [finsum_Ncount_eq_cast] at hρ ⊢
    exact hbd hT' hM huL huLR huR hρ
  · obtain ⟨C_rf, hCrf, hbd⟩ := hroof
    refine ⟨C_rf, hCrf, fun hT hM ha hb hu1 hu2 hab hcnt => hbd hT hM ha hb hu1 hu2 hab fun x hx1 hx2 => ?_⟩
    have h := hcnt x hx1 hx2
    rw [finsum_Ncount_eq_cast] at h
    exact h
  · obtain ⟨β, c', C', C_sep, X₁, hβ, hc', hC', hCs, hX₁, hX, htend⟩ := hsep
    refine ⟨β, c', C', C_sep, X₁, hβ, hc', hC', hCs, hX₁, fun hXge => ?_, htend⟩
    obtain ⟨E_tt, hEm, hEs, hEd, hT⟩ := hX hXge
    refine ⟨E_tt, hEm, hEs, hEd, fun hT₀ => ?_⟩
    obtain ⟨hs1, hs2, hboxes⟩ := hT hT₀
    refine ⟨hs1, hs2, fun hη0 hηu hlen hpw hrow hbox' hlo hhi =>
      hboxes hη0 hηu hlen hpw hrow
        (fun B hB =>
          let hb := hbox' B hB
          ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
            fun u hmem => ⟨(zero_sep_iff_raw _ _ u).mpr (hb.2.2.2.2.2.2.2 u hmem).1,
              fun r hr1 hr2 => by
                have h := (hb.2.2.2.2.2.2.2 u hmem).2 r hr1 hr2
                rw [finsum_Ncount_eq_cast] at h
                exact h⟩⟩)
        (fun j => let hj := hlo j; ⟨(mem_zerosFinset_filter_iff_raw _ _ _).mpr ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1⟩, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2⟩)
        (fun j => let hj := hhi j; ⟨(mem_zerosFinset_filter_iff_raw _ _ _).mpr ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1⟩, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2⟩)⟩
  · obtain ⟨β, c', C', C_omni, X₁, hβ, hc', hC', hCo, hX₁, hX, htend⟩ := homni
    refine ⟨β, c', C', C_omni, X₁, hβ, hc', hC', hCo, hX₁, fun hXge => ?_, htend⟩
    obtain ⟨E_tt, hEm, hEs, hEd, hT⟩ := hX hXge
    refine ⟨E_tt, hEm, hEs, hEd, fun hT₀ => ?_⟩
    obtain ⟨hs1, hs2, hboxes⟩ := hT hT₀
    refine ⟨hs1, hs2, fun hη0 hηu hlen hpw hbox' hlo hhi =>
      hboxes hη0 hηu hlen hpw
        (fun B hB =>
          let hb := hbox' B hB
          ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
            fun u hmem => ⟨(zero_sep_iff_raw _ _ u).mpr (hb.2.2.2.2.2.2.2 u hmem).1,
              fun r hr1 hr2 => by
                have h := (hb.2.2.2.2.2.2.2 u hmem).2 r hr1 hr2
                rw [finsum_Ncount_eq_cast] at h
                exact h⟩⟩)
        (fun j => let hj := hlo j; ⟨(mem_zerosFinset_filter_iff_raw _ _ _).mpr ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1⟩, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2⟩)
        (fun j => let hj := hhi j; ⟨(mem_zerosFinset_filter_iff_raw _ _ _).mpr ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1⟩, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2⟩)⟩
  · refine ⟨Classical.choose hhor, (Classical.choose_spec hhor).1, ?_, ?_⟩
    · intro T M₀ B hT hM hBv hBα hlo hhi hu
      exact (Classical.choose_spec hhor).2 hT hM hBv hBα hlo hhi fun u hmem =>
        ⟨(zero_sep_iff_raw _ _ u).mpr (hu u hmem).1,
         fun r hr1 hr2 => by
           have h := (hu u hmem).2 r hr1 hr2
           rw [finsum_Ncount_eq_cast] at h
           exact h⟩
    · obtain ⟨β, c', C', C_na, X₁, hβ, hc', hC', hCna, hX₁, hX, htend⟩ := hna
      refine ⟨β, c', C', C_na, X₁, hβ, hc', hC', hCna, hX₁, fun hXge => ?_, htend⟩
      obtain ⟨E_tt, hEm, hEs, hEd, hT⟩ := hX hXge
      refine ⟨E_tt, hEm, hEs, hEd, fun hT₀ => ?_⟩
      dsimp only
      intro η_e θ boxes ancLo ancHi hη0 hηu hpw hbox' hlo hhi hMhor htwo
      refine hT hT₀ hη0 hηu hpw
        (fun B hB =>
          let hb := hbox' B hB
          ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
            hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1,
            fun u hmem => ⟨(zero_sep_iff_raw _ _ u).mpr (hb.2.2.2.2.2.2.2.2.2 u hmem).1,
              fun r hr1 hr2 => by
                have h := (hb.2.2.2.2.2.2.2.2.2 u hmem).2 r hr1 hr2
                rw [finsum_Ncount_eq_cast] at h
                exact h⟩⟩)
        (fun j => let hj := hlo j; ⟨(mem_zerosFinset_filter_iff_raw _ _ _).mpr ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1⟩, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2⟩)
        (fun j => let hj := hhi j; ⟨(mem_zerosFinset_filter_iff_raw _ _ _).mpr ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1⟩, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2⟩)
        ?_ htwo
      simp only [show -(2 : ℝ) = -(2 * (1 : ℝ)) by norm_num, finsum_M_hor_subset_eq 1 _ (alpha0 _)] at hMhor
      exact hMhor

end

end ZeroHardGapAH.Paper
