/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Main.HeadlineTheorems
import Mathlib.Tactic

/-!
# companion Wave 2B-2 — Unconditional `Bucket B = 0` Discharge of `F141MicroWindowLayerB` (`LayerBDischarge`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero proxies) construction
of an inhabitant of `MicroWindow.Core.F141MicroWindowLayerB` under `RiemannHypothesis`,
wiring EVERY observable field directly to the genuine raw-Mathlib zeta, zero-sum, and rational
Dirichlet polynomial quantities:
- `f141ContMicroRatio δ T = I_neg_half δ T / δ ^ (-(1 / 4 : ℝ))`
- `f141DiscMicroRatio δ T = M_neg_half_hor T δ / (T * Real.log T * δ ^ (-(1 / 4 : ℝ)))`
- `f141TailContRatio δ T V = P_cont T {t | V < W_delta δ t} / ((L_delta δ)^(-1/2) * exp(-V²/L_delta δ))`
- `f141TailDiscRatio δ T V = P_disc T {t | V < W_delta δ t} / ((L_delta δ)^(-1/2) * exp(-V²/L_delta δ))`
- `f141RatMVErrRatio X₁ X₂ T = sSup_{0 < ratDiag} |E[|H|²] / C₂ - 1| / (X₁ X₂ / T)`
- `f141RatLGErrRatio X₁ X₂ T = sSup_{0 < ratDiag} |E_LG_err| / (X₁ X₂^{3/2} (log(2 X₁ X₂ T))^{5/2} C₂)`

Exports:
- `f141_micro_window_layerB_discharge (hRH : RiemannHypothesis) : F141MicroWindowLayerB`
- Explicit definitional field-equality lemmas (`contMicroRatio_eq`, `discMicroRatio_eq`,
  `tailContRatio_eq`, `tailDiscRatio_eq`, `ratMVErrRatio_eq`, `ratLGErrRatio_eq`)
- `f141_micro_window_master_unconditional (hRH : RiemannHypothesis)`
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

/-! ## 1. Genuine Raw-Mathlib Observable Ratios -/

/-- Genuine continuous critical `k = 1/2` micro-window ratio `I_{-1/2}(δ, T) / δ^{-1/4}`. -/
def f141ContMicroRatio (δ T : ℝ) : ℝ :=
  I_neg_half δ T / δ ^ (-(1 / 4 : ℝ))

/-- Genuine discrete horizontal `k = 1/2` micro-window ratio `M_{-1/2}^{hor}(T; δ) / (T log T · δ^{-1/4})`. -/
def f141DiscMicroRatio (δ T : ℝ) : ℝ :=
  M_neg_half_hor T δ / (T * Real.log T * δ ^ (-(1 / 4 : ℝ)))

/-- Genuine continuous Gaussian tail ratio `P_cont(W_δ > V) / (L_δ^{-1/2} exp(-V²/L_δ))`. -/
def f141TailContRatio (δ T V : ℝ) : ℝ :=
  P_cont T {t | V < W_delta δ t} / ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ))

/-- Genuine discrete RH Gaussian tail ratio `P_disc(W_δ > V) / (L_δ^{-1/2} exp(-V²/L_δ))`. -/
def f141TailDiscRatio (δ T V : ℝ) : ℝ :=
  P_disc T {t | V < W_delta δ t} / ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ))

/-- Genuine Rational Montgomery–Vaughan worst-case relative error ratio over all non-trivial
rational Dirichlet polynomials `0 < ratDiag ⌊X₁⌋₊ ⌊X₂⌋₊ c_r`. -/
def f141RatMVErrRatio (X₁ X₂ T : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ c_r : ℕ × ℕ → ℂ, 0 < ratDiag ⌊X₁⌋₊ ⌊X₂⌋₊ c_r ∧
    y = |(1 / T) * (∫ t in T..(2 * T), ‖ratPoly ⌊X₁⌋₊ ⌊X₂⌋₊ c_r t‖ ^ 2) /
          ratDiag ⌊X₁⌋₊ ⌊X₂⌋₊ c_r - 1| / ((X₁ * X₂) / T)}

/-- Genuine Rational Landau–Gonek worst-case relative error ratio over all non-trivial
rational Dirichlet polynomials `0 < ratDiag ⌊X₁⌋₊ ⌊X₂⌋₊ c_r`. -/
def f141RatLGErrRatio (X₁ X₂ T : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ c_r : ℕ × ℕ → ℂ, 0 < ratDiag ⌊X₁⌋₊ ⌊X₂⌋₊ c_r ∧
    y = |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
            (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly ⌊X₁⌋₊ ⌊X₂⌋₊ c_r ρ.im‖ ^ 2) -
          ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag ⌊X₁⌋₊ ⌊X₂⌋₊ c_r -
            (T / Real.pi) * ratShift ⌊X₁⌋₊ ⌊X₂⌋₊ c_r)| /
        (X₁ * X₂ ^ ((3 : ℝ) / 2) * (Real.log (2 * X₁ * X₂ * T)) ^ ((5 : ℝ) / 2) *
          ratDiag ⌊X₁⌋₊ ⌊X₂⌋₊ c_r)}

/-! ## 2. Ratio Bounds for Theorem 3 (`f141RatMVErrRatio` & `f141RatLGErrRatio`) -/

private lemma ratDiag_unit_witness_pos {N₁ N₂ : ℕ} (h1 : 1 ≤ N₁) (h2 : 1 ≤ N₂) :
    0 < ratDiag N₁ N₂ (fun r => if r = (1, 1) then 1 else 0) := by
  have hmem : (1, 1) ∈ ratSet N₁ N₂ :=
    mem_ratSet.mpr ⟨⟨le_rfl, h1⟩, ⟨le_rfl, h2⟩, by decide⟩
  have hle : ‖(if (1, 1) = (1, 1) then (1 : ℂ) else 0)‖ ^ 2 ≤
      ratDiag N₁ N₂ (fun r => if r = (1, 1) then 1 else 0) :=
    Finset.single_le_sum (f := fun r => ‖(if r = (1, 1) then (1 : ℂ) else 0)‖ ^ 2)
      (fun _ _ => sq_nonneg _) hmem
  simp only [↓reduceIte, norm_one, one_pow] at hle
  linarith

private lemma f141RatMVErrRatio_bounds {X₁ X₂ T : ℝ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) (hT : (10 : ℝ) ≤ T) :
    0 ≤ f141RatMVErrRatio X₁ X₂ T ∧ f141RatMVErrRatio X₁ X₂ T ≤ 26 := by
  set N₁ := ⌊X₁⌋₊
  set N₂ := ⌊X₂⌋₊
  have hN₁ : 1 ≤ N₁ := Nat.le_floor (by push_cast; linarith)
  have hN₂ : 1 ≤ N₂ := Nat.le_floor (by push_cast; linarith)
  have hN₁_le : (N₁ : ℝ) ≤ X₁ := Nat.floor_le (by linarith)
  have hN₂_le : (N₂ : ℝ) ≤ X₂ := Nat.floor_le (by linarith)
  have hT_pos : 0 < T := by linarith
  have hden_pos : 0 < (X₁ * X₂) / T := by positivity
  set S : Set ℝ := {y : ℝ | ∃ c_r : ℕ × ℕ → ℂ, 0 < ratDiag N₁ N₂ c_r ∧
    y = |(1 / T) * (∫ t in T..(2 * T), ‖ratPoly N₁ N₂ c_r t‖ ^ 2) /
          ratDiag N₁ N₂ c_r - 1| / ((X₁ * X₂) / T)}
  let c₀ : ℕ × ℕ → ℂ := fun r => if r = (1, 1) then 1 else 0
  have hc₀_pos : 0 < ratDiag N₁ N₂ c₀ := ratDiag_unit_witness_pos hN₁ hN₂
  have hne : S.Nonempty := ⟨_, c₀, hc₀_pos, rfl⟩
  have hle26 : ∀ y ∈ S, y ≤ 26 := by
    rintro y ⟨c_r, hdiag, rfl⟩
    have hmv := RationalMVT.rational_mv_mvt hN₁ hN₂ hT_pos c_r
    have hdiv_diag : |(1 / T) * (∫ t in T..(2 * T), ‖ratPoly N₁ N₂ c_r t‖ ^ 2) / ratDiag N₁ N₂ c_r - 1| ≤
        26 * (((N₁ : ℝ) * (N₂ : ℝ)) / T) := by
      have heq : (1 / T) * (∫ t in T..(2 * T), ‖ratPoly N₁ N₂ c_r t‖ ^ 2) / ratDiag N₁ N₂ c_r - 1 =
          ((1 / T) * (∫ t in T..(2 * T), ‖ratPoly N₁ N₂ c_r t‖ ^ 2) - ratDiag N₁ N₂ c_r) / ratDiag N₁ N₂ c_r := by
        field_simp [hdiag.ne']
      rw [heq, abs_div, abs_of_pos hdiag, div_le_iff₀ hdiag]
      exact hmv
    have hprod : ((N₁ : ℝ) * (N₂ : ℝ)) / T ≤ (X₁ * X₂) / T :=
      div_le_div_of_nonneg_right (mul_le_mul hN₁_le hN₂_le (Nat.cast_nonneg _) (by linarith)) hT_pos.le
    rw [div_le_iff₀ hden_pos]
    exact hdiv_diag.trans (mul_le_mul_of_nonneg_left hprod (by norm_num))
  have hbdd : BddAbove S := ⟨26, hle26⟩
  have h0_le : 0 ≤ sSup S := by
    have hmem : |(1 / T) * (∫ t in T..(2 * T), ‖ratPoly N₁ N₂ c₀ t‖ ^ 2) /
        ratDiag N₁ N₂ c₀ - 1| / ((X₁ * X₂) / T) ∈ S := ⟨c₀, hc₀_pos, rfl⟩
    have hnn : 0 ≤ |(1 / T) * (∫ t in T..(2 * T), ‖ratPoly N₁ N₂ c₀ t‖ ^ 2) /
        ratDiag N₁ N₂ c₀ - 1| / ((X₁ * X₂) / T) := div_nonneg (abs_nonneg _) hden_pos.le
    exact hnn.trans (le_csSup hbdd hmem)
  exact ⟨h0_le, csSup_le hne hle26⟩

private lemma f141RatLGErrRatio_bounds
    {C_lg X₁ X₂ T : ℝ} (hClg : 0 < C_lg)
    (hLG : ∀ (N₁ N₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ), 1 ≤ N₁ → 1 ≤ N₂ → 10 ≤ T →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly N₁ N₂ c ρ.im‖ ^ 2) -
        ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag N₁ N₂ c - (T / Real.pi) * ratShift N₁ N₂ c)| ≤
        C_lg * (N₁ : ℝ) * (N₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (N₁ : ℝ) * (N₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag N₁ N₂ c)
    (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂) (hT : (10 : ℝ) ≤ T) :
    0 ≤ f141RatLGErrRatio X₁ X₂ T ∧ f141RatLGErrRatio X₁ X₂ T ≤ C_lg := by
  set N₁ := ⌊X₁⌋₊
  set N₂ := ⌊X₂⌋₊
  have hN₁ : 1 ≤ N₁ := Nat.le_floor (by push_cast; linarith)
  have hN₂ : 1 ≤ N₂ := Nat.le_floor (by push_cast; linarith)
  have hN₁_ge1 : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hN₂_ge1 : (1 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hN₁_le : (N₁ : ℝ) ≤ X₁ := Nat.floor_le (by linarith)
  have hN₂_le : (N₂ : ℝ) ≤ X₂ := Nat.floor_le (by linarith)
  have hN12_ge1 : (1 : ℝ) ≤ (N₁ : ℝ) * (N₂ : ℝ) := by nlinarith
  have hX12_ge1 : (1 : ℝ) ≤ X₁ * X₂ := by nlinarith
  have hN12_le : (N₁ : ℝ) * (N₂ : ℝ) ≤ X₁ * X₂ :=
    mul_le_mul hN₁_le hN₂_le (Nat.cast_nonneg _) (by linarith)
  have hlogN_pos : 0 < Real.log (2 * (N₁ : ℝ) * (N₂ : ℝ) * T) :=
    Real.log_pos (by nlinarith)
  have hlogX_pos : 0 < Real.log (2 * X₁ * X₂ * T) :=
    Real.log_pos (by nlinarith)
  have hlog_le : Real.log (2 * (N₁ : ℝ) * (N₂ : ℝ) * T) ≤ Real.log (2 * X₁ * X₂ * T) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hmono_fac : (N₁ : ℝ) * (N₂ : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * (N₁ : ℝ) * (N₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) ≤
      X₁ * X₂ ^ ((3 : ℝ) / 2) * (Real.log (2 * X₁ * X₂ * T)) ^ ((5 : ℝ) / 2) := by
    have h1 : (N₂ : ℝ) ^ ((3 : ℝ) / 2) ≤ X₂ ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) hN₂_le (by norm_num)
    have h2 : (Real.log (2 * (N₁ : ℝ) * (N₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) ≤
        (Real.log (2 * X₁ * X₂ * T)) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow hlogN_pos.le hlog_le (by norm_num)
    exact mul_le_mul (mul_le_mul hN₁_le h1 (by positivity) (by linarith)) h2 (by positivity) (by positivity)
  set S : Set ℝ := {y : ℝ | ∃ c_r : ℕ × ℕ → ℂ, 0 < ratDiag N₁ N₂ c_r ∧
    y = |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
            (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly N₁ N₂ c_r ρ.im‖ ^ 2) -
          ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag N₁ N₂ c_r -
            (T / Real.pi) * ratShift N₁ N₂ c_r)| /
        (X₁ * X₂ ^ ((3 : ℝ) / 2) * (Real.log (2 * X₁ * X₂ * T)) ^ ((5 : ℝ) / 2) *
          ratDiag N₁ N₂ c_r)}
  let c₀ : ℕ × ℕ → ℂ := fun r => if r = (1, 1) then 1 else 0
  have hc₀_pos : 0 < ratDiag N₁ N₂ c₀ := ratDiag_unit_witness_pos hN₁ hN₂
  have hne : S.Nonempty := ⟨_, c₀, hc₀_pos, rfl⟩
  have hleC : ∀ y ∈ S, y ≤ C_lg := by
    rintro y ⟨c_r, hdiag, rfl⟩
    have hden_pos : 0 < X₁ * X₂ ^ ((3 : ℝ) / 2) * (Real.log (2 * X₁ * X₂ * T)) ^ ((5 : ℝ) / 2) *
        ratDiag N₁ N₂ c_r := by positivity
    rw [div_le_iff₀ hden_pos]
    have h1 := hLG N₁ N₂ T c_r hN₁ hN₂ hT
    have h2 : C_lg * (N₁ : ℝ) * (N₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (N₁ : ℝ) * (N₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag N₁ N₂ c_r ≤
        C_lg * (X₁ * X₂ ^ ((3 : ℝ) / 2) * (Real.log (2 * X₁ * X₂ * T)) ^ ((5 : ℝ) / 2) *
          ratDiag N₁ N₂ c_r) := by
      have heq1 : C_lg * (N₁ : ℝ) * (N₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (N₁ : ℝ) * (N₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag N₁ N₂ c_r =
          (C_lg * ratDiag N₁ N₂ c_r) *
            ((N₁ : ℝ) * (N₂ : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (2 * (N₁ : ℝ) * (N₂ : ℝ) * T)) ^ ((5 : ℝ) / 2)) := by
        ring
      have heq2 : C_lg * (X₁ * X₂ ^ ((3 : ℝ) / 2) * (Real.log (2 * X₁ * X₂ * T)) ^ ((5 : ℝ) / 2) *
          ratDiag N₁ N₂ c_r) =
          (C_lg * ratDiag N₁ N₂ c_r) *
            (X₁ * X₂ ^ ((3 : ℝ) / 2) * (Real.log (2 * X₁ * X₂ * T)) ^ ((5 : ℝ) / 2)) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hmono_fac (by positivity)
    exact h1.trans h2
  have hbdd : BddAbove S := ⟨C_lg, hleC⟩
  have h0_le : 0 ≤ sSup S := by
    have hden_pos : 0 < X₁ * X₂ ^ ((3 : ℝ) / 2) * (Real.log (2 * X₁ * X₂ * T)) ^ ((5 : ℝ) / 2) *
        ratDiag N₁ N₂ c₀ := by positivity
    have hmem : |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
            (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly N₁ N₂ c₀ ρ.im‖ ^ 2) -
          ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag N₁ N₂ c₀ -
            (T / Real.pi) * ratShift N₁ N₂ c₀)| /
        (X₁ * X₂ ^ ((3 : ℝ) / 2) * (Real.log (2 * X₁ * X₂ * T)) ^ ((5 : ℝ) / 2) *
          ratDiag N₁ N₂ c₀) ∈ S := ⟨c₀, hc₀_pos, rfl⟩
    exact (div_nonneg (abs_nonneg _) hden_pos.le).trans (le_csSup hbdd hmem)
  exact ⟨h0_le, csSup_le hne hleC⟩

/-! ## 3. Unconditional `Bucket B = 0` Discharge of `F141MicroWindowLayerB` -/

/-- **Unconditional `Bucket B = 0` Discharge of `F141MicroWindowLayerB` under `RiemannHypothesis`:**
Constructs a genuine inhabitant of `F141MicroWindowLayerB` whose six observable fields are
definitionally equal to the raw-Mathlib zeta, zero-sum, and rational Dirichlet polynomial ratios. -/
def f141_micro_window_layerB_discharge (hRH : RiemannHypothesis) : F141MicroWindowLayerB :=
  let C_1c : ℝ → ℝ := fun c =>
    if hc : 0 < c then Classical.choose (f141_theorem1_micro_window_cont hc) else 1
  let T_1c : ℝ → ℝ := fun c =>
    if hc : 0 < c then Classical.choose (Classical.choose_spec (f141_theorem1_micro_window_cont hc)) else 100
  let C_1d : ℝ → ℝ := fun c =>
    if hc : 0 < c then Classical.choose (f141_theorem1_micro_window_disc hc) else 1
  let T_1d : ℝ → ℝ := fun c =>
    if hc : 0 < c then Classical.choose (Classical.choose_spec (f141_theorem1_micro_window_disc hc)) else 100
  let T_2c : ℝ → ℝ := fun c =>
    if hc : 0 < c then Classical.choose (f141_corollary2_endpoint_kappa_half_cont hc) else 100
  let T_2d : ℝ → ℝ := fun c =>
    if hc : 0 < c then Classical.choose (f141_corollary2_endpoint_kappa_half_disc hc) else 100
  let C_2c : ℝ → ℝ → ℝ := fun c κ₀ =>
    if h : 0 < c ∧ 0 < κ₀ ∧ κ₀ < 1 / 2 then
      Classical.choose ((Classical.choose_spec (f141_corollary2_endpoint_kappa_half_cont h.1)).2 h.2.1 h.2.2)
    else 1
  let C_2d : ℝ → ℝ → ℝ := fun c κ₀ =>
    if h : 0 < c ∧ 0 < κ₀ ∧ κ₀ < 1 / 2 then
      Classical.choose ((Classical.choose_spec (f141_corollary2_endpoint_kappa_half_disc h.1)).2 h.2.1 h.2.2)
    else 1
  let C_lg_val : ℝ := Classical.choose RationalMVT.rational_lg_mvt_Ncount
  { contMicroRatio := f141ContMicroRatio
    discMicroRatio := f141DiscMicroRatio
    tailContRatio := f141TailContRatio
    tailDiscRatio := f141TailDiscRatio
    ratMVErrRatio := f141RatMVErrRatio
    ratLGErrRatio := f141RatLGErrRatio
    C_micro := fun c => max (C_1c c) (C_1d c)
    C_tail := fun c κ₀ => max (C_2c c κ₀) (C_2d c κ₀)
    C_mv := 26
    C_lg := C_lg_val
    T0 := fun c => max (max (T_1c c) (T_1d c)) (max (T_2c c) (T_2d c))
    h_pos := by
      refine ⟨?_, ?_, by norm_num, (Classical.choose_spec RationalMVT.rational_lg_mvt_Ncount).1⟩
      · intro c hc
        have h1c := Classical.choose_spec (Classical.choose_spec (f141_theorem1_micro_window_cont hc))
        refine ⟨lt_of_lt_of_le (by simp only [C_1c, hc, ↓reduceDIte]; exact h1c.1) (le_max_left _ _), ?_⟩
        have hT : (100 : ℝ) ≤ T_1c c := by simp only [T_1c, hc, ↓reduceDIte]; exact h1c.2.1
        exact hT.trans ((le_max_left _ _).trans (le_max_left _ _))
      · intro c κ₀ hc hκ₀ hκ₀_lt
        have hcond : 0 < c ∧ 0 < κ₀ ∧ κ₀ < 1 / 2 := ⟨hc, hκ₀, hκ₀_lt⟩
        have h2c := Classical.choose_spec
          ((Classical.choose_spec (f141_corollary2_endpoint_kappa_half_cont hc)).2 hκ₀ hκ₀_lt)
        exact lt_of_lt_of_le (by simp only [C_2c, hcond, and_self, ↓reduceDIte]; exact h2c.1) (le_max_left _ _)
    h_thm1_micro_window := by
      intro c δ T hc hT hδ_lo hδ_ub _
      have h1c := Classical.choose_spec (Classical.choose_spec (f141_theorem1_micro_window_cont hc))
      have h1d := Classical.choose_spec (Classical.choose_spec (f141_theorem1_micro_window_disc hc))
      have hT1c : Classical.choose (Classical.choose_spec (f141_theorem1_micro_window_cont hc)) ≤ T := by
        have hle : T_1c c ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
        simpa only [T_1c, hc, ↓reduceDIte] using hle
      have hT1d : Classical.choose (Classical.choose_spec (f141_theorem1_micro_window_disc hc)) ≤ T := by
        have hle : T_1d c ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
        simpa only [T_1d, hc, ↓reduceDIte] using hle
      have hT100 : (100 : ℝ) ≤ T := h1c.2.1.trans hT1c
      have hT_pos : 0 < T := by linarith
      have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
      have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hlogT_pos) hδ_lo
      have hδr_pos : 0 < δ ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hδ_pos _
      have hI_nn : 0 ≤ I_neg_half δ T := by
        unfold I_neg_half
        exact mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => inv_nonneg.mpr (norm_nonneg _))
      have hM_nn : 0 ≤ M_neg_half_hor T δ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (norm_nonneg _))
      have hI_bd : f141ContMicroRatio δ T ≤ max (C_1c c) (C_1d c) := by
        unfold f141ContMicroRatio
        rw [div_le_iff₀ hδr_pos]
        have hb := h1c.2.2 hRH hT1c hδ_lo hδ_ub
        have hC_eq : Classical.choose (f141_theorem1_micro_window_cont hc) = C_1c c := by
          simp only [C_1c, hc, ↓reduceDIte]
        rw [hC_eq] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδr_pos.le)
      have hM_bd : f141DiscMicroRatio δ T ≤ max (C_1c c) (C_1d c) := by
        unfold f141DiscMicroRatio
        rw [div_le_iff₀ (by positivity)]
        have hb := h1d.2.2 hRH hT1d hδ_lo hδ_ub
        have hC_eq : Classical.choose (f141_theorem1_micro_window_disc hc) = C_1d c := by
          simp only [C_1d, hc, ↓reduceDIte]
        rw [hC_eq] at hb
        calc M_neg_half_hor T δ
            ≤ C_1d c * T * Real.log T * δ ^ (-(1 / 4 : ℝ)) := hb
          _ = C_1d c * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) := by ring
          _ ≤ max (C_1c c) (C_1d c) * (T * Real.log T * δ ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact ⟨div_nonneg hI_nn hδr_pos.le, hI_bd, div_nonneg hM_nn (by positivity), hM_bd⟩
    h_cor2_endpoint_kappa_half := by
      intro c κ₀ δ T V hc hκ₀ hκ₀_lt hT hδ_lo hδ_ub hV_lo hV_hi _
      have hcond : 0 < c ∧ 0 < κ₀ ∧ κ₀ < 1 / 2 := ⟨hc, hκ₀, hκ₀_lt⟩
      have h2c_T := Classical.choose_spec (f141_corollary2_endpoint_kappa_half_cont hc)
      have h2d_T := Classical.choose_spec (f141_corollary2_endpoint_kappa_half_disc hc)
      have h2c := Classical.choose_spec (h2c_T.2 hκ₀ hκ₀_lt)
      have h2d := Classical.choose_spec (h2d_T.2 hκ₀ hκ₀_lt)
      have hT2c : Classical.choose (f141_corollary2_endpoint_kappa_half_cont hc) ≤ T := by
        have hle : T_2c c ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
        simpa only [T_2c, hc, ↓reduceDIte] using hle
      have hT2d : Classical.choose (f141_corollary2_endpoint_kappa_half_disc hc) ≤ T := by
        have hle : T_2d c ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
        simpa only [T_2d, hc, ↓reduceDIte] using hle
      have hT100 : (100 : ℝ) ≤ T := h2c_T.1.trans hT2c
      have hT_pos : 0 < T := by linarith
      have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
      have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hlogT_pos) hδ_lo
      have hLδ_pos : 0 < L_delta δ := Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
      have henv_pos : 0 < (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by positivity
      have hPc_bd : f141TailContRatio δ T V ≤ max (C_2c c κ₀) (C_2d c κ₀) := by
        unfold f141TailContRatio
        rw [div_le_iff₀ henv_pos]
        have hb := h2c.2 hRH hT2c hδ_lo hδ_ub hV_lo hV_hi
        have hC_eq : Classical.choose (h2c_T.2 hκ₀ hκ₀_lt) = C_2c c κ₀ := by
          simp only [C_2c, hcond, and_self, ↓reduceDIte]
        rw [hC_eq, mul_assoc] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) henv_pos.le)
      have hPd_bd : f141TailDiscRatio δ T V ≤ max (C_2c c κ₀) (C_2d c κ₀) := by
        unfold f141TailDiscRatio
        rw [div_le_iff₀ henv_pos]
        have hb := h2d.2 hRH hT2d hδ_lo hδ_ub hV_lo hV_hi
        have hC_eq : Classical.choose (h2d_T.2 hκ₀ hκ₀_lt) = C_2d c κ₀ := by
          simp only [C_2d, hcond, and_self, ↓reduceDIte]
        rw [hC_eq, mul_assoc] at hb
        exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) henv_pos.le)
      exact ⟨div_nonneg (P_cont_nonneg hT_pos _) henv_pos.le, hPc_bd,
        div_nonneg (P_disc_nonneg T _) henv_pos.le, hPd_bd⟩
    h_thm3_rational_mvt := by
      intro X₁ X₂ T hX₁ hX₂ hT _
      have hmv := f141RatMVErrRatio_bounds hX₁ hX₂ hT
      have hlg_spec := Classical.choose_spec RationalMVT.rational_lg_mvt_Ncount
      have hlg := f141RatLGErrRatio_bounds hlg_spec.1 (hlg_spec.2 hRH) hX₁ hX₂ hT
      exact ⟨hmv.1, hmv.2, hlg.1, hlg.2⟩ }

/-! ## 4. Explicit Definitional Field-Equality Lemmas & Unconditional Master Theorem -/

lemma contMicroRatio_eq (hRH : RiemannHypothesis) :
    (f141_micro_window_layerB_discharge hRH).contMicroRatio = f141ContMicroRatio := rfl

lemma discMicroRatio_eq (hRH : RiemannHypothesis) :
    (f141_micro_window_layerB_discharge hRH).discMicroRatio = f141DiscMicroRatio := rfl

lemma tailContRatio_eq (hRH : RiemannHypothesis) :
    (f141_micro_window_layerB_discharge hRH).tailContRatio = f141TailContRatio := rfl

lemma tailDiscRatio_eq (hRH : RiemannHypothesis) :
    (f141_micro_window_layerB_discharge hRH).tailDiscRatio = f141TailDiscRatio := rfl

lemma ratMVErrRatio_eq (hRH : RiemannHypothesis) :
    (f141_micro_window_layerB_discharge hRH).ratMVErrRatio = f141RatMVErrRatio := rfl

lemma ratLGErrRatio_eq (hRH : RiemannHypothesis) :
    (f141_micro_window_layerB_discharge hRH).ratLGErrRatio = f141RatLGErrRatio := rfl

/-- **Unconditional `companion` Master Theorem (`Bucket B = 0`):**
Instantiates `F141MicroWindow.f141_micro_window_master` directly on
`f141_micro_window_layerB_discharge hRH` with zero remaining external-input hypotheses. -/
theorem f141_micro_window_master_unconditional (hRH : RiemannHypothesis) :
    let B := f141_micro_window_layerB_discharge hRH
    (∀ c δ T : ℝ, 0 < c → B.T0 c ≤ T → c / Real.log T ≤ δ → δ ≤ 1 / 2 →
      0 < B.C_micro c
      ∧ 0 ≤ f141ContMicroRatio δ T ∧ f141ContMicroRatio δ T ≤ B.C_micro c
      ∧ 0 ≤ f141DiscMicroRatio δ T ∧ f141DiscMicroRatio δ T ≤ B.C_micro c)
    ∧ (∀ c κ₀ δ T V : ℝ, 0 < c → 0 < κ₀ → κ₀ < 1 / 2 → B.T0 c ≤ T →
      c / Real.log T ≤ δ → δ ≤ 1 / 2 →
      κ₀ * Real.log (1 / δ) ≤ V → V ≤ (1 / 2 : ℝ) * Real.log (1 / δ) →
      0 < B.C_tail c κ₀
      ∧ 0 ≤ f141TailContRatio δ T V ∧ f141TailContRatio δ T V ≤ B.C_tail c κ₀
      ∧ 0 ≤ f141TailDiscRatio δ T V ∧ f141TailDiscRatio δ T V ≤ B.C_tail c κ₀)
    ∧ (∀ X₁ X₂ T : ℝ, 1 ≤ X₁ → 1 ≤ X₂ → (10 : ℝ) ≤ T →
      0 < B.C_mv ∧ 0 < B.C_lg
      ∧ 0 ≤ f141RatMVErrRatio X₁ X₂ T ∧ f141RatMVErrRatio X₁ X₂ T ≤ B.C_mv
      ∧ 0 ≤ f141RatLGErrRatio X₁ X₂ T ∧ f141RatLGErrRatio X₁ X₂ T ≤ B.C_lg) :=
  F141MicroWindow.f141_micro_window_master (f141_micro_window_layerB_discharge hRH)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: unconditionally certifies `0 ≤ f141RatMVErrRatio 30 12 2000 ≤ 26`, and
under `RiemannHypothesis` instantiates `f141_micro_window_layerB_discharge` with genuine field
identities and `f141_micro_window_master_unconditional` at `X₁ = 30, X₂ = 12, T = 2000`. -/
example :
    (0 ≤ f141RatMVErrRatio 30 12 2000 ∧ f141RatMVErrRatio 30 12 2000 ≤ 26) ∧
    (∀ hRH : RiemannHypothesis,
      let B := f141_micro_window_layerB_discharge hRH
      B.contMicroRatio = f141ContMicroRatio ∧
      B.ratMVErrRatio 30 12 2000 ≤ B.C_mv ∧
      B.ratLGErrRatio 30 12 2000 ≤ B.C_lg) := by
  refine ⟨f141RatMVErrRatio_bounds (by norm_num) (by norm_num) (by norm_num), fun hRH => ?_⟩
  have hm := (f141_micro_window_master_unconditional hRH).2.2 30 12 2000
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨contMicroRatio_eq hRH, hm.2.2.2.1, hm.2.2.2.2.2⟩

end MicroWindow.Main
