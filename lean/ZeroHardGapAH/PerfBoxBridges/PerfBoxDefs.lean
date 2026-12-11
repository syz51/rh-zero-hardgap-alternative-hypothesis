/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PureAHBase.Main
import HardGapBarrier1.ShellLowerBound.T3D_HaarFactorizationPart2
import Mathlib.Tactic

/-!
# Paper B2-2A (`this-series`) — Perforated Tiny-Box Shell Energy Definitions & Wall Continuity

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions):
Defines the genuine perforated tiny-box Cauchy–Pompeiu shell boundary energy directly atop
`B22PureAHBase.{ExcisedBox, boxContourIntegral, perfBoxSum, cpIntegrand}` at the `11C` shell
cutoffs `X₁ = c₀ T₀ / (2π)`, `X₂ = 2 X₁`:
1. `perfBoxShellEnergy`, `perfBoxShellEnergySmooth`, `perfBoxShellEnergyOmegaAvg`;
2. `vertWallAmp`, `horWallAmp`, `boxAmp`, `boxGap`, `ValidShellBox`;
3. `norm_psiSharp_le_inv_one_add`, `norm_cpPref_right_le`, `norm_cpPref_left_mul_rpow_le`;
4. `continuous_boxContourIntegral`, `continuous_perfBoxSum`, `perfBoxShellEnergySmooth_le_two_mul`.
-/

set_option autoImplicit false

open scoped BigOperators Topology ComplexConjugate
open Real Complex MeasureTheory Set Filter Finset
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1
open ZeroHardGapAH.PureAHBase
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

/-! ## 1. Genuine Perforated Tiny-Box Shell Energy & Boundary Amplitudes -/

/-- Genuine unweighted `L²([T₀, 2 T₀])` perforated tiny-box Cauchy–Pompeiu shell boundary energy,
built directly from `B22PureAHBase.perfBoxSum` at the `11C` shell cutoffs `X₁ = c₀ T₀ / (2π)`,
`X₂ = 2 X₁` matching `shellEnergyUnweighted`. -/
def perfBoxShellEnergy (θ : ℝ → ℝ) (c₀ T₀ : ℝ) (boxes : List ExcisedBox) : ℝ :=
  let X₁ := c₀ * T₀ / (2 * Real.pi)
  (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖perfBoxSum θ X₁ (2 * X₁) t boxes‖ ^ 2

/-- Fejér-smoothed perforated tiny-box shell boundary energy matching `shellEnergySmooth`. -/
def perfBoxShellEnergySmooth (θ : ℝ → ℝ) (c₀ T₀ : ℝ) (boxes : List ExcisedBox) : ℝ :=
  let X₁ := c₀ * T₀ / (2 * Real.pi)
  ∫ t in T₀..(2 * T₀),
    (1 / T₀) * fejerWindow ((t - T₀) / T₀) * ‖perfBoxSum θ X₁ (2 * X₁) t boxes‖ ^ 2

/-- Non-adaptive `ω`-averaged perforated tiny-box shell boundary energy over `ω ∈ [ω_m / 2, ω_m]`. -/
def perfBoxShellEnergyOmegaAvg (θ : ℝ → ℝ) (ω_m T₀ : ℝ) (boxes : List ExcisedBox) : ℝ :=
  (2 / ω_m) * ∫ ω in (ω_m / 2)..ω_m, perfBoxShellEnergy θ (Real.exp ω) T₀ boxes

/-- Vertical-wall `L¹` inverse-zeta amplitude of an excised box `B = (α, u_lo, u_hi)`. -/
def vertWallAmp (B : ExcisedBox) : ℝ :=
  ∫ u in B.u_lo..B.u_hi, ‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹

/-- Horizontal-wall `L¹` inverse-zeta amplitude of an excised box `B = (α, u_lo, u_hi)`. -/
def horWallAmp (B : ExcisedBox) : ℝ :=
  (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹) +
  (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹)

/-- Total boundary inverse-zeta amplitude of an excised box `B`. -/
def boxAmp (B : ExcisedBox) : ℝ :=
  vertWallAmp B + horWallAmp B

/-- Exact vertical separation between two excised boxes `B₁` and `B₂`. -/
def boxGap (B₁ B₂ : ExcisedBox) : ℝ :=
  max 0 (max (B₁.u_lo - B₂.u_hi) (B₂.u_lo - B₁.u_hi))

/-- Shell-admissible excised box inside `[T₀ / 2, 5 T₀ / 2]` with sub-unit height `≤ 1`. -/
def ValidShellBox (T₀ : ℝ) (B : ExcisedBox) : Prop :=
  B.Valid ∧ T₀ / 2 ≤ B.u_lo ∧ B.u_hi ≤ 5 / 2 * T₀ ∧ B.u_hi - B.u_lo ≤ 1

lemma perfBoxShellEnergy_nonneg {θ : ℝ → ℝ} {c₀ T₀ : ℝ} (hT₀ : 0 < T₀)
    (boxes : List ExcisedBox) : 0 ≤ perfBoxShellEnergy θ c₀ T₀ boxes := by
  unfold perfBoxShellEnergy
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _)

lemma boxAmp_nonneg {B : ExcisedBox} (hB : B.Valid) :
    0 ≤ vertWallAmp B ∧ 0 ≤ horWallAmp B ∧ 0 ≤ boxAmp B := by
  have hv : 0 ≤ vertWallAmp B :=
    intervalIntegral.integral_nonneg hB.2.2.1.le fun _ _ => inv_nonneg.mpr (norm_nonneg _)
  have hh : 0 ≤ horWallAmp B :=
    add_nonneg
      (intervalIntegral.integral_nonneg hB.1.le fun _ _ => inv_nonneg.mpr (norm_nonneg _))
      (intervalIntegral.integral_nonneg hB.1.le fun _ _ => inv_nonneg.mpr (norm_nonneg _))
  exact ⟨hv, hh, add_nonneg hv hh⟩

lemma boxGap_nonneg (B₁ B₂ : ExcisedBox) : 0 ≤ boxGap B₁ B₂ := le_max_left _ _

lemma boxGap_le_abs_sub {B₁ B₂ : ExcisedBox} {u v : ℝ}
    (hu : u ∈ Set.Icc B₁.u_lo B₁.u_hi) (hv : v ∈ Set.Icc B₂.u_lo B₂.u_hi) :
    boxGap B₁ B₂ ≤ |u - v| := by
  unfold boxGap
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · exact (by linarith [hu.1, hv.2] : B₁.u_lo - B₂.u_hi ≤ u - v).trans (le_abs_self _)
  · exact (by linarith [hv.1, hu.2] : B₂.u_lo - B₁.u_hi ≤ -(u - v)).trans (neg_le_abs _)

/-- Fejér-smoothed perforated-box energy is at most `2` times the unweighted `L²` energy. -/
theorem perfBoxShellEnergySmooth_le_two_mul {θ : ℝ → ℝ} {c₀ T₀ : ℝ} (hT₀ : 0 < T₀)
    {boxes : List ExcisedBox}
    (hcont : Continuous (fun t : ℝ => perfBoxSum θ (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t boxes)) :
    perfBoxShellEnergySmooth θ c₀ T₀ boxes ≤ 2 * perfBoxShellEnergy θ c₀ T₀ boxes := by
  unfold perfBoxShellEnergySmooth perfBoxShellEnergy
  set X₁ := c₀ * T₀ / (2 * Real.pi)
  have hi_sq : IntervalIntegrable (fun t => ‖perfBoxSum θ X₁ (2 * X₁) t boxes‖ ^ 2) volume T₀ (2 * T₀) :=
    (hcont.norm.pow 2).intervalIntegrable _ _
  have hi_sm : IntervalIntegrable (fun t => (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
      ‖perfBoxSum θ X₁ (2 * X₁) t boxes‖ ^ 2) volume T₀ (2 * T₀) :=
    ((continuous_const.mul (continuous_fejerWindow.comp ((continuous_id.sub continuous_const).div_const T₀))).mul
      (hcont.norm.pow 2)).intervalIntegrable _ _
  calc ∫ t in T₀..(2 * T₀), (1 / T₀) * fejerWindow ((t - T₀) / T₀) * ‖perfBoxSum θ X₁ (2 * X₁) t boxes‖ ^ 2
      ≤ ∫ t in T₀..(2 * T₀), (2 * (1 / T₀)) * ‖perfBoxSum θ X₁ (2 * X₁) t boxes‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith) hi_sm (hi_sq.const_mul _) fun t _ => ?_
        have hfw := fejerWindow_le_two ((t - T₀) / T₀)
        have h1 : (1 / T₀) * fejerWindow ((t - T₀) / T₀) ≤ 2 * (1 / T₀) := by nlinarith [hfw, show 0 < 1 / T₀ by positivity]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = 2 * ((1 / T₀) * ∫ t in T₀..(2 * T₀), ‖perfBoxSum θ X₁ (2 * X₁) t boxes‖ ^ 2) := by
        rw [intervalIntegral.integral_const_mul]; ring

/-! ## 2. Exact `cpIntegrand` & `psiSharp` Wall Bounds and Continuity -/

/-- Complex `cpIntegrand` prefactor `(1 - F₀(Im s) χ(s)²) / ζ(s)`. -/
def cpPref (θ : ℝ → ℝ) (s : ℂ) : ℂ :=
  (1 - F0Phase θ s.im * chiFE s ^ 2) / riemannZeta s

lemma cpIntegrand_eq_cpPref_mul (θ : ℝ → ℝ) (X₁ X₂ t : ℝ) (s : ℂ) :
    cpIntegrand θ X₁ X₂ t s = cpPref θ s * psiSharp X₁ X₂ t s := rfl

private lemma continuous_psiSharp_t (X₁ X₂ : ℝ) (s : ℂ) :
    Continuous (fun t : ℝ => psiSharp X₁ X₂ t s) := by
  unfold psiSharp
  refine intervalIntegral.continuous_of_dominated_interval
    (bound := fun x => Real.exp ((s.re - 1 / 2) * x))
    (fun t => (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun x _ => by rw [Complex.norm_exp]; simp)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    (Eventually.of_forall fun x _ => by fun_prop)

/-- Uniform `1 / (1 + |u - t|)` bound on `psiSharp X₁ (2 X₁) t (1/2 + β + i u)` for ALL `u, t`. -/
theorem norm_psiSharp_le_inv_one_add {X₁ : ℝ} (hX₁ : 0 < X₁) (β u t : ℝ) :
    ‖psiSharp X₁ (2 * X₁) t (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      4 * max (X₁ ^ β) ((2 * X₁) ^ β) / (1 + |u - t|) := by
  set M : ℝ := max (X₁ ^ β) ((2 * X₁) ^ β)
  have hM_nn : 0 ≤ M := le_trans (Real.rpow_nonneg hX₁.le β) (le_max_left _ _)
  have hre : (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2 = β := by simp
  have him : (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I).im = u := by simp
  by_cases hle : |u - t| ≤ 1
  · have h1 := norm_psiSharp_le_length (X₂ := 2 * X₁) (t := t) hX₁ (by linarith) (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)
    rw [hre, show 2 * X₁ / X₁ = 2 by field_simp [hX₁.ne']] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog2_mul : Real.log 2 * (1 + |u - t|) ≤ 4 := by
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), abs_nonneg (u - t)]
    have h2 : M * Real.log 2 ≤ 4 * M / (1 + |u - t|) := by
      rw [le_div_iff₀ (by positivity)]
      calc M * Real.log 2 * (1 + |u - t|) = M * (Real.log 2 * (1 + |u - t|)) := by ring
        _ ≤ M * 4 := mul_le_mul_of_nonneg_left hlog2_mul hM_nn
        _ = 4 * M := by ring
    exact h1.trans h2
  · push Not at hle
    have hne : u ≠ t := fun heq => by subst heq; simp at hle; linarith
    have h1 := norm_psiSharp_le_div (X₂ := 2 * X₁) (t := t) hX₁ (by linarith) (s := ((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)
      (by rwa [him])
    rw [hre, him] at h1
    have hsum : (2 * X₁) ^ β + X₁ ^ β ≤ 2 * M := by
      linarith [le_max_left (X₁ ^ β) ((2 * X₁) ^ β), le_max_right (X₁ ^ β) ((2 * X₁) ^ β)]
    have h2 : ((2 * X₁) ^ β + X₁ ^ β) / |u - t| ≤ 4 * M / (1 + |u - t|) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith [hsum, hM_nn]
    exact h1.trans h2

/-- Pointwise bound on `‖cpPref θ (1/2 + β + i u)‖` for `0 ≤ β ≤ 1/4` and `12 ≤ u`. -/
lemma norm_cpPref_right_le {θ : ℝ → ℝ} {β u : ℝ} (hβ0 : 0 ≤ β) (hβ4 : β ≤ 1 / 4)
    (hu12 : 12 ≤ u) :
    ‖cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      2 * Real.exp 8 * ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
  unfold cpPref
  rw [div_eq_mul_inv, norm_mul, norm_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (norm_nonneg _))
  have hχ := (norm_chiFE_bounds (α := β) (u := u) (by linarith) (by linarith) hu12).2
  have hu2pi : (1 : ℝ) ≤ u / (2 * Real.pi) := (one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four])
  have hpow1 : (u / (2 * Real.pi)) ^ (-β) ≤ 1 := by
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu2pi hβ0)
  have hχ_le : ‖chiFE (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ Real.exp 4 :=
    hχ.trans (mul_le_of_le_one_right (Real.exp_pos 4).le hpow1)
  have htri : ‖(1 : ℂ) - F0Phase θ (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I).im *
      chiFE (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2‖ ≤ 1 + (Real.exp 4) ^ 2 := by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖F0Phase θ _ * chiFE _ ^ 2‖ := norm_sub_le _ _
      _ = 1 + ‖chiFE _‖ ^ 2 := by rw [norm_one, norm_mul, norm_F0Phase, one_mul, norm_pow]
      _ ≤ 1 + (Real.exp 4) ^ 2 := add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hχ_le 2)
  have he8 : (Real.exp 4) ^ 2 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  have h1e8 : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  linarith

/-- Pointwise reflected bound on `‖cpPref θ (1/2 - β + i u)‖ * X₁^{-β}` for `0 ≤ β ≤ 1/4`,
`12 ≤ u ≤ 3 T₀`, `2 ≤ c₀`, `X₁ = c₀ T₀ / (2π)`: the `(T₀ / (2π))^{±β}` factors cancel identically. -/
lemma norm_cpPref_left_mul_rpow_le {θ : ℝ → ℝ} {c₀ T₀ β u : ℝ}
    (hc₀ : 2 ≤ c₀) (hT₀ : 32 ≤ T₀) (hβ0 : 0 ≤ β) (hβ4 : β ≤ 1 / 4)
    (hu12 : 12 ≤ u) (hu3T : u ≤ 3 * T₀) :
    let X₁ := c₀ * T₀ / (2 * Real.pi)
    ‖cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ * X₁ ^ (-β) ≤
      4 * Real.exp 4 * ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
  intro X₁
  have hX₁ : 0 < X₁ := by dsimp only [X₁]; positivity
  have hT2pi : 0 < T₀ / (2 * Real.pi) := by positivity
  have hu2pi : 1 ≤ u / (2 * Real.pi) := (one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four])
  have hχb := norm_chiFE_bounds (α := -β) (u := u) (by linarith) (by linarith) hu12
  have hs_eq : ((1 / 2 + -β : ℝ) : ℂ) + (u : ℂ) * Complex.I = ((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
    simp [sub_eq_add_neg]
  rw [hs_eq] at hχb
  simp only [neg_neg] at hχb
  have hcp_le : ‖cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      (‖chiFE (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ +
       ‖chiFE (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) *
      ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
    unfold cpPref
    rw [sub_div]
    calc ‖(1 : ℂ) / riemannZeta _ - F0Phase θ _ * chiFE _ ^ 2 / riemannZeta _‖
        ≤ ‖(1 : ℂ) / riemannZeta _‖ + ‖F0Phase θ _ * (chiFE _ ^ 2 / riemannZeta _)‖ := by
          rw [mul_div_assoc]; exact norm_sub_le _ _
      _ = ‖(riemannZeta (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ +
          ‖chiFE (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
            riemannZeta (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
          rw [one_div, norm_mul, norm_F0Phase, one_mul]
      _ = (‖chiFE (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ +
           ‖chiFE (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) *
          ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
          rw [norm_inv_zeta_left_eq (by linarith),
              norm_chiFE_sq_div_zeta_left_eq (by linarith) (by linarith) hu12, norm_inv]; ring
  have hX₁_eq : X₁ ^ (-β) = c₀ ^ (-β) * (T₀ / (2 * Real.pi)) ^ (-β) := by
    dsimp only [X₁]
    rw [show c₀ * T₀ / (2 * Real.pi) = c₀ * (T₀ / (2 * Real.pi)) by ring,
        Real.mul_rpow (by linarith) hT2pi.le]
  have hc₀_le1 : c₀ ^ (-β) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hβ0)
  have hT2pi_le1 : (T₀ / (2 * Real.pi)) ^ (-β) ≤ 1 := by
    rw [Real.rpow_neg hT2pi.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four])) hβ0)
  have hterm1 : ‖chiFE (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ * X₁ ^ (-β) ≤ Real.exp 4 := by
    have hinv_le : ‖chiFE (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤ Real.exp 4 := by
      have h1 : Real.exp (-4) ≤ ‖chiFE (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
        le_trans (by simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hu2pi hβ0) (Real.exp_pos (-4)).le) hχb.1
      calc _ ≤ (Real.exp (-4))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
        _ = Real.exp 4 := by rw [← Real.exp_neg, neg_neg]
    have hX1_le1 : X₁ ^ (-β) ≤ 1 := by
      rw [hX₁_eq]
      exact (mul_le_mul_of_nonneg_right hc₀_le1 (by positivity)).trans (by linarith)
    exact (mul_le_mul_of_nonneg_right hinv_le (by positivity)).trans (mul_le_of_le_one_right (Real.exp_pos 4).le hX1_le1)
  have hterm2 : ‖chiFE (((1 / 2 - β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ * X₁ ^ (-β) ≤ 3 * Real.exp 4 := by
    have hu_rat : (u / (2 * Real.pi)) ^ β * (T₀ / (2 * Real.pi)) ^ (-β) ≤ 3 := by
      have hle3 : u / (2 * Real.pi) ≤ 3 * (T₀ / (2 * Real.pi)) := by
        rw [show 3 * (T₀ / (2 * Real.pi)) = (3 * T₀) / (2 * Real.pi) by ring]
        exact div_le_div_of_nonneg_right hu3T (by positivity)
      calc (u / (2 * Real.pi)) ^ β * (T₀ / (2 * Real.pi)) ^ (-β)
          ≤ (3 * (T₀ / (2 * Real.pi))) ^ β * (T₀ / (2 * Real.pi)) ^ (-β) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hle3 hβ0) (by positivity)
        _ = (3 : ℝ) ^ β * ((T₀ / (2 * Real.pi)) ^ β * (T₀ / (2 * Real.pi)) ^ (-β)) := by
            rw [Real.mul_rpow (by norm_num) hT2pi.le]; ring
        _ = (3 : ℝ) ^ β := by rw [← Real.rpow_add hT2pi, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 3 := Real.rpow_one 3
    calc ‖chiFE _‖ * X₁ ^ (-β)
        ≤ (Real.exp 4 * (u / (2 * Real.pi)) ^ β) * (1 * (T₀ / (2 * Real.pi)) ^ (-β)) := by
          rw [hX₁_eq]
          exact mul_le_mul hχb.2 (mul_le_mul_of_nonneg_right hc₀_le1 (by positivity)) (by positivity) (by positivity)
      _ = Real.exp 4 * ((u / (2 * Real.pi)) ^ β * (T₀ / (2 * Real.pi)) ^ (-β)) := by ring
      _ ≤ Real.exp 4 * 3 := mul_le_mul_of_nonneg_left hu_rat (Real.exp_pos 4).le
      _ = 3 * Real.exp 4 := by ring
  calc ‖cpPref θ _‖ * X₁ ^ (-β)
      ≤ ((‖chiFE _‖⁻¹ + ‖chiFE _‖) * ‖riemannZeta _‖⁻¹) * X₁ ^ (-β) :=
        mul_le_mul_of_nonneg_right hcp_le (by positivity)
    _ = (‖chiFE _‖⁻¹ * X₁ ^ (-β) + ‖chiFE _‖ * X₁ ^ (-β)) * ‖riemannZeta _‖⁻¹ := by ring
    _ ≤ (Real.exp 4 + 3 * Real.exp 4) * ‖riemannZeta _‖⁻¹ :=
        mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) (inv_nonneg.mpr (norm_nonneg _))
    _ = 4 * Real.exp 4 * ‖riemannZeta _‖⁻¹ := by ring

lemma continuousOn_cpPref_vert (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {σ a b : ℝ}
    (hσ0 : 0 < σ) (hσne : σ ≠ 1 / 2) (ha12 : 12 ≤ a) (hθ : ContinuousOn θ (Set.Icc a b)) :
    ContinuousOn (fun u : ℝ => cpPref θ ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc a b) := by
  have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hχ : ContinuousOn (fun u : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc a b) := fun u hu =>
    ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
      (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt hline.continuousWithinAt
  have hζ : ContinuousOn (fun u : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc a b) := fun u hu =>
    ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * Complex.I)
      (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
  have hnz : ∀ u ∈ Set.Icc a b, riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun u hu =>
    riemannZeta_ne_zero_off_half hRH (by simp [hσ0]) (by simpa using hσne) (by simp; linarith [hu.1])
  exact (((continuousOn_const (c := (1 : ℂ))).sub ((continuousOn_F0Phase hθ).mul (hχ.pow 2))).div hζ hnz).congr fun u _ => by
    simp [cpPref]

lemma continuousOn_cpPref_hor (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {α u : ℝ}
    (hα8 : α < 1 / 8) (hu12 : 12 ≤ u) (hζu : riemannZeta (sline u) ≠ 0) :
    ContinuousOn (fun σ : ℝ => cpPref θ ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 2 - α) (1 / 2 + α)) := by
  have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hχ : ContinuousOn (fun σ : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 2 - α) (1 / 2 + α)) :=
    fun σ _ => ContinuousAt.comp_continuousWithinAt (g := chiFE) (f := fun y : ℝ => (y : ℂ) + (u : ℂ) * Complex.I)
      (chiFE_analyticAt (by simp; linarith)).continuousAt hline.continuousWithinAt
  have hζ : ContinuousOn (fun σ : ℝ => riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (1 / 2 - α) (1 / 2 + α)) :=
    fun σ _ => ContinuousAt.comp_continuousWithinAt (g := riemannZeta) (f := fun y : ℝ => (y : ℂ) + (u : ℂ) * Complex.I)
      (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith))).continuousAt hline.continuousWithinAt
  have hnz : ∀ σ ∈ Set.Icc (1 / 2 - α) (1 / 2 + α), riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := by
    intro σ hσ
    by_cases hhalf : σ = 1 / 2
    · subst hhalf; simpa [sline] using hζu
    · exact riemannZeta_ne_zero_off_half hRH (by simp; linarith [hσ.1, hα8]) (by simpa using hhalf) (by simp; linarith)
  exact (((continuousOn_const (c := (1 : ℂ))).sub ((continuousOn_const (c := F0Phase θ u)).mul (hχ.pow 2))).div hζ hnz).congr fun σ _ => by
    simp [cpPref]

lemma continuousOn_inv_norm_zeta_vert (hRH : RiemannHypothesis) {α a b : ℝ}
    (hα0 : 0 < α) (ha12 : 12 ≤ a) :
    ContinuousOn (fun u : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) (Set.Icc a b) := by
  have hline : Continuous (fun u : ℝ => ((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hζ : ContinuousOn (fun u : ℝ => riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc a b) :=
    fun u hu => ContinuousAt.comp_continuousWithinAt (g := riemannZeta)
      (f := fun y : ℝ => ((1 / 2 + α : ℝ) : ℂ) + (y : ℂ) * Complex.I)
      (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
  exact hζ.norm.inv₀ fun u hu => norm_ne_zero_iff.mpr
    (riemannZeta_ne_zero_off_half hRH (by simp; linarith) (by simp; linarith) (by simp; linarith [hu.1]))

lemma continuousOn_inv_norm_zeta_hor (hRH : RiemannHypothesis) {α u : ℝ}
    (hu12 : 12 ≤ u) (hζu : riemannZeta (sline u) ≠ 0) :
    ContinuousOn (fun β : ℝ => ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) (Set.Icc 0 α) := by
  have hline : Continuous (fun β : ℝ => ((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add continuous_const
  have hζ : ContinuousOn (fun β : ℝ => riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc 0 α) :=
    fun β _ => ContinuousAt.comp_continuousWithinAt (g := riemannZeta)
      (f := fun y : ℝ => ((1 / 2 + y : ℝ) : ℂ) + (u : ℂ) * Complex.I)
      (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith))).continuousAt hline.continuousWithinAt
  refine hζ.norm.inv₀ fun β hβ => norm_ne_zero_iff.mpr ?_
  by_cases h0 : β = 0
  · subst h0; simpa [sline] using hζu
  · exact riemannZeta_ne_zero_off_half hRH (by simp; linarith [hβ.1]) (by simp; exact h0) (by simp; linarith)

/-- Continuity of `t ↦ boxContourIntegral θ X₁ X₂ t B` for any valid box `B` with `12 ≤ B.u_lo`
and continuous `θ` on `[B.u_lo, B.u_hi]`. -/
theorem continuous_boxContourIntegral (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {X₁ X₂ : ℝ}
    (hX₁ : 0 < X₁) (hX₁₂ : X₁ ≤ X₂) {B : ExcisedBox} (hB : B.Valid) (h12 : 12 ≤ B.u_lo)
    (hθ : ContinuousOn θ (Set.Icc B.u_lo B.u_hi)) :
    Continuous (fun t : ℝ => boxContourIntegral θ X₁ X₂ t B) := by
  have hMψ : ∀ σ_lo σ_hi : ℝ, σ_lo ≤ σ_hi → ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ σ ∈ Set.Icc σ_lo σ_hi, ∀ t u : ℝ,
      ‖psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ Mψ := by
    intro σ_lo σ_hi _
    set M := max (X₁ ^ (σ_lo - 1 / 2)) (max (X₁ ^ (σ_hi - 1 / 2))
      (max (X₂ ^ (σ_lo - 1 / 2)) (X₂ ^ (σ_hi - 1 / 2)))) * Real.log (X₂ / X₁)
    have hX₂ : 0 < X₂ := lt_of_lt_of_le hX₁ hX₁₂
    have hlog_nn : 0 ≤ Real.log (X₂ / X₁) := Real.log_nonneg ((one_le_div hX₁).mpr hX₁₂)
    refine ⟨M, mul_nonneg (le_trans (Real.rpow_nonneg hX₁.le _) (le_max_left _ _)) hlog_nn, fun σ hσ t u => ?_⟩
    have h1 := norm_psiSharp_le_length (t := t) hX₁ hX₁₂ ((σ : ℂ) + (u : ℂ) * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h1
    have hmono : ∀ X : ℝ, 0 < X → X ^ (σ - 1 / 2) ≤ max (X ^ (σ_lo - 1 / 2)) (X ^ (σ_hi - 1 / 2)) := fun X hX => by
      by_cases h1X : 1 ≤ X
      · exact (Real.rpow_le_rpow_of_exponent_le h1X (by linarith [hσ.2])).trans (le_max_right _ _)
      · push Not at h1X
        exact (Real.rpow_le_rpow_of_exponent_ge hX h1X.le (by linarith [hσ.1])).trans (le_max_left _ _)
    refine h1.trans (mul_le_mul_of_nonneg_right (max_le ?_ ?_) hlog_nn)
    · exact (hmono X₁ hX₁).trans (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hmono X₂ hX₂).trans (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hvert : ∀ σ : ℝ, 0 < σ → σ ≠ 1 / 2 →
      Continuous (fun t : ℝ => ∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
    intro σ hσ0 hσne
    have hcp := continuousOn_cpPref_vert hRH hσ0 hσne h12 hθ
    obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hcp
    have hMc_nn : 0 ≤ Mc := le_trans (norm_nonneg _) (hMc B.u_lo ⟨le_rfl, hB.2.2.1.le⟩)
    obtain ⟨Mψ, _, hMψ⟩ := hMψ σ σ le_rfl
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => Mc * Mψ)
      (fun t => ((hcp.mul ((differentiable_psiSharp X₁ X₂ t).continuous.continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn (Set.mapsTo_univ _ _))).mono
        (by rw [Set.uIoc_of_le hB.2.2.1.le]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
      (fun t => Eventually.of_forall fun u hu => by
        rw [Set.uIoc_of_le hB.2.2.1.le] at hu
        rw [cpIntegrand_eq_cpPref_mul, norm_mul]
        exact mul_le_mul (hMc u (Set.Ioc_subset_Icc_self hu)) (hMψ σ ⟨le_rfl, le_rfl⟩ t u) (norm_nonneg _) hMc_nn)
      intervalIntegrable_const
      (Eventually.of_forall fun u _ => continuous_const.mul (continuous_psiSharp_t X₁ X₂ _))
  have hhor : ∀ u : ℝ, 12 ≤ u → riemannZeta (sline u) ≠ 0 →
      Continuous (fun t : ℝ => ∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
    intro u hu12 hζu
    have hcp := continuousOn_cpPref_hor hRH hB.2.1 hu12 hζu (θ := θ)
    obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hcp
    have hMc_nn : 0 ≤ Mc := le_trans (norm_nonneg _) (hMc (1 / 2) ⟨by linarith [hB.1], by linarith [hB.1]⟩)
    obtain ⟨Mψ, _, hMψ⟩ := hMψ (1 / 2 - B.α) (1 / 2 + B.α) (by linarith [hB.1])
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => Mc * Mψ)
      (fun t => ((hcp.mul ((differentiable_psiSharp X₁ X₂ t).continuous.continuousOn.comp
        (Complex.continuous_ofReal.add continuous_const).continuousOn (Set.mapsTo_univ _ _))).mono
        (by rw [Set.uIoc_of_le (by linarith [hB.1])]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
      (fun t => Eventually.of_forall fun σ hσ => by
        rw [Set.uIoc_of_le (by linarith [hB.1])] at hσ
        rw [cpIntegrand_eq_cpPref_mul, norm_mul]
        exact mul_le_mul (hMc σ (Set.Ioc_subset_Icc_self hσ)) (hMψ σ (Set.Ioc_subset_Icc_self hσ) t u) (norm_nonneg _) hMc_nn)
      intervalIntegrable_const
      (Eventually.of_forall fun σ _ => continuous_const.mul (continuous_psiSharp_t X₁ X₂ _))
  unfold boxContourIntegral
  exact continuous_const.mul
    ((((hvert (1 / 2 + B.α) (by linarith [hB.1]) (by linarith [hB.1])).sub
       (hvert (1 / 2 - B.α) (by linarith [hB.2.1]) (by linarith [hB.1]))).add
      (continuous_const.mul (hhor B.u_hi (h12.trans hB.2.2.1.le) hB.2.2.2.2))).sub
      (continuous_const.mul (hhor B.u_lo h12 hB.2.2.2.1)))

/-- Continuity of `t ↦ perfBoxSum θ X₁ X₂ t boxes`. -/
theorem continuous_perfBoxSum (hRH : RiemannHypothesis) {θ : ℝ → ℝ} {X₁ X₂ : ℝ}
    (hX₁ : 0 < X₁) (hX₁₂ : X₁ ≤ X₂) {boxes : List ExcisedBox}
    (hvalid : ∀ B ∈ boxes, B.Valid ∧ 12 ≤ B.u_lo ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi)) :
    Continuous (fun t : ℝ => perfBoxSum θ X₁ X₂ t boxes) := by
  induction boxes with
  | nil => simp [perfBoxSum, continuous_const]
  | cons B rest ih =>
    simp only [perfBoxSum, List.map_cons, List.sum_cons]
    have hB := hvalid B (by simp)
    exact (continuous_boxContourIntegral hRH hX₁ hX₁₂ hB.1 hB.2.1 hB.2.2).add
      (ih fun B' hB' => hvalid B' (List.mem_cons_of_mem _ hB'))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: empty perforated box list yields exact zero energy and `norm_psiSharp_le_inv_one_add`
instantiates cleanly at `X₁ = 10, β = 1/16, u = 20, t = 20`. -/
example :
    perfBoxShellEnergy (fun _ => 0) 2 32 [] = 0 ∧
    perfBoxShellEnergySmooth (fun _ => 0) 2 32 [] ≤ 2 * perfBoxShellEnergy (fun _ => 0) 2 32 [] ∧
    ‖psiSharp 10 (2 * 10) 20 (((1 / 2 + (1 / 16 : ℝ) : ℝ) : ℂ) + (20 : ℂ) * Complex.I)‖ ≤
      4 * max ((10 : ℝ) ^ (1 / 16 : ℝ)) ((2 * 10 : ℝ) ^ (1 / 16 : ℝ)) / (1 + |(20 : ℝ) - 20|) :=
  ⟨by simp [perfBoxShellEnergy, perfBoxSum],
   perfBoxShellEnergySmooth_le_two_mul (by norm_num) (by simp [perfBoxSum]; exact continuous_const),
   norm_psiSharp_le_inv_one_add (by norm_num) (1 / 16) 20 20⟩

end ZeroHardGapAH.PerfBoxBridges
