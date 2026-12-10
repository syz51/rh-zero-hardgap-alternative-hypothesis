/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Localization.GridCoverHoeffding
import MicroWindow.Localization.BFHBumpDirichlet
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# companion Localization — Esseen Fejér Kernel & One-Coordinate Characteristic-Function Decay

Helper module for `TiltingBerryEsseen.lean` (`this-series`, Wave 2A-1), 100% pure Mathlib:
1. `cos_le_one_sub_sq_div_four`: `cos u ≤ 1 - u² / 4` on `|u| ≤ 1`.
2. `esseen_fejer_fourier`: Esseen's Fejér smoothing kernel `(1 - |t| / R) e^{i t x}` on `[-R, R]`
   has nonnegative real integral everywhere and `≥ (4 / π²) R` on `|R x| ≤ 1`.
3. `haar_double_diff_eq_two_var`: pairwise-difference variance identity on `AddCircle 1`.
4. `haar_charfun_decay_tilted`: for ANY continuous bounded `f : AddCircle 1 → ℝ` (`|f| ≤ b`) and
   tilt `λ ∈ ℝ`, `|E_λ[e^{i t f}]| ≤ exp(-(1/4) e^{-4 |λ| b} t² Var₀(f))` for `|t| b ≤ 1/2`.
5. `haar_fourier_re_mean_and_var`: exact mean `0` and variance `‖v‖² / 2` of `Re(v e(x))`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT

namespace MicroWindow.Localization

noncomputable section

/-! ## 1. Esseen's Fejér Fourier Smoothing Kernel & Elementary Cosine Upper Bound -/

/-- Elementary cosine upper bound on `[-1, 1]`: `Real.cos u ≤ 1 - u ^ 2 / 4`. -/
lemma cos_le_one_sub_sq_div_four {u : ℝ} (hu : |u| ≤ 1) :
    Real.cos u ≤ 1 - u ^ 2 / 4 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ 1 - x ^ 2 / 4 - Real.cos x := by
    intro x hx0 hx1
    let g : ℝ → ℝ := fun t => 1 - t ^ 2 / 4 - Real.cos t
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (Real.sin t - t / 2) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s ^ 2 / 4 - Real.cos s)
          (0 - (↑2 * t ^ (2 - 1) / 4) - (-Real.sin t)) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 4)).fun_sub (Real.hasDerivAt_cos t)
      convert h1 using 1; ring
    have hmono : MonotoneOn g (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      have ht_mem : t ∈ Set.Icc (0 : ℝ) x := interior_subset ht
      rw [(hderiv t ht_mem).deriv]
      have ht_pi2 : t ≤ Real.pi / 2 := by linarith [Real.pi_gt_d4, ht_mem.2]
      have hsin := Real.mul_le_sin ht_mem.1 ht_pi2
      have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
      have hmul := mul_le_mul_of_nonneg_right h2pi ht_mem.1
      linarith
    have hge := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    simpa [g] using hge
  have h := hnonneg |u| (abs_nonneg u) hu
  rw [sq_abs, Real.cos_abs] at h
  linarith

/-- **Esseen's Fejér Smoothing Kernel Identity & Bounds:**
For any `R > 0` and `x : ℝ`:
1. `(∫ t in (-R)..R, ((1 - |t| / R : ℝ) : ℂ) * cexp (I * t * x)).re ≥ 0`.
2. If `|R * x| ≤ 1`, then `(4 / π²) * R ≤ (∫ t in (-R)..R, ...).re`. -/
lemma esseen_fejer_fourier {R : ℝ} (hR : 0 < R) (x : ℝ) :
    let val := (∫ t in (-R)..R,
      ((1 - |t| / R : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).re
    0 ≤ val ∧ (|R * x| ≤ 1 → (4 / Real.pi ^ 2) * R ≤ val) := by
  intro val
  have hcont : Continuous (fun t : ℝ =>
      ((1 - |t| / R : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const R))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hre_eq : val = ∫ t in (-R)..R, (1 - |t| / R) * Real.cos (t * x) := by
    change Complex.reCLM (∫ t in (-R)..R,
      ((1 - |t| / R : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable (-R) R)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
    rw [show Complex.I * (t : ℂ) * (x : ℂ) = (((t * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have heven : ∫ t in (-R)..R, (1 - |t| / R) * Real.cos (t * x) =
      2 * ∫ t in (0 : ℝ)..R, (1 - t / R) * Real.cos (t * x) := by
    have hcont_r : Continuous (fun t : ℝ => (1 - |t| / R) * Real.cos (t * x)) :=
      (continuous_const.sub (continuous_abs.div_const R)).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_r.intervalIntegrable (-R) 0) (hcont_r.intervalIntegrable 0 R)]
    have hneg : ∫ t in (-R)..0, (1 - |t| / R) * Real.cos (t * x) =
        ∫ t in (0 : ℝ)..R, (1 - |t| / R) * Real.cos (t * x) := by
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
        (f := fun t : ℝ => (1 - |t| / R) * Real.cos (t * x))
      simp only [neg_zero, abs_neg, neg_mul, Real.cos_neg] at h1
      exact h1.symm
    have hpos_int : ∫ t in (0 : ℝ)..R, (1 - |t| / R) * Real.cos (t * x) =
        ∫ t in (0 : ℝ)..R, (1 - t / R) * Real.cos (t * x) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hR.le] at ht
      rw [abs_of_nonneg ht.1]
    rw [hneg, hpos_int]; ring
  rw [hre_eq, heven]
  by_cases hx0 : x = 0
  · subst hx0
    simp only [mul_zero, Real.cos_zero, mul_one]
    have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun s : ℝ => s - s ^ 2 / (2 * R)) (1 - t / R) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => s - s ^ 2 / (2 * R))
          (1 - ↑2 * t ^ (2 - 1) / (2 * R)) t :=
        (hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).div_const (2 * R))
      convert h1 using 1; field_simp [hR.ne']; ring
    have hint : ∫ t in (0 : ℝ)..R, (1 - t / R) = R / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((continuous_const.sub (continuous_id.div_const R)).intervalIntegrable 0 R)]
      field_simp [hR.ne']; ring
    rw [hint, show 2 * (R / 2) = R by ring]
    refine ⟨hR.le, fun _ => ?_⟩
    have h4pi : 4 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
      nlinarith [Real.pi_gt_d4]
    nlinarith
  · have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun s : ℝ => (1 - s / R) * Real.sin (s * x) / x - Real.cos (s * x) / (R * x ^ 2))
          ((1 - t / R) * Real.cos (t * x)) t := fun t _ => by
      have hlin : HasDerivAt (fun s : ℝ => 1 - s / R) (0 - 1 / R) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const R)
      have htx : HasDerivAt (fun s : ℝ => s * x) (1 * x) t :=
        (hasDerivAt_id t).mul_const x
      have hsin : HasDerivAt (fun s : ℝ => Real.sin (s * x)) (Real.cos (t * x) * (1 * x)) t :=
        htx.sin
      have hcos : HasDerivAt (fun s : ℝ => Real.cos (s * x)) (-Real.sin (t * x) * (1 * x)) t :=
        htx.cos
      have h1 := (hlin.mul hsin).div_const x
      have h2 := hcos.div_const (R * x ^ 2)
      convert h1.fun_sub h2 using 1
      field_simp [hR.ne', hx0]; ring
    have hint : ∫ t in (0 : ℝ)..R, (1 - t / R) * Real.cos (t * x) =
        (1 - Real.cos (R * x)) / (R * x ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        (((continuous_const.sub (continuous_id.div_const R)).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 R)]
      simp only [div_self hR.ne', sub_self, zero_mul, zero_div, zero_sub,
        sub_zero, one_mul, Real.sin_zero, Real.cos_zero]
      ring
    have htrig : 1 - Real.cos (R * x) = 2 * (Real.sin (R * x / 2)) ^ 2 := by
      have h := Real.cos_two_mul' (R * x / 2)
      have h2 : 2 * (R * x / 2) = R * x := by ring
      rw [h2] at h
      have hpyth := Real.sin_sq_add_cos_sq (R * x / 2)
      linarith
    have hval_eq : 2 * ∫ t in (0 : ℝ)..R, (1 - t / R) * Real.cos (t * x) =
        4 * (Real.sin (R * x / 2)) ^ 2 / (R * x ^ 2) := by
      rw [hint, htrig]; ring
    rw [hval_eq]
    refine ⟨by positivity, fun hRx => ?_⟩
    set u := |R * x / 2|
    have hu_le : u ≤ Real.pi / 2 := by
      have h1 : u ≤ 1 / 2 := by
        dsimp only [u]; rw [abs_div, abs_two]; linarith
      linarith [Real.pi_gt_d4]
    have hsin_lb : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin (abs_nonneg _) hu_le
    have hsin_sq : (4 / Real.pi ^ 2) * (R * x / 2) ^ 2 ≤ (Real.sin (R * x / 2)) ^ 2 := by
      have h1 : ((2 / Real.pi) * u) ^ 2 ≤ (Real.sin u) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_lb 2
      have hsin_abs : (Real.sin u) ^ 2 = (Real.sin (R * x / 2)) ^ 2 := by
        dsimp only [u]
        rcases le_total 0 (R * x / 2) with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_nonpos h0, Real.sin_neg, neg_sq]
      rw [hsin_abs, mul_pow, show u ^ 2 = (R * x / 2) ^ 2 from sq_abs _,
        show (2 / Real.pi) ^ 2 = 4 / Real.pi ^ 2 by ring] at h1
      exact h1
    have hden_pos : 0 < R * x ^ 2 := mul_pos hR (sq_pos_of_ne_zero hx0)
    calc (4 / Real.pi ^ 2) * R
        = 4 * ((4 / Real.pi ^ 2) * (R * x / 2) ^ 2) / (R * x ^ 2) := by
          field_simp [hR.ne', hx0]; ring
      _ ≤ 4 * (Real.sin (R * x / 2)) ^ 2 / (R * x ^ 2) := by gcongr

/-! ## 2. Tilted Characteristic-Function Decay on `AddCircle 1` -/

/-- Exact pairwise-difference variance identity on `AddCircle 1`:
`∫∫ (f x - f y)² dμ dμ = 2 (∫ (f x)² dμ - (∫ f x dμ)²)`. -/
lemma haar_double_diff_eq_two_var {f : AddCircle (1 : ℝ) → ℝ} (hf : Continuous f) :
    let μ := @AddCircle.haarAddCircle (1 : ℝ) _
    ∫ x : AddCircle (1 : ℝ), (∫ y : AddCircle (1 : ℝ), (f x - f y) ^ 2 ∂μ) ∂μ =
      2 * ((∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2) := by
  intro μ
  have hint_f : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_f2 : Integrable (fun x => (f x) ^ 2) μ :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinner : ∀ x : AddCircle (1 : ℝ),
      ∫ y : AddCircle (1 : ℝ), (f x - f y) ^ 2 ∂μ =
        (f x) ^ 2 - 2 * f x * (∫ y, f y ∂μ) + ∫ y, (f y) ^ 2 ∂μ := fun x => by
    have hrew : (fun y => (f x - f y) ^ 2) = fun y => ((f x) ^ 2 - 2 * f x * f y) + (f y) ^ 2 := by
      ext y; ring
    have hsub_int : Integrable (fun y => (f x) ^ 2 - 2 * f x * f y) μ :=
      (integrable_const _).sub (hint_f.const_mul _)
    rw [hrew, MeasureTheory.integral_add hsub_int hint_f2,
      MeasureTheory.integral_sub (integrable_const _) (hint_f.const_mul _),
      MeasureTheory.integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul]
  simp_rw [hinner]
  have hmid : Integrable (fun x => 2 * f x * ∫ y, f y ∂μ) μ :=
    (hint_f.const_mul 2).mul_const _
  have hsub2 : Integrable (fun x => (f x) ^ 2 - 2 * f x * ∫ y, f y ∂μ) μ :=
    hint_f2.sub hmid
  rw [MeasureTheory.integral_add hsub2 (integrable_const _),
    MeasureTheory.integral_sub hint_f2 hmid,
    MeasureTheory.integral_const, probReal_univ, one_smul,
    MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
  ring

/-- **Tilted Characteristic-Function Decay on One Prime Coordinate:**
For continuous `f : AddCircle 1 → ℝ` with `|f x| ≤ b`, tilt `lam : ℝ`, `Z = ∫ exp(lam * f) dμ`,
and `|t| * b ≤ 1 / 2`:
`‖∫ exp(lam * f x) / Z * cexp(I * t * f x) dμ‖ ≤ exp(-(1/4) * exp(-4 |lam| b) * t² * Var₀(f))`. -/
theorem haar_charfun_decay_tilted {f : AddCircle (1 : ℝ) → ℝ} (hf : Continuous f)
    {b lam t : ℝ} (hbdd : ∀ x, |f x| ≤ b) (ht : |t| * b ≤ 1 / 2) :
    let μ := @AddCircle.haarAddCircle (1 : ℝ) _
    let Z := ∫ x : AddCircle (1 : ℝ), Real.exp (lam * f x) ∂μ
    let v₀ := (∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2
    ‖∫ x : AddCircle (1 : ℝ),
        ((Real.exp (lam * f x) / Z : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) ∂μ‖ ≤
      Real.exp (-(1 / 4 : ℝ) * Real.exp (-4 * |lam| * b) * t ^ 2 * v₀) := by
  intro μ Z v₀
  have hwt_lo : ∀ x, Real.exp (-|lam| * b) ≤ Real.exp (lam * f x) := fun x =>
    Real.exp_le_exp.mpr (by
      have h1 : -(|lam| * b) ≤ lam * f x := by
        have := (abs_le.mp (show |lam * f x| ≤ |lam| * b by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbdd x) (abs_nonneg _))).1
        linarith
      linarith)
  have hwt_hi : ∀ x, Real.exp (lam * f x) ≤ Real.exp (|lam| * b) := fun x =>
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbdd x) (abs_nonneg _)))
  have hint_wt : Integrable (fun x => Real.exp (lam * f x)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hZ_lo : Real.exp (-|lam| * b) ≤ Z := by
    have h := MeasureTheory.integral_mono (integrable_const _) hint_wt hwt_lo
    simpa [Z] using h
  have hZ_hi : Z ≤ Real.exp (|lam| * b) := by
    have h := MeasureTheory.integral_mono hint_wt (integrable_const _) hwt_hi
    simpa [Z] using h
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lo
  let w : AddCircle (1 : ℝ) → ℝ := fun x => Real.exp (lam * f x) / Z
  have hw_cont : Continuous w := (Real.continuous_exp.comp (continuous_const.mul hf)).div_const Z
  have hw_nn : ∀ x, 0 ≤ w x := fun x => div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hw_lo : ∀ x, Real.exp (-2 * |lam| * b) ≤ w x := fun x => by
    dsimp only [w]
    rw [le_div_iff₀ hZ_pos]
    have h1 := mul_le_mul_of_nonneg_left hZ_hi (Real.exp_pos (-2 * |lam| * b)).le
    rw [← Real.exp_add, show -2 * |lam| * b + |lam| * b = -|lam| * b by ring] at h1
    exact h1.trans (hwt_lo x)
  have hw_int1 : ∫ x, w x ∂μ = 1 := by
    dsimp only [w]; rw [MeasureTheory.integral_div]; exact div_self hZ_pos.ne'
  set Φ : ℂ := ∫ x, ((w x : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) ∂μ
  have hΦ_sq : ‖Φ‖ ^ 2 = ∫ x, (∫ y, w x * w y * Real.cos (t * (f x - f y)) ∂μ) ∂μ := by
    have hint_c : Integrable (fun x => ((w x : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ))) μ :=
      ((Complex.continuous_ofReal.comp hw_cont).mul
        (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul
          (Complex.continuous_ofReal.comp hf)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmul : ((‖Φ‖ ^ 2 : ℝ) : ℂ) = Φ * starRingEnd ℂ Φ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hconj_eq : starRingEnd ℂ Φ =
        ∫ y, ((w y : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (f y : ℂ)) ∂μ := by
      change Complex.conjCLE (∫ x, ((w x : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) ∂μ) = _
      rw [← Complex.conjCLE.integral_comp_comm]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I]
    have hdouble : Φ * starRingEnd ℂ Φ =
        ∫ x, (∫ y, ((w x * w y : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((f x - f y : ℝ) : ℂ)) ∂μ) ∂μ := by
      rw [hconj_eq]
      dsimp only [Φ]
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Complex.ofReal_mul]
      have hexp : Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) *
            Complex.exp (-Complex.I * (t : ℂ) * (f y : ℂ)) =
          Complex.exp (Complex.I * (t : ℂ) * ((f x - f y : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((w x : ℝ) : ℂ) * ((w y : ℝ) : ℂ) * hexp
    have hre := congrArg Complex.re (hmul.trans hdouble)
    rw [Complex.ofReal_re] at hre
    rw [hre]
    have hcont_xy : Continuous (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
        ((w p.1 * w p.2 : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((f p.1 - f p.2 : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.comp ((hw_cont.comp continuous_fst).mul (hw_cont.comp continuous_snd))).mul
        (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul
          (Complex.continuous_ofReal.comp ((hf.comp continuous_fst).sub (hf.comp continuous_snd)))))
    have hint_outer : Integrable (fun x => ∫ y, ((w x * w y : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * ((f x - f y : ℝ) : ℂ)) ∂μ) μ :=
      (hcont_xy.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left
    change Complex.reCLM (∫ x, ∫ y, ((w x * w y : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * ((f x - f y : ℝ) : ℂ)) ∂μ ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm hint_outer]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hint_inner : Integrable (fun y => ((w x * w y : ℝ) : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * ((f x - f y : ℝ) : ℂ))) μ :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul hw_cont)).mul
        (Complex.continuous_exp.comp ((continuous_const.mul continuous_const).mul
          (Complex.continuous_ofReal.comp (continuous_const.sub hf))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only
    rw [← Complex.reCLM.integral_comp_comm hint_inner]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
    rw [show Complex.I * (t : ℂ) * ((f x - f y : ℝ) : ℂ) = (((t * (f x - f y) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hsq_le : ‖Φ‖ ^ 2 ≤ 1 - (1 / 2 : ℝ) * Real.exp (-4 * |lam| * b) * t ^ 2 * v₀ := by
    rw [hΦ_sq]
    have hpt : ∀ x y, w x * w y * Real.cos (t * (f x - f y)) ≤
        w x * w y - (t ^ 2 / 4) * Real.exp (-4 * |lam| * b) * (f x - f y) ^ 2 := fun x y => by
      have habs : |t * (f x - f y)| ≤ 1 := by
        rw [abs_mul]
        have hdiff : |f x - f y| ≤ 2 * b := by
          have h1 := abs_sub (f x) (f y)
          linarith [hbdd x, hbdd y]
        calc |t| * |f x - f y| ≤ |t| * (2 * b) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          _ = 2 * (|t| * b) := by ring
          _ ≤ 1 := by linarith
      have hcos := cos_le_one_sub_sq_div_four habs
      have hww : Real.exp (-4 * |lam| * b) ≤ w x * w y := by
        have h1 := mul_le_mul (hw_lo x) (hw_lo y) (Real.exp_pos _).le (hw_nn x)
        rw [← Real.exp_add, show -2 * |lam| * b + -2 * |lam| * b = -4 * |lam| * b by ring] at h1
        exact h1
      have h1 := mul_le_mul_of_nonneg_left hcos (mul_nonneg (hw_nn x) (hw_nn y))
      have h2 : (t ^ 2 / 4) * Real.exp (-4 * |lam| * b) * (f x - f y) ^ 2 ≤
          w x * w y * ((t * (f x - f y)) ^ 2 / 4) := by
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_right hww (by positivity : 0 ≤ t ^ 2 * (f x - f y) ^ 2 / 4)
        linarith [this, show (t ^ 2 / 4) * Real.exp (-4 * |lam| * b) * (f x - f y) ^ 2 =
          Real.exp (-4 * |lam| * b) * (t ^ 2 * (f x - f y) ^ 2 / 4) by ring]
      linarith
    have hinner_le : ∀ x,
        ∫ y, w x * w y * Real.cos (t * (f x - f y)) ∂μ ≤
          w x - (t ^ 2 / 4) * Real.exp (-4 * |lam| * b) * ∫ y, (f x - f y) ^ 2 ∂μ := fun x => by
      have hintL : Integrable (fun y => w x * w y * Real.cos (t * (f x - f y))) μ :=
        (((continuous_const.mul hw_cont).mul
          (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub hf))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintR1 : Integrable (fun y => w x * w y) μ :=
        (continuous_const.mul hw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hintR2 : Integrable (fun y => (t ^ 2 / 4) * Real.exp (-4 * |lam| * b) * (f x - f y) ^ 2) μ :=
        (continuous_const.mul ((continuous_const.sub hf).pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintR : Integrable (fun y => w x * w y - (t ^ 2 / 4) * Real.exp (-4 * |lam| * b) * (f x - f y) ^ 2) μ :=
        hintR1.sub hintR2
      have hmono := MeasureTheory.integral_mono hintL hintR (hpt x)
      rw [MeasureTheory.integral_sub hintR1 hintR2, MeasureTheory.integral_const_mul, hw_int1, mul_one,
        MeasureTheory.integral_const_mul] at hmono
      exact hmono
    have hcontL : Continuous (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
        w p.1 * w p.2 * Real.cos (t * (f p.1 - f p.2))) :=
      ((hw_cont.comp continuous_fst).mul (hw_cont.comp continuous_snd)).mul
        (Real.continuous_cos.comp (continuous_const.mul ((hf.comp continuous_fst).sub (hf.comp continuous_snd))))
    have hcontR2 : Continuous (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => (f p.1 - f p.2) ^ 2) :=
      ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).pow 2
    have hint_outL : Integrable (fun x => ∫ y, w x * w y * Real.cos (t * (f x - f y)) ∂μ) μ :=
      (hcontL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left
    have hint_outR2 : Integrable (fun x => ∫ y, (f x - f y) ^ 2 ∂μ) μ :=
      (hcontR2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left
    have hint_w : Integrable w μ :=
      hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_outR : Integrable (fun x => w x - (t ^ 2 / 4) * Real.exp (-4 * |lam| * b) * ∫ y, (f x - f y) ^ 2 ∂μ) μ :=
      hint_w.sub (hint_outR2.const_mul _)
    have hmono2 := MeasureTheory.integral_mono hint_outL hint_outR hinner_le
    rw [MeasureTheory.integral_sub hint_w (hint_outR2.const_mul _),
      hw_int1, MeasureTheory.integral_const_mul, haar_double_diff_eq_two_var hf] at hmono2
    linarith
  have hexp_le : ‖Φ‖ ^ 2 ≤ (Real.exp (-(1 / 4 : ℝ) * Real.exp (-4 * |lam| * b) * t ^ 2 * v₀)) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add,
      show -(1 / 4 : ℝ) * Real.exp (-4 * |lam| * b) * t ^ 2 * v₀ +
          -(1 / 4 : ℝ) * Real.exp (-4 * |lam| * b) * t ^ 2 * v₀ =
        -(1 / 2 : ℝ) * Real.exp (-4 * |lam| * b) * t ^ 2 * v₀ by ring]
    have hexp1 := Real.add_one_le_exp (-(1 / 2 : ℝ) * Real.exp (-4 * |lam| * b) * t ^ 2 * v₀)
    exact hsq_le.trans (by linarith)
  exact le_of_sq_le_sq (by simpa [sq_abs, abs_of_nonneg (norm_nonneg Φ)] using hexp_le) (Real.exp_pos _).le

/-! ## 3. Exact Mean & Variance of `Re(v * fourier 1 x)` on `AddCircle 1` -/

lemma haar_fourier_re_mean_and_var (v : ℂ) :
    let μ := @AddCircle.haarAddCircle (1 : ℝ) _
    (∫ x : AddCircle (1 : ℝ), (v * fourier (1 : ℤ) x).re ∂μ = 0) ∧
    (∫ x : AddCircle (1 : ℝ), ((v * fourier (1 : ℤ) x).re) ^ 2 ∂μ = ‖v‖ ^ 2 / 2) := by
  intro μ
  have hcont : Continuous (fun x : AddCircle (1 : ℝ) => v * fourier (1 : ℤ) x) :=
    continuous_const.mul (fourier (1 : ℤ)).continuous
  have hint : Integrable (fun x : AddCircle (1 : ℝ) => v * fourier (1 : ℤ) x) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ x : AddCircle (1 : ℝ), (v * fourier (1 : ℤ) x).re ∂μ = 0 := by
    rw [show (∫ x, (v * fourier (1 : ℤ) x).re ∂μ) = (∫ x, v * fourier (1 : ℤ) x ∂μ).re from
      Complex.reCLM.integral_comp_comm hint, MeasureTheory.integral_const_mul,
      integral_fourier_haarAddCircle]
    simp
  refine ⟨hmean, ?_⟩
  have hpt : ∀ x : AddCircle (1 : ℝ), ((((v * fourier (1 : ℤ) x).re) ^ 2 : ℝ) : ℂ) =
      (1 / 4 : ℂ) * (v ^ 2 * fourier (2 : ℤ) x) +
      (1 / 4 : ℂ) * ((starRingEnd ℂ v) ^ 2 * fourier (-2 : ℤ) x) +
      (((‖v‖ ^ 2 / 2 : ℝ) : ℂ)) := fun x => by
    have hre : ((v * fourier (1 : ℤ) x).re : ℂ) =
        (1 / 2 : ℂ) * (v * fourier (1 : ℤ) x + starRingEnd ℂ v * fourier (-1 : ℤ) x) := by
      have h := Complex.add_conj (v * fourier (1 : ℤ) x)
      rw [map_mul, ← fourier_neg] at h
      push_cast at h; linear_combination (1 / 2 : ℂ) * h.symm
    rw [Complex.ofReal_pow, hre]
    have h11 : fourier (1 : ℤ) x * fourier (1 : ℤ) x = fourier (2 : ℤ) x := by
      rw [← fourier_add]; norm_num
    have hm11 : fourier (-1 : ℤ) x * fourier (-1 : ℤ) x = fourier (-2 : ℤ) x := by
      rw [← fourier_add]; norm_num
    have h1m1 : fourier (1 : ℤ) x * fourier (-1 : ℤ) x = 1 := by
      rw [← fourier_add]; simp
    have hvv : v * starRingEnd ℂ v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at hvv ⊢
    linear_combination (1 / 4 : ℂ) * v ^ 2 * h11 + (1 / 4 : ℂ) * (starRingEnd ℂ v) ^ 2 * hm11 +
      (1 / 2 : ℂ) * (v * starRingEnd ℂ v) * h1m1 + (1 / 2 : ℂ) * hvv
  have hc : ((∫ x, ((v * fourier (1 : ℤ) x).re) ^ 2 ∂μ : ℝ) : ℂ) = ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) := by
    have hint_r : Integrable (fun x => ((v * fourier (1 : ℤ) x).re) ^ 2) μ :=
      ((Complex.continuous_re.comp hcont).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change Complex.ofRealCLM (∫ x, ((v * fourier (1 : ℤ) x).re) ^ 2 ∂μ) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint_r]
    simp only [Complex.ofRealCLM_apply]
    simp_rw [hpt]
    have hint2 : Integrable (fun x => (1 / 4 : ℂ) * (v ^ 2 * fourier (2 : ℤ) x)) μ :=
      (continuous_const.mul (continuous_const.mul (fourier (2 : ℤ)).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintm2 : Integrable (fun x => (1 / 4 : ℂ) * ((starRingEnd ℂ v) ^ 2 * fourier (-2 : ℤ) x)) μ :=
      (continuous_const.mul (continuous_const.mul (fourier (-2 : ℤ)).continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2m2 : Integrable (fun x => (1 / 4 : ℂ) * (v ^ 2 * fourier (2 : ℤ) x) +
        (1 / 4 : ℂ) * ((starRingEnd ℂ v) ^ 2 * fourier (-2 : ℤ) x)) μ := hint2.add hintm2
    rw [MeasureTheory.integral_add hint2m2 (integrable_const _),
      MeasureTheory.integral_add hint2 hintm2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_fourier_haarAddCircle, integral_fourier_haarAddCircle,
      MeasureTheory.integral_const, probReal_univ, one_smul]
    simp
  exact Complex.ofReal_injective hc

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Esseen's Fejér kernel at `R = 1, x = 0` is `≥ 4 / π²`. -/
example :
    (4 / Real.pi ^ 2) * (1 : ℝ) ≤
      (∫ t in (-(1 : ℝ))..(1 : ℝ),
        ((1 - |t| / (1 : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((0 : ℝ) : ℂ))).re :=
  (esseen_fejer_fourier one_pos 0).2 (by norm_num)

end MicroWindow.Localization
