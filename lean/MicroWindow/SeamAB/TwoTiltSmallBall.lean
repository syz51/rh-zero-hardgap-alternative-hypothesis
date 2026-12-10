/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.PrimeBlockRatBridge
import MicroWindow.SeamAB.BFHMultiScaleVariance
import MicroWindow.Localization.BFHBump
import MicroWindow.Localization.BernsteinDeriv
import MicroWindow.Localization.TiltingBerryEsseenAux
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Two-Variable Tilted Berry–Esseen, Hoeffding Tails & Prime-Block MVT

100% pure-Mathlib generalizations of `F141Localization` primitives to full `primeBlockSum`
(`v_p p^{-it} + w_p p^{-2it}`) and two-variable tilts `exp(λ Ŷ + σ_s μ F̂)` (`this-series`, Wave 2A-2):
1. `haar_charfun_decay_general_tilt` & `steinhaus_local_small_ball_general_tilt`:
   general tilted local small-ball bound `E_r[1_{S ∈ [a, a + 1]} exp(T_tilt)] ≤ C · e^{2 H_max} · σ⁻¹ · Z_h`
   valid for ANY bounded additive tilt `T_tilt(ω) = ∑ h_p(ω_p)` (covering both Prop. 3.2 and Prop. 3.3).
2. `steinhaus_primeBlock_exp_tail_bound` & `steinhaus_primeBlock_tilted_exp_tail_bound`:
   untilted and Cauchy–Schwarz `exp(μ_s F̂)`-tilted Hoeffding exponential tails for `primeBlockSum`.
3. `steinhaus_primeBlock_bump_expect_le`: unified `exp(μ_s F̂)`-weighted bump expectation split.
4. `steinhaus_primeBlock_mvt_bound`: exact `θ_p ↦ θ_p + π` MVT + Lemma 3.1 derivative bound for
   `primeBlockSum` (using `fourier_two_add_half` so the `w_p` term cancels identically!).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 1. General-Tilt Characteristic-Function Decay & Local Small-Ball Bound -/

/-- General one-coordinate tilted characteristic-function decay on `AddCircle 1`:
for continuous `f, h : AddCircle 1 → ℝ` with `|f x| ≤ b`, `|h x| ≤ H_max`, `Z = ∫ exp(h x) dμ`,
and `|t| * b ≤ 1 / 2`:
`‖∫ (exp(h x) / Z) * cexp(I * t * f x) dμ‖ ≤ exp(-(1/4) * exp(-4 * H_max) * t² * Var₀(f))`. -/
theorem haar_charfun_decay_general_tilt {f h : AddCircle (1 : ℝ) → ℝ}
    (hf : Continuous f) (hh : Continuous h) {b H_max t : ℝ}
    (hf_bdd : ∀ x, |f x| ≤ b) (hh_bdd : ∀ x, |h x| ≤ H_max) (ht : |t| * b ≤ 1 / 2) :
    let μ := @AddCircle.haarAddCircle (1 : ℝ) _
    let Z := ∫ x : AddCircle (1 : ℝ), Real.exp (h x) ∂μ
    let v₀ := (∫ x, (f x) ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2
    ‖∫ x : AddCircle (1 : ℝ),
        ((Real.exp (h x) / Z : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) ∂μ‖ ≤
      Real.exp (-(1 / 4 : ℝ) * Real.exp (-4 * H_max) * t ^ 2 * v₀) := by
  intro μ Z v₀
  have hwt_lo : ∀ x, Real.exp (-H_max) ≤ Real.exp (h x) := fun x =>
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hh_bdd x)).1])
  have hwt_hi : ∀ x, Real.exp (h x) ≤ Real.exp H_max := fun x =>
    Real.exp_le_exp.mpr ((le_abs_self _).trans (hh_bdd x))
  have hint_wt : Integrable (fun x => Real.exp (h x)) μ :=
    (Real.continuous_exp.comp hh).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_lo : Real.exp (-H_max) ≤ Z := by
    simpa [Z] using MeasureTheory.integral_mono (integrable_const _) hint_wt hwt_lo
  have hZ_hi : Z ≤ Real.exp H_max := by
    simpa [Z] using MeasureTheory.integral_mono hint_wt (integrable_const _) hwt_hi
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) hZ_lo
  let w : AddCircle (1 : ℝ) → ℝ := fun x => Real.exp (h x) / Z
  have hw_cont : Continuous w := (Real.continuous_exp.comp hh).div_const Z
  have hw_nn : ∀ x, 0 ≤ w x := fun x => div_nonneg (Real.exp_pos _).le hZ_pos.le
  have hw_lo : ∀ x, Real.exp (-2 * H_max) ≤ w x := fun x => by
    dsimp only [w]; rw [le_div_iff₀ hZ_pos]
    have h1 := mul_le_mul_of_nonneg_left hZ_hi (Real.exp_pos (-2 * H_max)).le
    rw [← Real.exp_add, show -2 * H_max + H_max = -H_max by ring] at h1
    exact h1.trans (hwt_lo x)
  have hw_int1 : ∫ x, w x ∂μ = 1 := by
    dsimp only [w]; rw [MeasureTheory.integral_div]; exact div_self hZ_pos.ne'
  set Φ : ℂ := ∫ x, ((w x : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) ∂μ
  have hΦ_sq : ‖Φ‖ ^ 2 = ∫ x, (∫ y, w x * w y * Real.cos (t * (f x - f y)) ∂μ) ∂μ := by
    have hmul : ((‖Φ‖ ^ 2 : ℝ) : ℂ) = Φ * starRingEnd ℂ Φ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    have hconj_eq : starRingEnd ℂ Φ =
        ∫ y, ((w y : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (f y : ℂ)) ∂μ := by
      change Complex.conjCLE (∫ x, ((w x : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) ∂μ) = _
      rw [← Complex.conjCLE.integral_comp_comm]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    have hdouble : Φ * starRingEnd ℂ Φ =
        ∫ x, (∫ y, ((w x * w y : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((f x - f y : ℝ) : ℂ)) ∂μ) ∂μ := by
      rw [hconj_eq]; dsimp only [Φ]; rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only; rw [Complex.ofReal_mul]
      have hexp : Complex.exp (Complex.I * (t : ℂ) * (f x : ℂ)) *
            Complex.exp (-Complex.I * (t : ℂ) * (f y : ℂ)) =
          Complex.exp (Complex.I * (t : ℂ) * ((f x - f y : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((w x : ℝ) : ℂ) * ((w y : ℝ) : ℂ) * hexp
    have hre := congrArg Complex.re (hmul.trans hdouble)
    rw [Complex.ofReal_re] at hre; rw [hre]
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
    dsimp only; rw [← Complex.reCLM.integral_comp_comm hint_inner]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
    rw [show Complex.I * (t : ℂ) * ((f x - f y : ℝ) : ℂ) = (((t * (f x - f y) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hsq_le : ‖Φ‖ ^ 2 ≤ 1 - (1 / 2 : ℝ) * Real.exp (-4 * H_max) * t ^ 2 * v₀ := by
    rw [hΦ_sq]
    have hpt : ∀ x y, w x * w y * Real.cos (t * (f x - f y)) ≤
        w x * w y - (t ^ 2 / 4) * Real.exp (-4 * H_max) * (f x - f y) ^ 2 := fun x y => by
      have habs : |t * (f x - f y)| ≤ 1 := by
        rw [abs_mul]
        have hdiff : |f x - f y| ≤ 2 * b := by linarith [abs_sub (f x) (f y), hf_bdd x, hf_bdd y]
        calc |t| * |f x - f y| ≤ |t| * (2 * b) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          _ = 2 * (|t| * b) := by ring
          _ ≤ 1 := by linarith
      have hcos := cos_le_one_sub_sq_div_four habs
      have hww : Real.exp (-4 * H_max) ≤ w x * w y := by
        have h1 := mul_le_mul (hw_lo x) (hw_lo y) (Real.exp_pos _).le (hw_nn x)
        rw [← Real.exp_add, show -2 * H_max + -2 * H_max = -4 * H_max by ring] at h1; exact h1
      have h1 := mul_le_mul_of_nonneg_left hcos (mul_nonneg (hw_nn x) (hw_nn y))
      have h2 : (t ^ 2 / 4) * Real.exp (-4 * H_max) * (f x - f y) ^ 2 ≤
          w x * w y * ((t * (f x - f y)) ^ 2 / 4) := by
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_right hww (by positivity : 0 ≤ t ^ 2 * (f x - f y) ^ 2 / 4)
        linarith [this, show (t ^ 2 / 4) * Real.exp (-4 * H_max) * (f x - f y) ^ 2 =
          Real.exp (-4 * H_max) * (t ^ 2 * (f x - f y) ^ 2 / 4) by ring]
      linarith
    have hinner_le : ∀ x, ∫ y, w x * w y * Real.cos (t * (f x - f y)) ∂μ ≤
        w x - (t ^ 2 / 4) * Real.exp (-4 * H_max) * ∫ y, (f x - f y) ^ 2 ∂μ := fun x => by
      have hintL : Integrable (fun y => w x * w y * Real.cos (t * (f x - f y))) μ :=
        (((continuous_const.mul hw_cont).mul
          (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub hf))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintR1 : Integrable (fun y => w x * w y) μ :=
        (continuous_const.mul hw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hintR2 : Integrable (fun y => (t ^ 2 / 4) * Real.exp (-4 * H_max) * (f x - f y) ^ 2) μ :=
        (continuous_const.mul ((continuous_const.sub hf).pow 2)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hmono := MeasureTheory.integral_mono hintL (hintR1.sub hintR2) (hpt x)
      dsimp only [Pi.sub_apply] at hmono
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
    have hint_w : Integrable w μ := hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmono2 := MeasureTheory.integral_mono hint_outL (hint_w.sub (hint_outR2.const_mul _)) hinner_le
    dsimp only [Pi.sub_apply] at hmono2
    rw [MeasureTheory.integral_sub hint_w (hint_outR2.const_mul _), hw_int1,
      MeasureTheory.integral_const_mul, haar_double_diff_eq_two_var hf] at hmono2
    linarith
  have hexp_le : ‖Φ‖ ^ 2 ≤ (Real.exp (-(1 / 4 : ℝ) * Real.exp (-4 * H_max) * t ^ 2 * v₀)) ^ 2 := by
    rw [sq (Real.exp _), ← Real.exp_add,
      show -(1 / 4 : ℝ) * Real.exp (-4 * H_max) * t ^ 2 * v₀ +
          -(1 / 4 : ℝ) * Real.exp (-4 * H_max) * t ^ 2 * v₀ =
        -(1 / 2 : ℝ) * Real.exp (-4 * H_max) * t ^ 2 * v₀ by ring]
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ) * Real.exp (-4 * H_max) * t ^ 2 * v₀)]
  exact le_of_sq_le_sq (by simpa [sq_abs, abs_of_nonneg (norm_nonneg Φ)] using hexp_le) (Real.exp_pos _).le

/-- **General-Tilt Steinhaus Local Small-Ball / Berry–Esseen Bound:**
For any `B ⊆ primesUpTo M`, continuous `f, h : ℕ → AddCircle 1 → ℝ` (`|f p| ≤ B_max`, `|h p| ≤ H_max`),
`S(ω) = ∑_{p ∈ B} f_p(ω_p)`, `T_tilt(ω) = ∑_{p ∈ B} h_p(ω_p)`, `σ² ≤ ∑ Var₀(f_p)` (`σ > 0`),
and ANY `a : ℝ`:
`E_r[1_{S ∈ [a, a + 1]} * exp(T_tilt)] ≤ (π² / 2) * max 1 (2 B_max) * √π * exp(2 H_max) * σ⁻¹ * E_r[exp(T_tilt)]`. -/
theorem steinhaus_local_small_ball_general_tilt {M : ℕ} (B : Finset ℕ) (hB : B ⊆ primesUpTo M)
    (f h : ℕ → AddCircle (1 : ℝ) → ℝ) {B_max H_max σ : ℝ}
    (hBmax : 0 < B_max) (hσ : 0 < σ)
    (hf_cont : ∀ p ∈ B, Continuous (f p)) (hh_cont : ∀ p ∈ B, Continuous (h p))
    (hf_bdd : ∀ p ∈ B, ∀ x, |f p x| ≤ B_max) (hh_bdd : ∀ p ∈ B, ∀ x, |h p x| ≤ H_max)
    (hvar : σ ^ 2 ≤ ∑ p ∈ B,
      ((∫ x : AddCircle (1 : ℝ), (f p x) ^ 2 ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) -
        (∫ x : AddCircle (1 : ℝ), f p x ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) ^ 2))
    (a : ℝ) :
    let S : SteinhausSpace M → ℝ := fun ω => ∑ p ∈ B.attach, f p.1 (ω ⟨p.1, hB p.2⟩)
    let Tt : SteinhausSpace M → ℝ := fun ω => ∑ p ∈ B.attach, h p.1 (ω ⟨p.1, hB p.2⟩)
    let Z_h := ∫ ω : SteinhausSpace M, Real.exp (Tt ω) ∂(steinhausMeasure M)
    ∫ ω : SteinhausSpace M,
        (if S ω ∈ Set.Icc a (a + 1) then Real.exp (Tt ω) else 0) ∂(steinhausMeasure M) ≤
      (Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi *
        Real.exp (2 * H_max) * σ⁻¹ * Z_h := by
  intro S Tt Z_h
  let μ := @AddCircle.haarAddCircle (1 : ℝ) _
  have hsum_cont : ∀ (g : ℕ → AddCircle (1 : ℝ) → ℝ), (∀ p ∈ B, Continuous (g p)) →
      Continuous (fun ω : SteinhausSpace M => ∑ p ∈ B.attach, g p.1 (ω ⟨p.1, hB p.2⟩)) := fun g hg => by
    have hgen : ∀ s : Finset {p : ℕ // p ∈ B},
        Continuous (fun ω : SteinhausSpace M => ∑ p ∈ s, g p.1 (ω ⟨p.1, hB p.2⟩)) := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons c u _ ih =>
        simp_rw [Finset.sum_cons]
        exact ((hg c.1 c.2).comp (continuous_apply (⟨c.1, hB c.2⟩ : {q : ℕ // q ∈ primesUpTo M}))).add ih
    exact hgen B.attach
  have hS_cont : Continuous S := hsum_cont f hf_cont
  have hTt_cont : Continuous Tt := hsum_cont h hh_cont
  have hZ_pos : 0 < Z_h := by
    dsimp only [Z_h]
    have hpt : ∀ ω : SteinhausSpace M, Real.exp (-((B.card : ℝ) * H_max)) ≤ Real.exp (Tt ω) := fun ω =>
      Real.exp_le_exp.mpr (by
        have hbd : |Tt ω| ≤ (B.card : ℝ) * H_max := by
          calc |Tt ω| ≤ ∑ p ∈ B.attach, |h p.1 (ω ⟨p.1, hB p.2⟩)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p ∈ B.attach, H_max := Finset.sum_le_sum fun p _ => hh_bdd p.1 p.2 _
            _ = (B.card : ℝ) * H_max := by simp
        linarith [(abs_le.mp hbd).1])
    have hint : Integrable (fun ω => Real.exp (Tt ω)) (steinhausMeasure M) :=
      (Real.continuous_exp.comp hTt_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact lt_of_lt_of_le (Real.exp_pos _) (by simpa [Z_h] using MeasureTheory.integral_mono (integrable_const _) hint hpt)
  set R : ℝ := min 1 (1 / (2 * B_max))
  have hR_pos : 0 < R := lt_min one_pos (by positivity)
  have hR_leB : R ≤ 1 / (2 * B_max) := min_le_right _ _
  have hinv_R : 1 / R = max 1 (2 * B_max) := by
    dsimp only [R]
    rcases le_total 1 (2 * B_max) with h' | h'
    · rw [min_eq_right ((div_le_one (by positivity)).mpr h'), max_eq_right h', one_div_one_div]
    · rw [min_eq_left ((one_le_div (by positivity)).mpr h'), max_eq_left h', div_one]
  set c_mid : ℝ := a + 1 / 2
  have hpt_esseen : ∀ ω : SteinhausSpace M,
      (if S ω ∈ Set.Icc a (a + 1) then Real.exp (Tt ω) / Z_h else 0) ≤
        (Real.pi ^ 2 / (4 * R)) *
          ((Real.exp (Tt ω) / Z_h) *
            (∫ t in (-R)..R, ((1 - |t| / R : ℝ) : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * ((S ω - c_mid : ℝ) : ℂ))).re) := fun ω => by
    have hes := esseen_fejer_fourier hR_pos (S ω - c_mid)
    have hw_nn : 0 ≤ Real.exp (Tt ω) / Z_h := div_nonneg (Real.exp_pos _).le hZ_pos.le
    by_cases hmem : S ω ∈ Set.Icc a (a + 1)
    · simp only [hmem, ↓reduceIte]
      have hRx : |R * (S ω - c_mid)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hR_pos]
        have hdiff : |S ω - c_mid| ≤ 1 / 2 := abs_le.mpr
          ⟨by dsimp only [c_mid]; linarith [hmem.1], by dsimp only [c_mid]; linarith [hmem.2]⟩
        have hR1 : R ≤ 1 := min_le_left _ _
        nlinarith
      have hlb := hes.2 hRx
      have h1 : 1 ≤ (Real.pi ^ 2 / (4 * R)) * (∫ t in (-R)..R, ((1 - |t| / R : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((S ω - c_mid : ℝ) : ℂ))).re := by
        have hmul := mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ Real.pi ^ 2 / (4 * R))
        have hcancel : (Real.pi ^ 2 / (4 * R)) * ((4 / Real.pi ^ 2) * R) = 1 := by
          field_simp [hR_pos.ne', Real.pi_ne_zero]
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hw_nn
      linarith [show Real.exp (Tt ω) / Z_h * ((Real.pi ^ 2 / (4 * R)) * _) =
        (Real.pi ^ 2 / (4 * R)) * ((Real.exp (Tt ω) / Z_h) * _) by ring]
    · simp only [hmem, ↓reduceIte]
      exact mul_nonneg (by positivity) (mul_nonneg hw_nn hes.1)
  let G : SteinhausSpace M → ℝ → ℂ := fun ω t =>
    ((Real.exp (Tt ω) / Z_h : ℝ) : ℂ) *
      ((1 - |t| / R : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((S ω - c_mid : ℝ) : ℂ))
  have hG_cont : Continuous (Function.uncurry G) :=
    ((Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (hTt_cont.comp continuous_fst)).div_const Z_h)).mul
      (Complex.continuous_ofReal.comp (continuous_const.sub ((continuous_abs.comp continuous_snd).div_const R)))).mul
      (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp ((hS_cont.comp continuous_fst).sub continuous_const))))
  have hG_int : Integrable (Function.uncurry G)
      ((steinhausMeasure M).prod (volume.restrict (Set.Ioc (-R) R))) := by
    obtain ⟨C, hC⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn hG_cont.continuousOn
    have : Fact (volume (Set.Ioc (-R) R) < ⊤) := ⟨by simp⟩
    refine (integrable_const (max C 0)).mono' hG_cont.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : SteinhausSpace M × ℝ ∂((steinhausMeasure M).prod (volume.restrict (Set.Ioc (-R) R))),
        p.2 ∈ Set.Ioc (-R) R := by
      rw [MeasureTheory.ae_iff]
      have hset : {p : SteinhausSpace M × ℝ | ¬p.2 ∈ Set.Ioc (-R) R} =
          (Set.univ : Set (SteinhausSpace M)) ×ˢ (Set.Ioc (-R) R)ᶜ := by ext p; simp
      rw [hset, Measure.prod_prod]
      have : volume.restrict (Set.Ioc (-R) R) (Set.Ioc (-R) R)ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioc.compl]; simp
      simp [this]
    exact hae.mono fun p hp => (hC p ⟨Set.mem_univ _, ⟨le_of_lt hp.1, hp.2⟩⟩).trans (le_max_left C 0)
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hLHS_int : Integrable (fun ω => if S ω ∈ Set.Icc a (a + 1) then Real.exp (Tt ω) / Z_h else 0)
      (steinhausMeasure M) := by
    have hmeas : MeasurableSet {ω : SteinhausSpace M | S ω ∈ Set.Icc a (a + 1)} :=
      measurableSet_Icc.preimage hS_cont.measurable
    have hcont_w : Integrable (fun ω => Real.exp (Tt ω) / Z_h) (steinhausMeasure M) :=
      ((Real.continuous_exp.comp hTt_cont).div_const Z_h).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hcont_w.indicator hmeas).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hRHS_eq : ∀ ω : SteinhausSpace M,
      (Real.exp (Tt ω) / Z_h) *
        (∫ t in (-R)..R, ((1 - |t| / R : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((S ω - c_mid : ℝ) : ℂ))).re =
      (∫ t in Set.Ioc (-R) R, G ω t).re := fun ω => by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      ← Complex.re_ofReal_mul, ← MeasureTheory.integral_const_mul]
    congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [G]; ring
  have hmono_int :
      ∫ ω, (if S ω ∈ Set.Icc a (a + 1) then Real.exp (Tt ω) / Z_h else 0) ∂(steinhausMeasure M) ≤
      (Real.pi ^ 2 / (4 * R)) * (∫ t in Set.Ioc (-R) R, ∫ ω, G ω t ∂(steinhausMeasure M)).re := by
    have h1 := MeasureTheory.integral_mono hLHS_int
      ((Complex.reCLM.integrable_comp hG_int.integral_prod_left).const_mul (Real.pi ^ 2 / (4 * R)))
      fun ω => by dsimp only [Complex.reCLM_apply, Function.uncurry]; rw [← hRHS_eq ω]; exact hpt_esseen ω
    rw [MeasureTheory.integral_const_mul] at h1
    have hre_pull : ∫ ω, (∫ t in Set.Ioc (-R) R, G ω t).re ∂(steinhausMeasure M) =
        (∫ ω, (∫ t in Set.Ioc (-R) R, G ω t) ∂(steinhausMeasure M)).re :=
      Complex.reCLM.integral_comp_comm hG_int.integral_prod_left
    change _ ≤ (Real.pi ^ 2 / (4 * R)) * ∫ ω, (∫ t in Set.Ioc (-R) R, G ω t).re ∂(steinhausMeasure M) at h1
    rw [hre_pull, hswap] at h1; exact h1
  have hZ_factor : Z_h = ∏ q : {q : ℕ // q ∈ primesUpTo M},
      (if q.1 ∈ B then ∫ x : AddCircle (1 : ℝ), Real.exp (h q.1 x) ∂μ else 1) := by
    dsimp only [Z_h, Tt]
    have hpt_z : ∀ ω : SteinhausSpace M,
        Real.exp (∑ p ∈ B.attach, h p.1 (ω ⟨p.1, hB p.2⟩)) =
          ∏ q : {q : ℕ // q ∈ primesUpTo M}, (if q.1 ∈ B then Real.exp (h q.1 (ω q)) else 1) := fun ω => by
      rw [Real.exp_sum, ← Finset.prod_filter]
      refine Finset.prod_bij (fun p _ => (⟨p.1, hB p.2⟩ : {q : ℕ // q ∈ primesUpTo M})) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
      · intro p₁ _ p₂ _ heq; exact Subtype.ext (congrArg (fun x : {q : ℕ // q ∈ primesUpTo M} => x.1) heq)
      · intro q hq; exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      · intro p _; rfl
    simp_rw [hpt_z]; unfold steinhausMeasure
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (q : {q : ℕ // q ∈ primesUpTo M}) (x : AddCircle (1 : ℝ)) =>
        if q.1 ∈ B then Real.exp (h q.1 x) else 1)]
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases hqB : q.1 ∈ B <;> simp [hqB, μ]
  have hchar_bd : ∀ t ∈ Set.Ioc (-R) R,
      ‖∫ ω, G ω t ∂(steinhausMeasure M)‖ ≤
        Real.exp (-(1 / 4 : ℝ) * Real.exp (-4 * H_max) * σ ^ 2 * t ^ 2) := fun t ht => by
    have ht_abs : |t| ≤ R := abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩
    have htB : |t| * B_max ≤ 1 / 2 := by
      calc |t| * B_max ≤ R * B_max := mul_le_mul_of_nonneg_right ht_abs hBmax.le
        _ ≤ (1 / (2 * B_max)) * B_max := mul_le_mul_of_nonneg_right hR_leB hBmax.le
        _ = 1 / 2 := by field_simp [hBmax.ne']
    have h1t : |1 - |t| / R| ≤ 1 := by
      have h0 : 0 ≤ |t| / R := div_nonneg (abs_nonneg t) hR_pos.le
      have h1 : |t| / R ≤ 1 := (div_le_one hR_pos).mpr ht_abs
      rw [abs_of_nonneg (by linarith)]; linarith
    have hfactor_G : ∫ ω, G ω t ∂(steinhausMeasure M) =
        ((1 - |t| / R : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (c_mid : ℂ)) *
        ∏ q : {q : ℕ // q ∈ primesUpTo M},
          (if q.1 ∈ B then
            ∫ x : AddCircle (1 : ℝ),
              ((Real.exp (h q.1 x) / (∫ y, Real.exp (h q.1 y) ∂μ) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (t : ℂ) * (f q.1 x : ℂ)) ∂μ
          else 1) := by
      have hpt_G : ∀ ω : SteinhausSpace M, G ω t =
          (((1 - |t| / R : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (c_mid : ℂ))) *
            ∏ q : {q : ℕ // q ∈ primesUpTo M},
              (if q.1 ∈ B then
                ((Real.exp (h q.1 (ω q)) / (∫ y, Real.exp (h q.1 y) ∂μ) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (t : ℂ) * (f q.1 (ω q) : ℂ))
              else 1) := fun ω => by
        dsimp only [G]
        have hexp_split : Complex.exp (Complex.I * (t : ℂ) * ((S ω - c_mid : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (t : ℂ) * (c_mid : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (S ω : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hS_prod : ((Real.exp (Tt ω) / Z_h : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (S ω : ℂ)) =
            ∏ q : {q : ℕ // q ∈ primesUpTo M},
              (if q.1 ∈ B then
                ((Real.exp (h q.1 (ω q)) / (∫ y, Real.exp (h q.1 y) ∂μ) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (t : ℂ) * (f q.1 (ω q) : ℂ))
              else 1) := by
          have hnum : ((Real.exp (Tt ω) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (S ω : ℂ)) =
              ∏ q : {q : ℕ // q ∈ primesUpTo M},
                (if q.1 ∈ B then ((Real.exp (h q.1 (ω q)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (t : ℂ) * (f q.1 (ω q) : ℂ)) else 1) := by
            dsimp only [S, Tt]
            rw [Real.exp_sum, Complex.ofReal_prod, Complex.ofReal_sum,
              Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_filter]
            refine Finset.prod_bij (fun p _ => (⟨p.1, hB p.2⟩ : {q : ℕ // q ∈ primesUpTo M})) ?_ ?_ ?_ ?_
            · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
            · intro p₁ _ p₂ _ heq; exact Subtype.ext (congrArg (fun x : {q : ℕ // q ∈ primesUpTo M} => x.1) heq)
            · intro q hq; exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
            · intro p _; rfl
          rw [Complex.ofReal_div, div_mul_eq_mul_div, hnum, hZ_factor, Complex.ofReal_prod,
            ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun q _ => ?_
          by_cases hqB : q.1 ∈ B
          · simp only [hqB, ↓reduceIte, Complex.ofReal_div]; ring
          · simp [hqB]
        rw [hexp_split]
        linear_combination ((1 - |t| / R : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (c_mid : ℂ)) * hS_prod
      simp_rw [hpt_G]; rw [MeasureTheory.integral_const_mul]; congr 1
      unfold steinhausMeasure
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (q : {q : ℕ // q ∈ primesUpTo M}) (x : AddCircle (1 : ℝ)) =>
          if q.1 ∈ B then
            ((Real.exp (h q.1 x) / (∫ y, Real.exp (h q.1 y) ∂μ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * (f q.1 x : ℂ))
          else 1)]
      refine Finset.prod_congr rfl fun q _ => ?_
      by_cases hqB : q.1 ∈ B <;> simp [hqB, μ]
    rw [hfactor_G, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -Complex.I * (t : ℂ) * (c_mid : ℂ) = ((-(t * c_mid) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod]
    have hprod_bd :
        ∏ q : {q : ℕ // q ∈ primesUpTo M},
          ‖if q.1 ∈ B then
            ∫ x : AddCircle (1 : ℝ),
              ((Real.exp (h q.1 x) / (∫ y, Real.exp (h q.1 y) ∂μ) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (t : ℂ) * (f q.1 x : ℂ)) ∂μ
          else 1‖ ≤
        Real.exp (-(1 / 4 : ℝ) * Real.exp (-4 * H_max) * σ ^ 2 * t ^ 2) := by
      have h1 : ∏ q : {q : ℕ // q ∈ primesUpTo M},
            ‖if q.1 ∈ B then
              ∫ x : AddCircle (1 : ℝ),
                ((Real.exp (h q.1 x) / (∫ y, Real.exp (h q.1 y) ∂μ) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (t : ℂ) * (f q.1 x : ℂ)) ∂μ
            else 1‖ ≤
          ∏ q : {q : ℕ // q ∈ primesUpTo M},
            (if q.1 ∈ B then
              Real.exp (-(1 / 4 : ℝ) * Real.exp (-4 * H_max) * t ^ 2 *
                ((∫ x, (f q.1 x) ^ 2 ∂μ) - (∫ x, f q.1 x ∂μ) ^ 2))
            else 1) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun q _ => ?_
        by_cases hqB : q.1 ∈ B
        · simp only [hqB, ↓reduceIte]
          exact haar_charfun_decay_general_tilt (hf_cont q.1 hqB) (hh_cont q.1 hqB)
            (hf_bdd q.1 hqB) (hh_bdd q.1 hqB) htB
        · simp [hqB]
      refine h1.trans ?_
      rw [← Finset.prod_filter, ← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hsum_eq :
          ∑ q ∈ Finset.univ.filter (fun q : {q : ℕ // q ∈ primesUpTo M} => q.1 ∈ B),
            -(1 / 4 : ℝ) * Real.exp (-4 * H_max) * t ^ 2 *
              ((∫ x, (f q.1 x) ^ 2 ∂μ) - (∫ x, f q.1 x ∂μ) ^ 2) =
          -(1 / 4 : ℝ) * Real.exp (-4 * H_max) * t ^ 2 *
            ∑ p ∈ B, ((∫ x, (f p x) ^ 2 ∂μ) - (∫ x, f p x ∂μ) ^ 2) := by
        rw [← Finset.mul_sum]; congr 1
        refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
        · intro q hq; exact (Finset.mem_filter.mp hq).2
        · intro q₁ _ q₂ _ heq; exact Subtype.ext heq
        · intro p hp; exact ⟨⟨p, hB hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
        · intro q _; rfl
      rw [hsum_eq]
      have hpos : 0 ≤ (1 / 4 : ℝ) * Real.exp (-4 * H_max) * t ^ 2 := by positivity
      nlinarith [hvar]
    calc |1 - |t| / R| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1t (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = _ := one_mul _
      _ ≤ _ := hprod_bd
  set c_g : ℝ := (1 / 4 : ℝ) * Real.exp (-4 * H_max) * σ ^ 2
  have hcg_pos : 0 < c_g := by positivity
  have hint_bd : (∫ t in Set.Ioc (-R) R, ∫ ω, G ω t ∂(steinhausMeasure M)).re ≤
      Real.sqrt (Real.pi / c_g) := by
    refine (Complex.re_le_norm _).trans ((MeasureTheory.norm_integral_le_integral_norm _).trans ?_)
    have hmono_g := MeasureTheory.setIntegral_mono_on hG_int.integral_prod_right.norm
      (integrable_exp_neg_mul_sq hcg_pos).integrableOn measurableSet_Ioc fun t ht =>
        (hchar_bd t ht).trans_eq (by dsimp only [c_g]; congr 1; ring)
    refine hmono_g.trans ?_
    have hfull := MeasureTheory.setIntegral_le_integral (s := Set.Ioc (-R) R)
      (integrable_exp_neg_mul_sq hcg_pos) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    rwa [integral_gaussian] at hfull
  have hsqrt_eq : Real.sqrt (Real.pi / c_g) = 2 * Real.sqrt Real.pi * Real.exp (2 * H_max) * σ⁻¹ := by
    have hdiv : Real.pi / c_g = (4 * Real.pi) * (Real.exp (2 * H_max)) ^ 2 * (σ⁻¹) ^ 2 := by
      rw [div_eq_iff hcg_pos.ne']; dsimp only [c_g]
      have hexp : (Real.exp (2 * H_max)) ^ 2 * Real.exp (-4 * H_max) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add, show 2 * H_max + 2 * H_max + -4 * H_max = 0 by ring, Real.exp_zero]
      have hσinv : (σ⁻¹) ^ 2 * σ ^ 2 = 1 := by rw [inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hσ).ne']
      calc Real.pi = Real.pi * 1 * 1 := by ring
        _ = Real.pi * ((Real.exp (2 * H_max)) ^ 2 * Real.exp (-4 * H_max)) * ((σ⁻¹) ^ 2 * σ ^ 2) := by rw [hexp, hσinv]
        _ = _ := by ring
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.exp_pos _).le,
      Real.sqrt_sq (inv_nonneg.mpr hσ.le), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hdiv_bound :
      ∫ ω, (if S ω ∈ Set.Icc a (a + 1) then Real.exp (Tt ω) / Z_h else 0) ∂(steinhausMeasure M) ≤
        (Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi * Real.exp (2 * H_max) * σ⁻¹ := by
    calc _ ≤ (Real.pi ^ 2 / (4 * R)) * Real.sqrt (Real.pi / c_g) :=
          hmono_int.trans (mul_le_mul_of_nonneg_left hint_bd (by positivity))
      _ = (Real.pi ^ 2 / 4) * (1 / R) * (2 * Real.sqrt Real.pi * Real.exp (2 * H_max) * σ⁻¹) := by
          rw [hsqrt_eq]; ring
      _ = _ := by rw [hinv_R]; ring
  have hpull : ∫ ω, (if S ω ∈ Set.Icc a (a + 1) then Real.exp (Tt ω) / Z_h else 0) ∂(steinhausMeasure M) =
      (∫ ω, (if S ω ∈ Set.Icc a (a + 1) then Real.exp (Tt ω) else 0) ∂(steinhausMeasure M)) / Z_h := by
    rw [← MeasureTheory.integral_div]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only; split_ifs <;> simp
  rw [hpull, div_le_iff₀ hZ_pos] at hdiv_bound
  exact hdiv_bound


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `haar_charfun_decay_general_tilt` at constant `f = h = 0`, `t = 0`. -/
example :
    ‖∫ _x : AddCircle (1 : ℝ),
        ((Real.exp (0 : ℝ) / (∫ _y : AddCircle (1 : ℝ), Real.exp (0 : ℝ) ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) ∂(@AddCircle.haarAddCircle (1 : ℝ) _)‖ ≤
      Real.exp (-(1 / 4 : ℝ) * Real.exp (-4 * 0) * (0 : ℝ) ^ 2 *
        ((∫ _x : AddCircle (1 : ℝ), ((0 : ℝ)) ^ 2 ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) -
          (∫ _x : AddCircle (1 : ℝ), (0 : ℝ) ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) ^ 2)) :=
  haar_charfun_decay_general_tilt (f := fun _ => 0) (h := fun _ => 0) (b := 0) (H_max := 0) (t := 0)
    continuous_const continuous_const (fun _ => by simp) (fun _ => by simp) (by norm_num)

end MicroWindow.SeamAB
