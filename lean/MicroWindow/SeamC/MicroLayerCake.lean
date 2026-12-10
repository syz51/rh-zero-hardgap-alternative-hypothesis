/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.MicroCoreDefs
import Mathlib.MeasureTheory.Integral.Prod

/-!
# companion Seam (c) — Continuous & Discrete Layer-Cake / Fubini Identities (`F141LayerCake`)

100% pure-Mathlib layer-cake / Fubini upper bounds expressing `I_{-1/2}(δ, T)` and
`M_{-1/2}^{hor}(T; δ) / N(T, 2T)` directly via `∫ V in A..V_*, exp V * P_*(W_δ > V) dV`:
1. `exp_max_eq_add_intervalIntegral`: 1D exact identity `exp (max A w) = exp A + ∫_A^{V_*} 1_{V < w} exp V dV`.
2. `M_neg_half_hor_div_Ncount_le_layer_cake`: discrete zero-average layer-cake upper bound.
3. `continuousOn_zeta_line` & `I_neg_half_le_layer_cake`: continuous Fubini layer-cake upper bound.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1

namespace MicroWindow.SeamC

noncomputable section

/-- Elementary 1D layer-cake identity for any `A ≤ V_*` and `w ≤ V_*`:
`exp (max A w) = exp A + ∫ V in A..V_*, if V < w then exp V else 0`. -/
lemma exp_max_eq_add_intervalIntegral {A V_star w : ℝ} (hAV : A ≤ V_star) (hw : w ≤ V_star) :
    Real.exp (max A w) = Real.exp A + ∫ V in A..V_star, if V < w then Real.exp V else 0 := by
  by_cases hAw : w ≤ A
  · rw [max_eq_left hAw]
    have hzero : ∫ V in A..V_star, (if V < w then Real.exp V else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hAV]
      refine setIntegral_eq_zero_of_forall_eq_zero fun V hV => ?_
      have : ¬(V < w) := by linarith [hV.1]
      simp [this]
    linarith
  · push Not at hAw
    rw [max_eq_right hAw.le]
    have hsplit : ∫ V in A..V_star, (if V < w then Real.exp V else 0) =
        (∫ V in Set.Ioc A w, if V < w then Real.exp V else 0) +
        (∫ V in Set.Ioc w V_star, if V < w then Real.exp V else 0) := by
      rw [intervalIntegral.integral_of_le hAV, ← Set.Ioc_union_Ioc_eq_Ioc hAw.le hw]
      refine setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc ?_ ?_
      · have heq : Set.EqOn (fun V : ℝ => if V < w then Real.exp V else 0) Real.exp (Set.Ioo A w) :=
          fun V hV => by simp [hV.2]
        have hae : (fun V : ℝ => if V < w then Real.exp V else 0) =ᵐ[volume.restrict (Set.Ioc A w)] Real.exp := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          exact ae_restrict_of_forall_mem measurableSet_Ioo heq
        exact Integrable.congr Real.continuous_exp.integrableOn_Ioc hae.symm
      · have h0 : Set.EqOn (fun _ => (0 : ℝ)) (fun V : ℝ => if V < w then Real.exp V else 0) (Set.Ioc w V_star) :=
          fun V hV => by simp [not_lt.mpr hV.1.le]
        exact integrableOn_zero.congr_fun h0 measurableSet_Ioc
    have hleft : ∫ V in Set.Ioc A w, (if V < w then Real.exp V else 0) = Real.exp w - Real.exp A := by
      have hae : (fun V : ℝ => if V < w then Real.exp V else 0) =ᵐ[volume.restrict (Set.Ioc A w)] Real.exp := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact ae_restrict_of_forall_mem measurableSet_Ioo fun V hV => by simp [hV.2]
      rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hAw.le, integral_exp]
    have hright : ∫ V in Set.Ioc w V_star, (if V < w then Real.exp V else 0) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun V hV => by simp [not_lt.mpr hV.1.le]
    rw [hsplit, hleft, hright]; ring

/-- **Discrete Layer-Cake Upper Bound** expressing `M_{-1/2}^{hor}(T; δ) / N(T, 2T)` directly via
`∫ V in A..V_*, exp V * P_disc T {t | V < W_delta δ t} dV`. -/
theorem M_neg_half_hor_div_Ncount_le_layer_cake {T δ A V_star : ℝ}
    (hRH : RiemannHypothesis) (hδ : 0 < δ) (hAV : A ≤ V_star) (hN : 0 < Zeta23.Ncount T (2 * T))
    (hceil : ∀ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, W_delta δ ρ.im ≤ V_star) :
    M_neg_half_hor T δ / (Zeta23.Ncount T (2 * T) : ℝ) ≤
      Real.exp A + ∫ V in A..V_star, Real.exp V * P_disc T {t : ℝ | V < W_delta δ t} := by
  set Z := (Zeta23.zerosIn_finite T (2 * T)).toFinset
  have hN_pos : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) := Nat.cast_pos.mpr hN
  have hN_eq : (Zeta23.Ncount T (2 * T) : ℝ) = ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) := by
    rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]
    push_cast; rfl
  have hζ_ne : ∀ ρ ∈ Z, riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) ≠ 0 := by
    intro ρ _ h0
    by_cases hre1 : 1 / 2 + δ < 1
    · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I) :=
        ⟨h0, by simp; linarith, by simp; linarith⟩
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
      simp at hre; linarith
    · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hterm_int : ∀ ρ ∈ Z,
      IntegrableOn (fun V : ℝ => ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then Real.exp V else 0)) (Set.Ioc A V_star) volume := fun ρ _ => by
    refine Integrable.const_mul ?_ _
    have hmeas : Measurable (fun V : ℝ => if V < W_delta δ ρ.im then Real.exp V else 0) :=
      Measurable.ite measurableSet_Iio Real.continuous_exp.measurable measurable_const
    refine (Real.continuous_exp.integrableOn_Ioc).mono' hmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun V => by
      split_ifs
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      · simp [(Real.exp_pos _).le]
  have hterm_le : ∀ ρ ∈ Z,
      ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹ ≤
      ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) * Real.exp A +
      ∫ V in Set.Ioc A V_star, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then Real.exp V else 0) := fun ρ hρ => by
    have hinv_pos : 0 < ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (hζ_ne ρ hρ))
    have hexp_eq : ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹ =
        Real.exp (W_delta δ ρ.im) := (Real.exp_log hinv_pos).symm
    have hle_max : Real.exp (W_delta δ ρ.im) ≤ Real.exp (max A (W_delta δ ρ.im)) :=
      Real.exp_le_exp.mpr (le_max_right _ _)
    rw [hexp_eq, integral_const_mul, ← mul_add, ← intervalIntegral.integral_of_le hAV,
      ← exp_max_eq_add_intervalIntegral hAV (hceil ρ hρ)]
    exact mul_le_mul_of_nonneg_left hle_max (by positivity)
  have hsum_le := Finset.sum_le_sum hterm_le
  have hsum_int : ∀ S : Finset ℂ,
      (∀ ρ ∈ S, IntegrableOn (fun V : ℝ => ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then Real.exp V else 0)) (Set.Ioc A V_star) volume) →
      ∑ ρ ∈ S, ∫ V in Set.Ioc A V_star,
        ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
          (if V < W_delta δ ρ.im then Real.exp V else 0) =
      ∫ V in Set.Ioc A V_star, ∑ ρ ∈ S,
        ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
          (if V < W_delta δ ρ.im then Real.exp V else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a S ha ih =>
      intro hS
      rw [Finset.sum_insert ha, ih fun ρ hρ => hS ρ (Finset.mem_insert_of_mem hρ)]
      have hintS : ∀ T' : Finset ℂ,
          (∀ ρ ∈ T', IntegrableOn (fun V : ℝ => ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
            (if V < W_delta δ ρ.im then Real.exp V else 0)) (Set.Ioc A V_star) volume) →
          IntegrableOn (fun V : ℝ => ∑ ρ ∈ T',
            ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
              (if V < W_delta δ ρ.im then Real.exp V else 0)) (Set.Ioc A V_star) volume := by
        intro T'
        induction T' using Finset.induction_on with
        | empty => intro _; simp
        | @insert b S' hb ih' =>
          intro hT'
          have h1 := hT' b (Finset.mem_insert_self b S')
          have h2 := ih' fun ρ hρ => hT' ρ (Finset.mem_insert_of_mem hρ)
          have hadd : Integrable (fun V =>
              ((Zeta23.zeroMult b : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) * (if V < W_delta δ b.im then Real.exp V else 0) +
              ∑ ρ ∈ S', ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) * (if V < W_delta δ ρ.im then Real.exp V else 0))
              (volume.restrict (Set.Ioc A V_star)) := h1.add h2
          simp_rw [Finset.sum_insert hb]
          exact hadd
      rw [← integral_add (hS a (Finset.mem_insert_self a S)) (hintS S fun ρ hρ => hS ρ (Finset.mem_insert_of_mem hρ))]
      refine setIntegral_congr_fun measurableSet_Ioc fun V _ => ?_
      rw [Finset.sum_insert ha]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← hN_eq, div_self hN_pos.ne', one_mul,
    hsum_int Z hterm_int] at hsum_le
  have hlhs : ∑ ρ ∈ Z, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
      ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹ =
      M_neg_half_hor T δ / (Zeta23.Ncount T (2 * T) : ℝ) := by
    unfold M_neg_half_hor; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hrhs_fn : ∀ V : ℝ,
      (∑ ρ ∈ Z, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then Real.exp V else 0)) =
      Real.exp V * P_disc T {t : ℝ | V < W_delta δ t} := fun V => by
    unfold P_disc
    rw [Finset.sum_filter, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> ring
  rw [hlhs] at hsum_le
  rw [intervalIntegral.integral_of_le hAV]
  simp_rw [hrhs_fn] at hsum_le
  exact hsum_le

/-- Continuity of `t ↦ riemannZeta (1/2 + δ + i t)` on `[T, 2T]` for `T > 0`. -/
lemma continuousOn_zeta_line {T δ : ℝ} (hT : 0 < T) :
    ContinuousOn (fun t : ℝ => riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      (Set.Icc T (2 * T)) := by
  intro t ht
  have hne : (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith [ht.1]
  have hdiff : ContinuousAt riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
    (differentiableAt_riemannZeta hne).continuousAt
  have hlin : Continuous (fun u : ℝ => ((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  exact (hdiff.comp (f := fun u : ℝ => ((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)
    (hlin.continuousAt (x := t))).continuousWithinAt

/-- Extension of a `ContinuousOn` function on `[T, 2T]` by `0` outside is `Measurable`. -/
lemma measurable_indicator_of_continuousOn_Icc {T : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc T (2 * T))) :
    Measurable (Set.indicator (Set.Icc T (2 * T)) f) := by
  have hcont_sub : Continuous ((Set.Icc T (2 * T)).domRestrict f) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  have hmeas_sub : Measurable ((Set.Icc T (2 * T)).domRestrict f) := hcont_sub.measurable
  intro s hs
  have hpre : (Set.indicator (Set.Icc T (2 * T)) f) ⁻¹' s =
      ((Set.Icc T (2 * T) ∩ f ⁻¹' s) ∪ ((Set.Icc T (2 * T))ᶜ ∩ (fun _ : ℝ => (0 : ℝ)) ⁻¹' s)) := by
    ext x
    by_cases hx : x ∈ Set.Icc T (2 * T)
    · simp [hx]
    · simp [hx]
  rw [hpre]
  refine MeasurableSet.union ?_ (measurableSet_Icc.compl.inter (measurable_const hs))
  have h1 : MeasurableSet (((Set.Icc T (2 * T)).domRestrict f) ⁻¹' s) := hmeas_sub hs
  have h2 := (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr h1
  convert h2 using 1
  ext x; simp [and_comm]

/-- **Continuous Layer-Cake Upper Bound** expressing `I_{-1/2}(δ, T)` via
`∫ V in A..V_*, exp V * P_cont T {t | V < W_delta δ t} dV` by Fubini on `[T, 2T] × [A, V_*]`. -/
theorem I_neg_half_le_layer_cake {T δ A V_star : ℝ}
    (hRH : RiemannHypothesis) (hT : 0 < T) (hδ : 0 < δ) (hAV : A ≤ V_star)
    (hceil : ∀ t ∈ Set.Icc T (2 * T), W_delta δ t ≤ V_star) :
    I_neg_half δ T ≤
      Real.exp A + ∫ V in A..V_star, Real.exp V * P_cont T {t : ℝ | V < W_delta δ t} := by
  have hζ_ne : ∀ t ∈ Set.Icc T (2 * T),
      riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t _ h0
    by_cases hre1 : 1 / 2 + δ < 1
    · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
        ⟨h0, by simp; linarith, by simp; linarith⟩
      have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
      simp at hre; linarith
    · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hcont_inv : ContinuousOn (fun t : ℝ => ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)
      (Set.Icc T (2 * T)) :=
    (continuousOn_zeta_line hT).norm.inv₀ fun t ht => norm_ne_zero_iff.mpr (hζ_ne t ht)
  have hcont_W : ContinuousOn (W_delta δ) (Set.Icc T (2 * T)) :=
    hcont_inv.log fun t ht => (inv_pos.mpr (norm_pos_iff.mpr (hζ_ne t ht))).ne'
  have hcont_max : ContinuousOn (fun t : ℝ => Real.exp (max A (W_delta δ t))) (Set.Icc T (2 * T)) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.sup hcont_W)
  have hstep1 : I_neg_half δ T ≤ E_cont T (fun t => Real.exp (max A (W_delta δ t))) := by
    unfold I_neg_half E_cont
    rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T), ← integral_Icc_eq_integral_Ioc]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hcont_inv.integrableOn_Icc
      hcont_max.integrableOn_Icc measurableSet_Icc fun t ht => ?_) (by positivity)
    have hpos : 0 < ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (hζ_ne t ht))
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (le_max_right _ _)
  let W_ext : ℝ → ℝ := Set.indicator (Set.Icc T (2 * T)) (W_delta δ)
  have hmeas_W : Measurable W_ext := measurable_indicator_of_continuousOn_Icc hcont_W
  let F : ℝ × ℝ → ℝ := fun p => if p.2 < W_ext p.1 then Real.exp (min p.2 V_star) else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ (Real.continuous_exp.measurable.comp (measurable_snd.min measurable_const)) measurable_const
    exact measurableSet_lt measurable_snd (hmeas_W.comp measurable_fst)
  have hF_int : Integrable F ((volume.restrict (Set.Icc T (2 * T))).prod (volume.restrict (Set.Ioc A V_star))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc T (2 * T))) := ⟨by simp [Real.volume_Icc]⟩
    have : IsFiniteMeasure (volume.restrict (Set.Ioc A V_star)) := ⟨by simp [Real.volume_Ioc]⟩
    refine (integrable_const (Real.exp V_star)).mono' hF_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [F]
    split_ifs
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (min_le_right _ _)
    · simp [(Real.exp_pos _).le]
  have hE_eq : E_cont T (fun t => Real.exp (max A (W_delta δ t))) =
      Real.exp A + ∫ V in A..V_star, Real.exp V * P_cont T {t : ℝ | V < W_delta δ t} := by
    unfold E_cont
    have hcongr : ∫ t in Set.Icc T (2 * T), Real.exp (max A (W_delta δ t)) =
        ∫ t in Set.Icc T (2 * T), (Real.exp A + ∫ V in Set.Ioc A V_star, F (t, V)) := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [exp_max_eq_add_intervalIntegral hAV (hceil t ht), intervalIntegral.integral_of_le hAV]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun V hV => ?_
      simp only [F, W_ext, Set.indicator_of_mem ht, min_eq_left hV.2]
    rw [hcongr, integral_add (integrableOn_const measure_Icc_lt_top.ne) hF_int.integral_prod_left,
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
      show 2 * T - T = T by ring, mul_add, ← mul_assoc, one_div_mul_cancel hT.ne', one_mul,
      MeasureTheory.integral_integral_swap hF_int, intervalIntegral.integral_of_le hAV,
      ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun V hV => ?_
    unfold P_cont
    have hmeas_S : MeasurableSet {t : ℝ | V < W_ext t} :=
      measurableSet_lt measurable_const hmeas_W
    have hcongr_t : ∫ t in Set.Icc T (2 * T), F (t, V) =
        ∫ t in Set.Icc T (2 * T), Set.indicator {t : ℝ | V < W_ext t} (fun _ => Real.exp V) t := by
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      simp [F, min_eq_left hV.2, Set.indicator_apply]
    have hinter_eq : Set.Icc T (2 * T) ∩ {t : ℝ | V < W_ext t} =
        {t ∈ Set.Icc T (2 * T) | t ∈ {t : ℝ | V < W_delta δ t}} := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨ht, hlt⟩ => ⟨ht, by simpa [W_ext, Set.indicator_of_mem ht] using hlt⟩,
        fun ⟨ht, hlt⟩ => ⟨ht, by simpa [W_ext, Set.indicator_of_mem ht] using hlt⟩⟩
    rw [hcongr_t, setIntegral_indicator hmeas_S, setIntegral_const, smul_eq_mul, Measure.real,
      hinter_eq]
    ring
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: exact 1D layer-cake identity at `A = 0, V_* = 2, w = 1`. -/
example :
    Real.exp (max (0 : ℝ) 1) =
      Real.exp 0 + ∫ V in (0 : ℝ)..2, (if V < 1 then Real.exp V else 0) :=
  exp_max_eq_add_intervalIntegral (by norm_num) (by norm_num)

end MicroWindow.SeamC
