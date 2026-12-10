/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.HolomorphicProdTilt
import Mathlib.Tactic

/-!
# companion Large-Λ — Layer-Cake Split at `60 L_2` & Pointwise Majorization Helpers
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 1. Exact Layer-Cake Split at `M` (`exp (min w M)` + Tail Integral) -/

/-- Exact 1D identity: for `M ≤ V_*` and `w ≤ V_*`,
`exp w = exp (min w M) + ∫ V in M..V_*, if V < w then exp V else 0`. -/
lemma exp_eq_exp_min_add_intervalIntegral {M V_star w : ℝ} (hMV : M ≤ V_star) (hw : w ≤ V_star) :
    Real.exp w = Real.exp (min w M) + ∫ V in M..V_star, if V < w then Real.exp V else 0 := by
  by_cases hle : w ≤ M
  · rw [min_eq_left hle]
    have h0 : ∫ V in M..V_star, (if V < w then Real.exp V else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hMV]
      refine setIntegral_eq_zero_of_forall_eq_zero fun V hV => ?_
      have : ¬(V < w) := by linarith [hV.1]
      simp [this]
    linarith
  · push Not at hle
    rw [min_eq_right hle.le]
    have h := exp_max_eq_add_intervalIntegral hMV hw
    rwa [max_eq_right hle.le] at h

/-- Continuous layer-cake split at `M`:
`I_neg_half δ T ≤ E_cont T (fun t => exp (min (W_delta δ t) M)) + ∫ V in M..V_*, exp V * P_cont T {t | V < W_delta δ t}`. -/
lemma I_neg_half_le_min_add_tail {T δ M V_star : ℝ}
    (hRH : RiemannHypothesis) (hT : 0 < T) (hδ : 0 < δ) (hMV : M ≤ V_star)
    (hceil : ∀ t ∈ Set.Icc T (2 * T), W_delta δ t ≤ V_star) :
    I_neg_half δ T ≤
      E_cont T (fun t => Real.exp (min (W_delta δ t) M)) +
        ∫ V in M..V_star, Real.exp V * P_cont T {t : ℝ | V < W_delta δ t} := by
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
  have hcont_min : ContinuousOn (fun t : ℝ => Real.exp (min (W_delta δ t) M)) (Set.Icc T (2 * T)) :=
    Real.continuous_exp.comp_continuousOn (hcont_W.inf continuousOn_const)
  let W_ext : ℝ → ℝ := Set.indicator (Set.Icc T (2 * T)) (W_delta δ)
  have hmeas_W : Measurable W_ext := measurable_indicator_of_continuousOn_Icc hcont_W
  let F : ℝ × ℝ → ℝ := fun p => if p.2 < W_ext p.1 then Real.exp (min p.2 V_star) else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite ?_ (Real.continuous_exp.measurable.comp (measurable_snd.min measurable_const)) measurable_const
    exact measurableSet_lt measurable_snd (hmeas_W.comp measurable_fst)
  have hF_int : Integrable F ((volume.restrict (Set.Icc T (2 * T))).prod (volume.restrict (Set.Ioc M V_star))) := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc T (2 * T))) := ⟨by simp [Real.volume_Icc]⟩
    have : IsFiniteMeasure (volume.restrict (Set.Ioc M V_star)) := ⟨by simp [Real.volume_Ioc]⟩
    refine (integrable_const (Real.exp V_star)).mono' hF_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [F]; split_ifs
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (min_le_right _ _)
    · simp [(Real.exp_pos _).le]
  unfold I_neg_half E_cont
  rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T), ← integral_Icc_eq_integral_Ioc]
  have hcongr : ∫ t in Set.Icc T (2 * T), ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ =
      ∫ t in Set.Icc T (2 * T), (Real.exp (min (W_delta δ t) M) + ∫ V in Set.Ioc M V_star, F (t, V)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hpos : 0 < ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (hζ_ne t ht))
    rw [← Real.exp_log hpos]
    change Real.exp (W_delta δ t) = _
    rw [exp_eq_exp_min_add_intervalIntegral hMV (hceil t ht), intervalIntegral.integral_of_le hMV]
    congr 1
    refine setIntegral_congr_fun (μ := (volume : Measure ℝ)) measurableSet_Ioc fun V hV => ?_
    simp only [F, W_ext, Set.indicator_of_mem ht, min_eq_left hV.2]
  rw [hcongr, integral_add hcont_min.integrableOn_Icc hF_int.integral_prod_left, mul_add,
    MeasureTheory.integral_integral_swap hF_int, intervalIntegral.integral_of_le hMV]
  have htail_eq : (1 / T) * ∫ V in Set.Ioc M V_star, ∫ t in Set.Icc T (2 * T), F (t, V) =
      ∫ V in Set.Ioc M V_star, Real.exp V * P_cont T {t : ℝ | V < W_delta δ t} := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun V hV => ?_
    unfold P_cont
    have hmeas_S : MeasurableSet {t : ℝ | V < W_ext t} := measurableSet_lt measurable_const hmeas_W
    have hcongr_t : ∫ t in Set.Icc T (2 * T), F (t, V) =
        ∫ t in Set.Icc T (2 * T), Set.indicator {t : ℝ | V < W_ext t} (fun _ => Real.exp V) t := by
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      simp [F, min_eq_left hV.2, Set.indicator_apply]
    have hinter_eq : Set.Icc T (2 * T) ∩ {t : ℝ | V < W_ext t} =
        {t ∈ Set.Icc T (2 * T) | t ∈ {t : ℝ | V < W_delta δ t}} := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨ht, hlt⟩ => ⟨ht, by simpa [W_ext, Set.indicator_of_mem ht] using hlt⟩,
        fun ⟨ht, hlt⟩ => ⟨ht, by simpa [W_ext, Set.indicator_of_mem ht] using hlt⟩⟩
    rw [hcongr_t, setIntegral_indicator hmeas_S, setIntegral_const, smul_eq_mul, Measure.real, hinter_eq]
    ring
  rw [htail_eq]

/-- Discrete layer-cake split at `M`:
`M_neg_half_hor T δ / Ncount T (2 * T) ≤ E_disc T (fun t => exp (min (W_delta δ t) M)) + ∫ V in M..V_*, exp V * P_disc T {t | V < W_delta δ t}`. -/
lemma M_neg_half_hor_div_Ncount_le_min_add_tail {T δ M V_star : ℝ}
    (hRH : RiemannHypothesis) (hδ : 0 < δ) (hMV : M ≤ V_star) (hN : 0 < Zeta23.Ncount T (2 * T))
    (hceil : ∀ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, W_delta δ ρ.im ≤ V_star) :
    M_neg_half_hor T δ / (Zeta23.Ncount T (2 * T) : ℝ) ≤
      E_disc T (fun t => Real.exp (min (W_delta δ t) M)) +
        ∫ V in M..V_star, Real.exp V * P_disc T {t : ℝ | V < W_delta δ t} := by
  set Z := (Zeta23.zerosIn_finite T (2 * T)).toFinset
  have hN_pos : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) := Nat.cast_pos.mpr hN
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
        (if V < W_delta δ ρ.im then Real.exp V else 0)) (Set.Ioc M V_star) volume := fun ρ _ => by
    refine Integrable.const_mul ?_ _
    have hmeas : Measurable (fun V : ℝ => if V < W_delta δ ρ.im then Real.exp V else 0) :=
      Measurable.ite measurableSet_Iio Real.continuous_exp.measurable measurable_const
    refine (Real.continuous_exp.integrableOn_Ioc).mono' hmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun V => by
      split_ifs
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      · simp [(Real.exp_pos _).le]
  have hterm_eq : ∀ ρ ∈ Z,
      ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹ =
      ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) * Real.exp (min (W_delta δ ρ.im) M) +
      ∫ V in Set.Ioc M V_star, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then Real.exp V else 0) := fun ρ hρ => by
    have hinv_pos : 0 < ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (hζ_ne ρ hρ))
    rw [← Real.exp_log hinv_pos]
    change _ * Real.exp (W_delta δ ρ.im) = _
    rw [exp_eq_exp_min_add_intervalIntegral hMV (hceil ρ hρ), intervalIntegral.integral_of_le hMV,
      integral_const_mul, mul_add]
  have hsum_int : ∀ S : Finset ℂ,
      (∀ ρ ∈ S, IntegrableOn (fun V : ℝ => ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then Real.exp V else 0)) (Set.Ioc M V_star) volume) →
      IntegrableOn (fun V : ℝ => ∑ ρ ∈ S,
        ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
          (if V < W_delta δ ρ.im then Real.exp V else 0)) (Set.Ioc M V_star) volume ∧
      ∑ ρ ∈ S, ∫ V in Set.Ioc M V_star,
        ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
          (if V < W_delta δ ρ.im then Real.exp V else 0) =
      ∫ V in Set.Ioc M V_star, ∑ ρ ∈ S,
        ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
          (if V < W_delta δ ρ.im then Real.exp V else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp⟩
    | @insert a S ha ih =>
      intro hS
      obtain ⟨hintS, heqS⟩ := ih fun ρ hρ => hS ρ (Finset.mem_insert_of_mem hρ)
      have ha_int := hS a (Finset.mem_insert_self a S)
      have hfun : (fun V : ℝ => ∑ ρ ∈ insert a S,
          ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
            (if V < W_delta δ ρ.im then Real.exp V else 0)) =
          fun V => (((Zeta23.zeroMult a : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
            (if V < W_delta δ a.im then Real.exp V else 0)) +
            ∑ ρ ∈ S, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
              (if V < W_delta δ ρ.im then Real.exp V else 0) := by
        ext V; rw [Finset.sum_insert ha]
      refine ⟨hfun ▸ ha_int.add hintS, ?_⟩
      rw [Finset.sum_insert ha, heqS, hfun, integral_add ha_int hintS]
  have hlhs : M_neg_half_hor T δ / (Zeta23.Ncount T (2 * T) : ℝ) =
      ∑ ρ ∈ Z, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹ := by
    unfold M_neg_half_hor; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hfirst : ∑ ρ ∈ Z, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
      Real.exp (min (W_delta δ ρ.im) M) = E_disc T (fun t => Real.exp (min (W_delta δ t) M)) := by
    unfold E_disc; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hrhs_fn : ∀ V : ℝ,
      (∑ ρ ∈ Z, ((Zeta23.zeroMult ρ : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) *
        (if V < W_delta δ ρ.im then Real.exp V else 0)) =
      Real.exp V * P_disc T {t : ℝ | V < W_delta δ t} := fun V => by
    unfold P_disc; rw [Finset.sum_filter, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => by simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
  rw [hlhs, Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, hfirst, (hsum_int Z hterm_int).2,
    intervalIntegral.integral_of_le hMV]
  simp_rw [hrhs_fn]; exact le_rfl

/-! ## 2. Pointwise Majorization of `exp (min (W_δ) (60 L_2))` & Moment Tail Decay -/

/-- Holomorphic indicator inequality for `z : ℂ` with `‖z‖ ≤ V / 4` (`1 ≤ V`):
`exp (2 * z.re) ≤ 4 * ‖truncExp ⌊2 * V⌋₊ z‖ ^ 2`. -/
lemma exp_two_re_le_four_norm_truncExp_sq {V : ℝ} (hV : 1 ≤ V) {z : ℂ} (hz : ‖z‖ ≤ V / 4) :
    Real.exp (2 * z.re) ≤ 4 * ‖truncExp ⌊2 * V⌋₊ z‖ ^ 2 := by
  have hrem := (truncExp_sub_exp_norm_le hV hz).trans (seam_c_case_a_slope_and_taylor.2 V hV)
  have hge_neg : -(V / 4) ≤ z.re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1; linarith
  have hexp_ge : Real.exp (-V / 4) ≤ ‖Complex.exp z‖ := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (by linarith)
  have hhalf : ‖Complex.exp z‖ ≤ 2 * ‖truncExp ⌊2 * V⌋₊ z‖ := by
    have htri : ‖Complex.exp z‖ - ‖truncExp ⌊2 * V⌋₊ z‖ ≤ ‖Complex.exp z - truncExp ⌊2 * V⌋₊ z‖ :=
      norm_sub_norm_le _ _
    linarith
  have hsq : ‖Complex.exp z‖ ^ 2 ≤ (2 * ‖truncExp ⌊2 * V⌋₊ z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hhalf 2
  rw [Complex.norm_exp, ← Real.exp_nat_mul] at hsq
  have h2 : ((2 : ℕ) : ℝ) * z.re = 2 * z.re := by norm_num
  rw [h2] at hsq; linarith

/-- Pointwise decomposition of `exp (min (W_delta δ t) (60 L_2 T))` on `[T, 2T]` into continuous
`2q`-th powers of `P_{x_big}`, `Q_{sq, > 100}`, and the holomorphic product tilt `E_N(½ P) * E_N(½ Q)`. -/
lemma exp_min_W_delta_pointwise_le {C_big T δ t : ℝ} (_hRH : RiemannHypothesis)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2) (ht : t ∈ Set.Icc T (2 * T))
    (hW : W_delta δ t ≤
      (P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        Q_sq_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re + C_big)
    (q : ℕ) :
    let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let N := ⌊240 * L_2 T⌋₊
    let Q_gt : ℂ := ∑ p ∈ primeIoc 100 (Real.sqrt (x_big T)),
      c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)
    Real.exp (min (W_delta δ t) (60 * L_2 T)) ≤
      (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * ‖P_x (x_big T) δ s‖ ^ (2 * q) +
      (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * ‖Q_gt‖ ^ (2 * q) +
      (16 * Real.exp (C_big + 600)) *
        ‖truncExp N ((1 / 2 : ℂ) * P_x (x_big T) δ s) * truncExp N ((1 / 2 : ℂ) * Q_gt)‖ ^ 2 := by
  intro s N Q_gt
  obtain ⟨hT_pos, _, hL2_pos, _, hL2_huge, _, _, _, _, _, hx2, _⟩ := large_lambda_tower_L3 hT
  obtain ⟨hδ_pos, _, _, _, hZ1, _, _⟩ := large_lambda_Z_and_err_le hT hδ_lb hδ_ub ht
  have h60_pos : 0 < 60 * L_2 T := by positivity
  have hnn1 : 0 ≤ (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * ‖P_x (x_big T) δ s‖ ^ (2 * q) := by positivity
  have hnn2 : 0 ≤ (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * ‖Q_gt‖ ^ (2 * q) := by positivity
  have hnn3 : 0 ≤ (16 * Real.exp (C_big + 600)) *
      ‖truncExp N ((1 / 2 : ℂ) * P_x (x_big T) δ s) * truncExp N ((1 / 2 : ℂ) * Q_gt)‖ ^ 2 := by positivity
  by_cases hP : 60 * L_2 T < ‖P_x (x_big T) δ s‖
  · have hpow : (60 * L_2 T) ^ (2 * q) ≤ ‖P_x (x_big T) δ s‖ ^ (2 * q) :=
      pow_le_pow_left₀ h60_pos.le hP.le _
    have hge1 : Real.exp (60 * L_2 T) ≤ (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * ‖P_x (x_big T) δ s‖ ^ (2 * q) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos h60_pos _)]
      exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    have hmin : Real.exp (min (W_delta δ t) (60 * L_2 T)) ≤ Real.exp (60 * L_2 T) :=
      Real.exp_le_exp.mpr (min_le_right _ _)
    linarith
  · by_cases hQ : 60 * L_2 T < ‖Q_gt‖
    · have hpow : (60 * L_2 T) ^ (2 * q) ≤ ‖Q_gt‖ ^ (2 * q) :=
        pow_le_pow_left₀ h60_pos.le hQ.le _
      have hge1 : Real.exp (60 * L_2 T) ≤ (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * ‖Q_gt‖ ^ (2 * q) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos h60_pos _)]
        exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      have hmin : Real.exp (min (W_delta δ t) (60 * L_2 T)) ≤ Real.exp (60 * L_2 T) :=
        Real.exp_le_exp.mpr (min_le_right _ _)
      linarith
    · push Not at hP hQ
      -- Split `Q_sq_x` into `p ≤ 100` (norm `≤ 600`) + `Q_gt` (`100 < p ≤ √x_big`)
      have hQ_split : Q_sq_x (x_big T) δ s =
          (∑ p ∈ primeSet (min (100 : ℝ) (Real.sqrt (x_big T))),
            c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)) + Q_gt := by
        unfold Q_sq_x Q_gt
        have hpart : primeSet (Real.sqrt (x_big T)) =
            primeSet (min (100 : ℝ) (Real.sqrt (x_big T))) ∪ primeIoc 100 (Real.sqrt (x_big T)) := by
          ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          have hfl : ⌊min (100 : ℝ) (Real.sqrt (x_big T))⌋₊ = min 100 ⌊Real.sqrt (x_big T)⌋₊ := by
            rcases le_total (100 : ℝ) (Real.sqrt (x_big T)) with h | h
            · rw [min_eq_left h, Nat.floor_ofNat, min_eq_left (Nat.le_floor (by norm_cast))]
            · rw [min_eq_right h, min_eq_right (Nat.floor_le_of_le (by norm_cast))]
          rw [hfl, Nat.floor_ofNat]
          constructor
          · rintro ⟨⟨h2, hle⟩, hpr⟩
            by_cases h100 : p ≤ 100
            · exact Or.inl ⟨⟨h2, le_min h100 hle⟩, hpr⟩
            · exact Or.inr ⟨⟨by omega, hle⟩, hpr⟩
          · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨h100, hle⟩, hpr⟩)
            · exact ⟨⟨h2, hle.trans (min_le_right _ _)⟩, hpr⟩
            · exact ⟨⟨hpr.two_le, hle⟩, hpr⟩
        have hdisj : Disjoint (primeSet (min (100 : ℝ) (Real.sqrt (x_big T))))
            (primeIoc 100 (Real.sqrt (x_big T))) := Finset.disjoint_left.mpr fun p h1 h2 => by
          have hfl : ⌊min (100 : ℝ) (Real.sqrt (x_big T))⌋₊ = min 100 ⌊Real.sqrt (x_big T)⌋₊ := by
            rcases le_total (100 : ℝ) (Real.sqrt (x_big T)) with h | h
            · rw [min_eq_left h, Nat.floor_ofNat, min_eq_left (Nat.le_floor (by norm_cast))]
            · rw [min_eq_right h, min_eq_right (Nat.floor_le_of_le (by norm_cast))]
          have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
          rw [hfl] at a; rw [Nat.floor_ofNat] at b
          have := a.trans (min_le_left _ _); omega
        rw [hpart, Finset.sum_union hdisj]
      have hQsm : (∑ p ∈ primeSet (min (100 : ℝ) (Real.sqrt (x_big T))),
          c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)).re ≤ 600 := by
        have h1 := (Complex.re_le_norm _).trans (norm_Q_sq_small_le (M := 100) hx2 hδ_pos hZ1 t)
        exact h1.trans (by norm_num)
      have hW_bd : W_delta δ t ≤ (P_x (x_big T) δ s).re + Q_gt.re + (C_big + 600) := by
        rw [hQ_split, Complex.add_re, Complex.add_re] at hW; linarith
      have hV1 : 1 ≤ 120 * L_2 T := by linarith only [hL2_huge]
      have hN_eq : N = ⌊2 * (120 * L_2 T)⌋₊ := by dsimp only [N]; congr 1; ring
      have hP_half : ‖(1 / 2 : ℂ) * P_x (x_big T) δ s‖ ≤ (120 * L_2 T) / 4 := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]; linarith
      have hQ_half : ‖(1 / 2 : ℂ) * Q_gt‖ ≤ (120 * L_2 T) / 4 := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]; linarith
      have hEP := exp_two_re_le_four_norm_truncExp_sq hV1 hP_half
      have hEQ := exp_two_re_le_four_norm_truncExp_sq hV1 hQ_half
      rw [← hN_eq] at hEP hEQ
      have hreP : 2 * ((1 / 2 : ℂ) * P_x (x_big T) δ s).re = (P_x (x_big T) δ s).re := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]; ring
      have hreQ : 2 * ((1 / 2 : ℂ) * Q_gt).re = Q_gt.re := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]; ring
      rw [hreP] at hEP; rw [hreQ] at hEQ
      have hmain : Real.exp (min (W_delta δ t) (60 * L_2 T)) ≤
          (16 * Real.exp (C_big + 600)) *
            ‖truncExp N ((1 / 2 : ℂ) * P_x (x_big T) δ s) * truncExp N ((1 / 2 : ℂ) * Q_gt)‖ ^ 2 := by
        calc Real.exp (min (W_delta δ t) (60 * L_2 T))
            ≤ Real.exp (W_delta δ t) := Real.exp_le_exp.mpr (min_le_left _ _)
          _ ≤ Real.exp ((P_x (x_big T) δ s).re + Q_gt.re + (C_big + 600)) := Real.exp_le_exp.mpr hW_bd
          _ = Real.exp (C_big + 600) * (Real.exp (P_x (x_big T) δ s).re * Real.exp Q_gt.re) := by
              rw [Real.exp_add, Real.exp_add]; ring
          _ ≤ Real.exp (C_big + 600) *
                ((4 * ‖truncExp N ((1 / 2 : ℂ) * P_x (x_big T) δ s)‖ ^ 2) *
                 (4 * ‖truncExp N ((1 / 2 : ℂ) * Q_gt)‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hEP hEQ (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
          _ = (16 * Real.exp (C_big + 600)) *
                ‖truncExp N ((1 / 2 : ℂ) * P_x (x_big T) δ s) * truncExp N ((1 / 2 : ℂ) * Q_gt)‖ ^ 2 := by
              rw [norm_mul, mul_pow]; ring
      linarith

/-- Moment ratio decay at `q = ⌊100 * L_2 T⌋₊`: for `σ² ≤ 2 * L_2 T`,
`(exp(60 L_2 T) / (60 L_2 T)^{2q}) * q! * (σ²)^q ≤ 1`. -/
lemma large_lambda_tail_ratio_le_one {T σsq : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) (hσ0 : 0 ≤ σsq) (hσ : σsq ≤ 2 * L_2 T) :
    let q := ⌊100 * L_2 T⌋₊
    (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * ((Nat.factorial q : ℝ) * σsq ^ q) ≤ 1 := by
  intro q
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  have hq_le : (q : ℝ) ≤ 100 * L_2 T := Nat.floor_le (by positivity)
  have hq_ge : 100 * L_2 T - 1 ≤ (q : ℝ) := by linarith [Nat.lt_floor_add_one (100 * L_2 T)]
  have hq_ge60 : 60 * L_2 T ≤ (q : ℝ) := by linarith only [hL2_huge, hq_ge]
  have hfac : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
  have hbase : (q : ℝ) * σsq / (60 * L_2 T) ^ 2 ≤ 1 / 18 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (q : ℝ) * σsq ≤ (100 * L_2 T) * (2 * L_2 T) := mul_le_mul hq_le hσ hσ0 (by positivity)
    nlinarith [sq_nonneg (L_2 T)]
  have hpow_eq : ((q : ℝ) ^ q * σsq ^ q) / (60 * L_2 T) ^ (2 * q) = ((q : ℝ) * σsq / (60 * L_2 T) ^ 2) ^ q := by
    rw [← mul_pow, pow_mul, ← div_pow]
  have h18_le : (1 / 18 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  calc (Real.exp (60 * L_2 T) / (60 * L_2 T) ^ (2 * q)) * ((Nat.factorial q : ℝ) * σsq ^ q)
      ≤ Real.exp (60 * L_2 T) * (((q : ℝ) ^ q * σsq ^ q) / (60 * L_2 T) ^ (2 * q)) := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfac (pow_nonneg hσ0 q)) (by positivity)) (Real.exp_pos _).le
    _ = Real.exp (60 * L_2 T) * ((q : ℝ) * σsq / (60 * L_2 T) ^ 2) ^ q := by rw [hpow_eq]
    _ ≤ Real.exp (60 * L_2 T) * (Real.exp (-1)) ^ q :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hbase.trans h18_le) q) (Real.exp_pos _).le
    _ = Real.exp (60 * L_2 T - (q : ℝ)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hq_ge60])
    _ = 1 := Real.exp_zero

/-- Length check `⌊x_big T⌋₊ ^ (2 * q) ≤ T / (L_T T)^4` at `q = ⌊100 * L_2 T⌋₊`. -/
lemma xbig_pow_2q_le_div_L4 {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    ((⌊x_big T⌋₊ ^ (2 * ⌊100 * L_2 T⌋₊) : ℕ) : ℝ) ≤ T / (L_T T) ^ 4 := by
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, hlogx, _, _, hx2, _⟩ := large_lambda_tower_L3 hT
  set B := ⌊x_big T⌋₊
  set q := ⌊100 * L_2 T⌋₊
  have hB1 : 1 ≤ B := Nat.le_floor (by norm_cast; linarith)
  have hpos : (0 : ℝ) < ((B ^ (2 * q) : ℕ) : ℝ) := by exact_mod_cast pow_pos hB1 (2 * q)
  rw [le_div_iff₀ (pow_pos hLT_pos 4)]
  have hlog1 : Real.log ((B ^ (2 * q) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * L_T T := by
    have hB_le : (B : ℝ) ≤ x_big T := Nat.floor_le (by linarith)
    have hpow_le : ((B ^ (2 * q) : ℕ) : ℝ) ≤ (x_big T) ^ (2 * q) := by
      push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le (2 * q)
    have hq_le : (q : ℝ) ≤ 100 * L_2 T := Nat.floor_le (by positivity)
    calc Real.log ((B ^ (2 * q) : ℕ) : ℝ) ≤ Real.log ((x_big T) ^ (2 * q)) := Real.log_le_log hpos hpow_le
      _ = (2 * (q : ℝ)) * Real.log (x_big T) := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (200 * L_2 T) * (L_T T / (L_2 T) ^ 12) := by rw [hlogx]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (200 / (L_2 T) ^ 11) * L_T T := by field_simp [hL2_pos.ne']
      _ ≤ (1 / 2 : ℝ) * L_T T := by
          refine mul_le_mul_of_nonneg_right ?_ hLT_pos.le
          rw [div_le_iff₀ (pow_pos hL2_pos 11)]
          have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
          have h2 : L_2 T ≤ (L_2 T) ^ 11 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 11)
          linarith only [hL2_huge, h2]
  have hlog2 : Real.log ((L_T T) ^ 4) ≤ (1 / 2 : ℝ) * L_T T := by
    rw [Real.log_pow]; change 4 * L_2 T ≤ (1 / 2 : ℝ) * L_T T
    have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
    have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 31 := pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 31)
    nlinarith only [hL2_huge, h2, hL2_31]
  have hsum : Real.log (((B ^ (2 * q) : ℕ) : ℝ) * (L_T T) ^ 4) ≤ Real.log T := by
    rw [Real.log_mul hpos.ne' (pow_pos hLT_pos 4).ne']; unfold L_T at hlog1 hlog2 ⊢; linarith only [hlog1, hlog2]
  have h2 := Real.exp_le_exp.mpr hsum
  rwa [Real.exp_log (mul_pos hpos (pow_pos hLT_pos 4)), Real.exp_log hT_pos] at h2


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `exp_eq_exp_min_add_intervalIntegral` at `M = 0, V_* = 2, w = 1` and
`exp_two_re_le_four_norm_truncExp_sq` at `V = 1, z = 0`. -/
example :
    Real.exp 1 = Real.exp (min 1 0) + ∫ V in (0 : ℝ)..2, (if V < 1 then Real.exp V else 0) ∧
    Real.exp (2 * (0 : ℂ).re) ≤ 4 * ‖truncExp ⌊2 * (1 : ℝ)⌋₊ (0 : ℂ)‖ ^ 2 :=
  ⟨exp_eq_exp_min_add_intervalIntegral (by norm_num) (by norm_num),
   exp_two_re_le_four_norm_truncExp_sq (V := 1) le_rfl (by norm_num)⟩

end MicroWindow.LargeLambda
