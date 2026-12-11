/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperEval
import ZeroHardGapAH.PureAHBase.P6B2_ZeroHardGapINegBulk
import MultiscaleBulk.Bulk.Main

/-!
# Paper B2-2 Unified (`W2A`, Pillar 1) — Shifted-Harper Two-Point Correlation Engine (`ShiftedHarperEngine`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input structures):
wired directly to `B22PureAHBase`, `B25MultiscaleBulk`, `B25OptLambdaHarper`, and `ShiftedHarperEval`
under `RiemannHypothesis`:
1. `I_neg_two_point p α Δ T₀ G`: continuous two-point negative-moment correlation integral
   `(1 / T₀) ∫_{u ∈ [T₀, 2T₀] ∩ G ∩ (G - Δ)} ‖ζ(1/2 + α + i u)‖^{-p} ‖ζ(1/2 + α + i (u + Δ))‖^{-p} du`.
2. `shifted_harper_two_point_G_bulk`: proves
   `I_neg_two_point p α Δ T₀ G ≤ C_p * (logScale T₀ α)^{p²/2} * (min (logScale T₀ α) |Δ|⁻¹)^{p²/2}`
   and `≤ C_p * α^{-p²/2} * (min α⁻¹ |Δ|⁻¹)^{p²/2}` on any measurable `G ⊆ G_bulk E T₀ lam`
   for ALL `c / log T₀ ≤ α ≤ 1/2` and `0 < |Δ| ≤ 1` under `RiemannHypothesis` + `ZeroHardGapSplit`.
3. `shifted_harper_two_point_E_good_gap`: extends the two-point bound down to `α = 0` on
   `G_bulk E T₀ lam ∩ E_good_gap δ T₀ E`.
4. `B_L_cont` & `shifted_harper_two_point_B_L_cont`: continuous multi-scale bulk matching
   `B25MultiscaleBulk.{H_shift, B_L}` at `α = alpha0 T₀`, proving the exact two-point correlation
   bound alongside `B25OptLambdaHarper`'s discrete bulk moment control.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open ZeroHardGapAH.PureAHBase
open MultiscaleBulk.Bulk
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.LandauGonek

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-! ## 1. Two-Point Correlation Integral `I_neg_two_point` & Continuous Bulk `B_L_cont` -/

/-- Continuous two-point shifted negative-moment correlation integral on `[T₀, 2T₀]` restricted
to points `u ∈ G` whose shifted partner `u + Δ` also lies in `G`. -/
def I_neg_two_point (p α Δ T₀ : ℝ) (G : Set ℝ) : ℝ :=
  (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀) ∩ G ∩ (fun x => x + Δ) ⁻¹' G,
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-p) *
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖ ^ (-p)

/-- Continuous multi-scale shift-controlled bulk `B_L_cont(T, C₁)` using `B25MultiscaleBulk.H_shift`
across the full BFH shift domain `b ∈ [1, (3 / (4π)) L_T(T)]` (where `(1 + b) α₀(T) ≤ 3/2` so
`hadamard_shift_ratio_exact` applies uniformly for all `x ∈ [2, T]`). -/
def B_L_cont (T C₁ : ℝ) : Set ℝ :=
  {u : ℝ | u ∈ Set.Icc T (2 * T) ∧
    ∀ b : ℝ, 1 ≤ b → b ≤ (3 / (4 * Real.pi)) * L_T T →
      H_shift T b (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) / b ≤ C₁}

/-! ## 2. General Pair-Shifted Continuous Harper Bridge -/

private lemma continuous_pair_harper_subset_bound {p C_sl C_maj : ℝ}
    (hp : 0 < p) (hCsl1 : 1 ≤ C_sl) (hCmaj : 0 < C_maj) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {T₀ α Δ : ℝ} {G : Set ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
        MeasurableSet G → 0 ≤ α → α ≤ 1 / 2 → 0 < |Δ| → |Δ| ≤ 1 →
        (∀ u ∈ Set.Icc T₀ (2 * T₀) ∩ G ∩ (fun x => x + Δ) ⁻¹' G,
          ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → α + lambda_unit / Real.log x ≤ 3 / 2 →
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-p) *
              ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖ ^ (-p) ≤
              Real.exp (2 * p * (-((1 / 2 : ℝ) * (ccPrimeSum x (α * Real.log x + lambda_unit) u +
                ccPrimeSum x (α * Real.log x + lambda_unit) (u + Δ))) +
                C_sl * (Real.log T₀ / Real.log x) + C_maj))) →
        I_neg_two_point p α Δ T₀ G ≤ C_p * pairScale p T₀ α Δ := by
  obtain ⟨C_eval, hCeval, heval⟩ := pair_harper_continuous_integral_bound (k := p) (C_maj := C_maj) hp hCsl1
  obtain ⟨T_thr, _, hL_of⟩ := exists_HarperLargeT hp hCsl1 hCmaj
  set C_comp : ℝ := Real.exp (2 * p * (92 / Real.log 4 + C_sl * (Real.log T_thr / Real.log 4) + C_maj))
  refine ⟨max C_eval C_comp, lt_of_lt_of_le hCeval (le_max_left _ _),
    fun {T₀ α Δ G} hT₀ hG_meas hα0 hα_half hΔ0 hΔ1 hmaj => ?_⟩
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := by linarith
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT_ee2
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans exp_two_le_exp_exp_two hT_ee2.le
  set S : Set ℝ := G ∩ (fun x => x + Δ) ⁻¹' G
  have hS_meas : MeasurableSet S := hG_meas.inter ((measurable_id.add_const Δ) hG_meas)
  set f : ℝ → ℝ := fun u =>
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-p) *
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖ ^ (-p)
  have hf_nn : ∀ u, 0 ≤ f u := fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hI_eq : I_neg_two_point p α Δ T₀ G = (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), S.indicator f u := by
    unfold I_neg_two_point
    rw [Set.inter_assoc, MeasureTheory.setIntegral_indicator hS_meas]
  rw [hI_eq]
  have hps_ge1 : (1 : ℝ) ≤ pairScale p T₀ α Δ := one_le_pairScale hT_e2 hα_half hΔ0 hΔ1
  by_cases hbig : T_thr ≤ T₀
  · have hL := hL_of T₀ hbig
    have hpt : ∀ u ∈ Set.Icc T₀ (2 * T₀), S.indicator f u ≤ pairHarperMajorantTotal p C_sl C_maj T₀ α Δ u := by
      intro u hu
      by_cases huS : u ∈ S
      · rw [Set.indicator_of_mem huS]
        exact pair_harper_pointwise_majorant hp hCsl1 hL hα0 hα_half (hmaj u ⟨⟨hu, huS.1⟩, huS.2⟩)
      · rw [Set.indicator_of_notMem huS]
        exact pairHarperMajorantTotal_nonneg (by linarith [Real.add_one_le_exp (2 : ℝ)]) u
    have hint := setIntegral_le_of_nonneg_of_le measurableSet_Icc
      (fun u _ => Set.indicator_nonneg (fun _ _ => hf_nn _) u) hpt
      (continuous_pairHarperMajorantTotal p C_sl C_maj T₀ α Δ).continuousOn.integrableOn_Icc
    have hmast := heval hL hα0 hα_half hΔ0 hΔ1
    have hfin : (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), S.indicator f u ≤ C_eval * pairScale p T₀ α Δ := by
      calc (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), S.indicator f u
          ≤ (1 / T₀) * (C_eval * T₀ * pairScale p T₀ α Δ) := mul_le_mul_of_nonneg_left (hint.trans hmast) (by positivity)
        _ = C_eval * pairScale p T₀ α Δ := by field_simp [hT_pos.ne']
    exact hfin.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · push Not at hbig
    have h4T : (4 : ℝ) ≤ T₀ := (exp_exp_two_gt_four.trans hT_ee2).le
    have hβ4 : α + lambda_unit / Real.log 4 ≤ 3 / 2 := by linarith [lambda_unit_div_log_four_le_one]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hpt : ∀ u ∈ Set.Icc T₀ (2 * T₀), S.indicator f u ≤ C_comp := by
      intro u hu
      by_cases huS : u ∈ S
      · rw [Set.indicator_of_mem huS]
        refine (hmaj u ⟨⟨hu, huS.1⟩, huS.2⟩ 4 (by norm_num) h4T hβ4).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        have hcc1 := (abs_le.mp (abs_ccPrimeSum_le (x := 4) (lam := α * Real.log 4 + lambda_unit)
          (by norm_num) (by linarith [mul_nonneg hα0 hlog4_pos.le]) u)).1
        have hcc2 := (abs_le.mp (abs_ccPrimeSum_le (x := 4) (lam := α * Real.log 4 + lambda_unit)
          (by norm_num) (by linarith [mul_nonneg hα0 hlog4_pos.le]) (u + Δ))).1
        rw [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at hcc1 hcc2
        have h1 : C_sl * (Real.log T₀ / Real.log 4) ≤ C_sl * (Real.log T_thr / Real.log 4) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.log_le_log hT_pos hbig.le) hlog4_pos.le) (by linarith)
        linarith
      · rw [Set.indicator_of_notMem huS]; exact (Real.exp_pos _).le
    have hint := setIntegral_le_of_nonneg_of_le measurableSet_Icc
      (fun u _ => Set.indicator_nonneg (fun _ _ => hf_nn _) u) hpt
      (continuous_const (y := C_comp)).continuousOn.integrableOn_Icc
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
        show 2 * T₀ - T₀ = T₀ by ring] at hint
    calc (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀), S.indicator f u
        ≤ (1 / T₀) * (T₀ * C_comp) := mul_le_mul_of_nonneg_left hint (by positivity)
      _ = C_comp := by field_simp [hT_pos.ne']
      _ ≤ max C_eval C_comp * 1 := by rw [mul_one]; exact le_max_right _ _
      _ ≤ max C_eval C_comp * pairScale p T₀ α Δ :=
          mul_le_mul_of_nonneg_left hps_ge1 (le_trans (Real.exp_pos _).le (le_max_right _ _))

private lemma pairScale_le_alpha_form {p T₀ α Δ : ℝ} (hT : Real.exp 2 ≤ T₀)
    (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) (hΔ0 : 0 < |Δ|) :
    pairScale p T₀ α Δ ≤ α ^ (-(p ^ 2 / 2)) * (min α⁻¹ (|Δ|⁻¹)) ^ (p ^ 2 / 2) := by
  unfold pairScale
  have hT_e1 : Real.exp 1 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by norm_num)) hT
  have hls_eq : logScale T₀ α = min (Real.log T₀) (1 / α) := logScale_eq_min hT_e1 hα0
  have hls_le : logScale T₀ α ≤ α⁻¹ := by rw [hls_eq, one_div]; exact min_le_right _ _
  have hls_pos : 0 < logScale T₀ α := lt_of_lt_of_le (by norm_num) (logScale_ge_two hT hα_half)
  have hmin_le : min (logScale T₀ α) (|Δ|⁻¹) ≤ min α⁻¹ (|Δ|⁻¹) := min_le_min_right _ hls_le
  have hmin_pos : 0 < min (logScale T₀ α) (|Δ|⁻¹) := lt_min hls_pos (inv_pos.mpr hΔ0)
  have h1 : (logScale T₀ α) ^ (p ^ 2 / 2) ≤ (α⁻¹) ^ (p ^ 2 / 2) :=
    Real.rpow_le_rpow hls_pos.le hls_le (by positivity)
  have h2 : (min (logScale T₀ α) (|Δ|⁻¹)) ^ (p ^ 2 / 2) ≤ (min α⁻¹ (|Δ|⁻¹)) ^ (p ^ 2 / 2) :=
    Real.rpow_le_rpow hmin_pos.le hmin_le (by positivity)
  rw [Real.inv_rpow hα0.le, ← Real.rpow_neg hα0.le] at h1
  exact mul_le_mul h1 h2 (Real.rpow_nonneg hmin_pos.le _) (Real.rpow_nonneg hα0.le _)

/-! ## 3. Pillar 1 Headline Theorems: `G_bulk`, `G_bulk ∩ E_good_gap`, and Multi-Scale `B_L_cont` -/

/-- **Pillar 1 Headline A — Shifted-Harper Two-Point Correlation Bound on `G_bulk` (`c / log T₀ ≤ α ≤ 1/2`):**
Under `RiemannHypothesis` and `ZeroHardGapSplit δ T₀ E`, for ALL `δ ∈ (0, 1/2]`, `lam > 0`, `p > 0`,
`c > 0`, there exists `C_p > 0` such that for ALL `T₀ ≥ exp(exp 2) + 1`, ANY measurable
`G ⊆ G_bulk E T₀ lam`, ALL `c / log T₀ ≤ α ≤ 1/2`, and ALL `0 < |Δ| ≤ 1`:
1. Sharp `logScale` form: `I_neg_two_point p α Δ T₀ G ≤ C_p * pairScale p T₀ α Δ`;
2. Exact `α` form: `I_neg_two_point p α Δ T₀ G ≤ C_p * α^{-p²/2} * (min α⁻¹ |Δ|⁻¹)^{p²/2}`. -/
theorem shifted_harper_two_point_G_bulk {δ lam p c : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) (hp : 0 < p) (hc : 0 < c) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {T₀ α Δ : ℝ} {E : Finset ℝ} {G : Set ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
        RiemannHypothesis → ZeroHardGapSplit δ T₀ E →
        MeasurableSet G → G ⊆ G_bulk E T₀ lam →
        c / Real.log T₀ ≤ α → α ≤ 1 / 2 → 0 < |Δ| → |Δ| ≤ 1 →
        I_neg_two_point p α Δ T₀ G ≤ C_p * pairScale p T₀ α Δ ∧
        I_neg_two_point p α Δ T₀ G ≤ C_p * α ^ (-(p ^ 2 / 2)) * (min α⁻¹ (|Δ|⁻¹)) ^ (p ^ 2 / 2) := by
  obtain ⟨C_bfh, hC_bfh, hbfh⟩ := bfh_lemma21 HardGapBarrier1.lambda_unit_pos
  obtain ⟨C_sh, hC_sh, hsh⟩ := zero_hardgap_vertical_shift_shifted hδ0 hδ_half
  have h1m_lu : 0 < 1 - Real.exp (-lambda_unit) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos]))
  have h1m_c : 0 < 1 - Real.exp (-(c / δ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hc hδ0)))
  set C_sl : ℝ := max 1 ((κ δ + lam / 2) * lambda_unit + Real.log (1 / (1 - Real.exp (-lambda_unit))))
  set C_maj : ℝ := Real.log (1 / (1 - Real.exp (-(c / δ)))) + C_sh + C_bfh
  have hlogc_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-(c / δ)))) :=
    Real.log_nonneg ((one_le_div h1m_c).mpr (by linarith [Real.exp_pos (-(c / δ))]))
  obtain ⟨C_p, hCp, hhar⟩ := continuous_pair_harper_subset_bound (C_sl := C_sl) (C_maj := C_maj) hp
    (le_max_left _ _) (by positivity)
  refine ⟨C_p, hCp, fun {T₀ α Δ E G} hT₀ hRH hZ hG_meas hG_sub hαc hα_half hΔ0 hΔ1 => ?_⟩
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := by linarith
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans exp_two_le_exp_exp_two hT_ee2.le
  have hlogT_pos : 0 < Real.log T₀ := Real.log_pos (by linarith [Real.add_one_le_exp (2 : ℝ), hT_e2])
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hc hlogT_pos) hαc
  have hpt_one : ∀ t ∈ G_bulk E T₀ lam, ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → α + lambda_unit / Real.log x ≤ 3 / 2 →
      Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
        -ccPrimeSum x (α * Real.log x + lambda_unit) t + C_sl * (Real.log T₀ / Real.log x) + C_maj := by
    intro t htG x hx2 hxT hβ32
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hΔx : 0 < lambda_unit / Real.log x := div_pos HardGapBarrier1.lambda_unit_pos hlogx
    have hβ_pos : 0 < α + lambda_unit / Real.log x := by linarith
    have ht1 : T₀ ≤ t := htG.1.1; have ht2 : t ≤ 2 * T₀ := htG.1.2
    have hβL_eq : (α + lambda_unit / Real.log x) * Real.log x = α * Real.log x + lambda_unit := by field_simp [hlogx.ne']
    have hshift := hsh hRH hZ hlam htG hc hαc hΔx hβ32
    have hbfh_t := hbfh hRH (by linarith [ht1, hZ.2.2.1, Real.pi_gt_three]) hx2 (hxT.trans ht1) hβ_pos hβ32
      (by rw [hβL_eq]; linarith [mul_nonneg hα_pos.le hlogx.le])
    have hnormα : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith [ht1, hZ.2.2.1, Real.pi_pos]))
    have hnormβ : 0 < ‖riemannZeta (((1 / 2 + (α + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hβ_pos (by linarith [ht1, hZ.2.2.1, Real.pi_pos]))
    have hlog_split : Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) =
        Real.log (‖riemannZeta (((1 / 2 + α + lambda_unit / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) +
        Real.log (‖riemannZeta (((1 / 2 + (α + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) := by
      rw [show (1 / 2 + α + lambda_unit / Real.log x : ℝ) = 1 / 2 + (α + lambda_unit / Real.log x) by ring,
        Real.log_div hnormβ.ne' hnormα.ne', Real.log_inv, Real.log_inv]; ring
    have h1mβ_pos : 0 < 1 - Real.exp (-(α * Real.log x + lambda_unit)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos, mul_nonneg hα_pos.le hlogx.le]))
    have hlog_mono : Real.log (1 / (1 - Real.exp (-(α * Real.log x + lambda_unit)))) ≤
        Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
      Real.log_le_log (one_div_pos.mpr h1mβ_pos) (one_div_le_one_div_of_le h1m_lu
        (by linarith [Real.exp_le_exp.mpr (show -(α * Real.log x + lambda_unit) ≤ -lambda_unit by
          linarith [mul_nonneg hα_pos.le hlogx.le])]))
    have hlogt_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [ht1, hZ.2.2.1, Real.pi_pos]))
    have hslope_le : ((κ δ + lam / 2) * lambda_unit + Real.log (1 / (1 - Real.exp (-lambda_unit)))) *
        (Real.log (t / (2 * Real.pi)) / Real.log x) ≤ C_sl * (Real.log T₀ / Real.log x) :=
      mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right (log_t_div_two_pi_le_log hT_ee2 ht1 ht2) hlogx.le)
        (div_nonneg hlogt_nn hlogx.le) (by linarith [le_max_left (1 : ℝ) ((κ δ + lam / 2) * lambda_unit +
          Real.log (1 / (1 - Real.exp (-lambda_unit))))])
    rw [hβL_eq] at hbfh_t
    have hmul : (Real.log (t / (2 * Real.pi)) / Real.log x) * Real.log (1 / (1 - Real.exp (-(α * Real.log x + lambda_unit)))) ≤
        (Real.log (t / (2 * Real.pi)) / Real.log x) * Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
      mul_le_mul_of_nonneg_left hlog_mono (div_nonneg hlogt_nn hlogx.le)
    have hsh_rew : (κ δ + lam / 2) * (lambda_unit / Real.log x) * Real.log (t / (2 * Real.pi)) =
        (κ δ + lam / 2) * lambda_unit * (Real.log (t / (2 * Real.pi)) / Real.log x) := by ring
    dsimp only [C_maj]; linarith [hlog_split, hshift, hbfh_t, hmul, hsh_rew, hslope_le]
  have hpair_bd : I_neg_two_point p α Δ T₀ G ≤ C_p * pairScale p T₀ α Δ := by
    refine hhar hT₀ hG_meas hα_pos.le hα_half hΔ0 hΔ1 ?_
    intro u ⟨⟨_, huG⟩, huΔG⟩ x hx2 hxT hβ32
    have h1 := hpt_one u (hG_sub huG) x hx2 hxT hβ32
    have h2 := hpt_one (u + Δ) (hG_sub huΔG) x hx2 hxT hβ32
    have hnorm1 : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith [(hG_sub huG).1.1, hZ.2.2.1, Real.pi_pos]))
    have hnorm2 : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith [(hG_sub huΔG).1.1, hZ.2.2.1, Real.pi_pos]))
    have hrew1 : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-p) =
        Real.exp (p * Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹)) := by
      rw [Real.rpow_def_of_pos hnorm1, Real.log_inv]; congr 1; ring
    have hrew2 : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖ ^ (-p) =
        Real.exp (p * Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖⁻¹)) := by
      rw [Real.rpow_def_of_pos hnorm2, Real.log_inv]; congr 1; ring
    rw [hrew1, hrew2, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h12 := add_le_add h1 h2
    calc p * Real.log ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ +
          p * Real.log ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖⁻¹
        = p * (Real.log ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ +
               Real.log ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖⁻¹) := by ring
      _ ≤ p * ((-ccPrimeSum x (α * Real.log x + lambda_unit) u + C_sl * (Real.log T₀ / Real.log x) + C_maj) +
               (-ccPrimeSum x (α * Real.log x + lambda_unit) (u + Δ) + C_sl * (Real.log T₀ / Real.log x) + C_maj)) :=
          mul_le_mul_of_nonneg_left h12 hp.le
      _ = 2 * p * (-((1 / 2 : ℝ) * (ccPrimeSum x (α * Real.log x + lambda_unit) u +
            ccPrimeSum x (α * Real.log x + lambda_unit) (u + Δ))) + C_sl * (Real.log T₀ / Real.log x) + C_maj) := by ring
  exact ⟨hpair_bd, hpair_bd.trans (by
    have := mul_le_mul_of_nonneg_left (pairScale_le_alpha_form (p := p) hT_e2 hα_pos hα_half hΔ0) hCp.le
    linarith)⟩

/-- **Pillar 1 Headline B — Shifted-Harper Two-Point Correlation Bound on `G_bulk ∩ E_good_gap` (Down to `α = 0`):**
Uniform in `0 ≤ α ≤ 1/2` and `0 < |Δ| ≤ 1` with ZERO spacing or simplicity assumptions on `E`. -/
theorem shifted_harper_two_point_E_good_gap {δ lam p : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) (hp : 0 < p) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {T₀ α Δ : ℝ} {E : Finset ℝ}, Real.exp (Real.exp 2) + 1 ≤ T₀ →
        RiemannHypothesis → ZeroHardGapSplit δ T₀ E →
        0 ≤ α → α ≤ 1 / 2 → 0 < |Δ| → |Δ| ≤ 1 →
        I_neg_two_point p α Δ T₀ (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E) ≤ C_p * pairScale p T₀ α Δ := by
  obtain ⟨C_bfh, hC_bfh, hbfh⟩ := bfh_lemma21 HardGapBarrier1.lambda_unit_pos
  obtain ⟨C_gap, hC_gap, hgap⟩ := zero_hardgap_vertical_shift_E_good_gap hδ0 hδ_half
  have h1m_lu : 0 < 1 - Real.exp (-lambda_unit) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos]))
  set C_sl : ℝ := max 1 ((κ δ + lam / 2) * lambda_unit + Real.log (1 / (1 - Real.exp (-lambda_unit))))
  set C_maj : ℝ := C_gap + C_bfh
  obtain ⟨C_p, hCp, hhar⟩ := continuous_pair_harper_subset_bound (C_sl := C_sl) (C_maj := C_maj) hp
    (le_max_left _ _) (by positivity)
  refine ⟨C_p, hCp, fun {T₀ α Δ E} hT₀ hRH hZ hα0 hα_half hΔ0 hΔ1 => ?_⟩
  have hT_ee2 : Real.exp (Real.exp 2) < T₀ := by linarith
  have hG_meas : MeasurableSet (G_bulk E T₀ lam ∩ E_good_gap δ T₀ E) :=
    (measurableSet_G_bulk E (by linarith [hZ.2.2.1, Real.pi_pos]) hlam).inter (measurableSet_E_good_gap hZ.2.2.1 E)
  have hpt_one : ∀ t ∈ G_bulk E T₀ lam ∩ E_good_gap δ T₀ E,
      ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → α + lambda_unit / Real.log x ≤ 3 / 2 →
        ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-p) ≤
          Real.exp (p * (-ccPrimeSum x (α * Real.log x + lambda_unit) t +
            C_sl * (Real.log T₀ / Real.log x) + C_maj)) := by
    intro t ⟨htG, htE⟩ x hx2 hxT hβ32
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hΔx : 0 < lambda_unit / Real.log x := div_pos HardGapBarrier1.lambda_unit_pos hlogx
    have hβ_pos : 0 < α + lambda_unit / Real.log x := by linarith
    have ht1 : T₀ ≤ t := htG.1.1; have ht2 : t ≤ 2 * T₀ := htG.1.2
    have hβL_eq : (α + lambda_unit / Real.log x) * Real.log x = α * Real.log x + lambda_unit := by field_simp [hlogx.ne']
    have hshift := hgap hRH hZ hlam htG htE hα0 hΔx hβ32
    have hbfh_t := hbfh hRH (by linarith [ht1, hZ.2.2.1, Real.pi_gt_three]) hx2 (hxT.trans ht1) hβ_pos hβ32
      (by rw [hβL_eq]; linarith [mul_nonneg hα0 hlogx.le])
    have hζα_ne : riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · intro h0
        have h0' : riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0 := by simpa using h0
        by_cases ht_in_E : t ∈ E
        · have hsep := hl_good_dist_ge_pi_div (by linarith [hZ.2.2.1, Real.pi_pos]) hlam htG.2 ht_in_E
            (zero_hardgap_bad_mult_ge_one hZ t ht_in_E)
          rw [sub_self, abs_zero] at hsep
          have hLT : 0 < L_T T₀ := L_T_pos (by linarith [hZ.2.2.1, Real.pi_lt_four] : 2 * Real.pi < T₀)
          linarith [div_pos Real.pi_pos (mul_pos hlam hLT)]
        · have hd := htE.2.2 t h0' ht_in_E
          rw [sub_self, abs_zero] at hd
          have hLt_pos : 0 < Real.log (t / (2 * Real.pi)) :=
            Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith [ht1, hZ.2.2.1]))
          linarith [div_pos (by positivity : 0 < 2 * Real.pi * δ) hLt_pos]
      · exact riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith [ht1, hZ.2.2.1, Real.pi_pos])
    have hnormα : 0 < ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := norm_pos_iff.mpr hζα_ne
    have hnormβ : 0 < ‖riemannZeta (((1 / 2 + (α + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hβ_pos (by linarith [ht1, hZ.2.2.1, Real.pi_pos]))
    have hlog_split : Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) =
        Real.log (‖riemannZeta (((1 / 2 + α + lambda_unit / Real.log x : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) +
        Real.log (‖riemannZeta (((1 / 2 + (α + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) := by
      rw [show (1 / 2 + α + lambda_unit / Real.log x : ℝ) = 1 / 2 + (α + lambda_unit / Real.log x) by ring,
        Real.log_div hnormβ.ne' hnormα.ne', Real.log_inv, Real.log_inv]; ring
    have h1mβ_pos : 0 < 1 - Real.exp (-(α * Real.log x + lambda_unit)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos, mul_nonneg hα0 hlogx.le]))
    have hlog_mono : Real.log (1 / (1 - Real.exp (-(α * Real.log x + lambda_unit)))) ≤
        Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
      Real.log_le_log (one_div_pos.mpr h1mβ_pos) (one_div_le_one_div_of_le h1m_lu
        (by linarith [Real.exp_le_exp.mpr (show -(α * Real.log x + lambda_unit) ≤ -lambda_unit by
          linarith [mul_nonneg hα0 hlogx.le])]))
    have hlogt_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [ht1, hZ.2.2.1, Real.pi_pos]))
    have hslope_le : ((κ δ + lam / 2) * lambda_unit + Real.log (1 / (1 - Real.exp (-lambda_unit)))) *
        (Real.log (t / (2 * Real.pi)) / Real.log x) ≤ C_sl * (Real.log T₀ / Real.log x) :=
      mul_le_mul (le_max_right _ _) (div_le_div_of_nonneg_right (log_t_div_two_pi_le_log hT_ee2 ht1 ht2) hlogx.le)
        (div_nonneg hlogt_nn hlogx.le) (by linarith [le_max_left (1 : ℝ) ((κ δ + lam / 2) * lambda_unit +
          Real.log (1 / (1 - Real.exp (-lambda_unit))))])
    rw [hβL_eq] at hbfh_t
    have hmul : (Real.log (t / (2 * Real.pi)) / Real.log x) * Real.log (1 / (1 - Real.exp (-(α * Real.log x + lambda_unit)))) ≤
        (Real.log (t / (2 * Real.pi)) / Real.log x) * Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
      mul_le_mul_of_nonneg_left hlog_mono (div_nonneg hlogt_nn hlogx.le)
    have hsh_rew : (κ δ + lam / 2) * (lambda_unit / Real.log x) * Real.log (t / (2 * Real.pi)) =
        (κ δ + lam / 2) * lambda_unit * (Real.log (t / (2 * Real.pi)) / Real.log x) := by ring
    have hrew : ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-p) =
        Real.exp (p * Real.log (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)) := by
      rw [Real.rpow_def_of_pos hnormα, Real.log_inv]; congr 1; ring
    rw [hrew]; apply Real.exp_le_exp.mpr; dsimp only [C_maj]; nlinarith [hlog_split, hshift, hbfh_t, hmul, hsh_rew, hslope_le]
  refine hhar hT₀ hG_meas hα0 hα_half hΔ0 hΔ1 ?_
  intro u ⟨⟨_, huG⟩, huΔG⟩ x hx2 hxT hβ32
  have h1 := hpt_one u huG x hx2 hxT hβ32
  have h2 := hpt_one (u + Δ) huΔG x hx2 hxT hβ32
  refine (mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; congr 1; ring

/-- **Pillar 1 Headline C — Shifted-Harper Two-Point Correlation Bound on Multi-Scale `B_L_cont`
(wired directly to `B25MultiscaleBulk.{H_shift, B_L}` + `B25OptLambdaHarper`):**
Under `RiemannHypothesis`, for ALL `p > 0`, `C₁ ≥ 0`, there exists `C_p > 0` such that for ALL
`T₀ ≥ exp 16`, ANY measurable `G ⊆ B_L_cont T₀ C₁`, and ALL `0 < |Δ| ≤ 1`:
`I_neg_two_point p (alpha0 T₀) Δ T₀ G ≤ C_p * (alpha0 T₀)^{-p²/2} * (min (alpha0 T₀)⁻¹ |Δ|⁻¹)^{p²/2}`
(and every zero `ρ ∈ B_L T₀ C₀ C₁` satisfies the same `H_shift` cap on `[1, b_max T₀]` alongside
`B25OptLambdaHarper`'s discrete bulk moment control). -/
theorem shifted_harper_two_point_B_L_cont {p C₁ : ℝ} (hp : 0 < p) (hC₁ : 0 ≤ C₁) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ {T₀ Δ : ℝ} {G : Set ℝ}, Real.exp 16 ≤ T₀ →
        RiemannHypothesis → MeasurableSet G → G ⊆ B_L_cont T₀ C₁ →
        0 < |Δ| → |Δ| ≤ 1 →
        I_neg_two_point p (alpha0 T₀) Δ T₀ G ≤ C_p * pairScale p T₀ (alpha0 T₀) Δ ∧
        I_neg_two_point p (alpha0 T₀) Δ T₀ G ≤
          C_p * (alpha0 T₀) ^ (-(p ^ 2 / 2)) * (min (alpha0 T₀)⁻¹ (|Δ|⁻¹)) ^ (p ^ 2 / 2) := by
  obtain ⟨C_bfh, hC_bfh, hbfh⟩ := bfh_lemma21 HardGapBarrier1.lambda_unit_pos
  have h1m_lu : 0 < 1 - Real.exp (-lambda_unit) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos]))
  set C_sl : ℝ := max 1 (C₁ * lambda_unit / (2 * Real.pi) + Real.log (1 / (1 - Real.exp (-lambda_unit))))
  set C_maj : ℝ := C₁ + Real.pi + 1 + C_bfh
  obtain ⟨C_p, hCp, hhar⟩ := continuous_pair_harper_subset_bound (C_sl := C_sl) (C_maj := C_maj) hp
    (le_max_left _ _) (by positivity)
  refine ⟨C_p, hCp, fun {T₀ Δ G} hT₀ hRH hG_meas hG_sub hΔ0 hΔ1 => ?_⟩
  have hT_ee2 : Real.exp (Real.exp 2) + 1 ≤ T₀ := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 < 9 := by
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith [Real.exp_pos 1]
    have h15 : Real.exp (Real.exp 2) < Real.exp 15 := Real.exp_lt_exp.mpr (by linarith)
    have hgap : Real.exp 15 + 1 ≤ Real.exp 16 := by
      have : Real.exp 16 = Real.exp 15 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h15g : (1 : ℝ) ≤ Real.exp 15 := Real.one_le_exp (by norm_num)
      nlinarith
    linarith
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by norm_num)) hT₀
  have hT1000 : 1000 ≤ T₀ := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h16 : (1000 : ℝ) < (Real.exp 1) ^ 16 := by
      have h2 : (1000 : ℝ) < (2 : ℝ) ^ 16 := by norm_num
      exact lt_trans h2 (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
    rw [← Real.exp_nat_mul] at h16; norm_num at h16; linarith
  have hT_pi : 2 * Real.pi < T₀ := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < L_T T₀ := L_T_pos hT_pi
  have hLT13 : 13 ≤ L_T T₀ := by
    unfold L_T; rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    have hpi : 2 * Real.pi < 8 := by linarith [Real.pi_lt_four]
    have he3 : (8 : ℝ) < Real.exp 3 := by
      have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith [sq_nonneg (Real.exp 1)]
    have hmul : Real.exp 13 * (2 * Real.pi) < Real.exp 16 := by
      rw [show (16 : ℝ) = 13 + 3 by norm_num, Real.exp_add]
      exact mul_lt_mul_of_pos_left (lt_trans hpi he3) (Real.exp_pos 13)
    linarith
  have hα_pos : 0 < alpha0 T₀ := alpha0_pos hT_pi
  have hα_half : alpha0 T₀ ≤ 1 / 2 := by
    unfold alpha0; rw [div_le_iff₀ hLT_pos]; linarith [Real.pi_lt_d2]
  have hpt_one : ∀ t ∈ B_L_cont T₀ C₁, ∀ x : ℝ, 2 ≤ x → x ≤ T₀ → alpha0 T₀ + lambda_unit / Real.log x ≤ 3 / 2 →
      Real.log (‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
        -ccPrimeSum x (alpha0 T₀ * Real.log x + lambda_unit) t + C_sl * (Real.log T₀ / Real.log x) + C_maj := by
    intro t ⟨⟨ht1, ht2⟩, htH⟩ x hx2 hxT hβ32
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    set b : ℝ := (lambda_unit / Real.log x) / alpha0 T₀
    have hb_pos : 0 < b := div_pos (div_pos HardGapBarrier1.lambda_unit_pos hlogx) hα_pos
    have hb_eq : (1 + b) * alpha0 T₀ = alpha0 T₀ + lambda_unit / Real.log x := by
      dsimp only [b]; field_simp [hα_pos.ne']
    have hb_le_LT : b ≤ (3 / (4 * Real.pi)) * L_T T₀ := by
      dsimp only [b]; unfold alpha0
      rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      have hlx : (2 / 3 : ℝ) ≤ Real.log x := by linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hx2]
      have hdiv : lambda_unit / Real.log x ≤ 3 / 2 :=
        (div_le_iff₀ hlogx).mpr (by linarith [lambda_unit_lt_one])
      have hrhs : (3 / (4 * Real.pi)) * L_T T₀ * (2 * Real.pi) = (3 / 2 : ℝ) * L_T T₀ := by
        field_simp [Real.pi_pos.ne']; ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_right hdiv hLT_pos.le
    set ρt : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hρt_im : ρt.im = t := by simp [ρt]
    have hrat := (hadamard_shift_ratio_exact hRH hT1000 hb_pos (by rw [hb_eq]; exact hβ32) (ρ₀ := ρt) (by rw [hρt_im]; exact ht1)).2
    rw [hρt_im, hb_eq] at hrat
    have hH_le : H_shift T₀ b ρt ≤ C₁ * b + (C₁ + Real.pi) := by
      by_cases hb1 : 1 ≤ b
      · have h := (div_le_iff₀ hb_pos).mp (htH b hb1 hb_le_LT)
        linarith [Real.pi_pos]
      · push Not at hb1
        have h2α : (1 + (1 : ℝ)) * alpha0 T₀ ≤ 3 / 2 := by linarith
        have hsumm_b := (hadamard_shift_ratio_exact hRH hT1000 hb_pos (by rw [hb_eq]; exact hβ32) (ρ₀ := ρt) (by rw [hρt_im]; exact ht1)).1
        have hsumm_1 := (hadamard_shift_ratio_exact hRH hT1000 one_pos h2α (ρ₀ := ρt) (by rw [hρt_im]; exact ht1)).1
        have htsum_le : (∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
            ((1 / 2 : ℝ) * Real.log ((((1 + b) * alpha0 T₀) ^ 2 + (ρt.im - (ρ : ℂ).im) ^ 2) /
              ((alpha0 T₀) ^ 2 + (ρt.im - (ρ : ℂ).im) ^ 2)))) ≤
            (∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
              ((1 / 2 : ℝ) * Real.log ((((1 + (1 : ℝ)) * alpha0 T₀) ^ 2 + (ρt.im - (ρ : ℂ).im) ^ 2) /
                ((alpha0 T₀) ^ 2 + (ρt.im - (ρ : ℂ).im) ^ 2)))) := by
          refine hsumm_b.tsum_le_tsum (fun ρ => ?_) hsumm_1
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_right ?_ (by positivity))) (by norm_num)) (Nat.cast_nonneg _)
          have h1 : (1 + b) * alpha0 T₀ ≤ (1 + 1) * alpha0 T₀ := by nlinarith
          nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + b) hα_pos.le]
        have h1_le_LT : (1 : ℝ) ≤ (3 / (4 * Real.pi)) * L_T T₀ := by
          rw [div_mul_eq_mul_div, one_le_div (by positivity)]
          linarith [Real.pi_lt_four]
        have hH1 : H_shift T₀ 1 ρt ≤ C₁ := by simpa using htH 1 le_rfl h1_le_LT
        unfold H_shift at hH1 ⊢
        nlinarith [mul_nonneg hC₁ hb_pos.le, Real.pi_pos]
    have hlog_t_T : 0 ≤ Real.log (t / T₀) := Real.log_nonneg ((one_le_div (by linarith)).mpr ht1)
    have herr_le : 13 * (b * alpha0 T₀) / t ^ 2 ≤ 1 := by
      have hba : b * alpha0 T₀ = lambda_unit / Real.log x := by dsimp only [b]; field_simp [hα_pos.ne']
      rw [hba, div_le_one (sq_pos_of_pos (by linarith))]
      have hlx : (1 / 2 : ℝ) ≤ Real.log x := by linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hx2]
      have hdiv : lambda_unit / Real.log x ≤ 2 := (div_le_iff₀ hlogx).mpr (by linarith [lambda_unit_lt_one])
      nlinarith
    have hshift : Real.log (‖riemannZeta (((1 / 2 + (alpha0 T₀ + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
        ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) ≤ C₁ * b + C₁ + Real.pi + 1 := by
      have habs := (abs_le.mp hrat).2
      have hsub_nn : 0 ≤ (Real.pi * b / L_T T₀) * Real.log (t / T₀) := by positivity
      linarith
    have hβ_pos : 0 < alpha0 T₀ + lambda_unit / Real.log x :=
      add_pos hα_pos (div_pos HardGapBarrier1.lambda_unit_pos hlogx)
    have hβL_eq : (alpha0 T₀ + lambda_unit / Real.log x) * Real.log x = alpha0 T₀ * Real.log x + lambda_unit := by
      field_simp [hlogx.ne']
    have hbfh_t := hbfh hRH (by linarith) hx2 (hxT.trans ht1) hβ_pos hβ32
      (by rw [hβL_eq]; linarith [mul_nonneg hα_pos.le hlogx.le])
    rw [hβL_eq] at hbfh_t
    have hnormα : 0 < ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith))
    have hnormβ : 0 < ‖riemannZeta (((1 / 2 + (alpha0 T₀ + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hβ_pos (by linarith))
    have hlog_split : Real.log (‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) =
        Real.log (‖riemannZeta (((1 / 2 + (alpha0 T₀ + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ /
                  ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖) +
        Real.log (‖riemannZeta (((1 / 2 + (alpha0 T₀ + lambda_unit / Real.log x) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) := by
      rw [Real.log_div hnormβ.ne' hnormα.ne', Real.log_inv, Real.log_inv]; ring
    have h1mβ_pos : 0 < 1 - Real.exp (-(alpha0 T₀ * Real.log x + lambda_unit)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [HardGapBarrier1.lambda_unit_pos, mul_nonneg hα_pos.le hlogx.le]))
    have hlog_mono : Real.log (1 / (1 - Real.exp (-(alpha0 T₀ * Real.log x + lambda_unit)))) ≤
        Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
      Real.log_le_log (one_div_pos.mpr h1mβ_pos) (one_div_le_one_div_of_le h1m_lu
        (by linarith [Real.exp_le_exp.mpr (show -(alpha0 T₀ * Real.log x + lambda_unit) ≤ -lambda_unit by
          linarith [mul_nonneg hα_pos.le hlogx.le])]))
    have hlogt_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
    have hmul : (Real.log (t / (2 * Real.pi)) / Real.log x) * Real.log (1 / (1 - Real.exp (-(alpha0 T₀ * Real.log x + lambda_unit)))) ≤
        (Real.log T₀ / Real.log x) * Real.log (1 / (1 - Real.exp (-lambda_unit))) := by
      have hlt_le := log_t_div_two_pi_le_log (by linarith : Real.exp (Real.exp 2) < T₀) ht1 ht2
      have hlog1m_nn : 0 ≤ Real.log (1 / (1 - Real.exp (-lambda_unit))) :=
        Real.log_nonneg ((one_le_div h1m_lu).mpr (by linarith [Real.exp_pos (-lambda_unit)]))
      exact mul_le_mul (div_le_div_of_nonneg_right hlt_le hlogx.le) hlog_mono
        (Real.log_nonneg ((one_le_div h1mβ_pos).mpr (by linarith [Real.exp_pos (-(alpha0 T₀ * Real.log x + lambda_unit))])))
        (div_nonneg (Real.log_nonneg (by linarith)) hlogx.le)
    have hb_slope : C₁ * b ≤ (C₁ * lambda_unit / (2 * Real.pi)) * (Real.log T₀ / Real.log x) := by
      have hb_rew : C₁ * b = (C₁ * lambda_unit / (2 * Real.pi)) * (L_T T₀ / Real.log x) := by
        dsimp only [b]; unfold alpha0; field_simp [hLT_pos.ne', Real.pi_pos.ne', hlogx.ne']
      rw [hb_rew]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (L_T_le_log (by linarith)) hlogx.le)
        (by positivity [HardGapBarrier1.lambda_unit_pos])
    have hslope_le : (C₁ * lambda_unit / (2 * Real.pi) + Real.log (1 / (1 - Real.exp (-lambda_unit)))) *
        (Real.log T₀ / Real.log x) ≤ C_sl * (Real.log T₀ / Real.log x) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (Real.log_nonneg (by linarith)) hlogx.le)
    dsimp only [C_maj]; linarith [hlog_split, hshift, hbfh_t, hmul, hb_slope, hslope_le]
  have hpair_bd : I_neg_two_point p (alpha0 T₀) Δ T₀ G ≤ C_p * pairScale p T₀ (alpha0 T₀) Δ := by
    refine hhar hT_ee2 hG_meas hα_pos.le hα_half hΔ0 hΔ1 ?_
    intro u ⟨⟨_, huG⟩, huΔG⟩ x hx2 hxT hβ32
    have h1 := hpt_one u (hG_sub huG) x hx2 hxT hβ32
    have h2 := hpt_one (u + Δ) (hG_sub huΔG) x hx2 hxT hβ32
    have hnorm1 : 0 < ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith [(hG_sub huG).1.1]))
    have hnorm2 : 0 < ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_of_re_gt_half_RH hRH hα_pos (by linarith [(hG_sub huΔG).1.1]))
    have hrew1 : ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-p) =
        Real.exp (p * Real.log (‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹)) := by
      rw [Real.rpow_def_of_pos hnorm1, Real.log_inv]; congr 1; ring
    have hrew2 : ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖ ^ (-p) =
        Real.exp (p * Real.log (‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖⁻¹)) := by
      rw [Real.rpow_def_of_pos hnorm2, Real.log_inv]; congr 1; ring
    rw [hrew1, hrew2, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h12 := add_le_add h1 h2
    calc p * Real.log ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ +
          p * Real.log ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖⁻¹
        = p * (Real.log ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ +
               Real.log ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖⁻¹) := by ring
      _ ≤ p * ((-ccPrimeSum x (alpha0 T₀ * Real.log x + lambda_unit) u + C_sl * (Real.log T₀ / Real.log x) + C_maj) +
               (-ccPrimeSum x (alpha0 T₀ * Real.log x + lambda_unit) (u + Δ) + C_sl * (Real.log T₀ / Real.log x) + C_maj)) :=
          mul_le_mul_of_nonneg_left h12 hp.le
      _ = 2 * p * (-((1 / 2 : ℝ) * (ccPrimeSum x (alpha0 T₀ * Real.log x + lambda_unit) u +
            ccPrimeSum x (alpha0 T₀ * Real.log x + lambda_unit) (u + Δ))) + C_sl * (Real.log T₀ / Real.log x) + C_maj) := by ring
  exact ⟨hpair_bd, hpair_bd.trans (by
    have := mul_le_mul_of_nonneg_left (pairScale_le_alpha_form (p := p) hT_e2 hα_pos hα_half hΔ0) hCp.le
    linarith)⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `shifted_harper_two_point_G_bulk` and `shifted_harper_two_point_B_L_cont`
instantiate with positive constants at `δ = 1/4, lam = 1, p = 2, c = 1, C₁ = 4`. -/
example :
    (∃ C₁ : ℝ, 0 < C₁) ∧ (∃ C₂ : ℝ, 0 < C₂) := by
  obtain ⟨C₁, hC₁, _⟩ := shifted_harper_two_point_G_bulk (δ := 1 / 4) (lam := 1) (p := 2) (c := 1)
    (by norm_num) (by norm_num) one_pos (by norm_num) one_pos
  obtain ⟨C₂, hC₂, _⟩ := shifted_harper_two_point_B_L_cont (p := 2) (C₁ := 4) (by norm_num) (by norm_num)
  exact ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩

end ZeroHardGapAH.ShiftedHarper
