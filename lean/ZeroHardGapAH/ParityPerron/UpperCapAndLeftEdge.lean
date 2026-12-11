/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.ChiRightStripAndLowerCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Upper-Cap 3-IBP & Left-Edge Exponential-Decay Bounds

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `upper_cap_l2_bound`: `L²(t ∈ [0, T_U^*])` bound on `u = T_U'` (`T_U^* + d ≤ T_U'`) via 3-fold IBP.
2. `left_edge_l2_bound`: `L²(t ∈ [0, T_U^*])` exponential-decay bound on `σ = 1 / 2 - c_L` (`c_L ≥ 2`).
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-- **Upper-Cap `L²` Bound at `u = T_U'` (`upper_cap_l2_bound`):**
At a zero-free height `T_U' ≥ T_U^* + d` (`d > 0`), 3-fold IBP at gap `d` gives
`O(T_U^* · M² · e^{(5/2) b} / (T_U'² · r⁴ · d⁶))`! -/
theorem upper_cap_l2_bound (hRH : RiemannHypothesis) (c_L : ℕ)
    {Δ a b r T_U' T_U_star d M θ₀ : ℝ}
    (hr : 0 < r) (h2r : 2 * r ≤ b - a) (ha0 : 0 ≤ a) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hTU : 0 ≤ T_U_star) (hd : 0 < d) (hgap : T_U_star + d ≤ T_U')
    (hTU12 : 12 ≤ T_U') (hTU_hi : T_U' ≤ 2 * Real.pi * Real.exp a) (hM5 : 5 ≤ M)
    (hζ_ne : riemannZeta ((1 / 2 : ℂ) + (T_U' : ℂ) * Complex.I) ≠ 0)
    (hζ_bd : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4), ‖invZeta ((σ : ℂ) + (T_U' : ℂ) * Complex.I)‖ ≤ M) :
    let C_χ : ℝ := Real.exp 4 * (1 + ((c_L : ℝ) + 2) ^ 2 / 144) ^ (c_L + 1)
    let C_top : ℝ := ((c_L : ℝ) + 3 / 4) ^ 2 * (2400 * Real.exp (5 / 4)) ^ 2 / (4 * Real.pi ^ 3) *
      (2 * C_χ + 4 * Real.exp 8 + 1) ^ 2
    (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star,
        ‖(Complex.I / (2 * Real.pi)) * ∫ σ in (1 / 2 - (c_L : ℝ))..(5 / 4 : ℝ),
          (invZeta ((σ : ℂ) + (T_U' : ℂ) * Complex.I) -
            F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T_U' : ℂ) * Complex.I) ^ 2 *
              invZeta ((σ : ℂ) + (T_U' : ℂ) * Complex.I)) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T_U' : ℂ) * Complex.I)‖ ^ 2 ≤
      C_top * T_U_star * M ^ 2 * Real.exp ((5 / 2 : ℝ) * b) / (T_U' ^ 2 * r ^ 4 * d ^ 6) := by
  intro C_χ C_top
  have hab : a ≤ b := by linarith
  have hσ_le : 1 / 2 - (c_L : ℝ) ≤ 5 / 4 := by linarith [Nat.cast_nonneg (α := ℝ) c_L]
  let g : ℝ → ℂ := fun σ => invZeta ((σ : ℂ) + (T_U' : ℂ) * Complex.I) -
    F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T_U' : ℂ) * Complex.I) ^ 2 * invZeta ((σ : ℂ) + (T_U' : ℂ) * Complex.I)
  have hg_cont : Continuous g := by
    have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (T_U' : ℂ) * Complex.I) := Complex.continuous_ofReal.add continuous_const
    have hζ_ne_all : ∀ σ : ℝ, riemannZeta ((σ : ℂ) + (T_U' : ℂ) * Complex.I) ≠ 0 := fun σ => by
      by_cases hhalf : σ = 1 / 2
      · subst hhalf; simpa using hζ_ne
      · by_cases hpos : 0 < σ
        · exact riemannZeta_ne_zero_off_half hRH (by simp [hpos]) (by simpa using hhalf) (by simp; linarith)
        · rw [zeta_eq_chiFE_mul (by simp; linarith)]
          exact mul_ne_zero (chiFE_ne_zero (by simp; linarith)) (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
    have hinv_c : Continuous (fun σ : ℝ => invZeta ((σ : ℂ) + (T_U' : ℂ) * Complex.I)) := by
      have hrew : (fun σ : ℝ => invZeta ((σ : ℂ) + (T_U' : ℂ) * Complex.I)) =
          fun (σ : ℝ) => (riemannZeta ((σ : ℂ) + (T_U' : ℂ) * Complex.I))⁻¹ := by
        ext σ; exact invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith))
      rw [hrew]
      exact Continuous.inv₀ (continuous_iff_continuousAt.mpr fun σ =>
        ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith))).continuousAt hline.continuousAt) hζ_ne_all
    have hχ_c : Continuous (fun σ : ℝ => chiFE ((σ : ℂ) + (T_U' : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun σ =>
        ContinuousAt.comp (g := chiFE) (chiFE_analyticAt (by simp; linarith)).continuousAt hline.continuousAt
    exact hinv_c.sub ((continuous_const.mul (hχ_c.pow 2)).mul hinv_c)
  -- Pointwise bound on the integrand for every `t ∈ [0, T_U^*]` and `σ ∈ [1/2 - c_L, 5/4]`!
  set B_pt : ℝ := ((c_L : ℝ) + 3 / 4) * (2400 * Real.exp (5 / 4)) * (2 * C_χ + 4 * Real.exp 8 + 1) * M *
    Real.exp ((5 / 4 : ℝ) * b) / (T_U' * r ^ 2 * d ^ 3)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T_U_star,
      ‖∫ σ in (1 / 2 - (c_L : ℝ))..(5 / 4 : ℝ),
        g σ * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T_U' : ℂ) * Complex.I)‖ ≤ B_pt := fun t ht => by
    have hbd_σ : ∀ σ ∈ Set.Icc (1 / 2 - (c_L : ℝ)) (5 / 4 : ℝ),
        ‖g σ * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T_U' : ℂ) * Complex.I)‖ ≤
          (2400 * Real.exp (5 / 4)) * (2 * C_χ + 4 * Real.exp 8 + 1) * M *
            Real.exp ((5 / 4 : ℝ) * b) / (T_U' * r ^ 2 * d ^ 3) := fun σ hσ => by
      have hz_im : d ≤ |T_U' - t| := by rw [abs_of_pos (by linarith [ht.2])]; linarith [ht.2]
      have hz_ne : ((σ : ℂ) + (T_U' : ℂ) * Complex.I).im ≠ t := by simp; linarith [ht.2]
      have hibp := norm_bumpMellinTransform_macroBump_ibp3_le hr h2r
        (s := (σ : ℂ) + (T_U' : ℂ) * Complex.I) (t := t) hz_ne
      have hre_s : ((σ : ℂ) + (T_U' : ℂ) * Complex.I).re = σ := by simp
      have him_s : ((σ : ℂ) + (T_U' : ℂ) * Complex.I).im = T_U' := by simp
      rw [hre_s, him_s] at hibp
      have hE_bd : ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (T_U' : ℂ) * Complex.I)‖ ≤ 2 * Real.exp (5 / 4) / T_U' := by
        have h1 := norm_shortIntervalDiffFactor_le_div Δ (s := (σ : ℂ) + (T_U' : ℂ) * Complex.I) (by simp; linarith)
        have hexp_le : Real.exp (σ * Δ) + 1 ≤ 2 * Real.exp (5 / 4) := by
          have h1e : (1 : ℝ) ≤ Real.exp (5 / 4) := Real.one_le_exp (by norm_num)
          have hσe : Real.exp (σ * Δ) ≤ Real.exp (5 / 4) := Real.exp_le_exp.mpr (by
            by_cases hσ0 : 0 ≤ σ
            · calc σ * Δ ≤ (5 / 4 : ℝ) * 1 := mul_le_mul hσ.2 hΔ1 hΔ0 (by norm_num)
                _ = 5 / 4 := mul_one _
            · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hσ0) hΔ0])
          linarith
        rw [hre_s, him_s, abs_of_pos (by linarith)] at h1
        exact h1.trans (div_le_div_of_nonneg_right hexp_le (by linarith))
      have hM_bd : ‖bumpMellinTransform a b (macroBump a b r) t ((σ : ℂ) + (T_U' : ℂ) * Complex.I)‖ ≤
          (1200 / r ^ 2) * max (Real.exp (σ * a)) (Real.exp (σ * b)) / d ^ 3 := by
        have h120 : (120 : ℝ) / r ^ 2 ≤ 1200 / r ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        calc _ ≤ (120 / r ^ 2) * max (Real.exp (σ * a)) (Real.exp (σ * b)) / |T_U' - t| ^ 3 := hibp
          _ ≤ (1200 / r ^ 2) * max (Real.exp (σ * a)) (Real.exp (σ * b)) / d ^ 3 := by
              gcongr
      have hg_w := norm_invZeta_sub_mirror_weighted_le (θ₀ := θ₀) (c_L := c_L) hTU12 ha0 hab hTU_hi hM5 hζ_bd hσ.1 hσ.2
      have hmax_s : max σ (1 / 2) ≤ 5 / 4 := max_le hσ.2 (by norm_num)
      have hg_w' : ‖g σ‖ * max (Real.exp (σ * a)) (Real.exp (σ * b)) ≤
          (2 * C_χ + 4 * Real.exp 8 + 1) * M * Real.exp ((5 / 4 : ℝ) * b) :=
        hg_w.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmax_s (by linarith))) (by positivity))
      unfold shortIntervalMellinKernel; rw [norm_mul, norm_mul]
      calc ‖g σ‖ * (‖shortIntervalDiffFactor Δ ((σ : ℂ) + (T_U' : ℂ) * Complex.I)‖ *
              ‖bumpMellinTransform a b (macroBump a b r) t ((σ : ℂ) + (T_U' : ℂ) * Complex.I)‖)
          ≤ ‖g σ‖ * ((2 * Real.exp (5 / 4) / T_U') * ((1200 / r ^ 2) * max (Real.exp (σ * a)) (Real.exp (σ * b)) / d ^ 3)) := by
            gcongr
        _ = (2400 * Real.exp (5 / 4)) * (‖g σ‖ * max (Real.exp (σ * a)) (Real.exp (σ * b))) / (T_U' * r ^ 2 * d ^ 3) := by ring
        _ ≤ (2400 * Real.exp (5 / 4)) * ((2 * C_χ + 4 * Real.exp 8 + 1) * M * Real.exp ((5 / 4 : ℝ) * b)) / (T_U' * r ^ 2 * d ^ 3) := by
            gcongr
        _ = _ := by ring
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := (2400 * Real.exp (5 / 4)) *
      (2 * C_χ + 4 * Real.exp 8 + 1) * M * Real.exp ((5 / 4 : ℝ) * b) / (T_U' * r ^ 2 * d ^ 3))
      fun σ hσm => hbd_σ σ (by rw [Set.uIoc_of_le hσ_le] at hσm; exact Set.Ioc_subset_Icc_self hσm)
    rw [abs_of_nonneg (sub_nonneg.mpr hσ_le), show (5 / 4 : ℝ) - (1 / 2 - (c_L : ℝ)) = (c_L : ℝ) + 3 / 4 by ring] at hnorm_le
    exact hnorm_le.trans (le_of_eq (by dsimp only [B_pt]; ring))
  have hK_cont : Continuous (fun p : ℝ × ℝ =>
      g p.2 * shortIntervalMellinKernel Δ a b (macroBump a b r) p.1 ((p.2 : ℂ) + (T_U' : ℂ) * Complex.I)) := by
    refine (hg_cont.comp continuous_snd).mul ?_
    unfold shortIntervalMellinKernel bumpMellinTransform
    exact ((differentiable_shortIntervalDiffFactor Δ).continuous.comp
      ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((Complex.continuous_ofReal.comp ((continuous_macroBump hr h2r).comp continuous_snd)).mul (by fun_prop)) a b)
  have hint_c : Continuous (fun t : ℝ =>
      ‖(Complex.I / (2 * Real.pi)) * ∫ σ in (1 / 2 - (c_L : ℝ))..(5 / 4 : ℝ),
        g σ * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T_U' : ℂ) * Complex.I)‖ ^ 2) :=
    ((continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK_cont _ _)).norm.pow 2)
  have hmono := intervalIntegral.integral_mono_on hTU (hint_c.intervalIntegrable 0 T_U_star)
    (intervalIntegrable_const (μ := volume) (c := (1 / (2 * Real.pi)) ^ 2 * B_pt ^ 2)) fun t ht => by
      rw [norm_mul, mul_pow, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpt t ht) 2) (by positivity)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  calc (1 / Real.pi) * _
      ≤ (1 / Real.pi) * (T_U_star * ((1 / (2 * Real.pi)) ^ 2 * B_pt ^ 2)) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = C_top * T_U_star * M ^ 2 * Real.exp ((5 / 2 : ℝ) * b) / (T_U' ^ 2 * r ^ 4 * d ^ 6) := by
        dsimp only [C_top, B_pt]
        have hexp52 : Real.exp ((5 / 4 : ℝ) * b) ^ 2 = Real.exp ((5 / 2 : ℝ) * b) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [← hexp52]
        field_simp [Real.pi_ne_zero]
        ring

/-! ## 4. Left-Edge Exponential-Decay `L²` Bound (`σ = 1/2 - c_L`, `c_L ≥ 2`) -/

/-- **Left-Edge Exponential-Decay `L²` Bound (`left_edge_l2_bound`):**
At integer shift `c_L ≥ 2`, `σ = 1 / 2 - c_L < 0`, `12 ≤ T₀ ≤ T_U'`, `0 ≤ Δ`, `0 < r`, `2 r ≤ b - a`,
`0 ≤ T_U^*`:
`(1 / π) ∫_0^{T_U^*} ‖(1/(2π)) ∫_{T₀}^{T_U'} (invZeta - F₀ χ² invZeta)(1/2 - c_L + i u) K du‖² dt`
`≤ (400 / (2 π² (2 c_L - 1))) * (1 + c_L² / T₀²)^{2 c_L} * (T_U' / (2π e^a))^{2 c_L - 1}`! -/
theorem left_edge_l2_bound (c_L : ℕ) (hcL : 2 ≤ c_L) {Δ a b r T₀ T_U' T_U_star θ₀ : ℝ}
    (hr : 0 < r) (h2r : 2 * r ≤ b - a) (hΔ0 : 0 ≤ Δ) (hT₀12 : 12 ≤ T₀) (hTT : T₀ ≤ T_U') (hTU : 0 ≤ T_U_star) :
    (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star,
        ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in T₀..T_U',
          (invZeta (((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
            F0Phase (fun _ => θ₀) 0 * chiFE (((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 *
              invZeta (((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t (((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      (400 / (2 * Real.pi ^ 2 * (2 * (c_L : ℝ) - 1))) *
        (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ (2 * c_L) *
        (T_U' / (2 * Real.pi * Real.exp a)) ^ (2 * c_L - 1) := by
  have hab : a ≤ b := by linarith
  set σ : ℝ := 1 / 2 - (c_L : ℝ)
  have hσ_neg : σ < 0 := by
    dsimp only [σ]; have hc : (2 : ℝ) ≤ (c_L : ℝ) := by exact_mod_cast hcL
    linarith
  let f : ℝ → ℂ := fun u => invZeta ((σ : ℂ) + (u : ℂ) * Complex.I) -
    F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 * invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)
  have hf_cont : ContinuousOn f (Set.Icc T₀ T_U') := by
    have hline : Continuous (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hζ_ne : ∀ u ∈ Set.Icc T₀ T_U', riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun u hu => by
      rw [zeta_eq_chiFE_mul (by simp; linarith [hu.1])]
      exact mul_ne_zero (chiFE_ne_zero (by simp; linarith [hu.1]))
        (riemannZeta_ne_zero_of_one_le_re (by simp [σ]; linarith [show (2 : ℝ) ≤ (c_L : ℝ) by exact_mod_cast hcL]))
    have hinv_c : ContinuousOn (fun u : ℝ => invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ T_U') := by
      refine ContinuousOn.congr (f := fun (u : ℝ) => (riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹) ?_
        (fun u hu => invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith [hu.1])))
      exact ContinuousOn.inv₀ (fun u hu => (ContinuousAt.comp (g := riemannZeta)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousAt).continuousWithinAt) hζ_ne
    have hχ_c : ContinuousOn (fun u : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ T_U') := fun u hu =>
      (ContinuousAt.comp (g := chiFE) (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt hline.continuousAt).continuousWithinAt
    exact hinv_c.sub ((continuousOn_const.mul (hχ_c.pow 2)).mul hinv_c)
  have hv := vertical_mellin_l2_le (Δ := Δ) (a := a) (b := b) (r := r) (σ := σ) hr h2r hTT hTU hf_cont
  have hmax_e : max (Real.exp (2 * σ * a)) (Real.exp (2 * σ * b)) = Real.exp (2 * σ * a) :=
    max_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (by linarith)))
  rw [hmax_e] at hv
  -- Pointwise bound on `‖f u‖² * ‖E_Δ (σ + i u)‖²` for `u ∈ [T₀, T_U']`!
  set K_fac : ℝ := 400 * (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ (2 * c_L) / (2 * Real.pi) ^ (2 * c_L)
  have hint_bd : ∫ u in T₀..T_U', ‖f u‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      K_fac * (T_U' ^ (2 * c_L - 1) / (2 * (c_L : ℝ) - 1)) := by
    have hpt_u : ∀ u ∈ Set.Icc T₀ T_U',
        ‖f u‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤ K_fac * u ^ (2 * c_L - 2) := fun u hu => by
      have hu_pos : 0 < u := by linarith [hu.1]
      have hF0 : ‖F0Phase (fun _ => θ₀) 0‖ = 1 := norm_F0Phase (fun _ => θ₀) 0
      -- `‖chiFE (1/2 - c_L + iu)‖` upper and lower (`≥ 1`) bounds from `norm_chiFE_half_sub_nat(_le)`!
      have hchi_ub : ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          (u / (2 * Real.pi)) ^ c_L * (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ c_L := by
        have h1 := norm_chiFE_half_sub_nat_le c_L (u := u) hu_pos.ne'
        rw [abs_of_pos hu_pos] at h1
        have hmono : 1 + (c_L : ℝ) ^ 2 / u ^ 2 ≤ 1 + (c_L : ℝ) ^ 2 / T₀ ^ 2 := by gcongr; exact hu.1
        have hpow : (1 + (c_L : ℝ) ^ 2 / u ^ 2) ^ c_L ≤ (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ c_L :=
          pow_le_pow_left₀ (by positivity) hmono c_L
        exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      have hchi_ge1 : (1 : ℝ) ≤ ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ := by
        rw [show ((σ : ℂ) + (u : ℂ) * Complex.I) = (((1 / 2 - (c_L : ℕ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) by simp [σ],
            norm_chiFE_half_sub_nat c_L hu_pos.ne']
        refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun j _ => ?_
        rw [one_le_div (by positivity)]
        have h1 : u ≤ ‖(((1 / 2 - (c_L : ℝ) + 2 * (j : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
          have h := Complex.abs_im_le_norm ((((1 / 2 - (c_L : ℝ) + 2 * (j : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I))
          have him : |((((1 / 2 - (c_L : ℝ) + 2 * (j : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)).im| = u := by
            simp [abs_of_pos hu_pos]
          linarith
        linarith [hu.1, Real.pi_lt_four]
      have hchi_inv : ‖(chiFE ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ ≤
          (u / (2 * Real.pi)) ^ c_L * (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ c_L := by
        rw [norm_inv]
        have h1 : ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hchi_ge1
        have h2 : (1 : ℝ) ≤ (u / (2 * Real.pi)) ^ c_L :=
          one_le_pow₀ ((one_le_div (by positivity)).mpr (by linarith [hu.1, Real.pi_lt_four]))
        have h3 : (1 : ℝ) ≤ (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ c_L := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
        exact h1.trans (one_le_mul_of_one_le_of_one_le h2 h3)
      have h1s_bd : ‖invZeta (1 - ((σ : ℂ) + (u : ℂ) * Complex.I))‖ ≤ 5 := by
        rw [invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith))]
        exact norm_inv_riemannZeta_le_five (by simp [σ]; linarith [show (2 : ℝ) ≤ (c_L : ℝ) by exact_mod_cast hcL])
      have hf_bd : ‖f u‖ ≤ 10 * (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ c_L * (u / (2 * Real.pi)) ^ c_L := by
        dsimp only [f]; rw [invZeta_sub_mirror_left_eq hu_pos.ne', norm_mul]
        have htri : ‖(chiFE ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹ - F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
            2 * ((u / (2 * Real.pi)) ^ c_L * (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ c_L) := by
          calc _ ≤ ‖(chiFE ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ + ‖F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ :=
                norm_sub_le _ _
            _ = ‖(chiFE ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ + ‖chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)‖ := by rw [norm_mul, hF0, one_mul]
            _ ≤ _ := by linarith
        calc _ ≤ (2 * ((u / (2 * Real.pi)) ^ c_L * (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ c_L)) * 5 :=
              mul_le_mul htri h1s_bd (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hE_bd : ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 2 / u := by
        have h1 := norm_shortIntervalDiffFactor_le_div Δ (s := (σ : ℂ) + (u : ℂ) * Complex.I) (by simp; linarith)
        have hre : ((σ : ℂ) + (u : ℂ) * Complex.I).re = σ := by simp
        have him : ((σ : ℂ) + (u : ℂ) * Complex.I).im = u := by simp
        have hle1 : Real.exp (σ * Δ) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hσ_neg.le hΔ0)
        rw [hre, him, abs_of_pos hu_pos] at h1
        exact h1.trans (div_le_div_of_nonneg_right (by linarith) hu_pos.le)
      have hf2 := pow_le_pow_left₀ (norm_nonneg _) hf_bd 2
      have hE2 := pow_le_pow_left₀ (norm_nonneg _) hE_bd 2
      have hupow : u ^ (2 * c_L) / u ^ 2 = u ^ (2 * c_L - 2) := by
        have : 2 * c_L = (2 * c_L - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        field_simp [hu_pos.ne']
      calc ‖f u‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
          ≤ (10 * (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ c_L * (u / (2 * Real.pi)) ^ c_L) ^ 2 * (2 / u) ^ 2 :=
            mul_le_mul hf2 hE2 (sq_nonneg _) (by positivity)
        _ = K_fac * (u ^ (2 * c_L) / u ^ 2) := by
            dsimp only [K_fac]; rw [mul_pow, mul_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            have : c_L * 2 = 2 * c_L := Nat.mul_comm _ _; rw [this]; ring
        _ = K_fac * u ^ (2 * c_L - 2) := by rw [hupow]
    have hcont_l : ContinuousOn (fun u => ‖f u‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) (Set.Icc T₀ T_U') :=
      (hf_cont.norm.pow 2).mul (((differentiable_shortIntervalDiffFactor Δ).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm.pow 2).continuousOn
    have hrhs_int : IntervalIntegrable (fun u : ℝ => K_fac * u ^ (2 * c_L - 2)) volume T₀ T_U' :=
      ((continuous_id.pow (2 * c_L - 2)).intervalIntegrable T₀ T_U').const_mul K_fac
    have hmono := intervalIntegral.integral_mono_on hTT (hcont_l.intervalIntegrable_of_Icc hTT) hrhs_int hpt_u
    rw [intervalIntegral.integral_const_mul, integral_pow] at hmono
    have hsub_nn : 0 ≤ T₀ ^ (2 * c_L - 2 + 1) := by positivity
    have h2c : 2 * c_L - 2 + 1 = 2 * c_L - 1 := by omega
    have hcast : ((2 * c_L - 2 : ℕ) : ℝ) + 1 = 2 * (c_L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * c_L)]; push_cast; ring
    rw [h2c, hcast] at hmono
    have hle_top : (T_U' ^ (2 * c_L - 1) - T₀ ^ (2 * c_L - 1)) / (2 * (c_L : ℝ) - 1) ≤
        T_U' ^ (2 * c_L - 1) / (2 * (c_L : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith [show 0 ≤ T₀ ^ (2 * c_L - 1) by positivity])
        (by have hc : (2 : ℝ) ≤ (c_L : ℝ) := by exact_mod_cast hcL
            linarith)
    exact hmono.trans (mul_le_mul_of_nonneg_left hle_top (by positivity))
  -- Combine `hv` and `hint_bd` and collect `(T_U' / (2π e^a))^{2 c_L - 1}`!
  calc (1 / Real.pi) * _
      ≤ (1 / Real.pi) * (Real.exp (2 * σ * a) * (K_fac * (T_U' ^ (2 * c_L - 1) / (2 * (c_L : ℝ) - 1)))) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hint_bd (Real.exp_pos _).le)) (by positivity)
    _ = (400 / (2 * Real.pi ^ 2 * (2 * (c_L : ℝ) - 1))) *
          (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ (2 * c_L) *
          (T_U' / (2 * Real.pi * Real.exp a)) ^ (2 * c_L - 1) := by
        dsimp only [K_fac, σ]
        have h2c1 : 2 * c_L = (2 * c_L - 1) + 1 := by omega
        have h2pi_pow : (2 * Real.pi) ^ (2 * c_L) = (2 * Real.pi) ^ (2 * c_L - 1) * (2 * Real.pi) := by
          conv_lhs => rw [h2c1, pow_succ]
        have hexp_inv : Real.exp (2 * (1 / 2 - (c_L : ℝ)) * a) * (Real.exp a) ^ (2 * c_L - 1) = 1 := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub (by omega : 1 ≤ 2 * c_L)]
          push_cast; rw [show 2 * (1 / 2 - (c_L : ℝ)) * a + (2 * (c_L : ℝ) - 1) * a = 0 by ring, Real.exp_zero]
        have hexp_eq : Real.exp (2 * (1 / 2 - (c_L : ℝ)) * a) = ((Real.exp a) ^ (2 * c_L - 1))⁻¹ :=
          eq_inv_of_mul_eq_one_left hexp_inv
        have h2c_ne : 2 * (c_L : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (c_L : ℝ) := by exact_mod_cast hcL
          linarith
        rw [hexp_eq, h2pi_pow, div_pow, mul_pow, mul_pow]
        field_simp [Real.pi_ne_zero, h2c_ne, (Real.exp_pos a).ne']
        rw [mul_pow]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness exercising BOTH `left_edge_l2_bound` and `upper_cap_l2_bound` at explicit
concrete parameters (`c_L = 2, Δ = 1, a = 3, b = 5, r = 1/2, T₀ = 12, T_U' = 20, T_U_star = 10, d = 10, M = 5, θ₀ = 0`). -/
example (hRH : RiemannHypothesis)
    (hζ_ne : riemannZeta ((1 / 2 : ℂ) + ((20 : ℝ) : ℂ) * Complex.I) ≠ 0)
    (hζ_bd : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4), ‖invZeta ((σ : ℂ) + ((20 : ℝ) : ℂ) * Complex.I)‖ ≤ 5) :
    ((1 / Real.pi) * ∫ t in (0 : ℝ)..10,
        ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in (12 : ℝ)..20,
          (invZeta (((1 / 2 - (2 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
            F0Phase (fun _ => 0) 0 * chiFE (((1 / 2 - (2 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 *
              invZeta (((1 / 2 - (2 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
            shortIntervalMellinKernel 1 3 5 (macroBump 3 5 (1 / 2)) t
              (((1 / 2 - (2 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      (400 / (2 * Real.pi ^ 2 * (2 * (2 : ℝ) - 1))) *
        (1 + (2 : ℝ) ^ 2 / (12 : ℝ) ^ 2) ^ (2 * 2) *
        ((20 : ℝ) / (2 * Real.pi * Real.exp 3)) ^ (2 * 2 - 1)) ∧
    ((1 / Real.pi) * ∫ t in (0 : ℝ)..10,
        ‖(Complex.I / (2 * Real.pi)) * ∫ σ in (1 / 2 - ((2 : ℕ) : ℝ))..(5 / 4 : ℝ),
          (invZeta ((σ : ℂ) + ((20 : ℝ) : ℂ) * Complex.I) -
            F0Phase (fun _ => 0) 0 * chiFE ((σ : ℂ) + ((20 : ℝ) : ℂ) * Complex.I) ^ 2 *
              invZeta ((σ : ℂ) + ((20 : ℝ) : ℂ) * Complex.I)) *
            shortIntervalMellinKernel 1 3 5 (macroBump 3 5 (1 / 2)) t
              ((σ : ℂ) + ((20 : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      (((2 : ℕ) : ℝ) + 3 / 4) ^ 2 * (2400 * Real.exp (5 / 4)) ^ 2 / (4 * Real.pi ^ 3) *
        (2 * (Real.exp 4 * (1 + (((2 : ℕ) : ℝ) + 2) ^ 2 / 144) ^ (2 + 1)) + 4 * Real.exp 8 + 1) ^ 2 *
        10 * 5 ^ 2 * Real.exp ((5 / 2 : ℝ) * 5) / ((20 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 4 * (10 : ℝ) ^ 6)) :=
  ⟨left_edge_l2_bound 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   upper_cap_l2_bound hRH 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num) (by norm_num) (by norm_num)
     (by nlinarith [Real.pi_gt_three, Real.add_one_le_exp (3 : ℝ)]) (by norm_num) hζ_ne hζ_bd⟩

end ZeroHardGapAH.ParityPerron
