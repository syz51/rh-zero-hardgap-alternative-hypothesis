/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.InvZetaAndMellinTails
import ZeroHardGapAH.PureAHBase.P4A_CauchyPompeiuRect
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Central Shift `[-T₀, T₀]` & Right-Edge Mirror Bounds

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `central_band_cauchy_shift_eq`: exact Cauchy rectangle shift `5/4 → 9/16` on `[-T₀, T₀]`.
2. `central_vert_l2_bound` & `central_bottom_cap_l2_bound`: `L²` bounds on `Re = 9/16` and `u = -T₀`.
3. `right_edge_mirror_l2_bound`: `L²` bound on `-F₀ χ(5/4 + i u)² invZeta(5/4 + i u)` over `[T₀, T_U']`.
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-- **Central Band Cauchy Shift (`5/4 → 9/16` on `[-T₀, T₀]`):**
Under `RiemannHypothesis`, `invZeta * K` is holomorphic on `{Re(s) > 1/2}`, so by Cauchy's rectangle
theorem: `∫_{-T₀}^{T₀} F(5/4 + i u) = ∫_{-T₀}^{T₀} F(9/16 + i u) + I ∫_{9/16}^{5/4} F(σ - i T₀) - I ∫_{9/16}^{5/4} F(σ + i T₀)`. -/
theorem central_band_cauchy_shift_eq (hRH : RiemannHypothesis) {Δ a b r t T₀ : ℝ}
    (hr : 0 < r) (h2r : 2 * r ≤ b - a) :
    let F : ℂ → ℂ := fun s => invZeta s * shortIntervalMellinKernel Δ a b (macroBump a b r) t s
    ∫ u in (-T₀)..T₀, F ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) =
      (∫ u in (-T₀)..T₀, F ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)) +
      Complex.I * (∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ), F ((σ : ℂ) - (T₀ : ℂ) * Complex.I)) -
      Complex.I * (∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ), F ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) := by
  intro F
  have hab : a ≤ b := by linarith
  have hK_diff : Differentiable ℂ (shortIntervalMellinKernel Δ a b (macroBump a b r) t) :=
    differentiable_shortIntervalMellinKernel hab zero_le_one (continuous_macroBump hr h2r).aestronglyMeasurable
      (fun y _ => by
        have h := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r
        rw [abs_of_nonneg h.1]; exact h.2) t
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    (differentiableOn_invZeta_half_gt hRH).mul hK_diff.differentiableOn
  set z : ℂ := (9 / 16 : ℂ) - (T₀ : ℂ) * Complex.I
  set w : ℂ := (5 / 4 : ℂ) + (T₀ : ℂ) * Complex.I
  have hrect_sub : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ {s : ℂ | (1 / 2 : ℝ) < s.re} := by
    intro s hs
    have hre := hs.1
    have hzre : z.re = 9 / 16 := by simp [z]
    have hwre : w.re = 5 / 4 := by simp [w]
    rw [hzre, hwre, Set.uIcc_of_le (by norm_num : (9 / 16 : ℝ) ≤ 5 / 4)] at hre
    simp only [Set.mem_ofPred_eq]; linarith [hre.1]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable F z w ∅
    Set.countable_empty (hF_diff.continuousOn.mono hrect_sub)
    (fun s hs => hF_diff.differentiableAt (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re)
      (hrect_sub ⟨Set.uIoo_subset_uIcc_self hs.1.1, Set.uIoo_subset_uIcc_self hs.1.2⟩)))
  have hzre : z.re = 9 / 16 := by simp [z]
  have hwre : w.re = 5 / 4 := by simp [w]
  have hzim : z.im = -T₀ := by simp [z]
  have hwim : w.im = T₀ := by simp [w]
  rw [hzre, hwre, hzim, hwim] at hcauchy
  have hsub1 : ∀ σ : ℝ, (σ : ℂ) + ((-T₀ : ℝ) : ℂ) * Complex.I = (σ : ℂ) - (T₀ : ℂ) * Complex.I := fun σ => by
    push_cast; ring
  have hsub2 : ∀ u : ℝ, ((5 / 4 : ℝ) : ℂ) + (u : ℂ) * Complex.I = (5 / 4 : ℂ) + (u : ℂ) * Complex.I := fun _ => by
    push_cast; ring
  have hsub3 : ∀ u : ℝ, ((9 / 16 : ℝ) : ℂ) + (u : ℂ) * Complex.I = (9 / 16 : ℂ) + (u : ℂ) * Complex.I := fun _ => by
    push_cast; ring
  simp_rw [hsub1, hsub2, hsub3] at hcauchy
  have hmul := congrArg (fun c : ℂ => (-Complex.I) * c) hcauchy
  simp only [smul_eq_mul, mul_zero, mul_sub, mul_add, ← mul_assoc, neg_mul,
    Complex.I_mul_I, neg_neg, one_mul] at hmul
  linear_combination hmul

/-- **Central Vertical Line `Re = 9/16` L² Bound (`central_vert_l2_bound`):**
For `T₀ ≥ 12`, `Δ ≥ 0`, `T_U_star ≥ 0`:
`∫_0^{T_U_star} ‖(1/(2π)) ∫_{-T₀}^{T₀} invZeta(9/16 + iu) K(t; 9/16 + iu)‖² ≤ C_rh² * 2 T₀ * (T₀ + 2)^{1/16} * (e^{(9/16) Δ} Δ)² * e^{(9/8) b}`! -/
theorem central_vert_l2_bound (hRH : RiemannHypothesis) :
    ∃ C_rh : ℝ, 0 < C_rh ∧
      ∀ {Δ a b r T₀ T_U_star : ℝ}, 0 ≤ Δ → 0 < r → 2 * r ≤ b - a → 0 ≤ T₀ → 0 ≤ T_U_star →
        ∫ t in (0 : ℝ)..T_U_star,
            ‖(1 / (2 * Real.pi) : ℂ) *
              ∫ u in (-T₀)..T₀, invZeta ((9 / 16 : ℂ) + (u : ℂ) * Complex.I) *
                shortIntervalMellinKernel Δ a b (macroBump a b r) t ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
          Real.exp ((9 / 8) * b) * (2 * T₀ * (C_rh * (T₀ + 2) ^ (1 / 32 : ℝ)) ^ 2 *
            (Real.exp ((9 / 16) * Δ) * Δ) ^ 2) := by
  obtain ⟨C_rh, hCrh, hbd⟩ := norm_invZeta_ge_half_add_le hRH (β₀ := 1 / 16) (by norm_num) (by norm_num)
  refine ⟨C_rh, hCrh, ?_⟩
  intro Δ a b r T₀ T_U_star hΔ hr h2r hT₀ hTU
  have hab : a ≤ b := by linarith
  have hf_cont : ContinuousOn (fun u : ℝ => invZeta ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc (-T₀) T₀) := by
    have hdiff := (differentiableOn_invZeta_half_gt hRH).continuousOn
    refine hdiff.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
    intro u _; simp; norm_num
  have hv := vertical_mellin_l2_le (Δ := Δ) (σ := 9 / 16) hr h2r (by linarith : -T₀ ≤ T₀) hTU hf_cont
  have h916 : ((9 / 16 : ℝ) : ℂ) = (9 / 16 : ℂ) := by push_cast; rfl
  simp_rw [h916] at hv
  have hmax_eq : max (Real.exp (2 * (9 / 16) * a)) (Real.exp (2 * (9 / 16) * b)) = Real.exp ((9 / 8) * b) := by
    have h1 : 2 * (9 / 16 : ℝ) * a = (9 / 8) * a := by ring
    have h2 : 2 * (9 / 16 : ℝ) * b = (9 / 8) * b := by ring
    rw [h1, h2, max_eq_right (Real.exp_le_exp.mpr (by linarith))]
  rw [hmax_eq] at hv
  have hE_cont : Continuous (fun u : ℝ => shortIntervalDiffFactor Δ ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)) :=
    (differentiable_shortIntervalDiffFactor Δ).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hint_u : ∫ u in (-T₀)..T₀,
        ‖invZeta ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 *
          ‖shortIntervalDiffFactor Δ ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      2 * T₀ * (C_rh * (T₀ + 2) ^ (1 / 32 : ℝ)) ^ 2 * (Real.exp ((9 / 16) * Δ) * Δ) ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : -T₀ ≤ T₀)
      (ContinuousOn.intervalIntegrable (μ := volume) (by
        rw [Set.uIcc_of_le (by linarith)]; exact (hf_cont.norm.pow 2).mul (hE_cont.norm.pow 2).continuousOn))
      (intervalIntegrable_const (μ := volume) (c := (C_rh * (T₀ + 2) ^ (1 / 32 : ℝ)) ^ 2 * (Real.exp ((9 / 16) * Δ) * Δ) ^ 2))
      fun u hu => by
        have hz := hbd (σ := 9 / 16) (u := u) (by norm_num)
        rw [h916] at hz
        have hu_abs : |u| ≤ T₀ := abs_le.mpr hu
        have hpow : (|u| + 2) ^ (1 / 32 : ℝ) ≤ (T₀ + 2) ^ (1 / 32 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        have hz2 : ‖invZeta ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤ (C_rh * (T₀ + 2) ^ (1 / 32 : ℝ)) ^ 2 := by
          have h1 : ‖invZeta ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)‖ ≤ C_rh * (T₀ + 2) ^ (1 / 32 : ℝ) :=
            hz.trans (mul_le_mul_of_nonneg_left hpow hCrh.le)
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hE := norm_shortIntervalDiffFactor_le_length hΔ ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)
        have hre : ((9 / 16 : ℂ) + (u : ℂ) * Complex.I).re = 9 / 16 := by simp
        rw [hre, max_eq_right (Real.one_le_exp (by positivity))] at hE
        have hE2 : ‖shortIntervalDiffFactor Δ ((9 / 16 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
            (Real.exp ((9 / 16) * Δ) * Δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hE 2
        exact mul_le_mul hz2 hE2 (sq_nonneg _) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    dsimp only [Pi.mul_apply, Pi.pow_apply] at hmono
    have hlen : T₀ - -T₀ = 2 * T₀ := by ring
    rw [hlen] at hmono; linarith
  exact hv.trans (mul_le_mul_of_nonneg_left hint_u (Real.exp_pos _).le)

/-- **Central Bottom Cap `u = -T₀` (`σ ∈ [9/16, 5/4]`) L² Bound (`central_bottom_cap_l2_bound`):**
Since `|-T₀ - t| = T₀ + t ≥ T₀` for ALL `t ≥ 0`, 3-fold IBP gives `O(e^{(5/2) b} Δ² (120/r²)² T₀^{1/16 - 5})`! -/
theorem central_bottom_cap_l2_bound (hRH : RiemannHypothesis) :
    ∃ C_rh : ℝ, 0 < C_rh ∧
      ∀ {Δ a b r T₀ T_U_star : ℝ}, 0 ≤ Δ → 0 < r → 2 * r ≤ b - a → 0 ≤ b → 0 < T₀ → 0 ≤ T_U_star →
        ∫ t in (0 : ℝ)..T_U_star,
            ‖(1 / (2 * Real.pi) : ℂ) *
              (Complex.I * ∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
                invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I) *
                  shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) - (T₀ : ℂ) * Complex.I))‖ ^ 2 ≤
          ((1 / (2 * Real.pi)) * (C_rh * (T₀ + 2) ^ (1 / 32 : ℝ)) *
            (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * b))) ^ 2 *
            (1 / (5 * T₀ ^ 5)) := by
  obtain ⟨C_rh, hCrh, hbd⟩ := norm_invZeta_ge_half_add_le hRH (β₀ := 1 / 16) (by norm_num) (by norm_num)
  refine ⟨C_rh, hCrh, ?_⟩
  intro Δ a b r T₀ T_U_star hΔ hr h2r hb hT₀ hTU
  have hab : a ≤ b := by linarith
  set C_cap : ℝ := (1 / (2 * Real.pi)) * (C_rh * (T₀ + 2) ^ (1 / 32 : ℝ)) *
    (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * b))
  have hCcap_nn : 0 ≤ C_cap := by dsimp [C_cap]; positivity
  -- Pointwise bound `≤ C_cap / (T₀ + t)³` for every `t ≥ 0`
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T_U_star,
      ‖(1 / (2 * Real.pi) : ℂ) * (Complex.I * ∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
        invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I) *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) - (T₀ : ℂ) * Complex.I))‖ ^ 2 ≤
        C_cap ^ 2 / (T₀ + t) ^ 6 := by
    intro t ht
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_div, norm_one,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hnorm_int : ‖∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
          invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) - (T₀ : ℂ) * Complex.I)‖ ≤
        (C_rh * (T₀ + 2) ^ (1 / 32 : ℝ)) * (Real.exp ((5 / 4) * Δ) * Δ) *
          ((120 / r ^ 2) * Real.exp ((5 / 4) * b)) / (T₀ + t) ^ 3 := by
      have hconst := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun σ : ℝ => invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I) *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) - (T₀ : ℂ) * Complex.I))
        (a := (9 / 16 : ℝ)) (b := (5 / 4 : ℝ))
        (C := (C_rh * (T₀ + 2) ^ (1 / 32 : ℝ)) * (Real.exp ((5 / 4) * Δ) * Δ) *
          ((120 / r ^ 2) * Real.exp ((5 / 4) * b)) / (T₀ + t) ^ 3)
        fun σ hσ => by
          rw [Set.uIoc_of_le (by norm_num : (9 / 16 : ℝ) ≤ 5 / 4)] at hσ
          have hsub_eq : (σ : ℂ) - (T₀ : ℂ) * Complex.I = (σ : ℂ) + ((-T₀ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hsub_eq, norm_mul, shortIntervalMellinKernel, norm_mul]
          have hz := hbd (σ := σ) (u := -T₀) (by linarith [hσ.1])
          rw [abs_neg, abs_of_pos hT₀] at hz
          have hE := norm_shortIntervalDiffFactor_le_length hΔ ((σ : ℂ) + ((-T₀ : ℝ) : ℂ) * Complex.I)
          have hre : ((σ : ℂ) + ((-T₀ : ℝ) : ℂ) * Complex.I).re = σ := by simp
          rw [hre, max_eq_right (Real.one_le_exp (by nlinarith [hσ.1]))] at hE
          have hE' : ‖shortIntervalDiffFactor Δ ((σ : ℂ) + ((-T₀ : ℝ) : ℂ) * Complex.I)‖ ≤ Real.exp ((5 / 4) * Δ) * Δ :=
            hE.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hσ.2])) hΔ)
          have hne : (((σ : ℂ) + ((-T₀ : ℝ) : ℂ) * Complex.I)).im ≠ t := by
            simp; linarith [ht.1]
          have hΦ := norm_bumpMellinTransform_macroBump_ibp3_le (a := a) (b := b) (r := r) (t := t) hr h2r hne
          have him : ((σ : ℂ) + ((-T₀ : ℝ) : ℂ) * Complex.I).im = -T₀ := by simp
          rw [hre, him, max_eq_right (Real.exp_le_exp.mpr (by nlinarith [hσ.1, hab])),
              show |-T₀ - t| = T₀ + t by rw [show -T₀ - t = -(T₀ + t) by ring, abs_neg, abs_of_pos (by linarith [ht.1])]] at hΦ
          have hTt_pos : 0 < T₀ + t := by linarith [ht.1]
          have hΦ' : ‖bumpMellinTransform a b (macroBump a b r) t ((σ : ℂ) + ((-T₀ : ℝ) : ℂ) * Complex.I)‖ ≤
              (120 / r ^ 2) * Real.exp ((5 / 4) * b) / (T₀ + t) ^ 3 :=
            hΦ.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [hσ.2, hσ.1, hb])) (by positivity)) (by positivity))
          calc _ ≤ (C_rh * (T₀ + 2) ^ (1 / 32 : ℝ)) *
                ((Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * b) / (T₀ + t) ^ 3)) := by gcongr
            _ = _ := by ring
      have hlen : |(5 / 4 : ℝ) - 9 / 16| ≤ 1 := by norm_num
      have hTt_pos : 0 < T₀ + t := by linarith [ht.1]
      exact hconst.trans (mul_le_of_le_one_right (by positivity) hlen)
    have h1 : (1 / (2 * Real.pi)) * ‖∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
        invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I) *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) - (T₀ : ℂ) * Complex.I)‖ ≤ C_cap / (T₀ + t) ^ 3 := by
      calc _ ≤ (1 / (2 * Real.pi)) * ((C_rh * (T₀ + 2) ^ (1 / 32 : ℝ)) * (Real.exp ((5 / 4) * Δ) * Δ) *
            ((120 / r ^ 2) * Real.exp ((5 / 4) * b)) / (T₀ + t) ^ 3) := mul_le_mul_of_nonneg_left hnorm_int (by positivity)
        _ = C_cap / (T₀ + t) ^ 3 := by dsimp only [C_cap]; ring
    calc _ ≤ (C_cap / (T₀ + t) ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = C_cap ^ 2 / (T₀ + t) ^ 6 := by rw [div_pow, ← pow_mul]
  -- Continuity of LHS in `t` and exact integration of `∫_0^{T_U_star} (T₀ + t)^{-6} dt ≤ 1 / (5 T₀⁵)`!
  have hcont_lhs : Continuous (fun t : ℝ =>
      ∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
        invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I) *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) - (T₀ : ℂ) * Complex.I)) := by
    have hK_c : Continuous (fun p : ℝ × ℝ =>
        shortIntervalMellinKernel Δ a b (macroBump a b r) p.1 ((p.2 : ℂ) - (T₀ : ℂ) * Complex.I)) := by
      unfold shortIntervalMellinKernel bumpMellinTransform
      have hE_c : Continuous (fun p : ℝ × ℝ => shortIntervalDiffFactor Δ ((p.2 : ℂ) - (T₀ : ℂ) * Complex.I)) :=
        (differentiable_shortIntervalDiffFactor Δ).continuous.comp
          ((Complex.continuous_ofReal.comp continuous_snd).sub continuous_const)
      refine hE_c.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b)
      exact (Complex.continuous_ofReal.comp ((continuous_macroBump hr h2r).comp continuous_snd)).mul (by fun_prop)
    have hζ_c : ContinuousOn (fun σ : ℝ => invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I)) (Set.Icc (9 / 16) (5 / 4)) := by
      refine (differentiableOn_invZeta_half_gt hRH).continuousOn.comp
        (Complex.continuous_ofReal.sub continuous_const).continuousOn fun σ hσ => by simp; linarith [hσ.1]
    obtain ⟨M_ζ, hMζ⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ_c
    refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    have hrew : ∀ t : ℝ, ∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
          invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) - (T₀ : ℂ) * Complex.I) =
        ∫ σ in Set.Icc (9 / 16 : ℝ) (5 / 4 : ℝ),
          invZeta ((σ : ℂ) - (T₀ : ℂ) * Complex.I) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) - (T₀ : ℂ) * Complex.I) := fun t => by
      rw [intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    simp_rw [hrew]
    set B_k : ℝ := (Real.exp ((5 / 4) * Δ) * Δ) * (Real.exp ((5 / 4) * b) * (b - a))
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => max M_ζ 0 * B_k)
      (Eventually.of_forall fun t =>
        (hζ_c.aestronglyMeasurable measurableSet_Icc).mul (hK_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
        rw [norm_mul]
        refine mul_le_mul ((hMζ σ hσ).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
        unfold shortIntervalMellinKernel bumpMellinTransform; rw [norm_mul]
        have hE := norm_shortIntervalDiffFactor_le_length hΔ ((σ : ℂ) - (T₀ : ℂ) * Complex.I)
        have hre : ((σ : ℂ) - (T₀ : ℂ) * Complex.I).re = σ := by simp
        rw [hre, max_eq_right (Real.one_le_exp (by nlinarith [hσ.1]))] at hE
        have hE' : ‖shortIntervalDiffFactor Δ ((σ : ℂ) - (T₀ : ℂ) * Complex.I)‖ ≤ Real.exp ((5 / 4) * Δ) * Δ :=
          hE.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hσ.2])) hΔ)
        have hΦ : ‖∫ y in a..b, (macroBump a b r y : ℂ) *
              Complex.exp ((((σ : ℂ) - (T₀ : ℂ) * Complex.I) - (t : ℂ) * Complex.I) * (y : ℂ))‖ ≤
            Real.exp ((5 / 4) * b) * (b - a) := by
          have hc := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp ((5 / 4) * b))
            (f := fun y : ℝ => (macroBump a b r y : ℂ) *
              Complex.exp ((((σ : ℂ) - (T₀ : ℂ) * Complex.I) - (t : ℂ) * Complex.I) * (y : ℂ))) fun y hy => by
            rw [Set.uIoc_of_le hab] at hy
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
                show ((((σ : ℂ) - (T₀ : ℂ) * Complex.I) - (t : ℂ) * Complex.I) * (y : ℂ)).re = σ * y by simp]
            have hmb := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r
            rw [abs_of_nonneg hmb.1]
            have hexp : Real.exp (σ * y) ≤ Real.exp ((5 / 4) * b) :=
              Real.exp_le_exp.mpr (by nlinarith [hσ.1, hσ.2, hy.2, hb])
            exact (mul_le_mul hmb.2 hexp (Real.exp_pos _).le zero_le_one).trans (by rw [one_mul])
          rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hc
        exact mul_le_mul hE' hΦ (norm_nonneg _) (by positivity))
      (integrableOn_const (hs := by simp [Real.volume_Icc]))
      (Eventually.of_forall fun σ => (continuous_const.mul (hK_c.comp (continuous_id.prodMk continuous_const))).continuousAt)
  have hdiv6_int : IntervalIntegrable (fun t : ℝ => C_cap ^ 2 / (T₀ + t) ^ 6) volume 0 T_U_star :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hTU]
      exact continuousOn_const.div ((continuous_const.add continuous_id).pow 6).continuousOn fun t ht =>
        pow_ne_zero 6 (ne_of_gt (show 0 < T₀ + t by linarith [ht.1])))
  have hmono := intervalIntegral.integral_mono_on hTU
    (((continuous_const.mul (continuous_const.mul hcont_lhs)).norm.pow 2).intervalIntegrable 0 T_U_star)
    hdiv6_int hpt
  have hint_6 : ∫ t in (0 : ℝ)..T_U_star, C_cap ^ 2 / (T₀ + t) ^ 6 ≤ C_cap ^ 2 * (1 / (5 * T₀ ^ 5)) := by
    simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hcomp := intervalIntegral.integral_comp_add_left (f := fun u : ℝ => (u ^ 6)⁻¹) T₀ (a := 0) (b := T_U_star)
    rw [add_zero] at hcomp; rw [hcomp]
    have hftc : ∫ u in T₀..(T₀ + T_U_star), (u ^ 6)⁻¹ = 1 / (5 * T₀ ^ 5) - 1 / (5 * (T₀ + T_U_star) ^ 5) := by
      have hd : ∀ u ∈ Set.uIcc T₀ (T₀ + T_U_star),
          HasDerivAt (fun x : ℝ => -(1 / (5 * x ^ 5))) ((u ^ 6)⁻¹) u := fun u hu => by
        rw [Set.uIcc_of_le (by linarith)] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hT₀ hu.1
        have h1 : HasDerivAt (fun x : ℝ => 5 * x ^ 5) (25 * u ^ 4) u := by
          simpa [mul_assoc] using ((hasDerivAt_pow 5 u).const_mul 5).congr_deriv (by ring)
        have h2 := (h1.inv (by positivity : 5 * u ^ 5 ≠ 0)).neg
        refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [one_div])).congr_deriv ?_
        field_simp [hu_pos.ne']; ring
      have hint : IntervalIntegrable (fun u : ℝ => (u ^ 6)⁻¹) volume T₀ (T₀ + T_U_star) :=
        ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le (by linarith)]
          exact (continuous_id.pow 6).continuousOn.inv₀ fun u hu =>
            pow_ne_zero 6 (ne_of_gt (show 0 < u by linarith [hu.1])))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring
    rw [hftc, show (1 : ℝ) * (5 * T₀ ^ 5)⁻¹ = 1 / (5 * T₀ ^ 5) by ring]
    linarith [show (0 : ℝ) ≤ 1 / (5 * (T₀ + T_U_star) ^ 5) by positivity]
  exact hmono.trans hint_6

/-! ## 4. Right-Edge Mirror L² Bound on `Re(s) = 5/4`, `u ∈ [T₀, T_U']` -/

/-- **Right-Edge Mirror L² Bound (`right_edge_mirror_l2_bound`):**
Bounds the mirror `-F₀ χ(s)² invZeta(s)` added on `Re(s) = 5/4`, `u ∈ [T₀, T_U']` (`12 ≤ T₀ ≤ T_U'`):
using `vertical_mellin_l2_le` + `norm_chiFE_left_strip_le` at `α = -3/4` (`‖χ(5/4 + iu)‖ ≤ C u^{-3/4}`),
the L² norm is `≤ C_mir * e^{(5/2) b} * (e^{(5/4) Δ} Δ)² / T₀²`! -/
theorem right_edge_mirror_l2_bound {Δ a b r T₀ T_U' T_U_star θ₀ : ℝ}
    (hΔ : 0 ≤ Δ) (hr : 0 < r) (h2r : 2 * r ≤ b - a) (hT₀ : 12 ≤ T₀) (hTT : T₀ ≤ T_U') (hTU : 0 ≤ T_U_star) :
    ∫ t in (0 : ℝ)..T_U_star,
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ u in T₀..T_U',
            (F0Phase (fun _ => θ₀) 0 * chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 *
              invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp ((5 / 2) * b) * (Real.exp ((5 / 4) * Δ) * Δ) ^ 2 *
        (25 * (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3) / (2 * T₀ ^ 2) := by
  have hab : a ≤ b := by linarith
  let f : ℝ → ℂ := fun u => F0Phase (fun _ => θ₀) 0 * chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 *
    invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)
  have hf_cont : ContinuousOn f (Set.Icc T₀ T_U') := by
    have hchi_c : ContinuousOn (fun u : ℝ => chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ T_U') :=
      fun u hu => (ContinuousAt.comp (g := chiFE) (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt
        ((by fun_prop : Continuous (fun v : ℝ => (5 / 4 : ℂ) + (v : ℂ) * Complex.I)).continuousAt)).continuousWithinAt
    have hζ_c : ContinuousOn (fun u : ℝ => invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ T_U') := by
      refine ContinuousOn.congr (f := fun u : ℝ => (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹) ?_ fun u _ => by
        exact invZeta_eq_inv (by intro h; have := congrArg Complex.re h; simp at this; norm_num at this)
      refine (continuous_iff_continuousAt.mpr fun u =>
        ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta (by
          intro h; have := congrArg Complex.re h; simp at this; norm_num at this)).continuousAt
        ((by fun_prop : Continuous (fun v : ℝ => (5 / 4 : ℂ) + (v : ℂ) * Complex.I)).continuousAt)).continuousOn.inv₀
        fun u _ => riemannZeta_ne_zero_of_one_le_re (by simp; norm_num)
    exact (continuousOn_const.mul (hchi_c.pow 2)).mul hζ_c
  have hv := vertical_mellin_l2_le (Δ := Δ) (σ := 5 / 4) hr h2r hTT hTU hf_cont
  have h54 : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; rfl
  simp_rw [h54] at hv
  have hmax_eq : max (Real.exp (2 * (5 / 4) * a)) (Real.exp (2 * (5 / 4) * b)) = Real.exp ((5 / 2) * b) := by
    have h1 : 2 * (5 / 4 : ℝ) * a = (5 / 2) * a := by ring
    have h2 : 2 * (5 / 4 : ℝ) * b = (5 / 2) * b := by ring
    rw [h1, h2, max_eq_right (Real.exp_le_exp.mpr (by linarith))]
  rw [hmax_eq] at hv
  -- Pointwise bound on `‖f u‖² * ‖E_Δ(5/4 + iu)‖² ≤ C / u³`
  set C_m : ℝ := (Real.exp ((5 / 4) * Δ) * Δ) ^ 2 * (25 * (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3)
  have hE_cont : Continuous (fun u : ℝ => shortIntervalDiffFactor Δ ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) :=
    (differentiable_shortIntervalDiffFactor Δ).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hint_u : ∫ u in T₀..T_U', ‖f u‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      C_m / (2 * T₀ ^ 2) := by
    have hdiv3_int : IntervalIntegrable (fun u : ℝ => C_m / u ^ 3) volume T₀ T_U' :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hTT]
        exact continuousOn_const.div (continuous_id.pow 3).continuousOn fun u hu =>
          pow_ne_zero 3 (ne_of_gt (show 0 < u by linarith [hu.1])))
    have hmono := intervalIntegral.integral_mono_on hTT
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le hTT]; exact (hf_cont.norm.pow 2).mul (hE_cont.norm.pow 2).continuousOn))
      hdiv3_int
      fun u hu => by
        have hu12 : 12 ≤ u := le_trans hT₀ hu.1
        have hu_pos : 0 < u := by linarith
        have hchi := norm_chiFE_left_strip_le (c_L := 0) (α := -(3 / 4 : ℝ)) (u := u) (by norm_num) (by norm_num) (by linarith)
        have h54 : (((1 / 2 - -(3 / 4 : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I) = (5 / 4 : ℂ) + (u : ℂ) * Complex.I := by
          push_cast; ring
        rw [h54] at hchi
        have hfac : (1 + ((0 : ℕ) + 2 : ℝ) ^ 2 / u ^ 2) ^ (0 + 1) ≤ 2 := by
          simp only [Nat.cast_zero, zero_add, pow_one]
          have : (2 : ℝ) ^ 2 / u ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
          linarith
        have hchi' : ‖chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
            (Real.exp 4 * 2) * (u / (2 * Real.pi)) ^ (-(3 / 4 : ℝ)) :=
          hchi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (Real.exp_pos 4).le) (by positivity))
        have hchi4 : ‖chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 4 ≤
            (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3 / u ^ 3 := by
          calc _ ≤ ((Real.exp 4 * 2) * (u / (2 * Real.pi)) ^ (-(3 / 4 : ℝ))) ^ 4 :=
                pow_le_pow_left₀ (norm_nonneg _) hchi' 4
            _ = (Real.exp 4 * 2) ^ 4 * ((u / (2 * Real.pi)) ^ (-(3 / 4 : ℝ))) ^ 4 := mul_pow _ _ 4
            _ = (Real.exp 4 * 2) ^ 4 * (u / (2 * Real.pi)) ^ (-(3 : ℝ)) := by
                rw [← Real.rpow_natCast ((u / (2 * Real.pi)) ^ _), ← Real.rpow_mul (by positivity)]; norm_num
            _ = (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3 / u ^ 3 := by
                rw [Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                    div_pow, inv_div]; ring
        have hF0 : ‖F0Phase (fun _ => θ₀) 0‖ = 1 := norm_F0Phase (fun _ => θ₀) 0
        have hz : ‖invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 5 := by
          rw [invZeta_eq_inv (by intro h; have := congrArg Complex.re h; simp at this; norm_num at this)]
          exact norm_inv_riemannZeta_le_five (by simp)
        have hf2 : ‖f u‖ ^ 2 ≤ 25 * (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3 / u ^ 3 := by
          dsimp only [f]
          rw [norm_mul, norm_mul, hF0, one_mul, norm_pow, mul_pow, ← pow_mul]
          have hz2 : ‖invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤ 25 := by
            calc _ ≤ (5 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
              _ = 25 := by norm_num
          calc _ ≤ ((Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3 / u ^ 3) * 25 :=
                mul_le_mul hchi4 hz2 (sq_nonneg _) (by positivity)
            _ = _ := by ring
        have hE := norm_shortIntervalDiffFactor_le_length hΔ ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)
        have hre : ((5 / 4 : ℂ) + (u : ℂ) * Complex.I).re = 5 / 4 := by simp
        rw [hre, max_eq_right (Real.one_le_exp (by positivity))] at hE
        have hE2 := pow_le_pow_left₀ (norm_nonneg _) hE 2
        calc ‖f u‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
            ≤ (25 * (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3 / u ^ 3) * (Real.exp ((5 / 4) * Δ) * Δ) ^ 2 :=
              mul_le_mul hf2 hE2 (sq_nonneg _) (by positivity)
          _ = C_m / u ^ 3 := by dsimp only [C_m]; ring
    have hint3 : ∫ u in T₀..T_U', C_m / u ^ 3 ≤ C_m / (2 * T₀ ^ 2) := by
      simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]
      have hftc : ∫ u in T₀..T_U', (u ^ 3)⁻¹ = 1 / (2 * T₀ ^ 2) - 1 / (2 * T_U' ^ 2) := by
        have hd : ∀ u ∈ Set.uIcc T₀ T_U', HasDerivAt (fun x : ℝ => -(1 / (2 * x ^ 2))) ((u ^ 3)⁻¹) u := fun u hu => by
          rw [Set.uIcc_of_le hTT] at hu
          have hu_pos : 0 < u := by linarith [hu.1]
          have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * u) u := by
            simpa using ((hasDerivAt_pow 2 u).const_mul 2).congr_deriv (by ring)
          have h2 := (h1.inv (by positivity : 2 * u ^ 2 ≠ 0)).neg
          refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [one_div])).congr_deriv ?_
          field_simp [hu_pos.ne']; ring
        have hint : IntervalIntegrable (fun u : ℝ => (u ^ 3)⁻¹) volume T₀ T_U' :=
          ContinuousOn.intervalIntegrable (by
            rw [Set.uIcc_of_le hTT]
            exact (continuous_id.pow 3).continuousOn.inv₀ fun u hu =>
              pow_ne_zero 3 (ne_of_gt (show 0 < u by linarith [hu.1])))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; ring
      rw [hftc]
      have hle : 1 / (2 * T₀ ^ 2) - 1 / (2 * T_U' ^ 2) ≤ (2 * T₀ ^ 2)⁻¹ := by
        rw [one_div]; linarith [show (0 : ℝ) ≤ 1 / (2 * T_U' ^ 2) by positivity]
      exact mul_le_mul_of_nonneg_left hle (by dsimp [C_m]; positivity)
    exact hmono.trans hint3
  calc _ ≤ Real.exp ((5 / 2) * b) * (C_m / (2 * T₀ ^ 2)) :=
        hv.trans (mul_le_mul_of_nonneg_left hint_u (Real.exp_pos _).le)
    _ = _ := by dsimp only [C_m]; ring

end


/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `right_edge_mirror_l2_bound` on `[0, 1]` with `T₀ = 12, T_U' = 20, T_U^* = 10`. -/
example :
    ∫ t in (0 : ℝ)..10,
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ u in (12 : ℝ)..20,
            (F0Phase (fun _ => 0) 0 * chiFE ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ^ 2 *
              invZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) *
            shortIntervalMellinKernel (1 / 10) 0 1 (macroBump 0 1 (1 / 4)) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.exp ((5 / 2) * 1) * (Real.exp ((5 / 4) * (1 / 10)) * (1 / 10)) ^ 2 *
        (25 * (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3) / (2 * (12 : ℝ) ^ 2) :=
  right_edge_mirror_l2_bound (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)

end ZeroHardGapAH.ParityPerron
