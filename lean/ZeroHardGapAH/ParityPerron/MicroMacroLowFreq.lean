/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.MicroBumpC1AndParseval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Micro-to-Macro Low-Frequency Bridge

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
Transfers `∑_{j < K} (1/π) ∫_0^{T_U} ‖F_j(t)‖² dt` into `(1 + α) * (1/π) ∫_0^{T_U^*} ‖F_mac(u)‖² du`
plus a `G⁻⁵ δ⁻⁴`-decaying cross-leakage tail (`G = T_U^* - T_U > 0`).
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-- Pointwise Cauchy–Schwarz bound on the high-frequency cross-leakage `I_hi(t)` via `microBump_ibp3_le`. -/
private lemma micro_low_freq_hi_tail_le {y0 δ T_U T_U_star E_mac : ℝ} {j : ℕ}
    (hδ : 0 < δ) (hG_pos : 0 < T_U_star - T_U) (hEmac : 0 ≤ E_mac)
    {F_mac : ℝ → ℂ} (hFmac_sq_int : Integrable (fun u : ℝ => ‖F_mac u‖ ^ 2) volume)
    (hFmac_tot : ∫ u : ℝ, ‖F_mac u‖ ^ 2 ≤ 2 * Real.pi * E_mac)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T_U) :
    let a_j := y0 + (j : ℝ) * δ
    let b_j := y0 + ((j + 2 : ℕ) : ℝ) * δ
    let ψhat : ℝ → ℂ := fun v => ∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) *
      Complex.exp (-(Complex.I * (v : ℂ) * (y : ℂ)))
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in {u : ℝ | T_U_star < |u|}, F_mac u * conj (ψhat (u - t))‖ ^ 2 ≤
      (1 / (2 * Real.pi)) * ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5))) * E_mac := by
  intro a_j b_j ψhat
  have hpsi_bd : ∀ u ∈ {u : ℝ | T_U_star < |u|}, ‖ψhat (u - t)‖ ≤ (1200 / δ ^ 2) * |u - t| ^ (-3 : ℤ) := by
    intro u hu
    have hgap : T_U_star - T_U ≤ |u - t| := by
      have h1 : |u| - |t| ≤ |u - t| := abs_sub_abs_le_abs_sub u t
      rw [abs_of_nonneg ht.1] at h1; linarith [Set.mem_ofPred_eq.mp hu, ht.2]
    have hne_ut : u - t ≠ 0 := fun h => by rw [h, abs_zero] at hgap; linarith
    have hne : (-(Complex.I * ((u - t : ℝ) : ℂ))) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hne_ut))
    have hibp := microBump_ibp3_le (y0 := y0) hδ j hne
    have hre : (-(Complex.I * ((u - t : ℝ) : ℂ))).re = 0 := by simp
    have hnormz : ‖-(Complex.I * ((u - t : ℝ) : ℂ))‖ = |u - t| := by
      rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [hre, zero_mul, Real.exp_zero, max_self, mul_one, hnormz] at hibp
    have hb_eq : y0 + (j : ℝ) * δ + 2 * δ = b_j := by dsimp only [b_j]; push_cast; ring
    rw [hb_eq] at hibp
    have hrew : ∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) * Complex.exp (-(Complex.I * ((u - t : ℝ) : ℂ)) * (y : ℂ)) =
        ψhat (u - t) := by
      dsimp only [ψhat]
      refine intervalIntegral.integral_congr fun y _ =>
        congrArg (fun z : ℂ => (microBump y0 δ j y : ℂ) * z) (congrArg Complex.exp (by ring))
    change ‖∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) * Complex.exp (-(Complex.I * ((u - t : ℝ) : ℂ)) * (y : ℂ))‖ ≤ _ at hibp
    rw [hrew] at hibp
    refine hibp.trans (le_of_eq ?_)
    rw [div_eq_mul_inv, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast]
  obtain ⟨h6_int, h6_eq⟩ := integral_abs_ge_inv_pow6 hG_pos
  have hsub : {u : ℝ | T_U_star < |u|} ⊆ (fun u => u - t) ⁻¹' {v : ℝ | T_U_star - T_U ≤ |v|} := by
    intro u hu; simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu ⊢
    have := abs_sub_abs_le_abs_sub u t; rw [abs_of_nonneg ht.1] at this; linarith [ht.2]
  have h6_shift_full : IntegrableOn (fun u : ℝ => |u - t| ^ (-6 : ℤ))
      ((fun u => u - t) ⁻¹' {v : ℝ | T_U_star - T_U ≤ |v|}) volume :=
    ((measurePreserving_sub_right (volume : Measure ℝ) t).integrableOn_comp_preimage
      (MeasurableEquiv.subRight t).measurableEmbedding (s := {v : ℝ | T_U_star - T_U ≤ |v|})
      (f := fun v : ℝ => |v| ^ (-6 : ℤ))).mpr h6_int
  have hpsi_sq_int : IntegrableOn (fun u : ℝ => ‖ψhat (u - t)‖ ^ 2) {u : ℝ | T_U_star < |u|} volume := by
    have hcont_psi : Continuous (fun u : ℝ => ψhat (u - t)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((Complex.continuous_ofReal.comp ((continuous_microBump hδ j).comp continuous_snd)).mul (by fun_prop)) a_j b_j
    refine ((h6_shift_full.mono_set hsub).const_mul ((1200 / δ ^ 2) ^ 2)).mono' (hcont_psi.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const continuous_abs.measurable)] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb := hpsi_bd u hu
    calc ‖ψhat (u - t)‖ ^ 2 ≤ ((1200 / δ ^ 2) * |u - t| ^ (-3 : ℤ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = (1200 / δ ^ 2) ^ 2 * |u - t| ^ (-6 : ℤ) := by
          rw [mul_pow, ← zpow_natCast (|u - t| ^ (-3 : ℤ)) 2, ← zpow_mul]; norm_num
  have hpsi_sq_le : ∫ u in {u : ℝ | T_U_star < |u|}, ‖ψhat (u - t)‖ ^ 2 ≤
      (1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5)) := by
    have h6_shift_val : ∫ u in (fun u => u - t) ⁻¹' {v : ℝ | T_U_star - T_U ≤ |v|}, |u - t| ^ (-6 : ℤ) =
        2 / (5 * (T_U_star - T_U) ^ 5) := by
      rw [← h6_eq]
      exact (measurePreserving_sub_right (volume : Measure ℝ) t).setIntegral_preimage_emb
        (MeasurableEquiv.subRight t).measurableEmbedding (fun v : ℝ => |v| ^ (-6 : ℤ)) _
    calc ∫ u in {u : ℝ | T_U_star < |u|}, ‖ψhat (u - t)‖ ^ 2
        ≤ ∫ u in {u : ℝ | T_U_star < |u|}, (1200 / δ ^ 2) ^ 2 * |u - t| ^ (-6 : ℤ) := by
          refine MeasureTheory.setIntegral_mono_ae_restrict hpsi_sq_int ((h6_shift_full.mono_set hsub).const_mul _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const continuous_abs.measurable)] with u hu
          have hb := hpsi_bd u hu
          calc ‖ψhat (u - t)‖ ^ 2 ≤ ((1200 / δ ^ 2) * |u - t| ^ (-3 : ℤ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
            _ = (1200 / δ ^ 2) ^ 2 * |u - t| ^ (-6 : ℤ) := by
                rw [mul_pow, ← zpow_natCast (|u - t| ^ (-3 : ℤ)) 2, ← zpow_mul]; norm_num
      _ = (1200 / δ ^ 2) ^ 2 * ∫ u in {u : ℝ | T_U_star < |u|}, |u - t| ^ (-6 : ℤ) :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5)) := by
          rw [← h6_shift_val]
          exact mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_set h6_shift_full
            (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hsub)) (by positivity)
  have hcs : (∫ u in {u : ℝ | T_U_star < |u|}, ‖F_mac u‖ * ‖ψhat (u - t)‖) ^ 2 ≤
      (∫ u in {u : ℝ | T_U_star < |u|}, ‖F_mac u‖ ^ 2) *
        (∫ u in {u : ℝ | T_U_star < |u|}, ‖ψhat (u - t)‖ ^ 2) := by
    have hF_m : MemLp (fun u => ‖F_mac u‖) 2 (volume.restrict {u : ℝ | T_U_star < |u|}) :=
      (memLp_two_iff_integrable_sq_norm
        ((Real.continuous_sqrt.comp_aestronglyMeasurable
          (hFmac_sq_int.aestronglyMeasurable.mono_measure Measure.restrict_le_self)).congr
          (Eventually.of_forall fun u => Real.sqrt_sq (norm_nonneg _)))).mpr
        (by
          have h1 : Integrable (fun u => ‖F_mac u‖ ^ 2) (volume.restrict {u : ℝ | T_U_star < |u|}) :=
            hFmac_sq_int.integrableOn
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h1)
    have hP_m : MemLp (fun u => ‖ψhat (u - t)‖) 2 (volume.restrict {u : ℝ | T_U_star < |u|}) :=
      (memLp_two_iff_integrable_sq_norm
        ((Real.continuous_sqrt.comp_aestronglyMeasurable hpsi_sq_int.aestronglyMeasurable).congr
          (Eventually.of_forall fun u => Real.sqrt_sq (norm_nonneg _)))).mpr
        (by
          have h1 : Integrable (fun u => ‖ψhat (u - t)‖ ^ 2) (volume.restrict {u : ℝ | T_U_star < |u|}) :=
            hpsi_sq_int
          simpa [Real.norm_of_nonneg (norm_nonneg _)] using h1)
    have hprod := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => norm_nonneg _) hF_m hP_m
    have hsq := pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ => by positivity) hprod 2
    simpa [Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
           Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ => sq_nonneg _), mul_pow] using hsq
  have hF_tot : ∫ u in {u : ℝ | T_U_star < |u|}, ‖F_mac u‖ ^ 2 ≤ 2 * Real.pi * E_mac :=
    (MeasureTheory.setIntegral_le_integral (s := {u : ℝ | T_U_star < |u|}) hFmac_sq_int
      (Eventually.of_forall fun _ => sq_nonneg _)).trans hFmac_tot
  have hIhi_norm : ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in {u : ℝ | T_U_star < |u|}, F_mac u * conj (ψhat (u - t))‖ ≤
      (1 / (2 * Real.pi)) * ∫ u in {u : ℝ | T_U_star < |u|}, ‖F_mac u‖ * ‖ψhat (u - t)‖ := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∫ u in {u : ℝ | T_U_star < |u|}, F_mac u * conj (ψhat (u - t))‖
        ≤ ∫ u in {u : ℝ | T_U_star < |u|}, ‖F_mac u * conj (ψhat (u - t))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ u in {u : ℝ | T_U_star < |u|}, ‖F_mac u‖ * ‖ψhat (u - t)‖ :=
          MeasureTheory.setIntegral_congr_fun (measurableSet_lt measurable_const continuous_abs.measurable) fun u _ => by
            rw [norm_mul, Complex.norm_conj]
  calc ‖(1 / (2 * Real.pi) : ℂ) * ∫ u in {u : ℝ | T_U_star < |u|}, F_mac u * conj (ψhat (u - t))‖ ^ 2
      ≤ ((1 / (2 * Real.pi)) * ∫ u in {u : ℝ | T_U_star < |u|}, ‖F_mac u‖ * ‖ψhat (u - t)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hIhi_norm 2
    _ = (1 / (2 * Real.pi)) ^ 2 * (∫ u in {u : ℝ | T_U_star < |u|}, ‖F_mac u‖ * ‖ψhat (u - t)‖) ^ 2 := mul_pow _ _ 2
    _ ≤ (1 / (2 * Real.pi)) ^ 2 * ((2 * Real.pi * E_mac) *
          ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5)))) := by
        gcongr; exact hcs.trans (mul_le_mul hF_tot hpsi_sq_le (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (by positivity))
    _ = (1 / (2 * Real.pi)) * ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5))) * E_mac := by
        field_simp [Real.pi_ne_zero]

set_option maxHeartbeats 400000 in
/-- **Micro-to-Macro Low-Frequency Bridge (`micro_to_macro_low_freq_bridge`):**
For `φ_mac = macroBump (a - 2 r) (b + 2 r) r` (`0 < δ ≤ r`, `K ≥ 2`, `y0 = a - δ`, `b = y0 + K δ`),
any bounded measurable real function `S` on `[a - 2 r, b + 2 r]`, and `0 < T_U < T_U^*` (`G = T_U^* - T_U`),
any `α > 0`:
`∑_{j < K} (1 / π) ∫_0^{T_U} ‖F_j(t)‖² dt ≤ (1 + α) * (1 / π) ∫_0^{T_U^*} ‖F_mac(u)‖² du + tail`. -/
theorem micro_to_macro_low_freq_bridge {a b r δ M_S T_U T_U_star α : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hδr : δ ≤ r) (hK : 2 ≤ K) (hb_eq : b = a + ((K - 1 : ℕ) : ℝ) * δ)
    (hMS : 0 ≤ M_S) (hTU : 0 < T_U) (hG : T_U < T_U_star) (hα : 0 < α)
    {S : ℝ → ℝ}
    (hS_meas : AEStronglyMeasurable S (volume.restrict (Set.Icc (a - 2 * r) (b + 2 * r))))
    (hS_bd : ∀ᵐ y ∂(volume.restrict (Set.Icc (a - 2 * r) (b + 2 * r))), |S y| ≤ M_S) :
    let y0 : ℝ := a - δ
    let A : ℝ := a - 2 * r
    let B : ℝ := b + 2 * r
    let φ_mac : ℝ → ℝ := macroBump A B r
    let F_mac : ℝ → ℂ := fun u => ∫ y in A..B, (φ_mac y : ℂ) * (S y : ℂ) * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ)))
    let F_mic : ℕ → ℝ → ℂ := fun j t =>
      ∫ y in (y0 + (j : ℝ) * δ)..(y0 + ((j + 2 : ℕ) : ℝ) * δ),
        (microBump y0 δ j y : ℂ) * (S y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))
    ∑ j ∈ Finset.range K, (1 / Real.pi) * (∫ t in (0 : ℝ)..T_U, ‖F_mic j t‖ ^ 2) ≤
      (1 + α) * ((1 / Real.pi) * (∫ u in (0 : ℝ)..T_U_star, ‖F_mac u‖ ^ 2)) +
      (1 + 1 / α) * ((K : ℝ) * T_U / (2 * Real.pi ^ 2)) *
        ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5))) *
        (∫ y in A..B, (φ_mac y * S y) ^ 2) := by
  intro y0 A B φ_mac F_mac F_mic
  have hr : 0 < r := lt_of_lt_of_le hδ hδr
  have hab : a ≤ b := by rw [hb_eq]; linarith [show (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) * δ by positivity]
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have h2r : 2 * r ≤ B - A := by dsimp [A, B]; linarith
  have hG_pos : 0 < T_U_star - T_U := sub_pos.mpr hG
  have hTU_star_pos : 0 < T_U_star := lt_trans hTU hG
  -- Define `g(y) = φ_mac(y) * S(y)` on `[A, B]`
  let g : ℝ → ℂ := fun y => (φ_mac y : ℂ) * (S y : ℂ)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc A B)) :=
    (Complex.continuous_ofReal.comp (continuous_macroBump hr h2r)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hS_meas)
  have hg_bd : ∀ᵐ y ∂(volume.restrict (Set.Icc A B)), ‖g y‖ ≤ M_S := by
    filter_upwards [hS_bd] with y hy
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hmb := macroBump_bounds (a := A) (b := B) (r := r) (y := y) hr h2r
    rw [abs_of_nonneg hmb.1]
    exact (mul_le_mul hmb.2 hy (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  obtain ⟨hFmac_sq_int, hFmac_planch⟩ := exact_plancherel_interval_eq hAB hMS hg_meas hg_bd
  have hFmac_norm_eq : ∫ y in A..B, ‖g y‖ ^ 2 = ∫ y in A..B, (φ_mac y * S y) ^ 2 := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp only [g]; rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hFmac_norm_eq] at hFmac_planch
  -- Symmetry `‖F_mac(-u)‖ = ‖F_mac(u)‖` and `‖F_mic j (-t)‖ = ‖F_mic j t‖`
  have hFmac_even : ∀ u : ℝ, ‖F_mac (-u)‖ = ‖F_mac u‖ := fun u => by
    dsimp only [F_mac]; rw [← Complex.norm_conj]; refine congrArg norm ?_
    rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hAB, ← integral_conj]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    simp [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  have hFmac_cont : Continuous F_mac := by
    have hFmac_eq : F_mac = fun u : ℝ => ∫ y in Set.Icc A B, g y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ))) := by
      ext u; dsimp only [F_mac, g]; rw [intervalIntegral.integral_of_le hAB, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hFmac_eq]
    refine continuous_iff_continuousAt.mpr fun u₀ => ?_
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => M_S)
      (Eventually.of_forall fun u => hg_meas.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).aestronglyMeasurable)
      (Eventually.of_forall fun u => hg_bd.mono fun y hy => by
        rw [norm_mul, show -(Complex.I * (u : ℂ) * (y : ℂ)) = (-(u * y) : ℝ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hy)
      (integrableOn_const (hs := by simp [Real.volume_Icc]))
      (Eventually.of_forall fun y =>
        (by fun_prop : Continuous (fun u : ℝ => g y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ))))).continuousAt)
  have hFmac_symm : (1 / (2 * Real.pi)) * (∫ u in (-T_U_star)..T_U_star, ‖F_mac u‖ ^ 2) =
      (1 / Real.pi) * (∫ u in (0 : ℝ)..T_U_star, ‖F_mac u‖ ^ 2) := by
    have hint1 : IntervalIntegrable (fun u => ‖F_mac u‖ ^ 2) volume (-T_U_star) 0 :=
      (hFmac_cont.norm.pow 2).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u => ‖F_mac u‖ ^ 2) volume 0 T_U_star :=
      (hFmac_cont.norm.pow 2).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hneg : ∫ u in (-T_U_star)..(0 : ℝ), ‖F_mac u‖ ^ 2 = ∫ u in (0 : ℝ)..T_U_star, ‖F_mac u‖ ^ 2 := by
      have hcomp := intervalIntegral.integral_comp_neg (f := fun u => ‖F_mac u‖ ^ 2) (a := 0) (b := T_U_star)
      simp only [neg_zero] at hcomp; rw [← hcomp]
      exact intervalIntegral.integral_congr fun u _ => by rw [hFmac_even u]
    rw [hneg]; ring
  -- Define `g_lo(y) := (1 / (2π)) ∫_{-T_U^*}^{T_U^*} F_mac(u) e^{i u y} du`
  let g_lo : ℝ → ℂ := fun y => (1 / (2 * Real.pi) : ℂ) *
    ∫ u in (-T_U_star)..T_U_star, F_mac u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))
  have hglo_cont : Continuous g_lo :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hFmac_cont.comp continuous_snd).mul (by fun_prop)) _ _)
  -- Apply Plancherel in the OTHER variable to get `∫_A^B ‖g_lo y‖² dy ≤ (1 / (2π)) ∫_{-T_U^*}^{T_U^*} ‖F_mac u‖² du`!
  have hglo_l2 : ∫ y in A..B, ‖g_lo y‖ ^ 2 ≤ (1 / Real.pi) * (∫ u in (0 : ℝ)..T_U_star, ‖F_mac u‖ ^ 2) := by
    let h_freq : ℝ → ℂ := fun u => (1 / (2 * Real.pi) : ℂ) * F_mac (-u)
    have hFmac_bd : ∀ u : ℝ, ‖F_mac u‖ ≤ M_S * (B - A) := fun u => by
      have hrew : F_mac u = ∫ y in Set.Icc A B, g y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ))) := by
        dsimp only [F_mac, g]; rw [intervalIntegral.integral_of_le hAB, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [hrew]
      calc ‖∫ y in Set.Icc A B, g y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ)))‖
          ≤ ∫ y in Set.Icc A B, ‖g y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ)))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _y in Set.Icc A B, M_S := by
            refine MeasureTheory.setIntegral_mono_ae_restrict ?_
              (integrableOn_const (hs := by simp [Real.volume_Icc])) ?_
            · exact ((integrableOn_const (hs := by simp [Real.volume_Icc]) (C := M_S)).mono'
                (hg_meas.mul (by fun_prop : Continuous (fun y : ℝ => Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ))))).aestronglyMeasurable)
                (hg_bd.mono fun y hy => by
                  rw [Pi.mul_apply, norm_mul, show -(Complex.I * (u : ℂ) * (y : ℂ)) = ((-(u * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hy)).norm
            · filter_upwards [hg_bd] with y hy
              rw [norm_mul, show -(Complex.I * (u : ℂ) * (y : ℂ)) = ((-(u * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one]; exact hy
        _ = M_S * (B - A) := by
            rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr hAB), smul_eq_mul, mul_comm]
    have hfreq_meas : AEStronglyMeasurable h_freq (volume.restrict (Set.Icc (-T_U_star) T_U_star)) :=
      (continuous_const.mul (hFmac_cont.comp continuous_neg)).aestronglyMeasurable
    have hfreq_bd : ∀ᵐ u ∂(volume.restrict (Set.Icc (-T_U_star) T_U_star)),
        ‖h_freq u‖ ≤ (1 / (2 * Real.pi)) * (M_S * (B - A)) :=
      Eventually.of_forall fun u => by
        dsimp only [h_freq]
        rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left (hFmac_bd (-u)) (by positivity)
    have hpl := exact_plancherel_interval_le (a := -T_U_star) (b := T_U_star) (c := A) (d := B)
      (by linarith) hAB (by positivity) hfreq_meas hfreq_bd
    have hft_glo : ∀ y : ℝ, ∫ u in (-T_U_star)..T_U_star, h_freq u * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ))) = g_lo y := fun y => by
      have hgen : ∀ (F : ℝ → ℂ),
          (1 / (2 * Real.pi) : ℂ) * ∫ u in (-T_U_star)..T_U_star, F (-u) * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ))) =
          (1 / (2 * Real.pi) : ℂ) * ∫ u in (-T_U_star)..T_U_star, F u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) := fun F => by
        refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z) ?_
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun u => F u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)))
          (a := -T_U_star) (b := T_U_star)
        simp only [neg_neg] at hcomp
        exact (intervalIntegral.integral_congr fun u _ =>
          congrArg (fun z : ℂ => F (-u) * z) (congrArg Complex.exp (by push_cast; ring))).trans hcomp
      dsimp only [h_freq, g_lo]
      have hmul : ∀ u : ℝ, (1 / (2 * Real.pi) : ℂ) * F_mac (-u) * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ))) =
          (1 / (2 * Real.pi) : ℂ) * (F_mac (-u) * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))) := fun _ => mul_assoc _ _ _
      simp_rw [hmul, intervalIntegral.integral_const_mul]
      exact hgen F_mac
    have hlhs_pl : ∫ y in A..B, ‖∫ u in (-T_U_star)..T_U_star, h_freq u * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))‖ ^ 2 =
        ∫ y in A..B, ‖g_lo y‖ ^ 2 :=
      intervalIntegral.integral_congr fun y _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hft_glo y)
    rw [hlhs_pl] at hpl
    have hrhs_eq : 2 * Real.pi * ∫ u in (-T_U_star)..T_U_star, ‖h_freq u‖ ^ 2 =
        (1 / (2 * Real.pi)) * ∫ u in (-T_U_star)..T_U_star, ‖F_mac u‖ ^ 2 := by
      have hpt : ∀ u : ℝ, ‖h_freq u‖ ^ 2 = (1 / (2 * Real.pi)) ^ 2 * ‖F_mac u‖ ^ 2 := fun u => by
        dsimp only [h_freq]
        rw [norm_mul, mul_pow, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, hFmac_even u]
      simp_rw [hpt, intervalIntegral.integral_const_mul]
      field_simp [Real.pi_ne_zero]
    rw [hrhs_eq, hFmac_symm] at hpl
    exact hpl
  -- For each `j < K`, split `F_mic j t = I_lo j t + I_hi j t` via `exact_plancherel_inner_eq`!
  have hterm_j : ∀ j ∈ Finset.range K,
      (1 / Real.pi) * (∫ t in (0 : ℝ)..T_U, ‖F_mic j t‖ ^ 2) ≤
        (1 + α) * (∫ y in A..B, (microBump y0 δ j y) ^ 2 * ‖g_lo y‖ ^ 2) +
        (1 + 1 / α) * (T_U / (2 * Real.pi ^ 2)) *
          ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5))) *
          (∫ y in A..B, (φ_mac y * S y) ^ 2) := by
    intro j hj
    have hj_lt : j < K := Finset.mem_range.mp hj
    set a_j : ℝ := y0 + (j : ℝ) * δ
    set b_j : ℝ := y0 + ((j + 2 : ℕ) : ℝ) * δ
    have haj_ge : A + r ≤ a_j := by
      dsimp only [A, a_j, y0]; linarith [show (0 : ℝ) ≤ (j : ℝ) * δ by positivity]
    have hbj_le : b_j ≤ B - r := by
      dsimp only [B, b_j, y0]; rw [hb_eq]
      have h1 : ((j + 2 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ K + 1)
      have h2 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      push_cast at h1 ⊢; rw [h2]; nlinarith
    have haj_bj : a_j ≤ b_j := by dsimp only [a_j, b_j]; push_cast; linarith
    -- On `[a_j, b_j]`, `φ_mac y = 1`, and outside `[a_j, b_j]`, `microBump y0 δ j y = 0`!
    have hφ_psi : ∀ y : ℝ, microBump y0 δ j y * φ_mac y = microBump y0 δ j y := fun y => by
      by_cases hmem : a_j ≤ y ∧ y ≤ b_j
      · have h1 : φ_mac y = 1 := macroBump_eq_one hr (by linarith [hmem.1]) (by linarith [hmem.2])
        rw [h1, mul_one]
      · rw [not_and_or] at hmem
        have h0 : microBump y0 δ j y = 0 := by
          rcases hmem with h1 | h2
          · exact microBump_eq_zero_of_outside hδ j (Or.inl (le_of_not_ge h1))
          · exact microBump_eq_zero_of_outside hδ j (Or.inr (le_of_not_ge h2))
        rw [h0, zero_mul]
    -- Rewrite `F_mic j t` as `∫ y in A..B, g y * conj (ψ_j(y) e^{i t y})` and apply `exact_plancherel_inner_eq`!
    let I_lo : ℝ → ℂ := fun t => ∫ y in A..B, (microBump y0 δ j y : ℂ) * g_lo y *
      Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))
    let ψhat : ℝ → ℂ := fun v => ∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) *
      Complex.exp (-(Complex.I * (v : ℂ) * (y : ℂ)))
    let I_hi : ℝ → ℂ := fun t => (1 / (2 * Real.pi) : ℂ) *
      ∫ u in {u : ℝ | T_U_star < |u|}, F_mac u * conj (ψhat (u - t))
    have hsplit_t : ∀ t : ℝ, F_mic j t = I_lo t + I_hi t := by
      intro t
      let h_t : ℝ → ℂ := fun y => (microBump y0 δ j y : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))
      have hh_cont : Continuous h_t :=
        (Complex.continuous_ofReal.comp (continuous_microBump hδ j)).mul (by fun_prop)
      have hh_bd : ∀ᵐ y ∂(volume.restrict (Set.Icc A B)), ‖h_t y‖ ≤ 1 :=
        Eventually.of_forall fun y => by
          dsimp only [h_t]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show Complex.I * (t : ℂ) * (y : ℂ) = ((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hb := microBump_bounds (y0 := y0) hδ j y
          rw [abs_of_nonneg hb.1]; exact hb.2
      obtain ⟨hint_gh, hpar⟩ := exact_plancherel_inner_eq hAB hMS zero_le_one hg_meas hg_bd hh_cont.aestronglyMeasurable hh_bd
      have hlhs_eq : ∫ y in A..B, g y * conj (h_t y) = F_mic j t := by
        have hrew : ∀ y : ℝ, g y * conj (h_t y) =
            (microBump y0 δ j y : ℂ) * (S y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) := fun y => by
          dsimp only [g, h_t]
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          have hc : conj (Complex.I * (t : ℂ) * (y : ℂ)) = -(Complex.I * (t : ℂ) * (y : ℂ)) := by
            simp [Complex.conj_I, Complex.conj_ofReal]
          rw [hc]
          have hmp := congrArg (fun r : ℝ => (r : ℂ)) (hφ_psi y)
          push_cast at hmp; linear_combination (S y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * hmp
        simp_rw [hrew]
        dsimp only [F_mic]
        have haA : A ≤ a_j := by linarith
        have hbB : b_j ≤ B := by linarith
        rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le haj_bj]
        refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
          (Set.Ioc_subset_Ioc haA hbB) ?_
        refine Eventually.of_forall fun y hy => ?_
        have hout : y ≤ a_j ∨ b_j ≤ y := by
          simp only [Set.mem_sdiff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
          rcases hy.2 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2.le
        simp [microBump_eq_zero_of_outside hδ j hout]
      have hhhat_eq : ∀ u : ℝ, ∫ y in A..B, h_t y * Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ))) = ψhat (u - t) := fun u => by
        dsimp only [h_t, ψhat]
        have hrew : ∀ y : ℝ, (microBump y0 δ j y : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) *
              Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ))) =
            (microBump y0 δ j y : ℂ) * Complex.exp (-(Complex.I * ((u - t : ℝ) : ℂ) * (y : ℂ))) := fun y => by
          rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        simp_rw [hrew]
        have haA : A ≤ a_j := by linarith
        have hbB : b_j ≤ B := by linarith
        rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le haj_bj]
        refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
          (Set.Ioc_subset_Ioc haA hbB) ?_
        refine Eventually.of_forall fun y hy => ?_
        have hout : y ≤ a_j ∨ b_j ≤ y := by
          simp only [Set.mem_sdiff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
          rcases hy.2 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2.le
        simp [microBump_eq_zero_of_outside hδ j hout]
      simp_rw [hhhat_eq] at hint_gh hpar
      rw [hlhs_eq] at hpar
      -- Split `∫_ℝ = ∫_{|u| ≤ T_U^*} + ∫_{|u| > T_U^*}`
      have hcompl : ({u : ℝ | T_U_star < |u|})ᶜ = Set.Icc (-T_U_star) T_U_star := by
        ext u; simp [abs_le]
      have hmeas_hi : MeasurableSet {u : ℝ | T_U_star < |u|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hsplit_u := MeasureTheory.integral_add_compl hmeas_hi hint_gh
      rw [hcompl, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T_U_star ≤ T_U_star)] at hsplit_u
      -- Show `(1/(2π)) ∫_{-T_U^*}^{T_U^*} F_mac u * conj (ψhat (u - t)) = I_lo t` by Fubini!
      have hIlo_eq : (1 / (2 * Real.pi) : ℂ) * ∫ u in (-T_U_star)..T_U_star, F_mac u * conj (ψhat (u - t)) = I_lo t := by
        dsimp only [I_lo, g_lo]
        have hmul_lo : ∀ y : ℝ,
            (microBump y0 δ j y : ℂ) *
              ((1 / (2 * Real.pi) : ℂ) * ∫ u in (-T_U_star)..T_U_star, F_mac u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) *
              Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
            (1 / (2 * Real.pi) : ℂ) *
              ((microBump y0 δ j y : ℂ) *
                ((∫ u in (-T_U_star)..T_U_star, F_mac u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) *
                  Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))) := fun _ => by ring
        simp_rw [hmul_lo, intervalIntegral.integral_const_mul]
        refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z) ?_
        let K_fub : ℝ × ℝ → ℂ := fun p =>
          F_mac p.1 * (microBump y0 δ j p.2 : ℂ) * Complex.exp (Complex.I * ((p.1 - t : ℝ) : ℂ) * (p.2 : ℂ))
        have hK_cont : Continuous K_fub := by
          dsimp only [K_fub]
          exact ((hFmac_cont.comp continuous_fst).mul
            (Complex.continuous_ofReal.comp ((continuous_microBump hδ j).comp continuous_snd))).mul (by fun_prop)
        have hK_int : Integrable K_fub ((volume.restrict (Set.Ioc (-T_U_star) T_U_star)).prod (volume.restrict (Set.Ioc A B))) := by
          obtain ⟨M_k, hMk⟩ := ((isCompact_Icc (a := -T_U_star) (b := T_U_star)).prod
            (isCompact_Icc (a := A) (b := B))).exists_bound_of_continuousOn hK_cont.continuousOn
          have hconst : Integrable (fun _ : ℝ × ℝ => M_k * (1 : ℝ))
              ((volume.restrict (Set.Ioc (-T_U_star) T_U_star)).prod (volume.restrict (Set.Ioc A B))) :=
            (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_k)).mul_prod
              (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
          refine hconst.mono' hK_cont.aestronglyMeasurable ?_
          rw [Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
          simpa only [mul_one] using hMk p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
        rw [intervalIntegral.integral_of_le (by linarith : -T_U_star ≤ T_U_star), intervalIntegral.integral_of_le hAB]
        have hlhs_fub : ∫ u in Set.Ioc (-T_U_star) T_U_star, F_mac u * conj (ψhat (u - t)) =
            ∫ u in Set.Ioc (-T_U_star) T_U_star, ∫ y in Set.Ioc A B, K_fub (u, y) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
          rw [← hhhat_eq u, intervalIntegral.integral_of_le hAB, ← integral_conj, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
          dsimp only [K_fub, h_t]
          rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_conj]
          have hc1 : conj (Complex.I * (t : ℂ) * (y : ℂ)) = -(Complex.I * (t : ℂ) * (y : ℂ)) := by
            simp [Complex.conj_I, Complex.conj_ofReal]
          have hc2 : conj (-(Complex.I * (u : ℂ) * (y : ℂ))) = Complex.I * (u : ℂ) * (y : ℂ) := by
            simp [Complex.conj_I, Complex.conj_ofReal]
          rw [hc1, hc2, mul_assoc (F_mac u), mul_assoc (microBump y0 δ j y : ℂ), ← Complex.exp_add]
          have hexp : -(Complex.I * (t : ℂ) * (y : ℂ)) + Complex.I * (u : ℂ) * (y : ℂ) =
              Complex.I * ((u - t : ℝ) : ℂ) * (y : ℂ) := by push_cast; ring
          rw [hexp]
        have hrhs_fub : ∫ y in Set.Ioc A B, (microBump y0 δ j y : ℂ) *
              ((∫ u in (-T_U_star)..T_U_star, F_mac u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) *
                Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) =
            ∫ y in Set.Ioc A B, ∫ u in Set.Ioc (-T_U_star) T_U_star, K_fub (u, y) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
          rw [intervalIntegral.integral_of_le (by linarith : -T_U_star ≤ T_U_star),
              ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
          dsimp only [K_fub]
          have hexp : Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
              Complex.exp (Complex.I * ((u - t : ℝ) : ℂ) * (y : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc (microBump y0 δ j y : ℂ) * (F_mac u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) *
                Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))
              = F_mac u * (microBump y0 δ j y : ℂ) * (Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) *
                  Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) := by ring
            _ = F_mac u * (microBump y0 δ j y : ℂ) * Complex.exp (Complex.I * ((u - t : ℝ) : ℂ) * (y : ℂ)) := by rw [hexp]
        rw [hlhs_fub, hrhs_fub, MeasureTheory.integral_integral_swap hK_int]
      rw [hpar, ← hsplit_u, mul_add, hIlo_eq, add_comm]
    -- Bound `I_lo` L² norm by exact Plancherel (`exact_plancherel_interval_eq`)!
    have hIlo_l2 : (1 / Real.pi) * (∫ t in (0 : ℝ)..T_U, ‖I_lo t‖ ^ 2) ≤
        ∫ y in A..B, (microBump y0 δ j y) ^ 2 * ‖g_lo y‖ ^ 2 := by
      -- Since `I_lo` is FT of `ψ_j * g_lo`, `(1/(2π)) ∫_{-T_U}^{T_U} ‖I_lo t‖² ≤ ∫_A^B ‖ψ_j g_lo‖²`, and `I_lo` is NOT necessarily even, wait: `g_lo` IS REAL!
      have hglo_real : ∀ y : ℝ, conj (g_lo y) = g_lo y := fun y => by
        dsimp only [g_lo]
        rw [map_mul, map_div₀, map_one, map_mul, map_ofNat, Complex.conj_ofReal]
        refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z) ?_
        have hFmac_conj : ∀ u : ℝ, conj (F_mac u) = F_mac (-u) := fun u => by
          dsimp only [F_mac]
          rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hAB, ← integral_conj]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
          simp [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
        have hconj_int : conj (∫ u in (-T_U_star)..T_U_star, F_mac u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) =
            ∫ u in (-T_U_star)..T_U_star, conj (F_mac u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) := by
          rw [intervalIntegral.integral_of_le (by linarith : -T_U_star ≤ T_U_star),
              intervalIntegral.integral_of_le (by linarith : -T_U_star ≤ T_U_star), ← integral_conj]
        rw [hconj_int]
        have hcomp := intervalIntegral.integral_comp_neg
          (f := fun u => F_mac u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) (a := -T_U_star) (b := T_U_star)
        simp only [neg_neg] at hcomp
        have hcongr : ∫ u in (-T_U_star)..T_U_star, conj (F_mac u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) =
            ∫ u in (-T_U_star)..T_U_star, F_mac (-u) * Complex.exp (Complex.I * ((-u : ℝ) : ℂ) * (y : ℂ)) := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          simp only [map_mul, hFmac_conj u, ← Complex.exp_conj]
          refine congrArg (fun z : ℂ => F_mac (-u) * z) (congrArg Complex.exp ?_)
          simp [Complex.conj_I, Complex.conj_ofReal]
        exact hcongr.trans hcomp
      obtain ⟨M_lo, hMlo⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (((Complex.continuous_ofReal.comp (continuous_microBump hδ j)).mul hglo_cont).continuousOn (s := Set.Icc A B))
      have hpl := exact_plancherel_interval_le (a := A) (b := B) (c := -T_U) (d := T_U) hAB (by linarith)
        (le_trans (norm_nonneg _) (hMlo A ⟨le_rfl, hAB⟩))
        ((Complex.continuous_ofReal.comp (continuous_microBump hδ j)).mul hglo_cont).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun y hy => hMlo y hy)
      have hIlo_even : ∀ t : ℝ, ‖I_lo (-t)‖ = ‖I_lo t‖ := fun t => by
        dsimp only [I_lo]; rw [← Complex.norm_conj]; refine congrArg norm ?_
        rw [intervalIntegral.integral_of_le hAB, intervalIntegral.integral_of_le hAB, ← integral_conj]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
        simp only [map_mul, Complex.conj_ofReal, hglo_real y, ← Complex.exp_conj]
        refine congrArg (fun z : ℂ => (microBump y0 δ j y : ℂ) * g_lo y * z) ?_
        congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
      have hIlo_cont : Continuous I_lo :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (((Complex.continuous_ofReal.comp ((continuous_microBump hδ j).comp continuous_snd)).mul
            (hglo_cont.comp continuous_snd)).mul (by fun_prop)) A B
      have hIlo_sq_cont : Continuous (fun t => ‖I_lo t‖ ^ 2) := hIlo_cont.norm.pow 2
      have hsym : ∫ t in (-T_U)..T_U, ‖I_lo t‖ ^ 2 = 2 * ∫ t in (0 : ℝ)..T_U, ‖I_lo t‖ ^ 2 := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hIlo_sq_cont.intervalIntegrable (-T_U) 0) (hIlo_sq_cont.intervalIntegrable 0 T_U)]
        have hneg : ∫ t in (-T_U)..(0 : ℝ), ‖I_lo t‖ ^ 2 = ∫ t in (0 : ℝ)..T_U, ‖I_lo t‖ ^ 2 := by
          have hc := intervalIntegral.integral_comp_neg (f := fun t => ‖I_lo t‖ ^ 2) (a := 0) (b := T_U)
          simp only [neg_zero] at hc; rw [← hc]
          exact intervalIntegral.integral_congr fun t _ => by rw [hIlo_even t]
        rw [hneg]; ring
      change ∫ t in (-T_U)..T_U, ‖I_lo t‖ ^ 2 ≤ _ at hpl
      rw [hsym] at hpl
      have hnorm_sq : ∫ y in A..B, ‖(microBump y0 δ j y : ℂ) * g_lo y‖ ^ 2 =
          ∫ y in A..B, (microBump y0 δ j y) ^ 2 * ‖g_lo y‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun y _ => ?_
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      dsimp only [Pi.mul_apply, Function.comp_apply] at hpl
      rw [hnorm_sq] at hpl
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      calc (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U, ‖I_lo t‖ ^ 2
          = (1 / (2 * Real.pi)) * (2 * ∫ t in (0 : ℝ)..T_U, ‖I_lo t‖ ^ 2) := by field_simp [Real.pi_ne_zero]
        _ ≤ (1 / (2 * Real.pi)) * (2 * Real.pi * ∫ y in A..B, (microBump y0 δ j y) ^ 2 * ‖g_lo y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hpl (by positivity)
        _ = ∫ y in A..B, (microBump y0 δ j y) ^ 2 * ‖g_lo y‖ ^ 2 := by field_simp [Real.pi_ne_zero]
    -- Pointwise Cauchy–Schwarz bound on `‖I_hi t‖²` for `t ∈ [0, T_U]` via `micro_low_freq_hi_tail_le`!
    have hIhi_pt : ∀ t ∈ Set.Icc (0 : ℝ) T_U,
        ‖I_hi t‖ ^ 2 ≤ (1 / (2 * Real.pi)) *
          ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5))) *
          (∫ y in A..B, (φ_mac y * S y) ^ 2) := fun t ht => by
      have hEmac_nn : 0 ≤ ∫ y in A..B, (φ_mac y * S y) ^ 2 :=
        intervalIntegral.integral_nonneg hAB fun _ _ => sq_nonneg _
      have hF_tot : ∫ u : ℝ, ‖F_mac u‖ ^ 2 ≤ 2 * Real.pi * ∫ y in A..B, (φ_mac y * S y) ^ 2 := by
        have h2pi := congrArg (fun x : ℝ => 2 * Real.pi * x) hFmac_planch
        have hr : 2 * Real.pi * ((1 / (2 * Real.pi)) * ∫ u : ℝ, ‖F_mac u‖ ^ 2) = ∫ u : ℝ, ‖F_mac u‖ ^ 2 := by
          field_simp [Real.pi_ne_zero]
        linarith
      exact micro_low_freq_hi_tail_le hδ hG_pos hEmac_nn hFmac_sq_int hF_tot ht
    -- Combine `I_lo` and `I_hi` with weighted AM-GM `(1 + α) ‖I_lo‖² + (1 + 1/α) ‖I_hi‖²`!
    have hFmic_cont : Continuous (F_mic j) := by
      refine continuous_iff_continuousAt.mpr fun t₀ => ?_
      have hrew : ∀ t : ℝ, F_mic j t = ∫ y in Set.Icc a_j b_j,
          (microBump y0 δ j y : ℂ) * (S y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) := fun t => by
        dsimp only [F_mic]; rw [intervalIntegral.integral_of_le haj_bj, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      change ContinuousAt (fun t => F_mic j t) t₀
      simp_rw [hrew]
      have hsub : Set.Icc a_j b_j ⊆ Set.Icc A B := Set.Icc_subset_Icc (by linarith) (by linarith)
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => M_S)
        (Eventually.of_forall fun t =>
          ((Complex.continuous_ofReal.comp (continuous_microBump hδ j)).aestronglyMeasurable.mul
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable hS_meas).mono_measure (Measure.restrict_mono hsub le_rfl))).mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hS_bd] with y hy
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              show -(Complex.I * (t : ℂ) * (y : ℂ)) = (-(t * y) : ℝ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hb := microBump_bounds (y0 := y0) hδ j y
          rw [abs_of_nonneg hb.1]
          exact (mul_le_mul hb.2 hy (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
        (integrableOn_const (hs := by simp [Real.volume_Icc]))
        (Eventually.of_forall fun y =>
          (by fun_prop : Continuous (fun t : ℝ =>
            (microBump y0 δ j y : ℂ) * (S y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))).continuousAt)
    have hIlo_cont : Continuous I_lo :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (((Complex.continuous_ofReal.comp ((continuous_microBump hδ j).comp continuous_snd)).mul
          (hglo_cont.comp continuous_snd)).mul (by fun_prop)) A B
    set C_hi : ℝ := (1 / (2 * Real.pi)) * ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5))) *
      (∫ y in A..B, (φ_mac y * S y) ^ 2)
    have hFmic_sq_int : IntervalIntegrable (fun t => ‖F_mic j t‖ ^ 2) volume 0 T_U :=
      (show Continuous (fun t => ‖F_mic j t‖ ^ 2) from hFmic_cont.norm.pow 2).intervalIntegrable 0 T_U
    have hIlo_sq_int : IntervalIntegrable (fun t => ‖I_lo t‖ ^ 2) volume 0 T_U :=
      (show Continuous (fun t => ‖I_lo t‖ ^ 2) from hIlo_cont.norm.pow 2).intervalIntegrable 0 T_U
    have hmono := intervalIntegral.integral_mono_on hTU.le
      hFmic_sq_int
      ((hIlo_sq_int.const_mul (1 + α)).add (intervalIntegrable_const (c := (1 + 1 / α) * C_hi)))
      fun t ht => by
        rw [hsplit_t t]
        have hw : ‖I_lo t + I_hi t‖ ^ 2 ≤ (1 + α) * ‖I_lo t‖ ^ 2 + (1 + 1 / α) * ‖I_hi t‖ ^ 2 := by
          have h1 : ‖I_lo t + I_hi t‖ ≤ ‖I_lo t‖ + ‖I_hi t‖ := norm_add_le _ _
          have h2 : ‖I_lo t + I_hi t‖ ^ 2 ≤ (‖I_lo t‖ + ‖I_hi t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have hsq : 0 ≤ (Real.sqrt α * ‖I_lo t‖ - ‖I_hi t‖ / Real.sqrt α) ^ 2 := sq_nonneg _
          have hαs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
          have hexp : (Real.sqrt α * ‖I_lo t‖ - ‖I_hi t‖ / Real.sqrt α) ^ 2 =
              α * ‖I_lo t‖ ^ 2 - 2 * ‖I_lo t‖ * ‖I_hi t‖ + (1 / α) * ‖I_hi t‖ ^ 2 := by
            field_simp [hαs, hα.ne']; rw [Real.sq_sqrt hα.le]; ring
          nlinarith
        have hhi := mul_le_mul_of_nonneg_left (hIhi_pt t ht) (by positivity : 0 ≤ 1 + 1 / α)
        linarith
    rw [intervalIntegral.integral_add (hIlo_sq_int.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 1 / Real.pi)
    have htail_eq : (1 / Real.pi) * (T_U * ((1 + 1 / α) * C_hi)) =
        (1 + 1 / α) * (T_U / (2 * Real.pi ^ 2)) *
          ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5))) *
          (∫ y in A..B, (φ_mac y * S y) ^ 2) := by
      dsimp only [C_hi]; ring
    have hmain_le : (1 / Real.pi) * ((1 + α) * ∫ t in (0 : ℝ)..T_U, ‖I_lo t‖ ^ 2) ≤
        (1 + α) * ∫ y in A..B, (microBump y0 δ j y) ^ 2 * ‖g_lo y‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hIlo_l2 (by positivity : 0 ≤ 1 + α)
      linarith
    linarith
  -- Sum `hterm_j` over `j ∈ Finset.range K` and apply `sum_sq_microBump_le_one` + `hglo_l2`!
  have hsum := Finset.sum_le_sum hterm_j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hsum_int : ∑ j ∈ Finset.range K, ∫ y in A..B, (microBump y0 δ j y) ^ 2 * ‖g_lo y‖ ^ 2 ≤
      ∫ y in A..B, ‖g_lo y‖ ^ 2 := by
    obtain ⟨hsum_i, hsum_eq⟩ := intervalIntegral_finset_sum (a := A) (b := B) (Finset.range K)
      (fun j y => (microBump y0 δ j y) ^ 2 * ‖g_lo y‖ ^ 2)
      (fun j _ => (((continuous_microBump hδ j).pow 2).mul (hglo_cont.norm.pow 2)).intervalIntegrable A B)
    rw [hsum_eq]
    refine intervalIntegral.integral_mono_on hAB hsum_i ((hglo_cont.norm.pow 2).intervalIntegrable A B) fun y _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (sum_sq_microBump_le_one hδ hK y)
  have hmain_tot : (1 + α) * ∑ j ∈ Finset.range K, ∫ y in A..B, (microBump y0 δ j y) ^ 2 * ‖g_lo y‖ ^ 2 ≤
      (1 + α) * ((1 / Real.pi) * ∫ u in (0 : ℝ)..T_U_star, ‖F_mac u‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (hsum_int.trans hglo_l2) (by positivity)
  have htail_rew : (K : ℝ) * ((1 + 1 / α) * (T_U / (2 * Real.pi ^ 2)) *
        ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5))) * (∫ y in A..B, (φ_mac y * S y) ^ 2)) =
      (1 + 1 / α) * ((K : ℝ) * T_U / (2 * Real.pi ^ 2)) *
        ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5))) * (∫ y in A..B, (φ_mac y * S y) ^ 2) := by ring
  have hfac : ∑ x ∈ Finset.range K, (1 + α) * ∫ y in A..B, (microBump y0 δ x y) ^ 2 * ‖g_lo y‖ ^ 2 =
      (1 + α) * ∑ x ∈ Finset.range K, ∫ y in A..B, (microBump y0 δ x y) ^ 2 * ‖g_lo y‖ ^ 2 :=
    (Finset.mul_sum _ _ _).symm
  rw [Finset.mul_sum] at hsum
  linarith

end


/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `micro_to_macro_low_freq_bridge` instantiated for `S ≡ 0` on `[0, 1]`. -/
example :
    ∑ j ∈ Finset.range 2, (1 / Real.pi) * (∫ t in (0 : ℝ)..10,
      ‖∫ y in (((0 : ℝ) - 1) + (j : ℝ) * 1)..(((0 : ℝ) - 1) + ((j + 2 : ℕ) : ℝ) * 1),
        (microBump ((0 : ℝ) - 1) 1 j y : ℂ) * ((0 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2) ≤
      (1 + (1 : ℝ)) * ((1 / Real.pi) * (∫ u in (0 : ℝ)..20,
        ‖∫ y in ((0 : ℝ) - 2 * 1)..((1 : ℝ) + 2 * 1),
          (macroBump ((0 : ℝ) - 2 * 1) ((1 : ℝ) + 2 * 1) 1 y : ℂ) * ((0 : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ)))‖ ^ 2)) +
      (1 + 1 / (1 : ℝ)) * ((2 : ℝ) * 10 / (2 * Real.pi ^ 2)) *
        ((1200 / (1 : ℝ) ^ 2) ^ 2 * (2 / (5 * (20 - 10) ^ 5))) *
        (∫ y in ((0 : ℝ) - 2 * 1)..((1 : ℝ) + 2 * 1), (macroBump ((0 : ℝ) - 2 * 1) ((1 : ℝ) + 2 * 1) 1 y * (0 : ℝ)) ^ 2) :=
  micro_to_macro_low_freq_bridge (a := 0) (b := 1) (r := 1) (δ := 1) (M_S := 0) (T_U := 10) (T_U_star := 20)
    (α := 1) (K := 2) one_pos le_rfl le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) one_pos
    aestronglyMeasurable_const (Eventually.of_forall fun _ => by simp)

end ZeroHardGapAH.ParityPerron
