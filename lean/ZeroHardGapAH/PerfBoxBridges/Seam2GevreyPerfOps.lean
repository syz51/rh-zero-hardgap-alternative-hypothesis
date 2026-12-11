/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.PerfBoxDefs
import ZeroHardGapAH.ShiftedHarper.GevreyDriftLift
import Mathlib.MeasureTheory.Integral.Prod

/-! Pure-Mathlib (`Bucket B = 0`) Gevrey-`G^σ` perforated-strip `∂̄` bulk & shifted-edge shell operators. -/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter Zeta23.XiPrime Zeta23.XiPrime.Hardy
open HardGapBarrier1 ZeroHardGapAH.PureAHBase ZeroHardGapAH.ChowlaShell
open ZeroHardGapAH.ShiftedHarper MultiscaleBulk.Bulk HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

/-! ## 1. Genuine Gevrey-`G^σ` Perforated-Strip `∂̄` & Shifted-Edge Shell Operators -/

/-- Exact left-strip complex `2 ∂_{\bar s}` derivative `(-∂_α + i ∂_u) F_k(-α, u)` on `s = (1/2 - α) + i u`
(where `∂_σ = -∂_α` and `F_k(-0, u) = exp(4π i θ(u))`). -/
def gevreyPhaseDbar (k : ℕ) (θ : ℝ → ℝ) (α u : ℝ) : ℂ :=
  -(deriv (fun a : ℝ => gevreyPhaseExt k θ (-a) u) α) +
    Complex.I * deriv (fun v : ℝ => gevreyPhaseExt k θ (-α) v) u

/-- Genuine perforated-strip `∂̄` bulk Cauchy–Pompeiu shell operator on `[1/2 - c_L', 1/2 - α_box] × ([T₀, 2 T₀] ∩ G)`. -/
def gevreyPerfDbarOp (k : ℕ) (θ : ℝ → ℝ) (X₁ X₂ α_box c_L' T₀ : ℝ) (G : Set ℝ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ α in α_box..c_L', ∫ u in Set.Icc T₀ (2 * T₀) ∩ G,
    (gevreyPhaseDbar k θ α u * chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
      riemannZeta (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
    psiSharp X₁ X₂ t (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)

/-- Genuine shifted-edge (`σ = 1/2 - c_L'`) Cauchy–Pompeiu shell operator on `[T₀, 2 T₀] ∩ G`. -/
def gevreyPerfEdgeOp (k : ℕ) (θ : ℝ → ℝ) (X₁ X₂ c_L' T₀ : ℝ) (G : Set ℝ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ u in Set.Icc T₀ (2 * T₀) ∩ G,
      ((1 - gevreyPhaseExt k θ (-c_L') u * chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2) /
        riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
      psiSharp X₁ X₂ t (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)

/-- Combined `L²([T₀, 2 T₀])` perforated-strip `∂̄` + shifted-edge Cauchy–Pompeiu shell energy
at the `11C` shell cutoffs `X₁ = c₀ T₀ / (2π)`, `X₂ = 2 X₁`. -/
def gevreyPerfStripEnergy (k : ℕ) (θ : ℝ → ℝ) (c₀ α_box c_L' T₀ : ℝ) (G : Set ℝ) : ℝ :=
  let X₁ := c₀ * T₀ / (2 * Real.pi)
  (1 / T₀) * ∫ t in T₀..(2 * T₀),
    ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t +
     gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2

private lemma iteratedDeriv_neg_loc (j : ℕ) (θ : ℝ → ℝ) :
    iteratedDeriv j (fun u => -θ u) = fun u => -iteratedDeriv j θ u := by
  induction j with
  | zero => ext u; simp
  | succ j ih =>
    ext u; rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    rw [show (fun v => -iteratedDeriv j θ v) = fun v => (-1 : ℝ) * iteratedDeriv j θ v by ext v; ring,
      deriv_const_mul_field, neg_one_mul]

private lemma norm_gevreyPhaseExt_neg_le {σ ψ : ℝ} {θ : ℝ → ℝ} {I : Set ℝ}
    (hG : IsGevreyClass σ ψ θ I) {k : ℕ} (hk : 1 ≤ k) {α u : ℝ} (hu : u ∈ I) (hα0 : 0 ≤ α) (hα_le : α ≤ gevreyStripWidth σ ψ k) :
    ‖gevreyPhaseExt k θ (-α) u‖ ≤ Real.exp (4 * Real.pi) := by
  have hGneg : IsGevreyClass σ ψ (fun v => -θ v) I :=
    ⟨hG.1, hG.2.1, fun j v hv => by rw [iteratedDeriv_neg_loc]; exact (hG.2.2.1 j v hv).neg,
     fun j hj v hv => by rw [iteratedDeriv_neg_loc, abs_neg]; exact hG.2.2.2 j hj v hv⟩
  have hnorm_eq : ‖gevreyPhaseExt k θ (-α) u‖ = ‖gevreyPhaseExt k (fun v => -θ v) α u‖ := by
    unfold gevreyPhaseExt; rw [Complex.norm_exp, Complex.norm_exp]; congr 1
    have him : (gevreyThetaExt k θ (-α) u).im = (gevreyThetaExt k (fun v => -θ v) α u).im := by
      unfold gevreyThetaExt
      have hconj : starRingEnd ℂ (∑ j ∈ Finset.range (k + 1), (((-Complex.I * (α : ℂ)) ^ j) / (Nat.factorial j : ℂ)) * ((iteratedDeriv j θ u : ℝ) : ℂ)) =
          ∑ j ∈ Finset.range (k + 1), (((-Complex.I * ((-α : ℝ) : ℂ)) ^ j) / (Nat.factorial j : ℂ)) * ((iteratedDeriv j θ u : ℝ) : ℂ) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, map_div₀, map_pow, map_neg, Complex.conj_I, Complex.conj_ofReal, map_natCast, Complex.ofReal_neg]; ring_nf
      rw [← hconj, Complex.conj_im, Complex.im_sum, Complex.im_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iteratedDeriv_neg_loc]; simp [Complex.mul_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    rw [him]; ring
  rw [hnorm_eq]; exact (gevrey_strip_nonblowup_and_dbar_bound hGneg hk hu hα0 hα_le).1

lemma gevreyPhaseDbar_eq_closed_form {σ ψ : ℝ} {θ : ℝ → ℝ} {I : Set ℝ}
    (hG : IsGevreyClass σ ψ θ I) (k : ℕ) {α u : ℝ} (hu : u ∈ I) :
    gevreyPhaseDbar k θ α u =
      (4 * Real.pi : ℂ) * Complex.I * gevreyPhaseExt k θ (-α) u *
        (Complex.I * (((-Complex.I * ((-α : ℝ) : ℂ)) ^ k) / (Nat.factorial k : ℂ)) *
          ((iteratedDeriv (k + 1) θ u : ℝ) : ℂ)) := by
  obtain ⟨_, dα, du, hdα, hdu, htel⟩ := gevrey_theta_dbar_exact k θ (-α) u (fun j _ => hG.2.2.1 j u hu)
  let c : ℂ := (4 * Real.pi : ℂ) * Complex.I
  have hdα_neg : HasDerivAt (fun a : ℝ => gevreyThetaExt k θ (-a) u) (-dα) α := by
    simpa [Function.comp_def, neg_one_smul] using HasDerivAt.scomp α hdα (hasDerivAt_neg α)
  have hdFα : HasDerivAt (fun a : ℝ => gevreyPhaseExt k θ (-a) u) (gevreyPhaseExt k θ (-α) u * (c * (-dα))) α := by
    simpa [gevreyPhaseExt, c, mul_comm] using (hdα_neg.const_mul c).cexp
  have hdFu : HasDerivAt (fun v : ℝ => gevreyPhaseExt k θ (-α) v) (gevreyPhaseExt k θ (-α) u * (c * du)) u := by
    simpa [gevreyPhaseExt, c, mul_comm] using (hdu.const_mul c).cexp
  unfold gevreyPhaseDbar; rw [hdFα.deriv, hdFu.deriv]
  calc -(gevreyPhaseExt k θ (-α) u * (c * -dα)) + Complex.I * (gevreyPhaseExt k θ (-α) u * (c * du))
      = c * gevreyPhaseExt k θ (-α) u * (dα + Complex.I * du) := by ring
    _ = _ := by rw [htel]

private lemma norm_gevreyPhaseDbar_le {σ ψ : ℝ} {θ : ℝ → ℝ} {I : Set ℝ}
    (hG : IsGevreyClass σ ψ θ I) {k : ℕ} (hk : 1 ≤ k) {α u : ℝ} (hu : u ∈ I) (hα0 : 0 ≤ α) (hα_le : α ≤ gevreyStripWidth σ ψ k) :
    ‖gevreyPhaseDbar k θ α u‖ ≤ 4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) * ((Nat.factorial k : ℝ) ^ (σ - 1)) * ψ ^ (k + 1) * α ^ k := by
  rw [gevreyPhaseDbar_eq_closed_form hG k hu]
  have hF := norm_gevreyPhaseExt_neg_le hG hk hu hα0 hα_le
  have hθ := hG.2.2.2 (k + 1) (by omega) u hu
  have hfp : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac : (Nat.factorial (k + 1) : ℝ) ^ σ / (Nat.factorial k : ℝ) = ((k + 1 : ℝ) ^ σ) * ((Nat.factorial k : ℝ) ^ (σ - 1)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) hfp.le, Nat.cast_add, Nat.cast_one,
      mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hfp, sub_eq_add_neg]
  have hn_eq : ‖(4 * Real.pi : ℂ) * Complex.I * gevreyPhaseExt k θ (-α) u *
        (Complex.I * (((-Complex.I * ((-α : ℝ) : ℂ)) ^ k) / (Nat.factorial k : ℂ)) * ((iteratedDeriv (k + 1) θ u : ℝ) : ℂ))‖ =
      4 * Real.pi * ‖gevreyPhaseExt k θ (-α) u‖ * (α ^ k / (Nat.factorial k : ℝ)) * |iteratedDeriv (k + 1) θ u| := by
    have h4pi : ‖(4 * Real.pi : ℂ)‖ = 4 * Real.pi := by
      rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_I, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs, abs_of_nonneg hα0, h4pi, mul_one, one_mul]; ring
  rw [hn_eq]
  calc 4 * Real.pi * ‖gevreyPhaseExt k θ (-α) u‖ * (α ^ k / (Nat.factorial k : ℝ)) * |iteratedDeriv (k + 1) θ u|
      ≤ 4 * Real.pi * Real.exp (4 * Real.pi) * (α ^ k / (Nat.factorial k : ℝ)) * (((Nat.factorial (k + 1) : ℝ) ^ σ) * ψ ^ (k + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by positivity)) (by positivity)) hθ (abs_nonneg _) (by positivity)
    _ = 4 * Real.pi * Real.exp (4 * Real.pi) * ((Nat.factorial (k + 1) : ℝ) ^ σ / (Nat.factorial k : ℝ)) * ψ ^ (k + 1) * α ^ k := by ring
    _ = 4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) * ((Nat.factorial k : ℝ) ^ (σ - 1)) * ψ ^ (k + 1) * α ^ k := by rw [hfac]; ring

lemma continuousAt_gevreyPhaseExt {σ ψ : ℝ} {θ : ℝ → ℝ} {I : Set ℝ}
    (hG : IsGevreyClass σ ψ θ I) (k : ℕ) {p : ℝ × ℝ} (hp : p.2 ∈ I) :
    ContinuousAt (fun q : ℝ × ℝ => gevreyPhaseExt k θ q.1 q.2) p := by
  have hfst_c : Continuous (fun q : ℝ × ℝ => (-Complex.I) * (q.1 : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)
  have hit : ∀ j : ℕ, ContinuousAt (fun q : ℝ × ℝ => ((iteratedDeriv j θ q.2 : ℝ) : ℂ)) p := fun j =>
    Complex.continuous_ofReal.continuousAt.comp ((hG.2.2.1 j p.2 hp).continuousAt.comp continuous_snd.continuousAt)
  have hsum : ∀ s : Finset ℕ, ContinuousAt (fun q : ℝ × ℝ => ∑ j ∈ s,
      (((-Complex.I * (q.1 : ℂ)) ^ j) / (Nat.factorial j : ℂ)) * ((iteratedDeriv j θ q.2 : ℝ) : ℂ)) p := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | @insert j s hj ih =>
      have hfn : (fun q : ℝ × ℝ => ∑ m ∈ insert j s, (((-Complex.I * (q.1 : ℂ)) ^ m) / (Nat.factorial m : ℂ)) * ((iteratedDeriv m θ q.2 : ℝ) : ℂ)) =
          fun q => (((-Complex.I * (q.1 : ℂ)) ^ j) / (Nat.factorial j : ℂ)) * ((iteratedDeriv j θ q.2 : ℝ) : ℂ) +
            ∑ m ∈ s, (((-Complex.I * (q.1 : ℂ)) ^ m) / (Nat.factorial m : ℂ)) * ((iteratedDeriv m θ q.2 : ℝ) : ℂ) := funext fun q => Finset.sum_insert hj
      rw [hfn]; exact ((((hfst_c.pow j).div_const (Nat.factorial j : ℂ)).continuousAt).mul (hit j)).add ih
  exact Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (hsum (Finset.range (k + 1))))

lemma continuousAt_gevreyPhaseDbarClosed {σ ψ : ℝ} {θ : ℝ → ℝ} {I : Set ℝ}
    (hG : IsGevreyClass σ ψ θ I) (k : ℕ) {p : ℝ × ℝ} (hp : p.2 ∈ I) :
    ContinuousAt (fun q : ℝ × ℝ =>
      ((4 * Real.pi : ℂ) * Complex.I) * gevreyPhaseExt k θ (-q.1) q.2 *
        (Complex.I * (((-Complex.I * ((-q.1 : ℝ) : ℂ)) ^ k) / (Nat.factorial k : ℂ)) * ((iteratedDeriv (k + 1) θ q.2 : ℝ) : ℂ))) p := by
  have hF : ContinuousAt (fun q : ℝ × ℝ => gevreyPhaseExt k θ (-q.1) q.2) p :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => gevreyPhaseExt k θ q.1 q.2) (f := fun q : ℝ × ℝ => (-q.1, q.2))
      (continuousAt_gevreyPhaseExt hG k (p := (-p.1, p.2)) hp) (continuous_fst.neg.prodMk continuous_snd).continuousAt
  have hfst_c : Continuous (fun q : ℝ × ℝ => (-Complex.I) * ((-q.1 : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst.neg)
  have hit : ContinuousAt (fun q : ℝ × ℝ => ((iteratedDeriv (k + 1) θ q.2 : ℝ) : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp ((hG.2.2.1 (k + 1) p.2 hp).continuousAt.comp continuous_snd.continuousAt)
  exact (continuousAt_const.mul hF).mul (((continuous_const.mul ((hfst_c.pow k).div_const (Nat.factorial k : ℂ))).continuousAt).mul hit)

lemma continuousOn_gevreyPhaseDbar {σ ψ : ℝ} {θ : ℝ → ℝ} {I : Set ℝ}
    (hG : IsGevreyClass σ ψ θ I) (k : ℕ) (S : Set ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => gevreyPhaseDbar k θ q.1 q.2) (S ×ˢ I) :=
  ContinuousOn.congr (fun _ hp => (continuousAt_gevreyPhaseDbarClosed hG k hp.2).continuousWithinAt)
    fun _ hp => gevreyPhaseDbar_eq_closed_form hG k hp.2

/-! ## 2. Exact `L²` Bounds for the Gevrey Shifted-Edge & `∂̄` Bulk Operators -/

private lemma norm_gevrey_edge_integrand_mul_rpow {σ ψ ω_m T₀ c_L' u : ℝ} {θ : ℝ → ℝ} {k : ℕ}
    (hG : IsGevreyClass σ ψ θ (Set.Icc T₀ (2 * T₀))) (hk : 1 ≤ k)
    (_hω : 0 < ω_m) (hT₀ : 32 ≤ T₀) (hc0 : 0 < c_L') (hc4 : c_L' ≤ 1 / 4)
    (hc_gev : c_L' ≤ gevreyStripWidth σ ψ k) (hu : u ∈ Set.Icc T₀ (2 * T₀)) :
    let X₁ := Real.exp ω_m * T₀ / (2 * Real.pi)
    ‖(1 - gevreyPhaseExt k θ (-c_L') u * chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2) /
        riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ * X₁ ^ (-c_L') ≤
      2 * Real.exp 4 * (1 + Real.exp (4 * Real.pi)) * Real.exp (-(ω_m * c_L')) *
        ‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
  intro X₁
  have hX₁_pos : 0 < X₁ := by dsimp only [X₁]; positivity
  have hT2pi_pos : 0 < T₀ / (2 * Real.pi) := by positivity
  have hu12 : 12 ≤ u := by linarith [hu.1]
  have hu2pi : 1 ≤ u / (2 * Real.pi) := (one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four])
  have hχb := norm_chiFE_bounds (α := -c_L') (u := u) (by linarith) (by linarith) hu12
  have hs_eq : ((1 / 2 + -c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I = ((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
    simp [sub_eq_add_neg]
  rw [hs_eq] at hχb; simp only [neg_neg] at hχb
  have hFk := norm_gevreyPhaseExt_neg_le hG hk hu hc0.le hc_gev
  have hsplit : ‖(1 - gevreyPhaseExt k θ (-c_L') u * chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2) /
      riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      (‖chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ +
        Real.exp (4 * Real.pi) * ‖chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) *
      ‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
    rw [sub_div]
    calc ‖(1 : ℂ) / riemannZeta _ - gevreyPhaseExt k θ (-c_L') u * chiFE _ ^ 2 / riemannZeta _‖
        ≤ ‖(1 : ℂ) / riemannZeta _‖ + ‖gevreyPhaseExt k θ (-c_L') u * (chiFE _ ^ 2 / riemannZeta _)‖ := by
          rw [mul_div_assoc]; exact norm_sub_le _ _
      _ = ‖riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ +
          ‖gevreyPhaseExt k θ (-c_L') u‖ * ‖chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
            riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
          rw [one_div, norm_inv, norm_mul]
      _ ≤ ‖riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ +
          Real.exp (4 * Real.pi) * ‖chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
            riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hFk (norm_nonneg _))
      _ = (‖chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ +
            Real.exp (4 * Real.pi) * ‖chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) *
          ‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
          rw [← norm_inv, norm_inv_zeta_left_eq (by linarith),
              norm_chiFE_sq_div_zeta_left_eq (by linarith) (by linarith) hu12, norm_inv]; ring
  have hX₁_pow : X₁ ^ (-c_L') = Real.exp (-(ω_m * c_L')) * (T₀ / (2 * Real.pi)) ^ (-c_L') := by
    dsimp only [X₁]
    rw [mul_div_assoc, Real.mul_rpow (Real.exp_pos _).le hT2pi_pos.le,
      ← Real.exp_mul, show ω_m * (-c_L') = -(ω_m * c_L') by ring]
  have hχ_hi : ‖chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ * (T₀ / (2 * Real.pi)) ^ (-c_L') ≤
      2 * Real.exp 4 := by
    have hu_le : (u / (2 * Real.pi)) ^ c_L' ≤ (2 * (T₀ / (2 * Real.pi))) ^ c_L' :=
      Real.rpow_le_rpow (by positivity) (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hu.2 (by positivity)) hc0.le
    rw [Real.mul_rpow (by norm_num) hT2pi_pos.le] at hu_le
    have h2c : (2 : ℝ) ^ c_L' ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
    calc ‖chiFE _‖ * (T₀ / (2 * Real.pi)) ^ (-c_L')
        ≤ (Real.exp 4 * (u / (2 * Real.pi)) ^ c_L') * (T₀ / (2 * Real.pi)) ^ (-c_L') :=
          mul_le_mul_of_nonneg_right hχb.2 (Real.rpow_nonneg hT2pi_pos.le _)
      _ ≤ (Real.exp 4 * (2 * (T₀ / (2 * Real.pi)) ^ c_L')) * (T₀ / (2 * Real.pi)) ^ (-c_L') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu_le.trans (mul_le_mul_of_nonneg_right h2c (Real.rpow_nonneg hT2pi_pos.le _))) (Real.exp_pos _).le) (Real.rpow_nonneg hT2pi_pos.le _)
      _ = 2 * Real.exp 4 * ((T₀ / (2 * Real.pi)) ^ c_L' * (T₀ / (2 * Real.pi)) ^ (-c_L')) := by ring
      _ = 2 * Real.exp 4 := by rw [← Real.rpow_add hT2pi_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hχ_inv : ‖chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ * (T₀ / (2 * Real.pi)) ^ (-c_L') ≤
      2 * Real.exp 4 := by
    have hinv1 : ‖chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤ Real.exp 4 * (u / (2 * Real.pi)) ^ (-c_L') := by
      have h1 := inv_anti₀ (by positivity) hχb.1
      rw [mul_inv, ← Real.exp_neg, neg_neg, ← Real.rpow_neg (by positivity)] at h1; exact h1
    have hle1 : (u / (2 * Real.pi)) ^ (-c_L') ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu2pi hc0.le)
    have hTge1 : 1 ≤ T₀ / (2 * Real.pi) := (one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four])
    have hTle1 : (T₀ / (2 * Real.pi)) ^ (-c_L') ≤ 1 := by
      rw [Real.rpow_neg hT2pi_pos.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hTge1 hc0.le)
    calc ‖chiFE _‖⁻¹ * (T₀ / (2 * Real.pi)) ^ (-c_L')
        ≤ (Real.exp 4 * 1) * 1 := mul_le_mul (hinv1.trans (mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le)) hTle1 (Real.rpow_nonneg hT2pi_pos.le _) (by positivity)
      _ ≤ 2 * Real.exp 4 := by linarith [Real.exp_pos 4]
  calc ‖(1 - gevreyPhaseExt k θ (-c_L') u * chiFE _ ^ 2) / riemannZeta _‖ * X₁ ^ (-c_L')
      ≤ ((‖chiFE _‖⁻¹ + Real.exp (4 * Real.pi) * ‖chiFE _‖) * ‖riemannZeta _‖⁻¹) *
          (Real.exp (-(ω_m * c_L')) * (T₀ / (2 * Real.pi)) ^ (-c_L')) := by
        rw [← hX₁_pow]; exact mul_le_mul_of_nonneg_right hsplit (Real.rpow_nonneg hX₁_pos.le _)
    _ = (‖chiFE _‖⁻¹ * (T₀ / (2 * Real.pi)) ^ (-c_L') +
          Real.exp (4 * Real.pi) * (‖chiFE _‖ * (T₀ / (2 * Real.pi)) ^ (-c_L'))) *
          Real.exp (-(ω_m * c_L')) * ‖riemannZeta _‖⁻¹ := by ring
    _ ≤ (2 * Real.exp 4 + Real.exp (4 * Real.pi) * (2 * Real.exp 4)) *
          Real.exp (-(ω_m * c_L')) * ‖riemannZeta _‖⁻¹ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (inv_nonneg.mpr (norm_nonneg _))
        exact add_le_add hχ_inv (mul_le_mul_of_nonneg_left hχ_hi (Real.exp_pos _).le)
    _ = 2 * Real.exp 4 * (1 + Real.exp (4 * Real.pi)) * Real.exp (-(ω_m * c_L')) * ‖riemannZeta _‖⁻¹ := by ring

set_option maxHeartbeats 600000 in
/-- **Shifted-Edge `L²` Bound for `gevreyPerfEdgeOp`:**
Under `RiemannHypothesis` + `IsGevreyClass σ ψ θ [T₀, 2 T₀]`,
`(1/T₀) ∫_{T₀}^{2T₀} ‖gevreyPerfEdgeOp ... t‖² dt ≤ 4 e⁹ (1 + e^{4π})² exp(-2 ω_m c_L') I_neg_subset 1 c_L' T₀ G`. -/
theorem gevreyPerfEdge_l2_bound (hRH : RiemannHypothesis) {σ ψ ω_m T₀ c_L' : ℝ} {θ : ℝ → ℝ}
    {k : ℕ} {G : Set ℝ}
    (hG : IsGevreyClass σ ψ θ (Set.Icc T₀ (2 * T₀))) (hk : 1 ≤ k)
    (hω : 0 < ω_m) (hT₀ : 32 ≤ T₀) (hc0 : 0 < c_L') (hc4 : c_L' ≤ 1 / 4)
    (hc_gev : c_L' ≤ gevreyStripWidth σ ψ k) (hGm : MeasurableSet G) :
    let X₁ := Real.exp ω_m * T₀ / (2 * Real.pi)
    (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2 ≤
      4 * Real.exp 9 * (1 + Real.exp (4 * Real.pi)) ^ 2 * Real.exp (-(2 * ω_m * c_L')) *
        I_neg_subset 1 c_L' T₀ G := by
  intro X₁
  have hX₁_pos : 0 < X₁ := by dsimp only [X₁]; positivity
  let f : ℝ → ℂ := fun u =>
    (1 - gevreyPhaseExt k θ (-c_L') u * chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2) /
      riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)
  let h : ℝ → ℂ := G.indicator f
  have hf_cont : ContinuousOn f (Set.Icc T₀ (2 * T₀)) := by
    have hF : ContinuousOn (fun u => gevreyPhaseExt k θ (-c_L') u) (Set.Icc T₀ (2 * T₀)) := fun u hu =>
      ((continuousAt_gevreyPhaseExt hG k (p := (-c_L', u)) hu).comp
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    have hline : Continuous (fun u : ℝ => ((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hχ : ContinuousOn (fun u : ℝ => chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ (2 * T₀)) :=
      fun u hu => ContinuousAt.comp_continuousWithinAt (g := chiFE)
        (chiFE_analyticAt (by simp; linarith [hu.1])).continuousAt hline.continuousWithinAt
    have hζ : ContinuousOn (fun u : ℝ => riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc T₀ (2 * T₀)) :=
      fun u hu => ContinuousAt.comp_continuousWithinAt (g := riemannZeta)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hu.1]))).continuousAt hline.continuousWithinAt
    have hnz : ∀ u ∈ Set.Icc T₀ (2 * T₀), riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
      fun u hu => riemannZeta_ne_zero_off_half hRH (by simp; linarith) (by simp; linarith) (by simp; linarith [hu.1])
    exact ((continuousOn_const (c := (1 : ℂ))).sub (hF.mul (hχ.pow 2))).div hζ hnz
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hMf_nn : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf T₀ ⟨le_rfl, by linarith⟩)
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc T₀ (2 * T₀))) :=
    (hf_cont.aestronglyMeasurable measurableSet_Icc).indicator hGm
  have hh_bd : ∀ᵐ u ∂(volume.restrict (Set.Icc T₀ (2 * T₀))), ‖h u‖ ≤ Mf :=
    (ae_restrict_mem measurableSet_Icc).mono fun u hu => by
      by_cases hG_u : u ∈ G
      · simp only [h, Set.indicator_of_mem hG_u]; exact hMf u hu
      · simp only [h, Set.indicator_of_notMem hG_u, norm_zero]; exact hMf_nn
  have hop_eq : ∀ t : ℝ, gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t =
      (1 / (2 * Real.pi) : ℂ) * ∫ u in T₀..(2 * T₀),
        h u * psiSharp X₁ (2 * X₁) t (((1 / 2 + -c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) := fun t => by
    unfold gevreyPerfEdgeOp; congr 1
    rw [intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hrew : (fun u => h u * psiSharp X₁ (2 * X₁) t (((1 / 2 + -c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)) =
        G.indicator (fun u => f u * psiSharp X₁ (2 * X₁) t (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
      ext u; by_cases hG_u : u ∈ G <;> simp [h, f, hG_u, sub_eq_add_neg]
    rw [hrew, MeasureTheory.setIntegral_indicator hGm]
  simp_rw [hop_eq]
  have hpl := gaussian_plancherel_vertical_op_bound_ae (β := -c_L')
    hX₁_pos (by linarith : X₁ ≤ 2 * X₁) (by linarith : 0 < T₀) (by linarith : T₀ ≤ 2 * T₀) hMf_nn hh_meas hh_bd
  have hmax : max (X₁ ^ (2 * -c_L')) ((2 * X₁) ^ (2 * -c_L')) = X₁ ^ (2 * -c_L') :=
    max_eq_left (Real.rpow_le_rpow_of_nonpos hX₁_pos (by linarith) (by linarith))
  rw [hmax] at hpl
  have hint_u : X₁ ^ (2 * -c_L') * ∫ u in T₀..(2 * T₀), ‖h u‖ ^ 2 ≤
      4 * Real.exp 8 * (1 + Real.exp (4 * Real.pi)) ^ 2 * Real.exp (-(2 * ω_m * c_L')) *
        ∫ u in Set.Icc T₀ (2 * T₀) ∩ G, ‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))) := by
    rw [intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hsq_ind : (fun u => ‖h u‖ ^ 2) = G.indicator (fun u => ‖f u‖ ^ 2) := by
      ext u; by_cases hG_u : u ∈ G <;> simp [h, hG_u]
    rw [hsq_ind, MeasureTheory.setIntegral_indicator hGm, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    have hi_lhs : IntegrableOn (fun u => X₁ ^ (2 * -c_L') * ‖f u‖ ^ 2) (Set.Icc T₀ (2 * T₀) ∩ G) volume :=
      ((hf_cont.norm.pow 2).const_mul _).integrableOn_Icc.mono_set Set.inter_subset_left
    have hi_rhs : IntegrableOn (fun u : ℝ => 4 * Real.exp 8 * (1 + Real.exp (4 * Real.pi)) ^ 2 *
        Real.exp (-(2 * ω_m * c_L')) * ‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))))
        (Set.Icc T₀ (2 * T₀) ∩ G) volume := by
      have hc_z := (continuousOn_inv_norm_zeta_vert hRH hc0 (by linarith : 12 ≤ T₀) (b := 2 * T₀)).pow 2
      have heq : Set.EqOn (fun u : ℝ => ‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))))
          (fun u : ℝ => (‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ^ 2) (Set.Icc T₀ (2 * T₀)) := by
        intro u _; dsimp only
        rw [show -(2 * (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
      exact ((hc_z.congr (fun u hu => heq hu)).const_mul _).integrableOn_Icc.mono_set Set.inter_subset_left
    refine MeasureTheory.setIntegral_mono_on hi_lhs hi_rhs (measurableSet_Icc.inter hGm) fun u hu => ?_
    have hpt := norm_gevrey_edge_integrand_mul_rpow hG hk hω hT₀ hc0 hc4 hc_gev hu.1
    have hsq := pow_le_pow_left₀ (by positivity) hpt 2
    have hX2 : (X₁ ^ (-c_L')) ^ 2 = X₁ ^ (2 * -c_L') := by
      rw [← Real.rpow_natCast (X₁ ^ (-c_L')) 2, ← Real.rpow_mul hX₁_pos.le]; congr 1; ring
    have he8 : (Real.exp 4) ^ 2 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
    have heω : (Real.exp (-(ω_m * c_L'))) ^ 2 = Real.exp (-(2 * ω_m * c_L')) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hz2 : (‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ^ 2 =
        ‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))) := by
      rw [show -(2 * (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
    calc X₁ ^ (2 * -c_L') * ‖f u‖ ^ 2 = (‖f u‖ * X₁ ^ (-c_L')) ^ 2 := by rw [mul_pow, hX2]; ring
      _ ≤ (2 * Real.exp 4 * (1 + Real.exp (4 * Real.pi)) * Real.exp (-(ω_m * c_L')) *
            ‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ^ 2 := hsq
      _ = 4 * (Real.exp 4) ^ 2 * (1 + Real.exp (4 * Real.pi)) ^ 2 * (Real.exp (-(ω_m * c_L'))) ^ 2 *
            (‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ^ 2 := by ring
      _ = _ := by rw [he8, heω, hz2]
  have he9 : Real.exp 1 * Real.exp 8 = Real.exp 9 := by rw [← Real.exp_add]; norm_num
  unfold I_neg_subset
  calc (1 / T₀) * ∫ t in T₀..(2 * T₀), _
      ≤ (1 / T₀) * (Real.exp 1 * (X₁ ^ (2 * -c_L') * ∫ u in T₀..(2 * T₀), ‖h u‖ ^ 2)) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpl (div_nonneg zero_le_one (by linarith : (0 : ℝ) < T₀).le)
    _ ≤ (1 / T₀) * (Real.exp 1 * (4 * Real.exp 8 * (1 + Real.exp (4 * Real.pi)) ^ 2 *
          Real.exp (-(2 * ω_m * c_L')) *
          ∫ u in Set.Icc T₀ (2 * T₀) ∩ G, ‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_u (Real.exp_pos 1).le) (by positivity)
    _ = 4 * (Real.exp 1 * Real.exp 8) * (1 + Real.exp (4 * Real.pi)) ^ 2 * Real.exp (-(2 * ω_m * c_L')) *
          ((1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀) ∩ G, ‖riemannZeta (((1 / 2 + c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ)))) := by ring
    _ = _ := by rw [he9]

set_option maxHeartbeats 600000 in
/-- **Perforated-Strip `∂̄` Bulk `L²` Bound for `gevreyPerfDbarOp`:**
By weighted Cauchy–Schwarz (`r(α) = α^{k - 1/2} e^{-ω_m α}`), Tonelli,
`gaussian_plancherel_vertical_op_bound_ae`, `gevrey_strip_nonblowup_and_dbar_bound`, and
`gevrey_half_gamma_integral_le`:
`(1/T₀) ∫_{T₀}^{2T₀} ‖gevreyPerfDbarOp ... t‖² dt ≤ 4 e⁹ * (4π e^{4π} (k+1)^σ (k!)^{σ-1} ψ^{k+1} √C_sub * (3 k! / ω_m^{k+1/2}))²`. -/
theorem gevreyPerfDbar_l2_bound (hRH : RiemannHypothesis) {σ ψ ω_m T₀ α_box c_L' C_sub : ℝ}
    {θ : ℝ → ℝ} {k : ℕ} {G : Set ℝ}
    (hG : IsGevreyClass σ ψ θ (Set.Icc T₀ (2 * T₀))) (hk : 1 ≤ k)
    (hω : 0 < ω_m) (hT₀ : 32 ≤ T₀) (hα_pos : 0 < α_box) (hα_le : α_box ≤ c_L')
    (hc4 : c_L' ≤ 1 / 4) (hc_gev : c_L' ≤ gevreyStripWidth σ ψ k) (hGm : MeasurableSet G)
    (hCsub : 0 < C_sub)
    (hIneg : ∀ α ∈ Set.Icc α_box c_L', I_neg_subset 1 α T₀ G ≤ C_sub / α) :
    let X₁ := Real.exp ω_m * T₀ / (2 * Real.pi)
    (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t‖ ^ 2 ≤
      4 * Real.exp 9 *
        (4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
          ((Nat.factorial k : ℝ) ^ (σ - 1)) * ψ ^ (k + 1) * Real.sqrt C_sub *
          (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2))) ^ 2 := by
  intro X₁
  have hX₁_pos : 0 < X₁ := by dsimp only [X₁]; positivity
  have hT2pi_pos : 0 < T₀ / (2 * Real.pi) := by positivity
  set B_k : ℝ := 4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
    ((Nat.factorial k : ℝ) ^ (σ - 1)) * ψ ^ (k + 1)
  have hBk_nn : 0 ≤ B_k := by have := hG.2.1; dsimp only [B_k]; positivity
  let r : ℝ → ℝ := fun α => α ^ ((k : ℝ) - 1 / 2) * Real.exp (-(ω_m * α))
  have hr_pos : ∀ α ∈ Set.Icc α_box c_L', 0 < r α := fun α hα =>
    mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hα_pos hα.1) _) (Real.exp_pos _)
  have hr_cont : ContinuousOn r (Set.Icc α_box c_L') :=
    (ContinuousOn.rpow_const (s := Set.Icc α_box c_L') continuousOn_id fun α (hα : α ∈ Set.Icc α_box c_L') => Or.inl (lt_of_lt_of_le hα_pos hα.1).ne').mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  let g : ℝ → ℝ → ℂ := fun α u =>
    gevreyPhaseDbar k θ α u * chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
      riemannZeta (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)
  let V : ℝ → ℝ → ℂ := fun α t =>
    (1 / (2 * Real.pi : ℂ)) *
      ∫ u in Set.Icc T₀ (2 * T₀) ∩ G,
        g α u * psiSharp X₁ (2 * X₁) t (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Set.Icc α_box c_L' ×ˢ Set.Icc T₀ (2 * T₀)) := by
    have hdbar := continuousOn_gevreyPhaseDbar hG k (Set.Icc α_box c_L')
    have hline : Continuous (fun q : ℝ × ℝ => ((1 / 2 - q.1 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hχ : ContinuousOn (fun q : ℝ × ℝ => chiFE (((1 / 2 - q.1 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I))
        (Set.Icc α_box c_L' ×ˢ Set.Icc T₀ (2 * T₀)) := fun p hp =>
      ((chiFE_analyticAt (by simp; linarith [hp.2.1])).continuousAt.comp hline.continuousAt).continuousWithinAt
    have hζ : ContinuousOn (fun q : ℝ × ℝ => riemannZeta (((1 / 2 - q.1 : ℝ) : ℂ) + (q.2 : ℂ) * Complex.I))
        (Set.Icc α_box c_L' ×ˢ Set.Icc T₀ (2 * T₀)) := fun p hp =>
      ((differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith [hp.2.1]))).continuousAt.comp hline.continuousAt).continuousWithinAt
    exact (hdbar.mul (hχ.pow 2)).div hζ fun p hp =>
      riemannZeta_ne_zero_off_half hRH (by simp; linarith [hp.1.2]) (by simp; linarith [hp.1.1]) (by simp; linarith [hp.2.1])
  have hV_cont : ContinuousOn (fun q : ℝ × ℝ => V q.1 q.2) (Set.Icc α_box c_L' ×ˢ Set.Icc T₀ (2 * T₀)) := by
    obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg_cont
    have hMg_nn : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg (α_box, T₀) ⟨⟨le_rfl, hα_le⟩, ⟨le_rfl, by linarith⟩⟩)
    have hMψ : ∀ α ∈ Set.Icc α_box c_L', ∀ t u : ℝ,
        ‖psiSharp X₁ (2 * X₁) t (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          max (X₁ ^ (-α_box)) (X₁ ^ (-c_L')) * Real.log 2 := fun α hα t u => by
      have h1 := norm_psiSharp_le_length (X₂ := 2 * X₁) (t := t) hX₁_pos (by linarith)
        (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)
      rw [show (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I).re - 1 / 2 = -α by simp,
        show 2 * X₁ / X₁ = 2 by field_simp [hX₁_pos.ne']] at h1
      have hmax : max (X₁ ^ (-α)) ((2 * X₁) ^ (-α)) = X₁ ^ (-α) :=
        max_eq_left (Real.rpow_le_rpow_of_nonpos hX₁_pos (by linarith) (by linarith [hα.1]))
      rw [hmax] at h1
      have hmono : X₁ ^ (-α) ≤ max (X₁ ^ (-α_box)) (X₁ ^ (-c_L')) := by
        by_cases hX1 : 1 ≤ X₁
        · exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hα.1])).trans (le_max_left _ _)
        · push Not at hX1
          exact (Real.rpow_le_rpow_of_exponent_ge hX₁_pos hX1.le (by linarith [hα.2])).trans (le_max_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_right hmono (Real.log_nonneg (by norm_num)))
    set Mψ : ℝ := max (X₁ ^ (-α_box)) (X₁ ^ (-c_L')) * Real.log 2
    have hpsi_c : Continuous (fun r : (ℝ × ℝ) × ℝ =>
        psiSharp X₁ (2 * X₁) r.1.2 (((1 / 2 - r.1.1 : ℝ) : ℂ) + (r.2 : ℂ) * Complex.I)) := by
      unfold psiSharp
      have hK : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
          Complex.exp (((((1 / 2 - z.1.1.1 : ℝ) : ℂ) + (z.1.2 : ℂ) * Complex.I) - 1 / 2 - (z.1.1.2 : ℂ) * Complex.I) * (z.2 : ℂ))) := by
        have hc1 : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ => ((1 / 2 - z.1.1.1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.comp (continuous_fst.comp continuous_fst)))
        have hc2 : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ => (z.1.2 : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).mul continuous_const
        have hc3 : Continuous (fun z : ((ℝ × ℝ) × ℝ) × ℝ => (z.1.1.2 : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).mul continuous_const
        exact Complex.continuous_exp.comp ((((hc1.add hc2).sub continuous_const).sub hc3).mul (Complex.continuous_ofReal.comp continuous_snd))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK (Real.log X₁) (Real.log (2 * X₁))
    have hV_int : ContinuousOn (fun q : ℝ × ℝ => ∫ u in Set.Icc T₀ (2 * T₀) ∩ G,
        g q.1 u * psiSharp X₁ (2 * X₁) q.2 (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I))
        (Set.Icc α_box c_L' ×ˢ Set.Icc T₀ (2 * T₀)) := by
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => Mg * Mψ) ?_ ?_ ?_ ?_
      · intro q hq
        have h1 : ContinuousOn (fun u => g q.1 u) (Set.Icc T₀ (2 * T₀)) := fun u hu =>
          ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => g p.1 p.2) (f := fun u : ℝ => (q.1, u)) (hg_cont (q.1, u) ⟨hq.1, hu⟩)
            ((continuous_const (y := q.1)).prodMk continuous_id).continuousWithinAt fun _ h => ⟨hq.1, h⟩
        have h2 : Continuous (fun u : ℝ => psiSharp X₁ (2 * X₁) q.2 (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
          simpa only [Function.comp_def, id_eq] using hpsi_c.comp (continuous_const.prodMk continuous_id)
        exact ((h1.mul h2.continuousOn).mono Set.inter_subset_left).aestronglyMeasurable (measurableSet_Icc.inter hGm)
      · intro q hq
        exact (ae_restrict_mem (measurableSet_Icc.inter hGm)).mono fun u hu => by
          rw [norm_mul]; exact mul_le_mul (hMg (q.1, u) ⟨hq.1, hu.1⟩) (hMψ q.1 hq.1 q.2 u) (norm_nonneg _) hMg_nn
      · exact integrableOn_const (by
          have hfin : volume (Set.Icc T₀ (2 * T₀) ∩ G) ≤ volume (Set.Icc T₀ (2 * T₀)) := measure_mono Set.inter_subset_left
          exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) hfin)
      · exact (ae_restrict_mem (measurableSet_Icc.inter hGm)).mono fun u hu => by
          have h2q : Continuous (fun q : ℝ × ℝ => psiSharp X₁ (2 * X₁) q.2 (((1 / 2 - q.1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
            simpa only [Function.comp_def, id_eq] using hpsi_c.comp (continuous_id.prodMk continuous_const)
          have h1q : ContinuousOn (fun q : ℝ × ℝ => g q.1 u) (Set.Icc α_box c_L' ×ˢ Set.Icc T₀ (2 * T₀)) := fun q hq =>
            ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => g p.1 p.2) (f := fun q : ℝ × ℝ => (q.1, u)) (hg_cont (q.1, u) ⟨hq.1, hu.1⟩)
              (continuous_fst.prodMk (continuous_const (y := u))).continuousWithinAt fun _ h => ⟨h.1, hu.1⟩
          exact h1q.mul h2q.continuousOn
    exact continuousOn_const.mul hV_int
  have hslice : ∀ α ∈ Set.Icc α_box c_L',
      (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖V α t‖ ^ 2 ≤ 4 * Real.exp 9 * B_k ^ 2 * C_sub * (r α) ^ 2 := by
    intro α hα
    have hα0 : 0 < α := lt_of_lt_of_le hα_pos hα.1
    let hα_fn : ℝ → ℂ := G.indicator (g α)
    have hgα : ContinuousOn (g α) (Set.Icc T₀ (2 * T₀)) := fun u hu =>
      ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => g p.1 p.2) (f := fun u : ℝ => (α, u)) (hg_cont (α, u) ⟨hα, hu⟩)
        ((continuous_const (y := α)).prodMk continuous_id).continuousWithinAt fun _ h => ⟨hα, h⟩
    obtain ⟨Mα, hMα⟩ := isCompact_Icc.exists_bound_of_continuousOn hgα
    have hMα_nn : 0 ≤ Mα := le_trans (norm_nonneg _) (hMα T₀ ⟨le_rfl, by linarith⟩)
    have hV_eq : ∀ t : ℝ, V α t = (1 / (2 * Real.pi) : ℂ) * ∫ u in T₀..(2 * T₀),
        hα_fn u * psiSharp X₁ (2 * X₁) t (((1 / 2 + -α : ℝ) : ℂ) + (u : ℂ) * Complex.I) := fun t => by
      dsimp only [V]; congr 1
      rw [intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hrew : (fun u => hα_fn u * psiSharp X₁ (2 * X₁) t (((1 / 2 + -α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) =
          G.indicator (fun u => g α u * psiSharp X₁ (2 * X₁) t (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
        ext u; by_cases hGu : u ∈ G <;> simp [hα_fn, hGu, sub_eq_add_neg]
      rw [hrew, MeasureTheory.setIntegral_indicator hGm]
    simp_rw [hV_eq]
    have hpl := gaussian_plancherel_vertical_op_bound_ae (β := -α)
      hX₁_pos (by linarith : X₁ ≤ 2 * X₁) (by linarith : 0 < T₀) (by linarith : T₀ ≤ 2 * T₀) hMα_nn
      ((hgα.aestronglyMeasurable measurableSet_Icc).indicator hGm)
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu => by
        by_cases hGu : u ∈ G
        · simp only [Set.indicator_of_mem hGu]; exact hMα u hu
        · simp only [Set.indicator_of_notMem hGu, norm_zero]; exact hMα_nn)
    rw [max_eq_left (Real.rpow_le_rpow_of_nonpos hX₁_pos (by linarith) (by linarith))] at hpl
    have hpt_u : ∀ u ∈ Set.Icc T₀ (2 * T₀),
        ‖g α u‖ * X₁ ^ (-α) ≤ 2 * Real.exp 4 * B_k * α ^ k * Real.exp (-(ω_m * α)) *
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := fun u hu => by
      dsimp only [g]
      have hd := norm_gevreyPhaseDbar_le hG hk hu hα0.le (hα.2.trans hc_gev)
      have hu12 : 12 ≤ u := by linarith [hu.1]
      have hχb := norm_chiFE_bounds (α := -α) (u := u) (by linarith [hα.2]) (by linarith) hu12
      have hs_eq : ((1 / 2 + -α : ℝ) : ℂ) + (u : ℂ) * Complex.I = ((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
        simp [sub_eq_add_neg]
      rw [hs_eq] at hχb; simp only [neg_neg] at hχb
      have hquot : ‖chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
          riemannZeta (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ =
          ‖chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
        simpa only [norm_inv] using norm_chiFE_sq_div_zeta_left_eq (α := α) (by linarith [hα.2]) (by linarith) hu12
      have hX_pow : X₁ ^ (-α) = Real.exp (-(ω_m * α)) * (T₀ / (2 * Real.pi)) ^ (-α) := by
        dsimp only [X₁]; rw [mul_div_assoc, Real.mul_rpow (Real.exp_pos _).le hT2pi_pos.le,
          ← Real.exp_mul, show ω_m * (-α) = -(ω_m * α) by ring]
      have hχ_canc : ‖chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ * (T₀ / (2 * Real.pi)) ^ (-α) ≤ 2 * Real.exp 4 := by
        have hu_le : (u / (2 * Real.pi)) ^ α ≤ (2 * (T₀ / (2 * Real.pi))) ^ α :=
          Real.rpow_le_rpow (by positivity) (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hu.2 (by positivity)) hα0.le
        rw [Real.mul_rpow (by norm_num) hT2pi_pos.le] at hu_le
        have h2a : (2 : ℝ) ^ α ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.2])).trans_eq (Real.rpow_one 2)
        calc ‖chiFE _‖ * (T₀ / (2 * Real.pi)) ^ (-α)
            ≤ (Real.exp 4 * (2 * (T₀ / (2 * Real.pi)) ^ α)) * (T₀ / (2 * Real.pi)) ^ (-α) :=
              mul_le_mul_of_nonneg_right (hχb.2.trans (mul_le_mul_of_nonneg_left (hu_le.trans (mul_le_mul_of_nonneg_right h2a (Real.rpow_nonneg hT2pi_pos.le _))) (Real.exp_pos _).le)) (Real.rpow_nonneg hT2pi_pos.le _)
          _ = 2 * Real.exp 4 * ((T₀ / (2 * Real.pi)) ^ α * (T₀ / (2 * Real.pi)) ^ (-α)) := by ring
          _ = 2 * Real.exp 4 := by rw [← Real.rpow_add hT2pi_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      rw [mul_div_assoc, norm_mul, hquot, hX_pow]
      calc ‖gevreyPhaseDbar k θ α u‖ * (‖chiFE _‖ * ‖riemannZeta _‖⁻¹) * (Real.exp (-(ω_m * α)) * (T₀ / (2 * Real.pi)) ^ (-α))
          = ‖gevreyPhaseDbar k θ α u‖ * (‖chiFE _‖ * (T₀ / (2 * Real.pi)) ^ (-α)) * Real.exp (-(ω_m * α)) * ‖riemannZeta _‖⁻¹ := by ring
        _ ≤ (B_k * α ^ k) * (2 * Real.exp 4) * Real.exp (-(ω_m * α)) * ‖riemannZeta _‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (inv_nonneg.mpr (norm_nonneg _))
            exact mul_le_mul hd hχ_canc (by positivity) (by positivity)
        _ = 2 * Real.exp 4 * B_k * α ^ k * Real.exp (-(ω_m * α)) * ‖riemannZeta _‖⁻¹ := by ring
    have hint_u : X₁ ^ (2 * -α) * ∫ u in T₀..(2 * T₀), ‖hα_fn u‖ ^ 2 ≤
        4 * Real.exp 8 * B_k ^ 2 * α ^ (2 * k) * Real.exp (-(2 * ω_m * α)) *
          ∫ u in Set.Icc T₀ (2 * T₀) ∩ G, ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))) := by
      rw [intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hsq_ind : (fun u => ‖hα_fn u‖ ^ 2) = G.indicator (fun u => ‖g α u‖ ^ 2) := by
        ext u; by_cases hGu : u ∈ G <;> simp [hα_fn, hGu]
      rw [hsq_ind, MeasureTheory.setIntegral_indicator hGm, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul]
      have hi_lhs : IntegrableOn (fun u => X₁ ^ (2 * -α) * ‖g α u‖ ^ 2) (Set.Icc T₀ (2 * T₀) ∩ G) volume :=
        ((hgα.norm.pow 2).const_mul _).integrableOn_Icc.mono_set Set.inter_subset_left
      have hi_rhs : IntegrableOn (fun u : ℝ => 4 * Real.exp 8 * B_k ^ 2 * α ^ (2 * k) * Real.exp (-(2 * ω_m * α)) *
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))))
          (Set.Icc T₀ (2 * T₀) ∩ G) volume := by
        have hc_z := (continuousOn_inv_norm_zeta_vert hRH hα0 (by linarith : 12 ≤ T₀) (b := 2 * T₀)).pow 2
        have heq : Set.EqOn (fun u : ℝ => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))))
            (fun u : ℝ => (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ^ 2) (Set.Icc T₀ (2 * T₀)) := by
          intro u _; dsimp only
          rw [show -(2 * (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
        exact ((hc_z.congr (fun u hu => heq hu)).const_mul _).integrableOn_Icc.mono_set Set.inter_subset_left
      refine MeasureTheory.setIntegral_mono_on hi_lhs hi_rhs (measurableSet_Icc.inter hGm) fun u hu => ?_
      have hsq := pow_le_pow_left₀ (by positivity) (hpt_u u hu.1) 2
      have hX2 : (X₁ ^ (-α)) ^ 2 = X₁ ^ (2 * -α) := by
        rw [← Real.rpow_natCast (X₁ ^ (-α)) 2, ← Real.rpow_mul hX₁_pos.le]; congr 1; ring
      have he8 : (Real.exp 4) ^ 2 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
      have heω : (Real.exp (-(ω_m * α))) ^ 2 = Real.exp (-(2 * ω_m * α)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hz2 : (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ^ 2 =
          ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-(2 * (1 : ℝ))) := by
        rw [show -(2 * (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
      calc X₁ ^ (2 * -α) * ‖g α u‖ ^ 2 = (‖g α u‖ * X₁ ^ (-α)) ^ 2 := by rw [mul_pow, hX2]; ring
        _ ≤ _ := hsq
        _ = 4 * (Real.exp 4) ^ 2 * B_k ^ 2 * (α ^ k) ^ 2 * (Real.exp (-(ω_m * α))) ^ 2 *
              (‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) ^ 2 := by ring
        _ = _ := by rw [he8, heω, hz2, ← pow_mul, mul_comm k 2]
    have he9 : Real.exp 1 * Real.exp 8 = Real.exp 9 := by rw [← Real.exp_add]; norm_num
    have hr2 : α ^ (2 * k) * Real.exp (-(2 * ω_m * α)) / α = (r α) ^ 2 := by
      dsimp only [r]
      rw [mul_pow, ← Real.rpow_natCast (α ^ ((k : ℝ) - 1 / 2)) 2, ← Real.rpow_mul hα0.le,
        ← Real.exp_nat_mul, show ((k : ℝ) - 1 / 2) * ((2 : ℕ) : ℝ) = (2 * k : ℕ) - (1 : ℝ) by push_cast; ring,
        Real.rpow_sub hα0, Real.rpow_natCast, Real.rpow_one, show (2 : ℕ) * -(ω_m * α) = -(2 * ω_m * α) by push_cast; ring]
      ring
    calc (1 / T₀) * ∫ t in T₀..(2 * T₀), _
        ≤ (1 / T₀) * (Real.exp 1 * (X₁ ^ (2 * -α) * ∫ u in T₀..(2 * T₀), ‖hα_fn u‖ ^ 2)) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpl (div_nonneg zero_le_one (by linarith : (0 : ℝ) < T₀).le)
      _ ≤ 4 * Real.exp 9 * B_k ^ 2 * α ^ (2 * k) * Real.exp (-(2 * ω_m * α)) * I_neg_subset 1 α T₀ G := by
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_u (Real.exp_pos 1).le) (by positivity : (0 : ℝ) ≤ 1 / T₀)
          refine h1.trans_eq ?_; unfold I_neg_subset; rw [← he9]; ring
      _ ≤ 4 * Real.exp 9 * B_k ^ 2 * α ^ (2 * k) * Real.exp (-(2 * ω_m * α)) * (C_sub / α) :=
          mul_le_mul_of_nonneg_left (hIneg α hα) (by positivity)
      _ = 4 * Real.exp 9 * B_k ^ 2 * C_sub * (α ^ (2 * k) * Real.exp (-(2 * ω_m * α)) / α) := by ring
      _ = 4 * Real.exp 9 * B_k ^ 2 * C_sub * (r α) ^ 2 := by rw [hr2]
  have hdbar_eq : ∀ t : ℝ, gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t = ∫ α in α_box..c_L', V α t := fun t => by
    unfold gevreyPerfDbarOp; dsimp only [V]; rw [intervalIntegral.integral_const_mul]
  have hcs_t : ∀ t ∈ Set.Icc T₀ (2 * T₀),
      ‖∫ α in α_box..c_L', V α t‖ ^ 2 ≤ (∫ α in α_box..c_L', r α) * ∫ α in α_box..c_L', ‖V α t‖ ^ 2 / r α := by
    intro t ht
    have hVt : ContinuousOn (fun α : ℝ => V α t) (Set.Icc α_box c_L') := fun α hα =>
      ContinuousWithinAt.comp (g := fun q : ℝ × ℝ => V q.1 q.2) (f := fun z : ℝ => (z, t)) (hV_cont (α, t) ⟨hα, ht⟩)
        (continuous_id.prodMk (continuous_const (y := t))).continuousWithinAt fun _ h => ⟨h, ht⟩
    have h1 : ‖∫ α in α_box..c_L', V α t‖ ≤ ∫ α in α_box..c_L', Real.sqrt (r α) * (‖V α t‖ / Real.sqrt (r α)) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hα_le).trans_eq ?_
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le hα_le] at hα
      have hsq : 0 < Real.sqrt (r α) := Real.sqrt_pos.mpr (hr_pos α hα)
      field_simp [hsq.ne']
    have ha_c : ContinuousOn (fun α => Real.sqrt (r α)) (Set.Icc α_box c_L') := Real.continuous_sqrt.comp_continuousOn hr_cont
    have hb_c : ContinuousOn (fun α => ‖V α t‖ / Real.sqrt (r α)) (Set.Icc α_box c_L') :=
      hVt.norm.div ha_c fun α hα => (Real.sqrt_pos.mpr (hr_pos α hα)).ne'
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Set.Ioc α_box c_L'))
      (Real.HolderConjugate.two_two) (ae_of_all _ fun α => Real.sqrt_nonneg (r α))
      (ae_of_all _ fun α => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (by obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_c
          exact MeasureTheory.MemLp.of_bound ((ha_c.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M
            ((ae_restrict_mem measurableSet_Ioc).mono fun α hα => hM α (Set.Ioc_subset_Icc_self hα)))
      (by obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hb_c
          exact MeasureTheory.MemLp.of_bound ((hb_c.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) M
            ((ae_restrict_mem measurableSet_Ioc).mono fun α hα => hM α (Set.Ioc_subset_Icc_self hα)))
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp_rw [intervalIntegral.integral_of_le hα_le] at hsq1 ⊢
    have hsq2 := pow_le_pow_left₀ (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun α _ => by positivity) hcs 2
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_natCast (_ ^ _) 2,
      ← Real.rpow_mul (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity),
      ← Real.rpow_mul (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity)] at hsq2
    norm_num at hsq2
    have hrew1 : ∫ α in Set.Ioc α_box c_L', Real.sqrt (r α) ^ (2 : ℕ) = ∫ α in Set.Ioc α_box c_L', r α :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun α hα => Real.sq_sqrt (hr_pos α (Set.Ioc_subset_Icc_self hα)).le
    have hrew2 : ∫ α in Set.Ioc α_box c_L', (‖V α t‖ / Real.sqrt (r α)) ^ (2 : ℕ) = ∫ α in Set.Ioc α_box c_L', ‖V α t‖ ^ 2 / r α :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun α hα => by
        rw [div_pow, Real.sq_sqrt (hr_pos α (Set.Ioc_subset_Icc_self hα)).le]
    rw [hrew1, hrew2] at hsq2
    exact hsq1.trans hsq2
  have hQ_cont : ContinuousOn (fun q : ℝ × ℝ => ‖V q.1 q.2‖ ^ 2 / r q.1) (Set.Icc α_box c_L' ×ˢ Set.Icc T₀ (2 * T₀)) :=
    (hV_cont.norm.pow 2).div (hr_cont.comp continuous_fst.continuousOn fun _ hq => hq.1)
      fun q hq => (hr_pos q.1 hq.1).ne'
  have hQ_int : Integrable (fun q : ℝ × ℝ => ‖V q.2 q.1‖ ^ 2 / r q.2)
      ((volume.restrict (Set.Ioc T₀ (2 * T₀))).prod (volume.restrict (Set.Ioc α_box c_L'))) := by
    rw [Measure.prod_restrict]
    have hsw : ContinuousOn (fun q : ℝ × ℝ => ‖V q.2 q.1‖ ^ 2 / r q.2) (Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc α_box c_L') := fun q hq =>
      ContinuousWithinAt.comp (g := fun q : ℝ × ℝ => ‖V q.1 q.2‖ ^ 2 / r q.1) (f := fun z : ℝ × ℝ => (z.2, z.1))
        (hQ_cont (q.2, q.1) ⟨hq.2, hq.1⟩) (continuous_snd.prodMk continuous_fst).continuousWithinAt fun _ h => ⟨h.2, h.1⟩
    exact (hsw.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap : ∫ t in T₀..(2 * T₀), ∫ α in α_box..c_L', ‖V α t‖ ^ 2 / r α = ∫ α in α_box..c_L', ∫ t in T₀..(2 * T₀), ‖V α t‖ ^ 2 / r α := by
    rw [intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀)]
    simp_rw [intervalIntegral.integral_of_le hα_le]
    rw [MeasureTheory.integral_integral_swap hQ_int]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun α _ => (intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀)).symm
  have hr_int_le : ∫ α in α_box..c_L', r α ≤ 3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2) := by
    have hgam := gevrey_half_gamma_integral_le hk hω (lt_of_lt_of_le hα_pos hα_le)
    have hnn : 0 ≤ ∫ α in (0 : ℝ)..α_box, r α :=
      intervalIntegral.integral_nonneg hα_pos.le fun α hα => mul_nonneg (Real.rpow_nonneg hα.1 _) (Real.exp_pos _).le
    have hi1 : IntervalIntegrable r volume 0 α_box := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact ((ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).intervalIntegrable_of_Icc hα_pos.le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 (hr_cont.intervalIntegrable_of_Icc hα_le)
    linarith [hgam, hsplit, hnn]
  have hr_int_nn : 0 ≤ ∫ α in α_box..c_L', r α := intervalIntegral.integral_nonneg hα_le fun α hα => (hr_pos α hα).le
  simp_rw [hdbar_eq]
  have hi_lhs : IntervalIntegrable (fun t => ‖∫ α in α_box..c_L', V α t‖ ^ 2) volume T₀ (2 * T₀) := by
    have hcont_t : ContinuousOn (fun t => ∫ α in α_box..c_L', V α t) (Set.Icc T₀ (2 * T₀)) := by
      obtain ⟨MV, hMV⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hV_cont
      simp_rw [intervalIntegral.integral_of_le hα_le]
      exact MeasureTheory.continuousOn_of_dominated (bound := fun _ => MV)
        (fun t ht => (ContinuousOn.mono (s := Set.Icc α_box c_L') (t := Set.Ioc α_box c_L')
          (fun α hα => ContinuousWithinAt.comp (g := fun q : ℝ × ℝ => V q.1 q.2) (f := fun z : ℝ => (z, t))
            (hV_cont (α, t) ⟨hα, ht⟩) (continuous_id.prodMk (continuous_const (y := t))).continuousWithinAt fun _ h => ⟨h, ht⟩)
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (fun t ht => (ae_restrict_mem measurableSet_Ioc).mono fun α hα => hMV (α, t) ⟨Set.Ioc_subset_Icc_self hα, ht⟩)
        (integrableOn_const (by simp [Real.volume_Ioc]))
        ((ae_restrict_mem measurableSet_Ioc).mono fun α hα => fun t ht =>
          ContinuousWithinAt.comp (g := fun q : ℝ × ℝ => V q.1 q.2) (f := fun z : ℝ => (α, z))
            (hV_cont (α, t) ⟨Set.Ioc_subset_Icc_self hα, ht⟩) ((continuous_const (y := α)).prodMk continuous_id).continuousWithinAt
            fun _ h => ⟨Set.Ioc_subset_Icc_self hα, h⟩)
    exact (hcont_t.norm.pow 2).intervalIntegrable_of_Icc (by linarith)
  have hi_rhs : IntervalIntegrable (fun t => (∫ α in α_box..c_L', r α) * ∫ α in α_box..c_L', ‖V α t‖ ^ 2 / r α) volume T₀ (2 * T₀) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : T₀ ≤ 2 * T₀)).mpr
      (by simp_rw [intervalIntegral.integral_of_le hα_le]; exact hQ_int.integral_prod_left)).const_mul _
  calc (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖∫ α in α_box..c_L', V α t‖ ^ 2
      ≤ (1 / T₀) * ∫ t in T₀..(2 * T₀), (∫ α in α_box..c_L', r α) * ∫ α in α_box..c_L', ‖V α t‖ ^ 2 / r α :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith) hi_lhs hi_rhs hcs_t) (by positivity)
    _ = (∫ α in α_box..c_L', r α) * ∫ α in α_box..c_L', ((1 / T₀) * ∫ t in T₀..(2 * T₀), ‖V α t‖ ^ 2) / r α := by
        rw [intervalIntegral.integral_const_mul, hswap, ← mul_assoc, mul_comm (1 / T₀), mul_assoc]
        congr 1; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun α _ => by rw [intervalIntegral.integral_div]; ring
    _ ≤ (∫ α in α_box..c_L', r α) * ∫ α in α_box..c_L', 4 * Real.exp 9 * B_k ^ 2 * C_sub * r α := by
        refine mul_le_mul_of_nonneg_left ?_ hr_int_nn
        have hi_a : IntervalIntegrable (fun α => ((1 / T₀) * ∫ t in T₀..(2 * T₀), ‖V α t‖ ^ 2) / r α) volume α_box c_L' := by
          have h1 : IntervalIntegrable (fun α => ∫ t in T₀..(2 * T₀), ‖V α t‖ ^ 2 / r α) volume α_box c_L' :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hα_le).mpr
              (by simp_rw [intervalIntegral.integral_of_le (by linarith : T₀ ≤ 2 * T₀)]; exact hQ_int.swap.integral_prod_left)
          exact (h1.const_mul (1 / T₀)).congr fun α _ => by rw [intervalIntegral.integral_div]; ring
        refine intervalIntegral.integral_mono_on hα_le hi_a ((hr_cont.intervalIntegrable_of_Icc hα_le).const_mul _) fun α hα => ?_
        rw [div_le_iff₀ (hr_pos α hα)]; exact (hslice α hα).trans (by ring_nf; rfl)
    _ = 4 * Real.exp 9 * B_k ^ 2 * C_sub * (∫ α in α_box..c_L', r α) ^ 2 := by rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ 4 * Real.exp 9 * B_k ^ 2 * C_sub * (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_int_nn hr_int_le 2) (by positivity)
    _ = 4 * Real.exp 9 * (B_k * Real.sqrt C_sub * (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2))) ^ 2 := by
        rw [mul_pow (B_k * Real.sqrt C_sub), mul_pow B_k, Real.sq_sqrt hCsub.le]; ring

end

/-! ## Concrete Non-Vacuity Witness -/
example : 0 ≤ gevreyPerfStripEnergy 1 (fun _ => 0) 2 (1 / 16) (1 / 8) 32 ∅ := by
  unfold gevreyPerfStripEnergy
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)

end ZeroHardGapAH.PerfBoxBridges
