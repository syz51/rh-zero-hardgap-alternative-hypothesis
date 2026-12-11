/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.MicroMacroLowFreq
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Single Micro-Band 1-IBP & UV Bound

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `micro_band_fourier_ibp_eq`: 1-fold IBP Fourier decomposition of `ψ_j(y) · mobiusMultSum Δ y`.
2. `micro_band_uv_ibp_le`: UV `L²` bound on `{|t| ≥ T_U}` via `micro_band_dirichlet_uv_toeplitz_le`
   and `dirichlet_poly_inv_sq_abs_ge_le`.
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open Foundations.LibANTGL1

namespace ZeroHardGapAH.ParityPerron

noncomputable section

private lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  have h1 : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := by
    by_cases h : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree h, abs_pow, abs_neg, abs_one, one_pow]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  exact_mod_cast h1

private lemma sq_intervalIntegral_le {Δ : ℝ} (hΔ : 0 < Δ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ w in (0 : ℝ)..Δ, f w) ^ 2 ≤ Δ * ∫ w in (0 : ℝ)..Δ, f w ^ 2 := by
  set m : ℝ := (∫ v in (0 : ℝ)..Δ, f v) / Δ
  have hnn : 0 ≤ ∫ w in (0 : ℝ)..Δ, (f w - m) ^ 2 :=
    intervalIntegral.integral_nonneg hΔ.le fun _ _ => sq_nonneg _
  have h1i : IntervalIntegrable (fun w => f w ^ 2) volume 0 Δ :=
    (show Continuous (fun w => f w ^ 2) from hf.pow 2).intervalIntegrable 0 Δ
  have h2i : IntervalIntegrable (fun w => (2 * m) * f w) volume 0 Δ :=
    (hf.intervalIntegrable 0 Δ).const_mul (2 * m)
  have hrew : ∫ w in (0 : ℝ)..Δ, (f w - m) ^ 2 =
      ∫ w in (0 : ℝ)..Δ, (f w ^ 2 - (2 * m) * f w + m ^ 2) :=
    intervalIntegral.integral_congr fun _ _ => by ring
  rw [hrew, intervalIntegral.integral_add (h1i.sub h2i) intervalIntegrable_const,
      intervalIntegral.integral_sub h1i h2i, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnn
  have hmΔ : m * Δ = ∫ v in (0 : ℝ)..Δ, f v := div_mul_cancel₀ _ hΔ.ne'
  nlinarith [mul_le_mul_of_nonneg_left hnn hΔ.le]

/-! ## 1. Single Micro-Band 1-IBP Fourier Decomposition -/

private lemma micro_band_single_term_ibp {y0 δ Δ t : ℝ} (hδ : 0 < δ) (_hΔ : 0 < Δ) (ht : t ≠ 0)
    (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)),
        (microBump y0 δ j y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
      ((Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) - 1) / (Complex.I * (t : ℂ))) *
        ((microBump y0 δ j (Real.log (n : ℝ)) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) +
      (Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) / (Complex.I * (t : ℂ))) *
        (((microBump y0 δ j (Real.log (n : ℝ) - Δ) - microBump y0 δ j (Real.log (n : ℝ)) : ℝ) : ℂ) *
          (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) +
      (1 / (Complex.I * (t : ℂ))) *
        ∫ w in (0 : ℝ)..Δ, Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) *
          ((microBumpDeriv y0 δ j (Real.log (n : ℝ) - w) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
  have hit : Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
  have hnit : -(Complex.I * (t : ℂ)) ≠ 0 := neg_ne_zero.mpr hit
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne_n : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hpow_eq : Complex.exp (-(Complex.I * (t : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ))) =
      (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero hne_n, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    congr 1; ring
  have hpow_shift : Complex.exp (-(Complex.I * (t : ℂ) * ((Real.log (n : ℝ) - Δ : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
    rw [← hpow_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  -- Apply IBP `∫ u v' = u(b) v(b) - u(a) v(a) - ∫ u' v` with `u(y) = ψ_j(y)`, `v(y) = e^{-i t y} / (-i t)`
  let u : ℝ → ℂ := fun y => (microBump y0 δ j y : ℂ)
  let u' : ℝ → ℂ := fun y => (microBumpDeriv y0 δ j y : ℂ)
  let v : ℝ → ℂ := fun y => Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) / (-(Complex.I * (t : ℂ)))
  let v' : ℝ → ℂ := fun y => Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))
  have hu : ∀ y ∈ Set.uIcc (Real.log (n : ℝ) - Δ) (Real.log (n : ℝ)), HasDerivAt u (u' y) y := fun y _ =>
    (hasDerivAt_microBump hδ j y).ofReal_comp
  have hv : ∀ y ∈ Set.uIcc (Real.log (n : ℝ) - Δ) (Real.log (n : ℝ)), HasDerivAt v (v' y) y := fun y _ => by
    have h1 : HasDerivAt (fun x : ℝ => -(Complex.I * (t : ℂ) * (x : ℂ))) (-(Complex.I * (t : ℂ))) y := by
      have h0 : HasDerivAt (fun x : ℝ => -(Complex.I * (t : ℂ)) * (x : ℂ)) (-(Complex.I * (t : ℂ)) * (1 : ℂ)) y :=
        (hasDerivAt_id y).ofReal_comp.const_mul (-(Complex.I * (t : ℂ)))
      simpa only [neg_mul, mul_one] using h0
    have h2 := (Complex.hasDerivAt_exp _).comp y h1
    exact (h2.div_const (-(Complex.I * (t : ℂ)))).congr_deriv (by
      dsimp only [v']; field_simp [hit, hnit, Complex.ofReal_ne_zero.mpr ht])
  have hu'_int : IntervalIntegrable u' volume (Real.log (n : ℝ) - Δ) (Real.log (n : ℝ)) :=
    (Complex.continuous_ofReal.comp (continuous_microBumpDeriv hδ j)).intervalIntegrable _ _
  have hv'_int : IntervalIntegrable v' volume (Real.log (n : ℝ) - Δ) (Real.log (n : ℝ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  rw [hibp]
  -- Rewrite `- ∫_{log n - Δ}^{log n} u'(y) v(y) dy` via `y = log n - w` (`w ∈ [0, Δ]`)!
  have hint_sub : -∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)), u' y * v y =
      (1 / (Complex.I * (t : ℂ))) *
        ∫ w in (0 : ℝ)..Δ, Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) *
          ((microBumpDeriv y0 δ j (Real.log (n : ℝ) - w) : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun y : ℝ => u' y * v y) (Real.log (n : ℝ)) (a := 0) (b := Δ)
    simp only [sub_zero] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ => ?_
    dsimp only [u', v]
    have hexp : Complex.exp (-(Complex.I * (t : ℂ) * ((Real.log (n : ℝ) - w : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
      rw [← hpow_eq, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; field_simp [hit]
  rw [sub_eq_add_neg, hint_sub]
  dsimp only [u, v]
  rw [hpow_eq, hpow_shift]
  push_cast; field_simp [hit]; ring

/-- Micro-band Fourier transform equals the sum of its `D_main`, `D_diff`, and `∫_0^Δ D_deriv` pieces (`t ≠ 0`). -/
theorem micro_band_fourier_ibp_eq {y0 δ Δ t : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ) (ht : t ≠ 0)
    (j : ℕ) (haj0 : 0 ≤ y0 + (j : ℝ) * δ) :
    let a_j := y0 + (j : ℝ) * δ
    let b_j := y0 + ((j + 2 : ℕ) : ℝ) * δ
    let N_hi := Nat.floor (Real.exp (b_j + Δ))
    let a_main : ℕ → ℂ := fun n =>
      if n ∈ Finset.Ioc (Nat.floor (Real.exp a_j)) (Nat.floor (Real.exp b_j))
      then (ArithmeticFunction.moebius n : ℂ) * (microBump y0 δ j (Real.log (n : ℝ)) : ℂ) else 0
    let a_diff : ℕ → ℂ := fun n =>
      if n ∈ Finset.Ioc (Nat.floor (Real.exp a_j)) N_hi
      then (ArithmeticFunction.moebius n : ℂ) *
        ((microBump y0 δ j (Real.log (n : ℝ) - Δ) - microBump y0 δ j (Real.log (n : ℝ)) : ℝ) : ℂ) else 0
    let a_deriv : ℝ → ℕ → ℂ := fun w n =>
      if n ∈ Finset.Ioc (Nat.floor (Real.exp a_j)) N_hi
      then (ArithmeticFunction.moebius n : ℂ) * (microBumpDeriv y0 δ j (Real.log (n : ℝ) - w) : ℂ) else 0
    ∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
      ((Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) - 1) / (Complex.I * (t : ℂ))) *
        dirichletPoly (Nat.floor (Real.exp b_j)) a_main t +
      (Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) / (Complex.I * (t : ℂ))) *
        dirichletPoly N_hi a_diff t +
      (1 / (Complex.I * (t : ℂ))) *
        ∫ w in (0 : ℝ)..Δ, Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) * dirichletPoly N_hi (a_deriv w) t := by
  intro a_j b_j N_hi a_main a_diff a_deriv
  have haj_bj : a_j ≤ b_j := by dsimp [a_j, b_j]; push_cast; linarith
  set S_n : Finset ℕ := Finset.Ioc (Nat.floor (Real.exp a_j)) N_hi
  -- Rewrite LHS as `∑_{n ∈ S_n} μ(n) * ∫_{log n - Δ}^{log n} ψ_j(y) e^{-i t y} dy`
  have hsum_eq : ∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
      ∑ n ∈ S_n, (ArithmeticFunction.moebius n : ℂ) *
        ∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)),
          (microBump y0 δ j y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) := by
    have hterm_ind : ∀ n ∈ S_n,
        (ArithmeticFunction.moebius n : ℂ) *
            ∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)),
              (microBump y0 δ j y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
          ∫ y in a_j..b_j,
            (if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
              then (ArithmeticFunction.moebius n : ℂ) else 0) *
            ((microBump y0 δ j y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) := by
      intro n hn
      have hn_pos : 1 ≤ n := by
        have h1 : 1 ≤ Nat.floor (Real.exp a_j) := Nat.le_floor (Real.one_le_exp haj0)
        have := (Finset.mem_Ioc.mp hn).1; omega
      have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      rw [intervalIntegral.integral_of_le (by linarith : Real.log (n : ℝ) - Δ ≤ Real.log (n : ℝ)),
          intervalIntegral.integral_of_le haj_bj, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_indicator measurableSet_Ioc, ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae ?_
      have hne_pts : ∀ᵐ y : ℝ ∂volume, y ≠ Real.log (n : ℝ) - Δ ∧ y ≠ Real.log (n : ℝ) := by
        have h1 : ∀ᵐ y : ℝ ∂volume, y ∉ ({Real.log (n : ℝ) - Δ, Real.log (n : ℝ)} : Set ℝ) := by
          rw [ae_iff]; simp only [not_not]; exact ((Set.finite_singleton _).insert _).measure_zero volume
        exact h1.mono fun y hy => by simpa [not_or] using hy
      filter_upwards [hne_pts] with y ⟨hy1, hy2⟩
      by_cases hy_ab : y ∈ Set.Ioc a_j b_j
      · have hiff : (Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))) ↔
            y ∈ Set.Ioc (Real.log (n : ℝ) - Δ) (Real.log (n : ℝ)) := by
          have hlt_iff : Nat.floor (Real.exp y) < n ↔ y < Real.log (n : ℝ) := by
            rw [Nat.floor_lt (Real.exp_pos _).le, ← Real.log_lt_log_iff (Real.exp_pos _) hnr_pos, Real.log_exp]
          have hle_iff : n ≤ Nat.floor (Real.exp (y + Δ)) ↔ Real.log (n : ℝ) - Δ ≤ y := by
            rw [Nat.le_floor_iff (Real.exp_pos _).le, ← Real.log_le_log_iff hnr_pos (Real.exp_pos _), Real.log_exp]
            constructor <;> intro h <;> linarith
          rw [hlt_iff, hle_iff]; simp only [Set.mem_Ioc]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne h2 hy1.symm, h1.le⟩
          · rintro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne h2 hy2, h1.le⟩
        by_cases hmem : y ∈ Set.Ioc (Real.log (n : ℝ) - Δ) (Real.log (n : ℝ))
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy_ab, ite_eq_left (hiff.mpr hmem)]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hy_ab,
              ite_eq_right (fun h => hmem (hiff.mp h)), zero_mul]
      · rw [Set.indicator_of_notMem hy_ab]
        have hout : y ≤ a_j ∨ b_j ≤ y := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy_ab
          rcases hy_ab with h1 | h2; exact Or.inl h1; exact Or.inr h2.le
        have hψ0 : microBump y0 δ j y = 0 := microBump_eq_zero_of_outside hδ j hout
        by_cases hmem : y ∈ Set.Ioc (Real.log (n : ℝ) - Δ) (Real.log (n : ℝ))
        · simp [hmem, hψ0]
        · simp [hmem]
    rw [Finset.sum_congr rfl hterm_ind]
    have hint_n : ∀ n ∈ S_n, IntervalIntegrable (fun y : ℝ =>
        (if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
          then (ArithmeticFunction.moebius n : ℂ) else 0) *
        ((microBump y0 δ j y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))))) volume a_j b_j := by
      intro n _
      have hm : Measurable (fun y : ℝ => if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
          then (ArithmeticFunction.moebius n : ℂ) else 0) :=
        Measurable.ite
          ((measurableSet_lt (Nat.measurable_floor.comp Real.continuous_exp.measurable) measurable_const).inter
            (measurableSet_le measurable_const (Nat.measurable_floor.comp (Real.continuous_exp.comp (continuous_id.add continuous_const)).measurable)))
          measurable_const measurable_const
      have hc : Continuous (fun y : ℝ => (microBump y0 δ j y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) :=
        (Complex.continuous_ofReal.comp (continuous_microBump hδ j)).mul (by fun_prop)
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := 1))
        (hm.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show -(Complex.I * (t : ℂ) * (y : ℂ)) = (-(t * y) : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hb := microBump_bounds (y0 := y0) hδ j y
      have h1 : ‖if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
          then (ArithmeticFunction.moebius n : ℂ) else 0‖ ≤ 1 := by
        split_ifs; exact norm_moebius_le_one n; simp
      rw [abs_of_nonneg hb.1]
      exact (mul_le_mul h1 hb.2 hb.1 zero_le_one).trans (by norm_num)
    rw [(intervalIntegral_finset_sum S_n _ hint_n).2]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le haj_bj] at hy
    rw [← Finset.sum_mul]
    have hsum_m : (∑ n ∈ S_n, if Nat.floor (Real.exp y) < n ∧ n ≤ Nat.floor (Real.exp (y + Δ))
        then (ArithmeticFunction.moebius n : ℂ) else 0) = (mobiusMultSum Δ y : ℂ) := by
      unfold mobiusMultSum; push_cast
      have hsub : Finset.Ioc (Nat.floor (Real.exp y)) (Nat.floor (Real.exp (y + Δ))) ⊆ S_n := by
        intro n hn; simp only [S_n, N_hi, Finset.mem_Ioc] at hn ⊢
        exact ⟨lt_of_le_of_lt (Nat.floor_mono (Real.exp_le_exp.mpr hy.1)) hn.1,
               hn.2.trans (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [hy.2])))⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => by rw [ite_eq_left (Finset.mem_Ioc.mp hn)]
      · intro n _ hnot; rw [ite_eq_right (by simpa [Finset.mem_Ioc] using hnot)]
    rw [hsum_m]; ring
  -- Wait: avoid `rw_ite_left` typo; replace with `ite_eq_left`!
  rw [hsum_eq]
  -- Apply `micro_band_single_term_ibp` to every `n ∈ S_n` and collect into the 3 Dirichlet polynomials!
  have h1 : ∀ n ∈ S_n,
      (ArithmeticFunction.moebius n : ℂ) *
          ∫ y in (Real.log (n : ℝ) - Δ)..(Real.log (n : ℝ)),
            (microBump y0 δ j y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
        ((Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) - 1) / (Complex.I * (t : ℂ))) *
          (a_main n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) +
        (Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) / (Complex.I * (t : ℂ))) *
          (a_diff n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) +
        (1 / (Complex.I * (t : ℂ))) *
          ∫ w in (0 : ℝ)..Δ, Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) *
            (a_deriv w n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have h1 : 1 ≤ Nat.floor (Real.exp a_j) := Nat.le_floor (Real.one_le_exp haj0)
      have := (Finset.mem_Ioc.mp hn).1; omega
    rw [micro_band_single_term_ibp hδ hΔ ht j hn1, mul_add, mul_add]
    congr 1
    · congr 1
      · dsimp only [a_main]
        by_cases hmem : n ∈ Finset.Ioc (Nat.floor (Real.exp a_j)) (Nat.floor (Real.exp b_j))
        · rw [ite_eq_left hmem]; ring
        · rw [ite_eq_right hmem, zero_mul, mul_zero]
          have hgt : Nat.floor (Real.exp b_j) < n := by
            have := Finset.mem_Ioc.mp hn
            simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hmem
            rcases hmem with hle | hgt; omega; exact hgt
          have hlog_ge : b_j ≤ Real.log (n : ℝ) := by
            have h1 : Real.exp b_j < (Nat.floor (Real.exp b_j) : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2 : (Nat.floor (Real.exp b_j) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
            have := Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le h1 h2)
            rw [Real.log_exp] at this; exact this.le
          rw [microBump_eq_zero_of_outside hδ j (Or.inr hlog_ge), Complex.ofReal_zero, zero_mul, mul_zero, mul_zero]
      · dsimp only [a_diff]; rw [ite_eq_left hn]; ring
    · rw [← mul_assoc, mul_comm (ArithmeticFunction.moebius n : ℂ), mul_assoc,
          ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun w _ => ?_
      dsimp only [a_deriv]; rw [ite_eq_left hn]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS_sub_hi : S_n ⊆ Finset.Icc 1 N_hi := fun n hn => by
    have h1 : 1 ≤ Nat.floor (Real.exp a_j) := Nat.le_floor (Real.one_le_exp haj0)
    simp only [S_n, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
  have hmain_sub : Finset.Ioc (Nat.floor (Real.exp a_j)) (Nat.floor (Real.exp b_j)) ⊆ S_n := by
    intro n hn; simp only [S_n, N_hi, Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))⟩
  have hmain_sub2 : Finset.Ioc (Nat.floor (Real.exp a_j)) (Nat.floor (Real.exp b_j)) ⊆ Finset.Icc 1 (Nat.floor (Real.exp b_j)) := by
    intro n hn
    have h1 : 1 ≤ Nat.floor (Real.exp a_j) := Nat.le_floor (Real.one_le_exp haj0)
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
  have hdp_main : ∑ n ∈ S_n, a_main n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
      dirichletPoly (Nat.floor (Real.exp b_j)) a_main t := by
    unfold dirichletPoly
    rw [← Finset.sum_subset hmain_sub (fun n _ hnot => by simp only [a_main, ite_eq_right hnot, zero_mul]),
        ← Finset.sum_subset hmain_sub2 (fun n _ hnot => by simp only [a_main, ite_eq_right hnot, zero_mul])]
  have hdp_diff : ∑ n ∈ S_n, a_diff n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
      dirichletPoly N_hi a_diff t := by
    unfold dirichletPoly
    exact Finset.sum_subset hS_sub_hi (fun n _ hnot => by dsimp only [a_diff]; rw [ite_eq_right hnot, zero_mul])
  have hdp_deriv : ∑ n ∈ S_n, ∫ w in (0 : ℝ)..Δ, Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) *
        (a_deriv w n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
      ∫ w in (0 : ℝ)..Δ, Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) * dirichletPoly N_hi (a_deriv w) t := by
    rw [(intervalIntegral_finset_sum S_n _ fun n _ => ?_).2]
    · refine intervalIntegral.integral_congr fun w _ => ?_
      rw [← Finset.mul_sum]
      refine congrArg (fun z : ℂ => Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) * z) ?_
      unfold dirichletPoly
      exact Finset.sum_subset hS_sub_hi (fun n _ hnot => by dsimp only [a_deriv]; rw [ite_eq_right hnot, zero_mul])
    · refine (Continuous.mul (by fun_prop) ?_).intervalIntegrable 0 Δ
      have hcont_d : Continuous (fun w : ℝ => a_deriv w n) := by
        dsimp only [a_deriv]
        by_cases hnS : n ∈ Finset.Ioc (Nat.floor (Real.exp a_j)) N_hi
        · simp only [hnS, ↓reduceIte]
          exact continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_microBumpDeriv hδ j).comp (continuous_const.sub continuous_id)))
        · simp only [hnS, ↓reduceIte]; exact continuous_const
      exact hcont_d.mul continuous_const
  rw [hdp_main, hdp_diff, hdp_deriv]

/-! ## 2. Single Micro-Band UV Bound -/

/-- **Single Micro-Band UV Bound (`micro_band_uv_ibp_le`):**
Combines `micro_band_fourier_ibp_eq`, `micro_band_dirichlet_uv_toeplitz_le`, and
`dirichlet_poly_inv_sq_abs_ge_le` on `{t | T_U ≤ |t|}`! -/
theorem micro_band_uv_ibp_le :
    ∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ {y0 δ Δ κ T_U α : ℝ} {j M : ℕ},
        0 < δ → 0 < Δ → 0 < κ → κ ≤ 1 → 0 < α → 1 ≤ M →
        0 ≤ y0 + (j : ℝ) * δ →
        let a_j := y0 + (j : ℝ) * δ
        let b_j := y0 + ((j + 2 : ℕ) : ℝ) * δ
        let Y_j := Nat.floor (Real.exp a_j) + 1
        let N_j := Nat.floor (Real.exp b_j) + 1 - Y_j
        let N_hi := Nat.floor (Real.exp (b_j + Δ))
        1 ≤ N_j →
        2 * Real.pi * κ * (Y_j : ℝ) ≤ T_U →
        (1 / (2 * Real.pi)) *
            ∫ t in {t : ℝ | T_U ≤ |t|},
              ‖∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ) *
                Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2 ≤
          (1 + α) * ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ)) +
            (1 + 1 / α) * (2 * (M : ℝ) * (Y_j : ℝ) * (N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4) +
            (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
              4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2)) *
            (∑ n ∈ Finset.Ico Y_j (Y_j + N_j), (ArithmeticFunction.moebius n : ℝ) ^ 2 * (microBump y0 δ j (Real.log (n : ℝ))) ^ 2) +
          ((1 + 1 / α) / Real.pi) * (4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2) *
            (2 * ((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 * Δ / δ) ^ 2) := by
  obtain ⟨C_mv1, hC1, htoep⟩ := micro_band_dirichlet_uv_toeplitz_le
  obtain ⟨C_mv2, hC2, hmv⟩ := dirichlet_poly_inv_sq_abs_ge_le
  set C_mv : ℝ := max C_mv1 C_mv2
  refine ⟨C_mv, lt_of_lt_of_le hC1 (le_max_left _ _), ?_⟩
  intro y0 δ Δ κ T_U α j M hδ hΔ hκ0 hκ1 hα hM haj0 a_j b_j Y_j N_j N_hi hNj hTU
  have hY1 : 1 ≤ Y_j := by dsimp [Y_j]; omega
  have hTU_pos : 0 < T_U := lt_of_lt_of_le (by positivity) hTU
  have haj_bj : a_j ≤ b_j := by dsimp [a_j, b_j]; push_cast; linarith
  have hNhi_ge1 : 1 ≤ N_hi := Nat.le_floor (Real.one_le_exp (by linarith))
  let S_n : Finset ℕ := Finset.Ioc (Nat.floor (Real.exp a_j)) N_hi
  let a_main : ℕ → ℂ := fun n =>
    if n ∈ Finset.Ioc (Nat.floor (Real.exp a_j)) (Nat.floor (Real.exp b_j))
    then (ArithmeticFunction.moebius n : ℂ) * (microBump y0 δ j (Real.log (n : ℝ)) : ℂ) else 0
  let a_diff : ℕ → ℂ := fun n =>
    if n ∈ S_n then (ArithmeticFunction.moebius n : ℂ) *
      ((microBump y0 δ j (Real.log (n : ℝ) - Δ) - microBump y0 δ j (Real.log (n : ℝ)) : ℝ) : ℂ) else 0
  let a_deriv : ℝ → ℕ → ℂ := fun w n =>
    if n ∈ S_n then (ArithmeticFunction.moebius n : ℂ) * (microBumpDeriv y0 δ j (Real.log (n : ℝ) - w) : ℂ) else 0
  have hfl_le : Nat.floor (Real.exp a_j) ≤ Nat.floor (Real.exp b_j) :=
    Nat.floor_mono (Real.exp_le_exp.mpr haj_bj)
  have hIco_eq : Finset.Ico Y_j (Y_j + N_j) = Finset.Ioc (Nat.floor (Real.exp a_j)) (Nat.floor (Real.exp b_j)) := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Ioc, Y_j, N_j]; omega
  have ha_main_supp : ∀ n, n ∉ Finset.Ico Y_j (Y_j + N_j) → a_main n = 0 := fun n hnot => by
    rw [hIco_eq] at hnot; exact ite_eq_right hnot
  have hdp_main_eq : ∀ t : ℝ, dirichletPoly (Nat.floor (Real.exp b_j)) a_main t =
      dirichletPoly (Y_j + N_j) a_main t := fun t => by
    unfold dirichletPoly
    have hsub : Finset.Icc 1 (Nat.floor (Real.exp b_j)) ⊆ Finset.Icc 1 (Y_j + N_j) :=
      Finset.Icc_subset_Icc_right (by dsimp [Y_j, N_j]; omega)
    refine Finset.sum_subset hsub fun n _ hnot => ?_
    have hnot' : n ∉ Finset.Ioc (Nat.floor (Real.exp a_j)) (Nat.floor (Real.exp b_j)) := by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hnot ⊢; omega
    simp only [a_main, ite_eq_right hnot', zero_mul]
  -- Integrability of LHS on `{|t| ≥ T_U}` (from Plancherel!)
  have hlhs_int : IntegrableOn (fun t : ℝ =>
      ‖∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2) {t : ℝ | T_U ≤ |t|} volume := by
    have hm : AEStronglyMeasurable (fun y => (microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ))
        (volume.restrict (Set.Icc a_j b_j)) :=
      (Complex.continuous_ofReal.comp (continuous_microBump hδ j)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (measurable_mobiusMultSum Δ).aestronglyMeasurable)
    have hbd : ∀ᵐ y ∂(volume.restrict (Set.Icc a_j b_j)),
        ‖(microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ)‖ ≤ Real.exp (b_j + Δ) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hb := microBump_bounds (y0 := y0) hδ j y
      have hs : |mobiusMultSum Δ y| ≤ Real.exp (y + Δ) :=
        (abs_mobiusMultSum_le (y := y) hΔ.le).trans (Nat.floor_le (Real.exp_pos _).le)
      rw [abs_of_nonneg hb.1]
      exact (mul_le_mul hb.2 (hs.trans (Real.exp_le_exp.mpr (add_le_add hy.2 le_rfl))) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    exact (exact_plancherel_interval_eq haj_bj (Real.exp_pos _).le hm hbd).1.integrableOn
  -- Pointwise bound on `{|t| ≥ T_U}` using `micro_band_fourier_ibp_eq` + weighted AM-GM + Cauchy–Schwarz in `w`
  have hpt : ∀ t ∈ {t : ℝ | T_U ≤ |t|},
      ‖∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2 ≤
      (1 + α) * ((4 / t ^ 2) * ‖dirichletPoly (Y_j + N_j) a_main t‖ ^ 2) +
      (1 + 1 / α) * (2 * (‖dirichletPoly N_hi a_diff t‖ ^ 2 / t ^ 2) +
        2 * Δ * ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 / t ^ 2) := by
    intro t ht
    have ht_ne : t ≠ 0 := fun h0 => by simp only [Set.mem_ofPred_eq, h0, abs_zero] at ht; linarith
    have hibp := micro_band_fourier_ibp_eq hδ hΔ ht_ne j haj0
    rw [hibp, hdp_main_eq t]
    set U : ℂ := ((Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) - 1) / (Complex.I * (t : ℂ))) *
      dirichletPoly (Y_j + N_j) a_main t
    set V1 : ℂ := (Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) / (Complex.I * (t : ℂ))) *
      dirichletPoly N_hi a_diff t
    set V2 : ℂ := (1 / (Complex.I * (t : ℂ))) *
      ∫ w in (0 : ℝ)..Δ, Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) * dirichletPoly N_hi (a_deriv w) t
    have hUV : ‖U + V1 + V2‖ ^ 2 ≤ (1 + α) * ‖U‖ ^ 2 + (1 + 1 / α) * (2 * ‖V1‖ ^ 2 + 2 * ‖V2‖ ^ 2) := by
      have h1 : ‖U + (V1 + V2)‖ ≤ ‖U‖ + ‖V1 + V2‖ := norm_add_le _ _
      have h2 : ‖U + (V1 + V2)‖ ^ 2 ≤ (‖U‖ + ‖V1 + V2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq : 0 ≤ (Real.sqrt α * ‖U‖ - ‖V1 + V2‖ / Real.sqrt α) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt α * ‖U‖ - ‖V1 + V2‖ / Real.sqrt α) ^ 2 =
          α * ‖U‖ ^ 2 - 2 * ‖U‖ * ‖V1 + V2‖ + (1 / α) * ‖V1 + V2‖ ^ 2 := by
        field_simp [(Real.sqrt_pos.mpr hα).ne', hα.ne']; rw [Real.sq_sqrt hα.le]; ring
      have hV12 : ‖V1 + V2‖ ^ 2 ≤ 2 * ‖V1‖ ^ 2 + 2 * ‖V2‖ ^ 2 := by
        have := norm_add_le V1 V2; nlinarith [sq_nonneg (‖V1‖ - ‖V2‖), norm_nonneg (V1 + V2)]
      rw [add_assoc]; nlinarith [show (0 : ℝ) ≤ 1 + 1 / α by positivity]
    have hU_bd : ‖U‖ ^ 2 ≤ (4 / t ^ 2) * ‖dirichletPoly (Y_j + N_j) a_main t‖ ^ 2 := by
      dsimp only [U]
      rw [norm_mul, mul_pow, norm_div, div_pow, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hnum : ‖Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) - 1‖ ≤ 2 := by
        calc ‖Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) - 1‖
            ≤ ‖Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by
              rw [show Complex.I * (t : ℂ) * (Δ : ℂ) = ((t * Δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      have hnum2 : ‖Complex.exp (Complex.I * (t : ℂ) * (Δ : ℂ)) - 1‖ ^ 2 ≤ 4 := by
        calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnum 2
          _ = 4 := by norm_num
      gcongr
    have hV1_bd : ‖V1‖ ^ 2 = ‖dirichletPoly N_hi a_diff t‖ ^ 2 / t ^ 2 := by
      dsimp only [V1]
      rw [norm_mul, mul_pow, norm_div, div_pow,
          show Complex.I * (t : ℂ) * (Δ : ℂ) = ((t * Δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, one_pow, one_div, inv_mul_eq_div]
    have hV2_bd : ‖V2‖ ^ 2 ≤ Δ * ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 / t ^ 2 := by
      dsimp only [V2]
      rw [norm_mul, mul_pow, norm_div, div_pow, norm_one, one_pow, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div]
      have hcont_d : Continuous (fun w : ℝ => dirichletPoly N_hi (a_deriv w) t) := by
        unfold dirichletPoly
        refine Finset.induction_on (Finset.Icc 1 N_hi) (by simpa using continuous_const) fun n s hns ihs => ?_
        have hc : Continuous (fun w : ℝ => a_deriv w n) := by
          dsimp only [a_deriv]; split_ifs
          · exact continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_microBumpDeriv hδ j).comp (continuous_const.sub continuous_id)))
          · exact continuous_const
        have hrw : (fun w : ℝ => ∑ m ∈ insert n s, a_deriv w m * (m : ℂ) ^ (-(Complex.I * (t : ℂ)))) =
            fun w => a_deriv w n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) +
              ∑ m ∈ s, a_deriv w m * (m : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
          ext w; exact Finset.sum_insert hns
        rw [hrw]; exact (hc.mul continuous_const).add ihs
      have hcs : ‖∫ w in (0 : ℝ)..Δ, Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) * dirichletPoly N_hi (a_deriv w) t‖ ^ 2 ≤
          Δ * ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 := by
        have h1 : ‖∫ w in (0 : ℝ)..Δ, Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) * dirichletPoly N_hi (a_deriv w) t‖ ≤
            ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ := by
          calc _ ≤ ∫ w in (0 : ℝ)..Δ, ‖Complex.exp (Complex.I * (t : ℂ) * (w : ℂ)) * dirichletPoly N_hi (a_deriv w) t‖ :=
                intervalIntegral.norm_integral_le_integral_norm hΔ.le
            _ = ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ :=
                intervalIntegral.integral_congr fun w _ => by
                  rw [norm_mul, show Complex.I * (t : ℂ) * (w : ℂ) = ((t * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
                      Complex.norm_exp_ofReal_mul_I, one_mul]
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sq_intervalIntegral_le hΔ hcont_d.norm)
      have hrw : ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 / t ^ 2 =
          (t ^ 2)⁻¹ * ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 := by
        simp_rw [div_eq_inv_mul, intervalIntegral.integral_const_mul]
      rw [hrw, ← mul_assoc, mul_comm Δ (t ^ 2)⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
    have h1a : 0 ≤ 1 + α := by positivity
    have h2a : 0 ≤ 1 + 1 / α := by positivity
    nlinarith
  -- Integrate each of the 3 RHS terms over `{|t| ≥ T_U}`!
  obtain ⟨hint_main, _⟩ := hmv (Y_j + N_j) (by omega) a_main T_U hTU_pos
  obtain ⟨hint_diff, hbd_diff⟩ := hmv N_hi hNhi_ge1 a_diff T_U hTU_pos
  have hmain_int : IntegrableOn (fun t : ℝ => (4 / t ^ 2) * ‖dirichletPoly (Y_j + N_j) a_main t‖ ^ 2)
      {t : ℝ | T_U ≤ |t|} volume :=
    (hint_main.const_mul 4).congr (Eventually.of_forall fun t => by ring)
  -- Fubini/Tonelli for `∫_{|t| ≥ T_U} ∫_0^Δ ‖D_deriv(w, t)‖² / t² dw dt`
  have hderiv_sum_bd : ∀ w : ℝ, ∑ n ∈ Finset.Icc 1 N_hi, ‖a_deriv w n‖ ^ 2 ≤
      ((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 / δ) ^ 2 := fun w => by
    have hsub : S_n ⊆ Finset.Icc 1 N_hi := fun n hn => by
      have h1 : 1 ≤ Nat.floor (Real.exp a_j) := Nat.le_floor (Real.one_le_exp haj0)
      simp only [S_n, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
    rw [← Finset.sum_subset hsub (fun n _ hnot => by simp [a_deriv, hnot])]
    calc ∑ n ∈ S_n, ‖a_deriv w n‖ ^ 2
        ≤ ∑ _n ∈ S_n, (4 / δ) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          dsimp only [a_deriv]; rw [ite_eq_left hn, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ * |microBumpDeriv y0 δ j (Real.log (n : ℝ) - w)| ≤ 4 / δ :=
            (mul_le_mul (norm_moebius_le_one n) (abs_microBumpDeriv_le hδ j _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
          exact pow_le_pow_left₀ (by positivity) h1 2
      _ = ((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 / δ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp [S_n, Nat.card_Ioc]
  have hdiff_sum_bd : ∑ n ∈ Finset.Icc 1 N_hi, ‖a_diff n‖ ^ 2 ≤
      ((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 * Δ / δ) ^ 2 := by
    have hsub : S_n ⊆ Finset.Icc 1 N_hi := fun n hn => by
      have h1 : 1 ≤ Nat.floor (Real.exp a_j) := Nat.le_floor (Real.one_le_exp haj0)
      simp only [S_n, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
    rw [← Finset.sum_subset hsub (fun n _ hnot => by simp [a_diff, hnot])]
    calc ∑ n ∈ S_n, ‖a_diff n‖ ^ 2
        ≤ ∑ _n ∈ S_n, (4 * Δ / δ) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          dsimp only [a_diff]; rw [ite_eq_left hn, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hlip := abs_microBump_sub_le (y0 := y0) hδ j (Real.log (n : ℝ)) (Real.log (n : ℝ) - Δ)
          rw [show Real.log (n : ℝ) - Δ - Real.log (n : ℝ) = -Δ by ring, abs_neg, abs_of_pos hΔ] at hlip
          have h1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ *
              |microBump y0 δ j (Real.log (n : ℝ) - Δ) - microBump y0 δ j (Real.log (n : ℝ))| ≤ 4 * Δ / δ := by
            calc _ ≤ 1 * ((4 / δ) * Δ) := mul_le_mul (norm_moebius_le_one n) hlip (abs_nonneg _) zero_le_one
              _ = 4 * Δ / δ := by ring
          exact pow_le_pow_left₀ (by positivity) h1 2
      _ = ((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 * Δ / δ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp [S_n, Nat.card_Ioc]
  -- Product integrability for Fubini on `{|t| ≥ T_U} × (0, Δ]`
  let G_prod : ℝ × ℝ → ℝ := fun p => ‖dirichletPoly N_hi (a_deriv p.2) p.1‖ ^ 2 / p.1 ^ 2
  have hG_cont : ContinuousOn G_prod ({t : ℝ | T_U ≤ |t|} ×ˢ Set.Icc 0 Δ) := by
    have hdp_c : Continuous (fun p : ℝ × ℝ => dirichletPoly N_hi (a_deriv p.2) p.1) := by
      unfold dirichletPoly
      have hind : ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
          Continuous (fun p : ℝ × ℝ => ∑ n ∈ s, a_deriv p.2 n * (n : ℂ) ^ (-(Complex.I * (p.1 : ℂ)))) := fun s =>
        Finset.induction_on s (fun _ => by simpa using continuous_const) fun n s hns ihs hs1 => by
          have hn1 : 1 ≤ n := hs1 n (Finset.mem_insert_self n s)
          have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          have hc1 : Continuous (fun p : ℝ × ℝ => a_deriv p.2 n) := by
            dsimp only [a_deriv]; split_ifs
            · exact continuous_const.mul (Complex.continuous_ofReal.comp
                ((continuous_microBumpDeriv hδ j).comp (continuous_const.sub continuous_snd)))
            · exact continuous_const
          have hc2 : Continuous (fun p : ℝ × ℝ => (n : ℂ) ^ (-(Complex.I * (p.1 : ℂ)))) := by
            have hrw : (fun p : ℝ × ℝ => (n : ℂ) ^ (-(Complex.I * (p.1 : ℂ)))) =
                fun p => Complex.exp (Complex.log (n : ℂ) * (-(Complex.I * (p.1 : ℂ)))) := by
              ext p; rw [Complex.cpow_def_of_ne_zero hne]
            rw [hrw]; fun_prop
          have hrw : (fun p : ℝ × ℝ => ∑ m ∈ insert n s, a_deriv p.2 m * (m : ℂ) ^ (-(Complex.I * (p.1 : ℂ)))) =
              fun p => a_deriv p.2 n * (n : ℂ) ^ (-(Complex.I * (p.1 : ℂ))) +
                ∑ m ∈ s, a_deriv p.2 m * (m : ℂ) ^ (-(Complex.I * (p.1 : ℂ))) := by
            ext p; exact Finset.sum_insert hns
          rw [hrw]; exact (hc1.mul hc2).add (ihs fun m hm => hs1 m (Finset.mem_insert_of_mem hm))
      exact hind (Finset.Icc 1 N_hi) (fun n hn => (Finset.mem_Icc.mp hn).1)
    exact (hdp_c.norm.pow 2).continuousOn.div (continuous_fst.pow 2).continuousOn fun p hp =>
      pow_ne_zero 2 (fun h0 => by have := hp.1; simp [h0] at this; linarith)
  have hG_int : Integrable G_prod ((volume.restrict {t : ℝ | T_U ≤ |t|}).prod (volume.restrict (Set.Ioc 0 Δ))) := by
    set B_d : ℝ := ((N_hi : ℝ) * (4 / δ)) ^ 2
    have hinv_sq_int : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) {t : ℝ | T_U ≤ |t|} volume := by
      have hpos : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi T_U) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hTU_pos
      have hIci : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Ici T_U) volume := by
        refine (hpos.congr_set_ae Ioi_ae_eq_Ici.symm).congr_fun (fun t ht => ?_) measurableSet_Ici
        have ht0 : 0 < t := lt_of_lt_of_le hTU_pos ht
        dsimp only; rw [Real.rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
      have hIic : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Iic (-T_U)) volume := by
        have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ici T_U) (f := fun t : ℝ => (1 : ℝ) / t ^ 2)
        have hmap : Set.Iic (-T_U) = Neg.neg ⁻¹' Set.Ici T_U := by ext t; simp
        have h2 := h1.mpr hIci; rw [← hmap] at h2
        exact h2.congr_fun (fun t _ => by simp) measurableSet_Iic
      have hset : {t : ℝ | T_U ≤ |t|} = Set.Ici T_U ∪ Set.Iic (-T_U) := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs]
        constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith); exact Or.inl h; exact Or.inr (by linarith)]
      rw [hset]; exact hIci.union hIic
    have hdom : Integrable (fun p : ℝ × ℝ => B_d * (1 / p.1 ^ 2))
        ((volume.restrict {t : ℝ | T_U ≤ |t|}).prod (volume.restrict (Set.Ioc 0 Δ))) := by
      have h1 : Integrable (fun t : ℝ => B_d * (1 / t ^ 2)) (volume.restrict {t : ℝ | T_U ≤ |t|}) :=
        hinv_sq_int.const_mul B_d
      have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc 0 Δ)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      simpa using h1.mul_prod h2
    refine hdom.mono' ?_ ?_
    · have hmeas_s : MeasurableSet ({t : ℝ | T_U ≤ |t|} ×ˢ Set.Ioc 0 Δ) :=
        (measurableSet_le measurable_const continuous_abs.measurable).prod measurableSet_Ioc
      rw [Measure.prod_restrict]
      exact (hG_cont.mono (Set.prod_mono le_rfl Set.Ioc_subset_Icc_self)).aestronglyMeasurable hmeas_s
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem ((measurableSet_le measurable_const continuous_abs.measurable).prod measurableSet_Ioc)] with p _
      rw [Real.norm_of_nonneg (by dsimp [G_prod]; positivity)]
      dsimp only [G_prod, B_d]
      rw [div_eq_mul_inv, mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hsum_le : ‖dirichletPoly N_hi (a_deriv p.2) p.1‖ ≤ (N_hi : ℝ) * (4 / δ) := by
        unfold dirichletPoly
        calc ‖∑ n ∈ Finset.Icc 1 N_hi, a_deriv p.2 n * (n : ℂ) ^ (-(Complex.I * (p.1 : ℂ)))‖
            ≤ ∑ n ∈ Finset.Icc 1 N_hi, ‖a_deriv p.2 n * (n : ℂ) ^ (-(Complex.I * (p.1 : ℂ)))‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 N_hi, (4 / δ) := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [norm_mul, norm_natCast_cpow_neg_I_mul (Finset.mem_Icc.mp hn).1, mul_one]
              dsimp only [a_deriv]; split_ifs
              · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact (mul_le_mul (norm_moebius_le_one n) (abs_microBumpDeriv_le hδ j _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
              · rw [norm_zero]; positivity
          _ = (N_hi : ℝ) * (4 / δ) := by rw [Finset.sum_const, nsmul_eq_mul]; simp
      exact pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
  have hint_w_t : IntegrableOn (fun t : ℝ => ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 / t ^ 2)
      {t : ℝ | T_U ≤ |t|} volume := by
    have h1 := hG_int.integral_prod_left
    exact h1.congr (Eventually.of_forall fun t => (intervalIntegral.integral_of_le hΔ.le).symm)
  have hderiv_tot : ∫ t in {t : ℝ | T_U ≤ |t|}, (∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 / t ^ 2) ≤
      Δ * ((4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2) *
        (((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 / δ) ^ 2)) := by
    have hrew : ∫ t in {t : ℝ | T_U ≤ |t|}, (∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 / t ^ 2) =
        ∫ w in Set.Ioc 0 Δ, ∫ t in {t : ℝ | T_U ≤ |t|}, G_prod (t, w) := by
      simp_rw [intervalIntegral.integral_of_le hΔ.le]
      exact MeasureTheory.integral_integral_swap hG_int
    rw [hrew]
    set C_w : ℝ := (4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2) *
      (((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 / δ) ^ 2)
    calc ∫ w in Set.Ioc 0 Δ, ∫ t in {t : ℝ | T_U ≤ |t|}, G_prod (t, w)
        ≤ ∫ _w in Set.Ioc 0 Δ, C_w := by
          refine MeasureTheory.setIntegral_mono_on hG_int.integral_prod_right
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun w _ => ?_
          have hbdw := (hmv N_hi hNhi_ge1 (a_deriv w) T_U hTU_pos).2
          have hC_mono : 4 / T_U + 4 * C_mv2 * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2 ≤
              4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2 := by
            have := le_max_right C_mv1 C_mv2; gcongr
          exact hbdw.trans (mul_le_mul hC_mono (hderiv_sum_bd w) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = Δ * C_w := by
          rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hΔ.le, smul_eq_mul]
  -- Integrate `hpt` over `{|t| ≥ T_U}` and assemble!
  have hmono_all : ∫ t in {t : ℝ | T_U ≤ |t|},
      ‖∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2 ≤
      (1 + α) * (∫ t in {t : ℝ | T_U ≤ |t|}, (4 / t ^ 2) * ‖dirichletPoly (Y_j + N_j) a_main t‖ ^ 2) +
      (1 + 1 / α) * (2 * (∫ t in {t : ℝ | T_U ≤ |t|}, ‖dirichletPoly N_hi a_diff t‖ ^ 2 / t ^ 2) +
        2 * Δ * (∫ t in {t : ℝ | T_U ≤ |t|}, ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 / t ^ 2)) := by
    have hstep := MeasureTheory.setIntegral_mono_on hlhs_int
      ((hmain_int.const_mul (1 + α)).add (((hint_diff.const_mul 2).add (hint_w_t.const_mul (2 * Δ))).const_mul (1 + 1 / α)))
      (measurableSet_le measurable_const continuous_abs.measurable) hpt
    dsimp only [Pi.add_apply] at hstep
    have hi1 : Integrable (fun t => (1 + α) * (4 / t ^ 2 * ‖dirichletPoly (Y_j + N_j) a_main t‖ ^ 2))
        (volume.restrict {t : ℝ | T_U ≤ |t|}) := hmain_int.const_mul (1 + α)
    have hi2a : Integrable (fun t => 2 * (‖dirichletPoly N_hi a_diff t‖ ^ 2 / t ^ 2))
        (volume.restrict {t : ℝ | T_U ≤ |t|}) := hint_diff.const_mul 2
    have hi2b : Integrable (fun t => 2 * Δ * ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 / t ^ 2)
        (volume.restrict {t : ℝ | T_U ≤ |t|}) := hint_w_t.const_mul (2 * Δ)
    have hi2 : Integrable (fun t => (1 + 1 / α) * (2 * (‖dirichletPoly N_hi a_diff t‖ ^ 2 / t ^ 2) +
        2 * Δ * ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 / t ^ 2))
        (volume.restrict {t : ℝ | T_U ≤ |t|}) := by
      simpa only [Pi.add_apply] using (hi2a.add hi2b).const_mul (1 + 1 / α)
    rw [MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add hi2a hi2b, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hstep
    exact hstep
  have hmain_bd := htoep Y_j N_j M hY1 hNj hM a_main ha_main_supp hκ0 hκ1 hTU hα
  have hmain_sum : ∑ n ∈ Finset.Ico Y_j (Y_j + N_j), ‖a_main n‖ ^ 2 =
      ∑ n ∈ Finset.Ico Y_j (Y_j + N_j), (ArithmeticFunction.moebius n : ℝ) ^ 2 * (microBump y0 δ j (Real.log (n : ℝ))) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hIco_eq] at hn; dsimp only [a_main]; rw [ite_eq_left hn, norm_mul, mul_pow,
      Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp [sq_abs]
  rw [hmain_sum] at hmain_bd
  have hmain_bd' : (1 / (2 * Real.pi)) * ∫ t in {t : ℝ | T_U ≤ |t|}, (4 / t ^ 2) * ‖dirichletPoly (Y_j + N_j) a_main t‖ ^ 2 ≤
      ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ)) +
        (1 + 1 / α) * (2 * (M : ℝ) * (Y_j : ℝ) * (N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4) +
        (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
          4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2)) *
      (∑ n ∈ Finset.Ico Y_j (Y_j + N_j), (ArithmeticFunction.moebius n : ℝ) ^ 2 * (microBump y0 δ j (Real.log (n : ℝ))) ^ 2) := by
    refine hmain_bd.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity))
    have := le_max_left C_mv1 C_mv2; gcongr
  have hdiff_bd' : ∫ t in {t : ℝ | T_U ≤ |t|}, ‖dirichletPoly N_hi a_diff t‖ ^ 2 / t ^ 2 ≤
      (4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2) *
        (((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 * Δ / δ) ^ 2) := by
    have hC_mono : 4 / T_U + 4 * C_mv2 * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2 ≤
        4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2 := by
      have := le_max_right C_mv1 C_mv2; gcongr
    exact hbd_diff.trans (mul_le_mul hC_mono hdiff_sum_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hcomb_err : 2 * (∫ t in {t : ℝ | T_U ≤ |t|}, ‖dirichletPoly N_hi a_diff t‖ ^ 2 / t ^ 2) +
        2 * Δ * (∫ t in {t : ℝ | T_U ≤ |t|}, ∫ w in (0 : ℝ)..Δ, ‖dirichletPoly N_hi (a_deriv w) t‖ ^ 2 / t ^ 2) ≤
      2 * ((4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2) *
        (2 * ((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 * Δ / δ) ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hderiv_tot (by positivity : 0 ≤ 2 * Δ)
    have h2 : 2 * Δ * (Δ * ((4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2) *
        (((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 / δ) ^ 2))) =
        2 * ((4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2) *
          (((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 * Δ / δ) ^ 2)) := by ring
    linarith
  have hmul_all := mul_le_mul_of_nonneg_left hmono_all (by positivity : 0 ≤ 1 / (2 * Real.pi))
  have h1 := mul_le_mul_of_nonneg_left hmain_bd' (by positivity : 0 ≤ 1 + α)
  have h2 := mul_le_mul_of_nonneg_left hcomb_err (by positivity : 0 ≤ (1 / (2 * Real.pi)) * (1 + 1 / α))
  have h2eq : (1 / (2 * Real.pi)) * (1 + 1 / α) * (2 * ((4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2) *
      (2 * ((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 * Δ / δ) ^ 2))) =
      ((1 + 1 / α) / Real.pi) * (4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2) *
        (2 * ((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 * Δ / δ) ^ 2) := by field_simp [Real.pi_ne_zero]
  linarith
end
/-- Concrete witness: `micro_band_uv_ibp_le` yields a positive Montgomery–Vaughan constant `C_mv > 0`. -/
example : ∃ C_mv : ℝ, 0 < C_mv := let ⟨C_mv, hC, _⟩ := micro_band_uv_ibp_le; ⟨C_mv, hC⟩

end ZeroHardGapAH.ParityPerron
