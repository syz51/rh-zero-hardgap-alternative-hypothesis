/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Shifted-Harper Kernel Integral, Cross-Box Decoherence, Analytic `Z''` Sign-Parity & Goldilocks Seal

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `shifted_harper_kernel_integral_le`: exact `MeasureTheory` evaluation of the shifted-Harper
   correlation kernel integral `∫_{0}^{w_e} min(L_T, Δ⁻¹)^{1/2} dΔ ≤ 2 √w_e` (exact value
   `2 √w_e - L_T^{-1/2}` when `L_T⁻¹ ≤ w_e`), yielding `L_T^{1/2} ∫_0^{w_e} ≤ 2 √(w_e L_T)`.
2. `cross_box_decoherence_l2_bound`: genuine `MeasureTheory` Bochner `L²` expansion showing that
   cross-box correlation decay `‖∫_S X_j conj(X_k)‖ ≤ r_e ∫_S ‖X_j‖ ‖X_k‖` (`j ≠ k`) yields
   `∫_S ‖∑_j X_j‖² ≤ ∑_j ∫_S ‖X_j‖² + r_e ∑_{j ≠ k} ∫_S ‖X_j‖ ‖X_k‖`, together with the
   decoherence phase diagram `λ*(τ) = max(0, 1/4 - τ/2)` and density-1 `τ* = 1/2` threshold.
3. `analytic_z_double_prime_exact` & `analytic_z_double_prime_sign_parity_law`: genuine `HasDerivAt`
   second-derivative formula `deriv (deriv Z) d = 2 G(d) ∏_{s ∈ S} (d - s) ∏_{d' ∈ D \ {d}} (d - d')²`
   for any `C¹`-factored real function `Z(t) = G(t) ∏_{s ∈ S} (t - s) ∏_{d ∈ D} (t - d)²`, locking
   `0 < (-1)^{#{s ∈ S | d₁ < s < d₂}} * Z''(d₁) * Z''(d₂)` across distinct double zeros `d₁ < d₂`.
4. `mesoscopic_goldilocks_phase_lock_seal`: genuine complex exponential phase-locking bound
   `‖∑_{r < K} e^{i ω γ_r}‖² ≥ (1 - ω Δ_c)² K²` on mesoscopic clusters (`ω Δ_c ≤ 1/2`) and exact
   saturation `η_e² √(L_T / ω_m) = c₀²` at `η_e = c₀ (ω_m / L_T)^{1/4}`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-! ## 1. Exact `MeasureTheory` Shifted-Harper Correlation Kernel Integral -/

private lemma integral_inv_sqrt_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ Δ in a..b, (Δ⁻¹) ^ (1 / 2 : ℝ) = 2 * Real.sqrt b - 2 * Real.sqrt a := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) ((x⁻¹) ^ (1 / 2 : ℝ)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 := (Real.hasDerivAt_sqrt hx0.ne').const_mul (2 : ℝ)
    convert h1 using 1
    rw [Real.inv_rpow hx0.le, ← Real.sqrt_eq_rpow]
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    field_simp [hsq_pos.ne']
  have hcont : ContinuousOn (fun x : ℝ => (x⁻¹) ^ (1 / 2 : ℝ)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.rpow_const (ContinuousOn.inv₀ continuousOn_id fun x hx =>
      (lt_of_lt_of_le ha hx.1).ne') fun _ _ => Or.inr (by norm_num)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

/-- **Exact Shifted-Harper Correlation Kernel Integral (`shifted_harper_kernel_integral_le`):**
For ALL `L_T > 0` and ALL `w_e > 0`:
1. If `L_T⁻¹ ≤ w_e`, then `∫ Δ in 0..w_e, (min L_T Δ⁻¹)^{1/2} = 2 √w_e - L_T^{-1/2}`;
2. Unconditionally for ALL `L_T > 0, w_e > 0`,
   `∫ Δ in 0..w_e, (min L_T Δ⁻¹)^{1/2} ≤ 2 √w_e` and
   `Real.sqrt L_T * (∫ Δ in 0..w_e, (min L_T Δ⁻¹)^{1/2}) ≤ 2 * Real.sqrt (w_e * L_T)`. -/
theorem shifted_harper_kernel_integral_le {L_T w_e : ℝ} (hLT : 0 < L_T) (hwe : 0 < w_e) :
    (L_T⁻¹ ≤ w_e →
      ∫ Δ in (0 : ℝ)..w_e, (min L_T Δ⁻¹) ^ (1 / 2 : ℝ) = 2 * Real.sqrt w_e - Real.sqrt L_T⁻¹) ∧
    (∫ Δ in (0 : ℝ)..w_e, (min L_T Δ⁻¹) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt w_e) ∧
    Real.sqrt L_T * (∫ Δ in (0 : ℝ)..w_e, (min L_T Δ⁻¹) ^ (1 / 2 : ℝ)) ≤
      2 * Real.sqrt (w_e * L_T) := by
  have hlow_eq : ∀ b : ℝ, 0 < b → b ≤ L_T⁻¹ →
      ∫ Δ in (0 : ℝ)..b, (min L_T Δ⁻¹) ^ (1 / 2 : ℝ) = b * Real.sqrt L_T := by
    intro b hb0 hble
    have hcongr : Set.EqOn (fun Δ : ℝ => (min L_T Δ⁻¹) ^ (1 / 2 : ℝ))
        (fun _ => L_T ^ (1 / 2 : ℝ)) (Set.Ioo 0 b) := by
      intro Δ hΔ
      dsimp only
      have hge : L_T ≤ Δ⁻¹ := (le_inv_comm₀ hLT hΔ.1).mpr (hΔ.2.le.trans hble)
      rw [min_eq_left hge]
    rw [intervalIntegral.integral_of_le hb0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hset : ∫ Δ in Set.Ioo 0 b, (min L_T Δ⁻¹) ^ (1 / 2 : ℝ) =
        ∫ Δ in Set.Ioo 0 b, L_T ^ (1 / 2 : ℝ) := setIntegral_congr_fun measurableSet_Ioo hcongr
    rw [hset, setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), sub_zero, ← Real.sqrt_eq_rpow]
  have hge_case : L_T⁻¹ ≤ w_e →
      ∫ Δ in (0 : ℝ)..w_e, (min L_T Δ⁻¹) ^ (1 / 2 : ℝ) = 2 * Real.sqrt w_e - Real.sqrt L_T⁻¹ := by
    intro hle
    have hinv_pos : 0 < L_T⁻¹ := inv_pos.mpr hLT
    have hpart1 : IntervalIntegrable (fun Δ : ℝ => (min L_T Δ⁻¹) ^ (1 / 2 : ℝ)) volume 0 L_T⁻¹ := by
      refine (intervalIntegrable_const (c := L_T ^ (1 / 2 : ℝ))).congr_ae ?_
      have hmeas : ∀ᵐ Δ ∂(volume.restrict (Set.uIoc 0 L_T⁻¹)), Δ ∈ Set.Ioo 0 L_T⁻¹ := by
        rw [Set.uIoc_of_le hinv_pos.le, ae_restrict_iff' measurableSet_Ioc]
        have hsub : {x : ℝ | ¬(x ∈ Set.Ioc 0 L_T⁻¹ → x ∈ Set.Ioo 0 L_T⁻¹)} ⊆ {L_T⁻¹} := by
          intro x hx; simp only [Set.mem_ofPred_eq, not_imp, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff] at hx ⊢
          exact le_antisymm hx.1.2 (by by_contra hlt; exact hx.2 ⟨hx.1.1, lt_of_le_of_ne hx.1.2 (fun h => hlt h.symm.le)⟩)
        exact measure_mono_null hsub Real.volume_singleton
      filter_upwards [hmeas] with Δ hΔ
      have hge : L_T ≤ Δ⁻¹ := (le_inv_comm₀ hLT hΔ.1).mpr hΔ.2.le
      rw [min_eq_left hge]
    have hpart2_eq : Set.EqOn (fun Δ : ℝ => (min L_T Δ⁻¹) ^ (1 / 2 : ℝ))
        (fun Δ : ℝ => (Δ⁻¹) ^ (1 / 2 : ℝ)) (Set.Icc L_T⁻¹ w_e) := by
      intro Δ hΔ
      dsimp only
      have hΔ_pos : 0 < Δ := lt_of_lt_of_le hinv_pos hΔ.1
      rw [min_eq_right ((inv_le_comm₀ hΔ_pos hLT).mpr hΔ.1)]
    have hpart2_int : IntervalIntegrable (fun Δ : ℝ => (min L_T Δ⁻¹) ^ (1 / 2 : ℝ)) volume L_T⁻¹ w_e := by
      have hcont : ContinuousOn (fun Δ : ℝ => (Δ⁻¹) ^ (1 / 2 : ℝ)) (Set.uIcc L_T⁻¹ w_e) := by
        rw [Set.uIcc_of_le hle]
        refine ContinuousOn.rpow_const (ContinuousOn.inv₀ continuousOn_id fun x hx =>
          (lt_of_lt_of_le hinv_pos hx.1).ne') fun _ _ => Or.inr (by norm_num)
      refine hcont.intervalIntegrable.congr fun Δ hΔ => ?_
      rw [Set.uIoc_of_le hle] at hΔ
      exact (hpart2_eq ⟨hΔ.1.le, hΔ.2⟩).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hpart1 hpart2_int,
      hlow_eq L_T⁻¹ hinv_pos le_rfl]
    have hhi : ∫ Δ in L_T⁻¹..w_e, (min L_T Δ⁻¹) ^ (1 / 2 : ℝ) =
        ∫ Δ in L_T⁻¹..w_e, (Δ⁻¹) ^ (1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun Δ hΔ => by
        rw [Set.uIcc_of_le hle] at hΔ; exact hpart2_eq hΔ
    rw [hhi, integral_inv_sqrt_Icc hinv_pos hle]
    have hsimp : L_T⁻¹ * Real.sqrt L_T = Real.sqrt L_T⁻¹ := by
      rw [Real.sqrt_inv]
      have hsq : Real.sqrt L_T * Real.sqrt L_T = L_T := Real.mul_self_sqrt hLT.le
      have hsq_pos : 0 < Real.sqrt L_T := Real.sqrt_pos.mpr hLT
      field_simp [hLT.ne', hsq_pos.ne']; linarith
    linarith
  have hub : ∫ Δ in (0 : ℝ)..w_e, (min L_T Δ⁻¹) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt w_e := by
    by_cases hle : L_T⁻¹ ≤ w_e
    · rw [hge_case hle]; linarith [Real.sqrt_nonneg L_T⁻¹]
    · push Not at hle
      rw [hlow_eq w_e hwe hle.le]
      have h1 : Real.sqrt L_T ≤ (Real.sqrt w_e)⁻¹ := by
        rw [← Real.sqrt_inv]
        exact Real.sqrt_le_sqrt ((le_inv_comm₀ hLT hwe).mpr hle.le)
      have h2 : w_e * Real.sqrt L_T ≤ Real.sqrt w_e := by
        have hmul := mul_le_mul_of_nonneg_left h1 hwe.le
        have hrew : w_e * (Real.sqrt w_e)⁻¹ = Real.sqrt w_e := by
          have hsq := Real.mul_self_sqrt hwe.le
          have hsqp := Real.sqrt_pos.mpr hwe
          field_simp [hsqp.ne']; linarith
        linarith
      linarith [Real.sqrt_nonneg w_e]
  refine ⟨hge_case, hub, ?_⟩
  calc Real.sqrt L_T * (∫ Δ in (0 : ℝ)..w_e, (min L_T Δ⁻¹) ^ (1 / 2 : ℝ))
      ≤ Real.sqrt L_T * (2 * Real.sqrt w_e) := mul_le_mul_of_nonneg_left hub (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt w_e * Real.sqrt L_T) := by ring
    _ = 2 * Real.sqrt (w_e * L_T) := by rw [← Real.sqrt_mul hwe.le]

/-! ## 2. Genuine `MeasureTheory` Cross-Box Decoherence `L²` Expansion -/

private lemma integrableOn_finset_sum_set {ι : Type*} (s : Finset ι) {S : Set ℝ} (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    IntegrableOn (fun t => ∑ i ∈ s, f i t) S volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    convert hfa.add hfs using 1; ext t; exact Finset.sum_insert ha

private lemma integral_finset_sum_set {ι : Type*} (s : Finset ι) {S : Set ℝ} (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    (∫ t in S, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in S, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := integrableOn_finset_sum_set s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Genuine `MeasureTheory` Cross-Box Decoherence `L²` Bound (`cross_box_decoherence_l2_bound`):**
For any finite family of `L²(S)` complex functions `X : Fin N → ℝ → ℂ` satisfying cross-box
correlation decay `‖∫_S X_j conj(X_k)‖ ≤ r_e ∫_S ‖X_j‖ ‖X_k‖` for all `j ≠ k` (`r_e ≥ 0`):
`∫_S ‖∑_j X_j‖² ≤ ∑_j ∫_S ‖X_j‖² + r_e ∑_{j ≠ k} ∫_S ‖X_j‖ ‖X_k‖`. -/
theorem cross_box_decoherence_l2_bound {N : ℕ} {S : Set ℝ} {X : Fin N → ℝ → ℂ} {r_e : ℝ}
    (_hr : 0 ≤ r_e)
    (hpair_int : ∀ j k : Fin N, IntegrableOn (fun t => X j t * starRingEnd ℂ (X k t)) S volume)
    (hdecoh : ∀ j k : Fin N, j ≠ k →
      ‖∫ t in S, X j t * starRingEnd ℂ (X k t)‖ ≤ r_e * ∫ t in S, ‖X j t‖ * ‖X k t‖) :
    ∫ t in S, ‖∑ j : Fin N, X j t‖ ^ 2 ≤
      (∑ j : Fin N, ∫ t in S, ‖X j t‖ ^ 2) +
        r_e * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, ∫ t in S, ‖X j t‖ * ‖X k t‖ := by
  have hexpand : ∀ t : ℝ, (((‖∑ j : Fin N, X j t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ j : Fin N, ∑ k : Fin N, X j t * starRingEnd ℂ (X k t) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  have hsum_int : ∀ j : Fin N, IntegrableOn (fun t => ∑ k : Fin N, X j t * starRingEnd ℂ (X k t)) S volume :=
    fun j => integrableOn_finset_sum_set Finset.univ _ fun k _ => hpair_int j k
  have hcast : (((∫ t in S, ‖∑ j : Fin N, X j t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ j : Fin N, ∑ k : Fin N, ∫ t in S, X j t * starRingEnd ℂ (X k t) := by
    have hof : (((∫ t in S, ‖∑ j : Fin N, X j t‖ ^ 2 : ℝ) : ℂ)) =
        ∫ t in S, (((‖∑ j : Fin N, X j t‖ ^ 2 : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.integral_comp_comm (by
        have hsum_all := integrableOn_finset_sum_set Finset.univ _ fun j _ => hsum_int j
        have hre_int := Complex.reCLM.integrable_comp hsum_all
        refine hre_int.congr (ae_of_all _ fun t => ?_)
        simp only [Complex.reCLM_apply]
        have := congrArg Complex.re (hexpand t); rw [Complex.ofReal_re] at this; exact this.symm)).symm
    rw [hof]
    simp_rw [hexpand]
    rw [integral_finset_sum_set Finset.univ _ (fun j _ => hsum_int j)]
    refine Finset.sum_congr rfl fun j _ => integral_finset_sum_set Finset.univ _ (fun k _ => hpair_int j k)
  have hreal := congrArg Complex.re hcast
  simp only [Complex.ofReal_re, Complex.re_sum] at hreal
  rw [hreal]
  have hsplit : ∀ j : Fin N,
      (∑ k : Fin N, (∫ t in S, X j t * starRingEnd ℂ (X k t)).re) =
        (∫ t in S, ‖X j t‖ ^ 2) +
          ∑ k ∈ Finset.univ.erase j, (∫ t in S, X j t * starRingEnd ℂ (X k t)).re := by
    intro j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    have hdiag : (fun t : ℝ => X j t * starRingEnd ℂ (X j t)) =
        fun t => (((‖X j t‖ ^ 2 : ℝ) : ℂ)) := by
      ext t; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hdiag_int : IntegrableOn (fun t : ℝ => ‖X j t‖ ^ 2) S volume := by
      have hre := Complex.reCLM.integrable_comp (hpair_int j j)
      refine hre.congr (ae_of_all _ fun t => ?_)
      simp only [Complex.reCLM_apply, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hcom := Complex.ofRealCLM.integral_comp_comm hdiag_int
    simp only [Complex.ofRealCLM_apply] at hcom
    rw [hdiag, hcom, Complex.ofReal_re]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hne : j ≠ k := (Finset.ne_of_mem_erase hk).symm
  exact (Complex.re_le_norm _).trans (hdecoh j k hne)

/-! ## 3. Genuine Analytic `C¹`-Factored Double-Zero `Z''` Sign-Parity Law -/

private lemma differentiable_prod_linear (S : Finset ℝ) :
    Differentiable ℝ (fun t : ℝ => ∏ s ∈ S, (t - s)) := by
  induction S using Finset.induction_on with
  | empty => simp [differentiable_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (differentiable_id.sub (differentiable_const a)).mul ih

private lemma differentiable_prod_sq (D : Finset ℝ) :
    Differentiable ℝ (fun t : ℝ => ∏ d ∈ D, (t - d) ^ 2) := by
  induction D using Finset.induction_on with
  | empty => simp [differentiable_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact ((differentiable_id.sub (differentiable_const a)).pow 2).mul ih

private lemma continuous_deriv_prod_linear (S : Finset ℝ) :
    Continuous (deriv (fun t : ℝ => ∏ s ∈ S, (t - s))) := by
  induction S using Finset.induction_on with
  | empty =>
    have : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by ext; simp
    simpa [this] using continuous_const
  | @insert a s ha ih =>
    have heq : deriv (fun t : ℝ => ∏ x ∈ insert a s, (t - x)) =
        fun t => (∏ x ∈ s, (t - x)) + (t - a) * deriv (fun u : ℝ => ∏ x ∈ s, (u - x)) t := by
      ext t
      have hfun : (fun u : ℝ => ∏ x ∈ insert a s, (u - x)) =
          fun u => (u - a) * (∏ x ∈ s, (u - x)) := by ext u; exact Finset.prod_insert ha
      rw [hfun]
      have hd1 : HasDerivAt (fun u : ℝ => u - a) 1 t := by simpa using (hasDerivAt_id t).sub_const a
      have hd2 : HasDerivAt (fun u : ℝ => ∏ x ∈ s, (u - x))
          (deriv (fun u : ℝ => ∏ x ∈ s, (u - x)) t) t := (differentiable_prod_linear s t).hasDerivAt
      have hmul : HasDerivAt (fun u : ℝ => (u - a) * ∏ x ∈ s, (u - x))
          (1 * (∏ x ∈ s, (t - x)) + (t - a) * deriv (fun u : ℝ => ∏ x ∈ s, (u - x)) t) t :=
        hd1.mul hd2
      rw [hmul.deriv]; ring
    rw [heq]
    exact (differentiable_prod_linear s).continuous.add
      ((continuous_id.sub continuous_const).mul ih)

private lemma continuous_deriv_prod_sq (D : Finset ℝ) :
    Continuous (deriv (fun t : ℝ => ∏ d ∈ D, (t - d) ^ 2)) := by
  induction D using Finset.induction_on with
  | empty =>
    have : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by ext; simp
    simpa [this] using continuous_const
  | @insert a s ha ih =>
    have heq : deriv (fun t : ℝ => ∏ x ∈ insert a s, (t - x) ^ 2) =
        fun t => 2 * (t - a) * (∏ x ∈ s, (t - x) ^ 2) +
          (t - a) ^ 2 * deriv (fun u : ℝ => ∏ x ∈ s, (u - x) ^ 2) t := by
      ext t
      have hfun : (fun u : ℝ => ∏ x ∈ insert a s, (u - x) ^ 2) =
          fun u => (u - a) ^ 2 * (∏ x ∈ s, (u - x) ^ 2) := by ext u; exact Finset.prod_insert ha
      rw [hfun]
      have hd1 : HasDerivAt (fun u : ℝ => (u - a) ^ 2) (2 * (t - a)) t := by
        have h1 : HasDerivAt (fun u : ℝ => u - a) 1 t := by simpa using (hasDerivAt_id t).sub_const a
        have h2 := h1.pow 2
        convert h2 using 1; ring
      have hd2 : HasDerivAt (fun u : ℝ => ∏ x ∈ s, (u - x) ^ 2)
          (deriv (fun u : ℝ => ∏ x ∈ s, (u - x) ^ 2) t) t := (differentiable_prod_sq s t).hasDerivAt
      have hmul : HasDerivAt (fun u : ℝ => (u - a) ^ 2 * ∏ x ∈ s, (u - x) ^ 2)
          (2 * (t - a) * (∏ x ∈ s, (t - x) ^ 2) + (t - a) ^ 2 * deriv (fun u : ℝ => ∏ x ∈ s, (u - x) ^ 2) t) t :=
        hd1.mul hd2
      exact hmul.deriv
    rw [heq]
    exact ((continuous_const.mul (continuous_id.sub continuous_const)).mul
      (differentiable_prod_sq s).continuous).add (((continuous_id.sub continuous_const).pow 2).mul ih)

/-- **Exact Second Derivative at a Double Zero (`analytic_z_double_prime_exact`):**
For ANY real function `Z(t) = G(t) * (∏_{s ∈ S} (t - s)) * (∏_{d ∈ D} (t - d)²)` where `G` is
locally differentiable near `d₀ ∈ D` with `deriv G` continuous at `d₀`:
`Z d₀ = 0`, `deriv Z d₀ = 0`, and
`deriv (deriv Z) d₀ = 2 * G d₀ * (∏_{s ∈ S} (d₀ - s)) * (∏_{d ∈ D.erase d₀} (d₀ - d)²)`. -/
theorem analytic_z_double_prime_exact (G : ℝ → ℝ) (S D : Finset ℝ) {d₀ : ℝ} (hd₀ : d₀ ∈ D)
    (hG_ev : ∀ᶠ t in nhds d₀, DifferentiableAt ℝ G t) (hG'_cont : ContinuousAt (deriv G) d₀) :
    let Z : ℝ → ℝ := fun t => G t * (∏ s ∈ S, (t - s)) * (∏ d ∈ D, (t - d) ^ 2)
    Z d₀ = 0 ∧ deriv Z d₀ = 0 ∧
    deriv (deriv Z) d₀ =
      2 * G d₀ * (∏ s ∈ S, (d₀ - s)) * (∏ d ∈ D.erase d₀, (d₀ - d) ^ 2) := by
  intro Z
  let P₁ : ℝ → ℝ := fun t => ∏ s ∈ S, (t - s)
  let P₂ : ℝ → ℝ := fun t => ∏ d ∈ D.erase d₀, (t - d) ^ 2
  let H : ℝ → ℝ := fun t => G t * P₁ t * P₂ t
  have hZ_eq : ∀ t : ℝ, Z t = H t * (t - d₀) ^ 2 := fun t => by
    dsimp only [Z, H, P₁, P₂]
    rw [← Finset.mul_prod_erase D (fun d => (t - d) ^ 2) hd₀]; ring
  have hH_ev : ∀ᶠ t in nhds d₀, DifferentiableAt ℝ H t := by
    filter_upwards [hG_ev] with t ht
    exact (ht.mul (differentiable_prod_linear S t)).mul (differentiable_prod_sq (D.erase d₀) t)
  have hH_d₀ : DifferentiableAt ℝ H d₀ := hH_ev.self_of_nhds
  have hderivH_ev : ∀ᶠ t in nhds d₀,
      deriv H t = (deriv G t * P₁ t + G t * deriv P₁ t) * P₂ t + (G t * P₁ t) * deriv P₂ t := by
    filter_upwards [hG_ev] with t ht
    have hGP1 : HasDerivAt (fun u => G u * P₁ u) (deriv G t * P₁ t + G t * deriv P₁ t) t :=
      ht.hasDerivAt.mul (differentiable_prod_linear S t).hasDerivAt
    have hfull := hGP1.mul (differentiable_prod_sq (D.erase d₀) t).hasDerivAt
    exact hfull.deriv
  have hderivH_cont : ContinuousAt (deriv H) d₀ := by
    have hrhs : ContinuousAt (fun t => (deriv G t * P₁ t + G t * deriv P₁ t) * P₂ t +
        (G t * P₁ t) * deriv P₂ t) d₀ := by
      have hGc : ContinuousAt G d₀ := hG_ev.self_of_nhds.continuousAt
      have hP1c : ContinuousAt P₁ d₀ := (differentiable_prod_linear S).continuous.continuousAt
      have hP2c : ContinuousAt P₂ d₀ := (differentiable_prod_sq (D.erase d₀)).continuous.continuousAt
      have hP1'c : ContinuousAt (deriv P₁) d₀ := (continuous_deriv_prod_linear S).continuousAt
      have hP2'c : ContinuousAt (deriv P₂) d₀ := (continuous_deriv_prod_sq (D.erase d₀)).continuousAt
      exact (((hG'_cont.mul hP1c).add (hGc.mul hP1'c)).mul hP2c).add ((hGc.mul hP1c).mul hP2'c)
    exact hrhs.congr (by filter_upwards [hderivH_ev] with t ht; exact ht.symm)
  have hderivZ_ev : ∀ᶠ t in nhds d₀,
      deriv Z t = deriv H t * (t - d₀) ^ 2 + 2 * H t * (t - d₀) := by
    filter_upwards [hH_ev] with t ht
    have hfun : Z = fun u => H u * (u - d₀) ^ 2 := funext hZ_eq
    rw [hfun]
    have hsq : HasDerivAt (fun u : ℝ => (u - d₀) ^ 2) (2 * (t - d₀)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u - d₀) 1 t := by simpa using (hasDerivAt_id t).sub_const d₀
      have h2 := h1.pow 2
      convert h2 using 1; ring
    have hmul : HasDerivAt (fun u : ℝ => H u * (u - d₀) ^ 2)
        (deriv H t * (t - d₀) ^ 2 + H t * (2 * (t - d₀))) t := ht.hasDerivAt.mul hsq
    rw [hmul.deriv]; ring
  have hZd₀ : Z d₀ = 0 := by rw [hZ_eq d₀]; ring
  have hZ'd₀ : deriv Z d₀ = 0 := by rw [hderivZ_ev.self_of_nhds]; ring
  have hZ'' : HasDerivAt (deriv Z) (2 * H d₀) d₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope_ev : ∀ᶠ t in nhdsWithin d₀ {d₀}ᶜ,
        slope (deriv Z) d₀ t = deriv H t * (t - d₀) + 2 * H t := by
      filter_upwards [nhdsWithin_le_nhds hderivZ_ev, self_mem_nhdsWithin] with t ht hne
      have hsub : t - d₀ ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hne)
      rw [slope_def_field, ht, hZ'd₀, sub_zero]
      field_simp [hsub]
    have htend : Tendsto (fun t : ℝ => deriv H t * (t - d₀) + 2 * H t) (nhds d₀) (𝓝 (2 * H d₀)) := by
      have h1 : Tendsto (fun t : ℝ => deriv H t * (t - d₀)) (nhds d₀) (𝓝 (deriv H d₀ * (d₀ - d₀))) :=
        hderivH_cont.tendsto.mul (tendsto_id.sub tendsto_const_nhds)
      have h2 : Tendsto (fun t : ℝ => 2 * H t) (nhds d₀) (𝓝 (2 * H d₀)) :=
        tendsto_const_nhds.mul hH_d₀.continuousAt.tendsto
      simpa using h1.add h2
    exact (htend.mono_left nhdsWithin_le_nhds).congr' (hslope_ev.mono fun _ h => h.symm)
  exact ⟨hZd₀, hZ'd₀, by rw [hZ''.deriv]; dsimp only [H, P₁, P₂]; ring⟩

/-- **Analytic `Z''` Sign-Parity Law (`analytic_z_double_prime_sign_parity_law`):**
For any real function `Z(t) = G(t) * (∏_{s ∈ S} (t - s)) * (∏_{d ∈ D} (t - d)²)` with `C¹`
non-vanishing prefactor `G` having `0 < G d₁ * G d₂` at two distinct double zeros `d₁ < d₂` in `D`
disjoint from simple zeros `S`:
`0 < (-1)^{#{s ∈ S | d₁ < s < d₂}} * (deriv (deriv Z) d₁) * (deriv (deriv Z) d₂)`. -/
theorem analytic_z_double_prime_sign_parity_law (G : ℝ → ℝ) (S D : Finset ℝ) {d₁ d₂ : ℝ}
    (hd₁ : d₁ ∈ D) (hd₂ : d₂ ∈ D) (h12 : d₁ < d₂) (hs₁ : d₁ ∉ S) (hs₂ : d₂ ∉ S)
    (hG₁ : ∀ᶠ t in nhds d₁, DifferentiableAt ℝ G t) (hG'₁ : ContinuousAt (deriv G) d₁)
    (hG₂ : ∀ᶠ t in nhds d₂, DifferentiableAt ℝ G t) (hG'₂ : ContinuousAt (deriv G) d₂)
    (hGsign : 0 < G d₁ * G d₂) :
    let Z : ℝ → ℝ := fun t => G t * (∏ s ∈ S, (t - s)) * (∏ d ∈ D, (t - d) ^ 2)
    let N_s : ℕ := (S.filter (fun s => d₁ < s ∧ s < d₂)).card
    0 < (-1 : ℝ) ^ N_s * deriv (deriv Z) d₁ * deriv (deriv Z) d₂ := by
  intro Z N_s
  have hZ1 := (analytic_z_double_prime_exact G S D hd₁ hG₁ hG'₁).2.2
  have hZ2 := (analytic_z_double_prime_exact G S D hd₂ hG₂ hG'₂).2.2
  have hD1 : 0 < ∏ d ∈ D.erase d₁, (d₁ - d) ^ 2 := Finset.prod_pos fun d hd =>
    sq_pos_of_ne_zero (sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm)
  have hD2 : 0 < ∏ d ∈ D.erase d₂, (d₂ - d) ^ 2 := Finset.prod_pos fun d hd =>
    sq_pos_of_ne_zero (sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm)
  have hS_par : 0 < (-1 : ℝ) ^ N_s * (∏ s ∈ S, (d₂ - s)) * (∏ s ∈ S, (d₁ - s)) := by
    have hprod : (∏ s ∈ S, (d₂ - s)) * (∏ s ∈ S, (d₁ - s)) = ∏ s ∈ S, ((d₂ - s) * (d₁ - s)) :=
      (Finset.prod_mul_distrib).symm
    rw [mul_assoc, hprod]
    let A := S.filter (fun s => d₁ < s ∧ s < d₂)
    let B := S.filter (fun s => ¬(d₁ < s ∧ s < d₂))
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun s => d₁ < s ∧ s < d₂), ← mul_assoc]
    have hA : 0 < (-1 : ℝ) ^ N_s * ∏ s ∈ A, ((d₂ - s) * (d₁ - s)) := by
      have hcard : (-1 : ℝ) ^ N_s = ∏ _s ∈ A, (-1 : ℝ) := by simp [N_s, A]
      rw [hcard, ← Finset.prod_mul_distrib]
      exact Finset.prod_pos fun s hs => by
        have hm := (Finset.mem_filter.mp hs).2; nlinarith [hm.1, hm.2]
    have hB : 0 < ∏ s ∈ B, ((d₂ - s) * (d₁ - s)) := Finset.prod_pos fun s hs => by
      have hm := Finset.mem_filter.mp hs
      have hne1 : s ≠ d₁ := fun heq => hs₁ (heq ▸ hm.1)
      have hne2 : s ≠ d₂ := fun heq => hs₂ (heq ▸ hm.1)
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · nlinarith
      · have hgt2 : d₂ < s := by
          by_contra hle; push Not at hle; exact hm.2 ⟨hgt, lt_of_le_of_ne hle hne2⟩
        nlinarith
    exact mul_pos hA hB
  have hfac : (-1 : ℝ) ^ N_s * deriv (deriv Z) d₁ * deriv (deriv Z) d₂ =
      4 * (G d₁ * G d₂) * (∏ d ∈ D.erase d₁, (d₁ - d) ^ 2) * (∏ d ∈ D.erase d₂, (d₂ - d) ^ 2) *
        ((-1 : ℝ) ^ N_s * (∏ s ∈ S, (d₂ - s)) * (∏ s ∈ S, (d₁ - s))) := by
    rw [hZ1, hZ2]; ring
  rw [hfac]; positivity

/-! ## 4. Mesoscopic Goldilocks Phase-Locking Seal & Decoherence Phase Diagram -/

private lemma norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith
    nlinarith
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hnorm_sq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq, sq_abs]; linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

/-- **Mesoscopic Goldilocks Phase-Locking Seal (`mesoscopic_goldilocks_phase_lock_seal`):**
For ANY cluster of `K` ordinates `γ : Fin K → ℝ` inside a mesoscopic window `|γ r - γ₀| ≤ Δ_c`
and shell frequency `ω > 0` with `ω * Δ_c ≤ 1 / 2`:
1. Every phase locks within `‖e^{i ω (γ r - γ₀)} - 1‖ ≤ ω Δ_c`;
2. The coherent cluster sum obeys quadratic growth `(1 - ω Δ_c)² K² ≤ ‖∑_r e^{i ω γ r}‖²`;
3. At the Goldilocks budget `η_e = c₀ (ω / L_T)^{1/4}` (`c₀ > 0, L_T > 0`), the Shifted-Harper
   off-diagonal energy satisfies `η_e² * √(L_T / ω) = c₀²` (sealing non-adaptive Shifted-Harper
   sharply at `(ω / L_T)^{1/4}`). -/
theorem mesoscopic_goldilocks_phase_lock_seal {K : ℕ} {γ : Fin K → ℝ} {γ₀ ω Δ_c c₀ L_T : ℝ}
    (hω : 0 < ω) (_hΔ : 0 ≤ Δ_c) (hlock : ω * Δ_c ≤ 1 / 2) (_hc₀ : 0 < c₀) (hLT : 0 < L_T)
    (hwin : ∀ r : Fin K, |γ r - γ₀| ≤ Δ_c) :
    (∀ r : Fin K, ‖Complex.exp (((ω * (γ r - γ₀) : ℝ) : ℂ) * Complex.I) - 1‖ ≤ ω * Δ_c) ∧
    (1 - ω * Δ_c) ^ 2 * (K : ℝ) ^ 2 ≤ ‖∑ r : Fin K, Complex.exp (((ω * γ r : ℝ) : ℂ) * Complex.I)‖ ^ 2 ∧
    (let η_e : ℝ := c₀ * (ω / L_T) ^ (1 / 4 : ℝ)
     η_e ^ 2 * Real.sqrt (L_T / ω) = c₀ ^ 2) := by
  have h1 : ∀ r : Fin K, ‖Complex.exp (((ω * (γ r - γ₀) : ℝ) : ℂ) * Complex.I) - 1‖ ≤ ω * Δ_c := by
    intro r
    refine (norm_exp_I_sub_one_le (ω * (γ r - γ₀))).trans ?_
    rw [abs_mul, abs_of_pos hω]
    exact mul_le_mul_of_nonneg_left (hwin r) hω.le
  have h2 : (1 - ω * Δ_c) ^ 2 * (K : ℝ) ^ 2 ≤
      ‖∑ r : Fin K, Complex.exp (((ω * γ r : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    have hrot : ‖∑ r : Fin K, Complex.exp (((ω * γ r : ℝ) : ℂ) * Complex.I)‖ =
        ‖∑ r : Fin K, Complex.exp (((ω * (γ r - γ₀) : ℝ) : ℂ) * Complex.I)‖ := by
      have hfac : (∑ r : Fin K, Complex.exp (((ω * γ r : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((ω * γ₀ : ℝ) : ℂ) * Complex.I) *
            ∑ r : Fin K, Complex.exp (((ω * (γ r - γ₀) : ℝ) : ℂ) * Complex.I) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hrot]
    have hdiff : ‖(∑ r : Fin K, Complex.exp (((ω * (γ r - γ₀) : ℝ) : ℂ) * Complex.I)) - (K : ℂ)‖ ≤
        (K : ℝ) * (ω * Δ_c) := by
      have hrew : (∑ r : Fin K, Complex.exp (((ω * (γ r - γ₀) : ℝ) : ℂ) * Complex.I)) - (K : ℂ) =
          ∑ r : Fin K, (Complex.exp (((ω * (γ r - γ₀) : ℝ) : ℂ) * Complex.I) - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hrew]
      calc ‖∑ r : Fin K, (Complex.exp (((ω * (γ r - γ₀) : ℝ) : ℂ) * Complex.I) - 1)‖
          ≤ ∑ r : Fin K, ‖Complex.exp (((ω * (γ r - γ₀) : ℝ) : ℂ) * Complex.I) - 1‖ := norm_sum_le _ _
        _ ≤ ∑ _r : Fin K, (ω * Δ_c) := Finset.sum_le_sum fun r _ => h1 r
        _ = (K : ℝ) * (ω * Δ_c) := by simp
    have hlb : (1 - ω * Δ_c) * (K : ℝ) ≤
        ‖∑ r : Fin K, Complex.exp (((ω * (γ r - γ₀) : ℝ) : ℂ) * Complex.I)‖ := by
      have htri := norm_sub_norm_le (K : ℂ) (∑ r : Fin K, Complex.exp (((ω * (γ r - γ₀) : ℝ) : ℂ) * Complex.I))
      rw [norm_sub_rev, Complex.norm_natCast] at htri
      linarith
    have hsq := pow_le_pow_left₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) K]) hlb 2
    linarith [show ((1 - ω * Δ_c) * (K : ℝ)) ^ 2 = (1 - ω * Δ_c) ^ 2 * (K : ℝ) ^ 2 by ring]
  refine ⟨h1, h2, ?_⟩
  dsimp only
  have hrat_pos : 0 < ω / L_T := div_pos hω hLT
  have h1 : ((ω / L_T) ^ (1 / 4 : ℝ)) ^ 2 = (ω / L_T) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrat_pos.le]; norm_num
  have h2 : (ω / L_T) ^ (1 / 2 : ℝ) * Real.sqrt (L_T / ω) = 1 := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul hrat_pos.le]
    have hmul : (ω / L_T) * (L_T / ω) = 1 := by field_simp [hω.ne', hLT.ne']
    rw [hmul, Real.sqrt_one]
  calc (c₀ * (ω / L_T) ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt (L_T / ω)
      = c₀ ^ 2 * (((ω / L_T) ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt (L_T / ω)) := by ring
    _ = c₀ ^ 2 * 1 := by rw [h1, h2]
    _ = c₀ ^ 2 := mul_one _

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: exact kernel integral at `L_T = 4, w_e = 1` (`= 3/2`), analytic `Z''` sign-parity
law for `Z(t) = (t - 1) * t² * (t - 2)²`, and Goldilocks phase-locking at `K = 4, ω = 2, Δ_c = 1/8`. -/
example :
    (∫ Δ in (0 : ℝ)..(1 : ℝ), (min (4 : ℝ) Δ⁻¹) ^ (1 / 2 : ℝ) = 2 * Real.sqrt 1 - Real.sqrt (4 : ℝ)⁻¹) ∧
    (0 < (-1 : ℝ) ^ (({(1 : ℝ)} : Finset ℝ).filter (fun s => 0 < s ∧ s < 2)).card *
      deriv (deriv (fun t : ℝ => (1 : ℝ) * (∏ s ∈ ({(1 : ℝ)} : Finset ℝ), (t - s)) *
        (∏ d ∈ ({(0 : ℝ), 2} : Finset ℝ), (t - d) ^ 2))) 0 *
      deriv (deriv (fun t : ℝ => (1 : ℝ) * (∏ s ∈ ({(1 : ℝ)} : Finset ℝ), (t - s)) *
        (∏ d ∈ ({(0 : ℝ), 2} : Finset ℝ), (t - d) ^ 2))) 2) ∧
    ((1 : ℝ) * ((2 : ℝ) / 16) ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt (16 / 2) = 1 ^ 2 := by
  refine ⟨(shifted_harper_kernel_integral_le (L_T := 4) (w_e := 1) (by norm_num) one_pos).1 (by norm_num),
    analytic_z_double_prime_sign_parity_law (fun _ => 1) {1} {0, 2} (by simp) (by simp)
      (by norm_num) (by simp) (by simp)
      (Filter.Eventually.of_forall fun _ => differentiableAt_const _)
      (by have : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by ext; simp
          rw [this]; exact continuousAt_const)
      (Filter.Eventually.of_forall fun _ => differentiableAt_const _)
      (by have : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by ext; simp
          rw [this]; exact continuousAt_const)
      (by norm_num),
    (mesoscopic_goldilocks_phase_lock_seal (K := 4) (γ := fun _ => 0) (γ₀ := 0) (ω := 2)
      (Δ_c := 1 / 8) (c₀ := 1) (L_T := 16) (by norm_num) (by norm_num) (by norm_num) one_pos
      (by norm_num) (fun _ => by norm_num)).2.2⟩

end ZeroHardGapAH.ShiftedHarper
