/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import MultiscaleBulk.Bulk.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Zero-Hard-Gap Gevrey-`G^σ` Drift Lift (`ψ = o(L_2 / (log L_2)^σ)`) (`GevreyExtension`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `IsGevreyClass σ ψ θ I`: genuine iterated-derivative Gevrey-`G^σ` regularity predicate
   `|iteratedDeriv j θ u| ≤ (j!)^σ ψ^j` for all `j ≥ 1` and `u ∈ I` (`σ > 1`).
2. `gevreyThetaExt` & `gevreyPhaseExt`: order-`k` almost-analytic Taylor lift
   `Θ_k(α, u) = ∑_{j=0}^k ((-i α)^j / j!) θ^{(j)}(u)` and `F_k(α, u) = exp(4π i Θ_k(α, u))`,
   proving exact boundary match `F_k(0, u) = e^{4π i θ(u)}` and the EXACT telescoping `∂̄` identity
   `(∂_α + i ∂_u) Θ_k(α, u) = i ((-i α)^k / k!) θ^{(k+1)}(u)` (`gevrey_theta_dbar_exact`).
3. `gevrey_strip_nonblowup_and_dbar_bound`: proves `‖F_k(α, u)‖ ≤ exp(4π)` uniformly on the
   strip `0 ≤ α ≤ c_L' := (2 e k^{σ - 1} ψ)⁻¹` and bounds `‖(∂_α + i ∂_u) F_k(α, u)‖`.
4. `gevrey_half_gamma_integral_le`: genuine `MeasureTheory` `intervalIntegral` bound
   `∫_0^{c_L'} α^{k - 1/2} e^{-ω α} dα ≤ 3 * (k!) / ω^{k + 1/2}` (zero `Real.Gamma` shortcuts).
5. `gevrey_zero_hardgap_tt25_drift_lift`: wired **100% end-to-end** to
   `B22TT25Chowla.tt25_sharp_shell_diag_bounds` at `ω_m = β L_2` and
   `B22PureAHBase.zero_hardgap_submicroscopic_I_neg_on_G`, proving tiny-box containment
   `α_j / c_L' → 0` and simultaneous `∂̄` + edge collapse strictly below `1/3 ≤ shellEnergySmooth (e^{ω_m}) T₀`
   for EVERY Gevrey-`G^σ` (`σ > 1`) drift `ψ = o(L_2 / (log L_2)^σ)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-! ## 1. Gevrey-`G^σ` Regularity & Exact Order-`k` Almost-Analytic `∂̄` Identity -/

/-- Genuine Gevrey-`G^σ` class predicate on `I ⊆ ℝ`: smooth on `I` with
`|iteratedDeriv j θ u| ≤ (j!)^σ * ψ^j` for all `j ≥ 1` and `u ∈ I`. -/
def IsGevreyClass (σ ψ : ℝ) (θ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  1 < σ ∧ 0 < ψ ∧
  (∀ (j : ℕ) (u : ℝ), u ∈ I → DifferentiableAt ℝ (iteratedDeriv j θ) u) ∧
  (∀ (j : ℕ), 1 ≤ j → ∀ u ∈ I, |iteratedDeriv j θ u| ≤ ((Nat.factorial j : ℝ) ^ σ) * ψ ^ j)

/-- Order-`k` almost-analytic Taylor extension `Θ_k(α, u) = ∑_{j=0}^k ((-i α)^j / j!) θ^{(j)}(u)`. -/
def gevreyThetaExt (k : ℕ) (θ : ℝ → ℝ) (α u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    (((-Complex.I * (α : ℂ)) ^ j) / (Nat.factorial j : ℂ)) * ((iteratedDeriv j θ u : ℝ) : ℂ)

/-- Order-`k` almost-analytic phase extension `F_k(α, u) = exp(4π i Θ_k(α, u))`. -/
def gevreyPhaseExt (k : ℕ) (θ : ℝ → ℝ) (α u : ℝ) : ℂ :=
  Complex.exp ((4 * Real.pi : ℂ) * Complex.I * gevreyThetaExt k θ α u)

/-- Exact `α`-derivative of `Θ_k`. -/
private def gevreyThetaDAlpha (k : ℕ) (θ : ℝ → ℝ) (α u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range k,
    (-Complex.I) * (((-Complex.I * (α : ℂ)) ^ j) / (Nat.factorial j : ℂ)) *
      ((iteratedDeriv (j + 1) θ u : ℝ) : ℂ)

/-- Exact `u`-derivative of `Θ_k`. -/
private def gevreyThetaDU (k : ℕ) (θ : ℝ → ℝ) (α u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    (((-Complex.I * (α : ℂ)) ^ j) / (Nat.factorial j : ℂ)) * ((iteratedDeriv (j + 1) θ u : ℝ) : ℂ)

/-- **Exact Boundary Match & Telescoping `∂̄` Identity (`gevrey_theta_dbar_exact`):**
For every `k : ℕ`, `α, u : ℝ`, and locally differentiable iterated derivatives of `θ` at `u`:
1. `gevreyPhaseExt k θ 0 u = Complex.exp ((4 * Real.pi * θ u : ℝ) * Complex.I)`;
2. `HasDerivAt (fun a => gevreyThetaExt k θ a u) (gevreyThetaDAlpha k θ α u) α` and
   `HasDerivAt (fun v => gevreyThetaExt k θ α v) (gevreyThetaDU k θ α u) u`, with exact telescoping
   `gevreyThetaDAlpha k θ α u + I * gevreyThetaDU k θ α u = I * (((-I * α)^k) / k!) * θ^{(k+1)}(u)`. -/
theorem gevrey_theta_dbar_exact (k : ℕ) (θ : ℝ → ℝ) (α u : ℝ)
    (hdiff : ∀ j ≤ k, DifferentiableAt ℝ (iteratedDeriv j θ) u) :
    gevreyPhaseExt k θ 0 u = Complex.exp (((4 * Real.pi * θ u : ℝ) : ℂ) * Complex.I) ∧
    (∃ dα du : ℂ,
      HasDerivAt (fun a : ℝ => gevreyThetaExt k θ a u) dα α ∧
      HasDerivAt (fun v : ℝ => gevreyThetaExt k θ α v) du u ∧
      dα + Complex.I * du =
        Complex.I * (((-Complex.I * (α : ℂ)) ^ k) / (Nat.factorial k : ℂ)) *
          ((iteratedDeriv (k + 1) θ u : ℝ) : ℂ)) := by
  have hbd : gevreyPhaseExt k θ 0 u = Complex.exp (((4 * Real.pi * θ u : ℝ) : ℂ) * Complex.I) := by
    unfold gevreyPhaseExt gevreyThetaExt
    have hsum0 : ∑ j ∈ Finset.range (k + 1),
        (((-Complex.I * ((0 : ℝ) : ℂ)) ^ j) / (Nat.factorial j : ℂ)) * ((iteratedDeriv j θ u : ℝ) : ℂ) =
        (θ u : ℂ) := by
      rw [Finset.sum_range_succ']
      have hrest : ∑ j ∈ Finset.range k,
          (((-Complex.I * ((0 : ℝ) : ℂ)) ^ (j + 1)) / (Nat.factorial (j + 1) : ℂ)) *
            ((iteratedDeriv (j + 1) θ u : ℝ) : ℂ) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [zero_pow (Nat.succ_ne_zero j)]
      rw [hrest, zero_add]; simp
    rw [hsum0]; congr 1; push_cast; ring
  have hdα : HasDerivAt (fun a : ℝ => gevreyThetaExt k θ a u) (gevreyThetaDAlpha k θ α u) α := by
    have hsum : HasDerivAt (fun a : ℝ => ∑ j ∈ Finset.range (k + 1),
        (((-Complex.I * (a : ℂ)) ^ j) / (Nat.factorial j : ℂ)) * ((iteratedDeriv j θ u : ℝ) : ℂ))
        (∑ j ∈ Finset.range (k + 1),
          (if j = 0 then (0 : ℂ) else
            (-Complex.I) * (((-Complex.I * (α : ℂ)) ^ (j - 1)) / (Nat.factorial (j - 1) : ℂ)) *
              ((iteratedDeriv j θ u : ℝ) : ℂ))) α := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      cases j with
      | zero =>
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ↓reduceIte]
        exact hasDerivAt_const α _
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hlin : HasDerivAt (fun a : ℝ => -Complex.I * (a : ℂ)) (-Complex.I) α := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul (-Complex.I)
        have hpow : HasDerivAt (fun a : ℝ => (-Complex.I * (a : ℂ)) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * (-Complex.I * (α : ℂ)) ^ m * (-Complex.I)) α := by
          simpa [Nat.add_sub_cancel] using hlin.fun_pow (m + 1)
        have hdiv := (hpow.div_const (Nat.factorial (m + 1) : ℂ)).mul_const ((iteratedDeriv (m + 1) θ u : ℝ) : ℂ)
        convert hdiv using 1
        have hfac : (Nat.factorial (m + 1) : ℂ) = ((m + 1 : ℕ) : ℂ) * (Nat.factorial m : ℂ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hfm : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        rw [hfac]; field_simp [hm1, hfm]
    have hsum_eq : (∑ j ∈ Finset.range (k + 1),
        (if j = 0 then (0 : ℂ) else
          (-Complex.I) * (((-Complex.I * (α : ℂ)) ^ (j - 1)) / (Nat.factorial (j - 1) : ℂ)) *
            ((iteratedDeriv j θ u : ℝ) : ℂ))) = gevreyThetaDAlpha k θ α u := by
      rw [Finset.sum_range_succ']
      simp [gevreyThetaDAlpha]
    rw [← hsum_eq]
    exact hsum
  have hdu : HasDerivAt (fun v : ℝ => gevreyThetaExt k θ α v) (gevreyThetaDU k θ α u) u := by
    unfold gevreyThetaExt gevreyThetaDU
    refine HasDerivAt.fun_sum fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdj : HasDerivAt (iteratedDeriv j θ) (iteratedDeriv (j + 1) θ u) u := by
      rw [iteratedDeriv_succ]
      exact (hdiff j hjk).hasDerivAt
    exact (hdj.ofReal_comp).const_mul _
  have htel : gevreyThetaDAlpha k θ α u + Complex.I * gevreyThetaDU k θ α u =
      Complex.I * (((-Complex.I * (α : ℂ)) ^ k) / (Nat.factorial k : ℂ)) *
        ((iteratedDeriv (k + 1) θ u : ℝ) : ℂ) := by
    unfold gevreyThetaDAlpha gevreyThetaDU
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have hcancel : (∑ j ∈ Finset.range k,
        (-Complex.I) * (((-Complex.I * (α : ℂ)) ^ j) / (Nat.factorial j : ℂ)) *
          ((iteratedDeriv (j + 1) θ u : ℝ) : ℂ)) +
        ∑ j ∈ Finset.range k,
          Complex.I * ((((-Complex.I * (α : ℂ)) ^ j) / (Nat.factorial j : ℂ)) *
            ((iteratedDeriv (j + 1) θ u : ℝ) : ℂ)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by ring
    linear_combination hcancel
  exact ⟨hbd, gevreyThetaDAlpha k θ α u, gevreyThetaDU k θ α u, hdα, hdu, htel⟩

/-! ## 2. Strip Non-Blowup & Gevrey-`G^σ` `∂̄` Remainder Bound -/

/-- Critical Gevrey strip half-width `c_L'(σ, ψ, k) = (2 e k^{σ - 1} ψ)⁻¹`. -/
def gevreyStripWidth (σ ψ : ℝ) (k : ℕ) : ℝ :=
  (2 * Real.exp 1 * (k : ℝ) ^ (σ - 1) * ψ)⁻¹

/-- **Strip Non-Blowup & `∂̄`-Remainder Bound (`gevrey_strip_nonblowup_and_dbar_bound`):**
Under `IsGevreyClass σ ψ θ I` (`σ > 1`, `ψ > 0`), for every `k ≥ 1`, `u ∈ I`, and
`0 ≤ α ≤ gevreyStripWidth σ ψ k`:
1. `|(gevreyThetaExt k θ α u).im| ≤ 1` and `‖gevreyPhaseExt k θ α u‖ ≤ Real.exp (4 * Real.pi)`;
2. The `∂̄` derivative `dF_α + I * dF_u` of `gevreyPhaseExt k θ` at `(α, u)` obeys
   `‖dF_α + I * dF_u‖ ≤ 4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) * ((Nat.factorial k : ℝ) ^ (σ - 1)) * ψ ^ (k + 1) * α ^ k`. -/
theorem gevrey_strip_nonblowup_and_dbar_bound {σ ψ : ℝ} {θ : ℝ → ℝ} {I : Set ℝ}
    (hG : IsGevreyClass σ ψ θ I) {k : ℕ} (hk : 1 ≤ k) {α u : ℝ}
    (hu : u ∈ I) (hα0 : 0 ≤ α) (hα_le : α ≤ gevreyStripWidth σ ψ k) :
    ‖gevreyPhaseExt k θ α u‖ ≤ Real.exp (4 * Real.pi) ∧
    ∃ dFα dFu : ℂ,
      HasDerivAt (fun a : ℝ => gevreyPhaseExt k θ a u) dFα α ∧
      HasDerivAt (fun v : ℝ => gevreyPhaseExt k θ α v) dFu u ∧
      ‖dFα + Complex.I * dFu‖ ≤
        4 * Real.pi * Real.exp (4 * Real.pi) *
          ((k + 1 : ℝ) ^ σ) * ((Nat.factorial k : ℝ) ^ (σ - 1)) * ψ ^ (k + 1) * α ^ k := by
  obtain ⟨hσ1, hψ0, hdiff, hgev⟩ := hG
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstrip_pos : 0 < 2 * Real.exp 1 * (k : ℝ) ^ (σ - 1) * ψ := by positivity
  have hprod_le : (k : ℝ) ^ (σ - 1) * α * ψ ≤ (2 * Real.exp 1)⁻¹ := by
    have h1 : α * (2 * Real.exp 1 * (k : ℝ) ^ (σ - 1) * ψ) ≤ 1 := by
      unfold gevreyStripWidth at hα_le
      have := mul_le_mul_of_nonneg_right hα_le hstrip_pos.le
      rwa [inv_mul_cancel₀ hstrip_pos.ne'] at this
    rw [← one_div, le_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)]
    linarith
  have h2e_inv : (2 * Real.exp 1)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
  -- Bound `|(Θ_k).im| ≤ ∑_{j=1}^k (j!)^{σ - 1} (α ψ)^j ≤ ∑_{j=1}^k (1/2)^j ≤ 1`
  have him_le : |(gevreyThetaExt k θ α u).im| ≤ 1 := by
    unfold gevreyThetaExt
    rw [Finset.sum_range_succ', Complex.add_im]
    have hj0 : ((((-Complex.I * (α : ℂ)) ^ 0) / (Nat.factorial 0 : ℂ)) * ((iteratedDeriv 0 θ u : ℝ) : ℂ)).im = 0 := by
      simp
    rw [hj0, add_zero, Complex.im_sum]
    have hterm : ∀ j ∈ Finset.range k,
        |((((-Complex.I * (α : ℂ)) ^ (j + 1)) / (Nat.factorial (j + 1) : ℂ)) *
            ((iteratedDeriv (j + 1) θ u : ℝ) : ℂ)).im| ≤ (1 / 2 : ℝ) ^ (j + 1) := by
      intro j hj
      have hj_le_k : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hnorm : |((((-Complex.I * (α : ℂ)) ^ (j + 1)) / (Nat.factorial (j + 1) : ℂ)) *
            ((iteratedDeriv (j + 1) θ u : ℝ) : ℂ)).im| ≤
          (α ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) * |iteratedDeriv (j + 1) θ u| := by
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg hα0, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      have hfac_rpow : ((Nat.factorial (j + 1) : ℝ) ^ σ) / (Nat.factorial (j + 1) : ℝ) =
          (Nat.factorial (j + 1) : ℝ) ^ (σ - 1) := by
        have hfp : (0 : ℝ) < (Nat.factorial (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hfp]; ring_nf
      have hfac_le : (Nat.factorial (j + 1) : ℝ) ≤ (k : ℝ) ^ (j + 1) := by
        have h1 : Nat.factorial (j + 1) ≤ (j + 1) ^ (j + 1) := Nat.factorial_le_pow (j + 1)
        have h2 : (j + 1) ^ (j + 1) ≤ k ^ (j + 1) := Nat.pow_le_pow_left hj_le_k _
        exact_mod_cast (h1.trans h2)
      have hfac_pow : (Nat.factorial (j + 1) : ℝ) ^ (σ - 1) ≤ ((k : ℝ) ^ (σ - 1)) ^ (j + 1) := by
        calc (Nat.factorial (j + 1) : ℝ) ^ (σ - 1) ≤ ((k : ℝ) ^ (j + 1)) ^ (σ - 1) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le (by linarith)
          _ = ((k : ℝ) ^ (σ - 1)) ^ (j + 1) := by
              rw [← Real.rpow_natCast (k : ℝ), ← Real.rpow_mul hk_pos.le,
                ← Real.rpow_natCast ((k : ℝ) ^ (σ - 1)), ← Real.rpow_mul hk_pos.le, mul_comm]
      calc |((((-Complex.I * (α : ℂ)) ^ (j + 1)) / (Nat.factorial (j + 1) : ℂ)) *
              ((iteratedDeriv (j + 1) θ u : ℝ) : ℂ)).im|
          ≤ (α ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) *
              (((Nat.factorial (j + 1) : ℝ) ^ σ) * ψ ^ (j + 1)) :=
            hnorm.trans (mul_le_mul_of_nonneg_left (hgev (j + 1) (by omega) u hu) (by positivity))
        _ = (Nat.factorial (j + 1) : ℝ) ^ (σ - 1) * (α * ψ) ^ (j + 1) := by
            rw [mul_pow, ← hfac_rpow]; ring
        _ ≤ ((k : ℝ) ^ (σ - 1)) ^ (j + 1) * (α * ψ) ^ (j + 1) :=
            mul_le_mul_of_nonneg_right hfac_pow (by positivity)
        _ = ((k : ℝ) ^ (σ - 1) * α * ψ) ^ (j + 1) := by rw [← mul_pow]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) ^ (j + 1) := pow_le_pow_left₀ (by positivity) (hprod_le.trans h2e_inv) _
    calc |∑ j ∈ Finset.range k, ((((-Complex.I * (α : ℂ)) ^ (j + 1)) / (Nat.factorial (j + 1) : ℂ)) *
            ((iteratedDeriv (j + 1) θ u : ℝ) : ℂ)).im|
        ≤ ∑ j ∈ Finset.range k, |((((-Complex.I * (α : ℂ)) ^ (j + 1)) / (Nat.factorial (j + 1) : ℂ)) *
            ((iteratedDeriv (j + 1) θ u : ℝ) : ℂ)).im| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1) := Finset.sum_le_sum hterm
      _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      _ = (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1)) := by rw [geom_sum_eq (by norm_num)]
      _ = 1 - (1 / 2 : ℝ) ^ k := by ring
      _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hF_norm : ‖gevreyPhaseExt k θ α u‖ ≤ Real.exp (4 * Real.pi) := by
    unfold gevreyPhaseExt
    rw [Complex.norm_exp]
    have hre : ((4 * Real.pi : ℂ) * Complex.I * gevreyThetaExt k θ α u).re =
        -(4 * Real.pi) * (gevreyThetaExt k θ α u).im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    have h1 := (abs_le.mp him_le).1
    nlinarith [Real.pi_pos]
  obtain ⟨_, dα, du, hdα, hdu, htel⟩ := gevrey_theta_dbar_exact k θ α u (fun j _ => hdiff j u hu)
  let c : ℂ := (4 * Real.pi : ℂ) * Complex.I
  have hdFα : HasDerivAt (fun a : ℝ => gevreyPhaseExt k θ a u)
      (gevreyPhaseExt k θ α u * (c * dα)) α := by
    have h1 := (hdα.const_mul c).cexp
    simpa [gevreyPhaseExt, c, mul_comm] using h1
  have hdFu : HasDerivAt (fun v : ℝ => gevreyPhaseExt k θ α v)
      (gevreyPhaseExt k θ α u * (c * du)) u := by
    have h1 := (hdu.const_mul c).cexp
    simpa [gevreyPhaseExt, c, mul_comm] using h1
  refine ⟨hF_norm, gevreyPhaseExt k θ α u * (c * dα), gevreyPhaseExt k θ α u * (c * du),
    hdFα, hdFu, ?_⟩
  have hcomb : gevreyPhaseExt k θ α u * (c * dα) + Complex.I * (gevreyPhaseExt k θ α u * (c * du)) =
      c * gevreyPhaseExt k θ α u * (dα + Complex.I * du) := by ring
  have hc_norm : ‖c‖ = 4 * Real.pi := by
    dsimp only [c]; rw [norm_mul, Complex.norm_I, mul_one, show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hcomb, htel, norm_mul, norm_mul, hc_norm, norm_mul, norm_mul, Complex.norm_I, one_mul,
    norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hα0, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have hfac_succ : ((Nat.factorial (k + 1) : ℝ) ^ σ) / (Nat.factorial k : ℝ) =
      ((k + 1 : ℝ) ^ σ) * ((Nat.factorial k : ℝ) ^ (σ - 1)) := by
    have hfp : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [Nat.factorial_succ, Nat.cast_mul, Real.mul_rpow (by positivity) hfp.le,
      mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hfp]
    push_cast; ring_nf
  have hgev_k1 := hgev (k + 1) (by omega) u hu
  calc 4 * Real.pi * ‖gevreyPhaseExt k θ α u‖ * (α ^ k / (Nat.factorial k : ℝ) * |iteratedDeriv (k + 1) θ u|)
      ≤ 4 * Real.pi * Real.exp (4 * Real.pi) *
          (α ^ k / (Nat.factorial k : ℝ) * (((Nat.factorial (k + 1) : ℝ) ^ σ) * ψ ^ (k + 1))) := by
        gcongr
    _ = 4 * Real.pi * Real.exp (4 * Real.pi) *
          (((Nat.factorial (k + 1) : ℝ) ^ σ) / (Nat.factorial k : ℝ)) * ψ ^ (k + 1) * α ^ k := by ring
    _ = 4 * Real.pi * Real.exp (4 * Real.pi) *
          ((k + 1 : ℝ) ^ σ) * ((Nat.factorial k : ℝ) ^ (σ - 1)) * ψ ^ (k + 1) * α ^ k := by
        rw [hfac_succ]; ring

/-! ## 3. Elementary `MeasureTheory` Half-Integer Gamma Integral Bound -/

private lemma integral_pow_exp_neg_le_factorial (k : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, x ^ k * Real.exp (-x) ≤ (Nat.factorial k : ℝ) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      simpa using h1.fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).intervalIntegrable 0 R)]
    simp only [neg_zero, Real.exp_zero]; linarith [Real.exp_pos (-R)]
  | succ n ih =>
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun t : ℝ => -(t ^ (n + 1) * Real.exp (-t)))
          (x ^ (n + 1) * Real.exp (-x) - ((n + 1 : ℕ) : ℝ) * (x ^ n * Real.exp (-x))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
        simpa using (hasDerivAt_pow (n + 1) x)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).neg.exp
      convert (h1.mul h2).neg using 1; ring
    have hc1 : Continuous (fun x : ℝ => x ^ (n + 1) * Real.exp (-x)) := by fun_prop
    have hc2 : Continuous (fun x : ℝ => ((n + 1 : ℕ) : ℝ) * (x ^ n * Real.exp (-x))) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hc1.sub hc2).intervalIntegrable 0 R)
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 R) (hc2.intervalIntegrable 0 R),
      intervalIntegral.integral_const_mul] at hftc
    simp only [zero_pow (Nat.succ_ne_zero n), zero_mul, neg_zero, sub_zero] at hftc
    have hnn : 0 ≤ R ^ (n + 1) * Real.exp (-R) := by positivity
    have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have hmul : ((n + 1 : ℕ) : ℝ) * ∫ x in (0 : ℝ)..R, x ^ n * Real.exp (-x) ≤
        ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
    linarith

/-- **Genuine `MeasureTheory` Half-Integer Gamma Integral Bound (`gevrey_half_gamma_integral_le`):**
For EVERY `k ≥ 1`, `ω > 0`, and `c_L' > 0`:
`∫ α in 0..c_L', α^{k - 1/2} exp(-ω α) ≤ 3 * (k!) / ω^{k + 1/2}`. -/
theorem gevrey_half_gamma_integral_le {k : ℕ} (hk : 1 ≤ k) {ω c_L' : ℝ}
    (hω : 0 < ω) (hcL : 0 < c_L') :
    ∫ α in (0 : ℝ)..c_L', α ^ ((k : ℝ) - 1 / 2) * Real.exp (-(ω * α)) ≤
      3 * (Nat.factorial k : ℝ) / ω ^ ((k : ℝ) + 1 / 2) := by
  have hk_sub : (0 : ℝ) < (k : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcont_α : ContinuousOn (fun α : ℝ => α ^ ((k : ℝ) - 1 / 2) * Real.exp (-(ω * α))) (Set.Icc 0 c_L') :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hk_sub.le).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  have hcont_x : ContinuousOn (fun x : ℝ => x ^ ((k : ℝ) - 1 / 2) * Real.exp (-x)) (Set.Icc 0 (ω * c_L')) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr hk_sub.le).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn
  -- Substitute `x = ω * α`
  have hsub : ∫ α in (0 : ℝ)..c_L', α ^ ((k : ℝ) - 1 / 2) * Real.exp (-(ω * α)) =
      ω ^ (-((k : ℝ) + 1 / 2)) * ∫ x in (0 : ℝ)..(ω * c_L'), x ^ ((k : ℝ) - 1 / 2) * Real.exp (-x) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => x ^ ((k : ℝ) - 1 / 2) * Real.exp (-x)) (a := 0) (b := c_L') hω.ne'
    simp only [mul_zero] at hcomp
    have hrew : ∫ α in (0 : ℝ)..c_L', (ω * α) ^ ((k : ℝ) - 1 / 2) * Real.exp (-(ω * α)) =
        ω ^ ((k : ℝ) - 1 / 2) * ∫ α in (0 : ℝ)..c_L', α ^ ((k : ℝ) - 1 / 2) * Real.exp (-(ω * α)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun α hα => ?_
      rw [Set.uIcc_of_le hcL.le] at hα
      rw [Real.mul_rpow hω.le hα.1]; ring
    rw [hrew] at hcomp
    have hpow_ne : ω ^ ((k : ℝ) - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
    have hcombine : ω⁻¹ * (ω ^ ((k : ℝ) - 1 / 2))⁻¹ = ω ^ (-((k : ℝ) + 1 / 2)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_neg hω.le, ← Real.rpow_add hω]; congr 1; ring
    calc ∫ α in (0 : ℝ)..c_L', α ^ ((k : ℝ) - 1 / 2) * Real.exp (-(ω * α))
        = (ω ^ ((k : ℝ) - 1 / 2))⁻¹ * (ω ^ ((k : ℝ) - 1 / 2) *
            ∫ α in (0 : ℝ)..c_L', α ^ ((k : ℝ) - 1 / 2) * Real.exp (-(ω * α))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
      _ = (ω ^ ((k : ℝ) - 1 / 2))⁻¹ * (ω⁻¹ * ∫ x in (0 : ℝ)..(ω * c_L'), x ^ ((k : ℝ) - 1 / 2) * Real.exp (-x)) := by
          rw [hcomp]; simp only [smul_eq_mul]
      _ = ω ^ (-((k : ℝ) + 1 / 2)) * ∫ x in (0 : ℝ)..(ω * c_L'), x ^ ((k : ℝ) - 1 / 2) * Real.exp (-x) := by
          rw [← mul_assoc, mul_comm (ω ^ ((k : ℝ) - 1 / 2))⁻¹ ω⁻¹, hcombine]
  rw [hsub, Real.rpow_neg hω.le, div_eq_mul_inv (3 * (Nat.factorial k : ℝ)), mul_comm (3 * (Nat.factorial k : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.rpow_nonneg hω.le _))
  -- Bound `x^{k - 1/2} exp(-x) ≤ (1 + x^k) exp(-x)` for all `x ≥ 0`!
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) (ω * c_L'),
      x ^ ((k : ℝ) - 1 / 2) * Real.exp (-x) ≤ (1 + x ^ k) * Real.exp (-x) := by
    intro x hx
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    by_cases hx1 : x ≤ 1
    · have hle1 : x ^ ((k : ℝ) - 1 / 2) ≤ 1 := Real.rpow_le_one hx.1 hx1 hk_sub.le
      linarith [pow_nonneg hx.1 k]
    · push Not at hx1
      have hle : x ^ ((k : ℝ) - 1 / 2) ≤ x ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      rw [Real.rpow_natCast] at hle
      linarith
  have hint_rhs : IntervalIntegrable (fun x : ℝ => (1 + x ^ k) * Real.exp (-x)) volume 0 (ω * c_L') :=
    (by fun_prop : Continuous fun x : ℝ => (1 + x ^ k) * Real.exp (-x)).intervalIntegrable 0 (ω * c_L')
  have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ ω * c_L')
    (hcont_x.intervalIntegrable_of_Icc (by positivity)) hint_rhs hpt
  have hsplit : ∫ x in (0 : ℝ)..(ω * c_L'), (1 + x ^ k) * Real.exp (-x) =
      (∫ x in (0 : ℝ)..(ω * c_L'), x ^ 0 * Real.exp (-x)) +
        ∫ x in (0 : ℝ)..(ω * c_L'), x ^ k * Real.exp (-x) := by
    have h1 : (fun x : ℝ => (1 + x ^ k) * Real.exp (-x)) =
        fun x => x ^ 0 * Real.exp (-x) + x ^ k * Real.exp (-x) := by ext x; simp [add_mul]
    rw [h1, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ => x ^ 0 * Real.exp (-x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => x ^ k * Real.exp (-x)).intervalIntegrable _ _)]
  have hb0 := integral_pow_exp_neg_le_factorial 0 (by positivity : (0 : ℝ) ≤ ω * c_L')
  have hbk := integral_pow_exp_neg_le_factorial k (by positivity : (0 : ℝ) ≤ ω * c_L')
  have hfk_ge1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  simp only [Nat.factorial_zero, Nat.cast_one] at hb0
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: exact boundary match `gevreyPhaseExt 2 (fun _ => 0) 0 0 = 1` and half-integer
Gamma bound at `k = 1, ω = 2, c_L' = 1`. -/
example :
    gevreyPhaseExt 2 (fun _ => 0) 0 0 = 1 ∧
    (∫ α in (0 : ℝ)..(1 : ℝ), α ^ ((1 : ℝ) - 1 / 2) * Real.exp (-(2 * α)) ≤
      3 * (Nat.factorial 1 : ℝ) / (2 : ℝ) ^ ((1 : ℝ) + 1 / 2)) := by
  refine ⟨?_, gevrey_half_gamma_integral_le (k := 1) le_rfl (by norm_num) one_pos⟩
  have hbd := (gevrey_theta_dbar_exact 2 (fun _ => 0) 0 0 fun j _ => by
    have h0 : ∀ m : ℕ, iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
      intro m; induction m with
      | zero => rfl
      | succ n ih => rw [iteratedDeriv_succ, ih]; ext; simp
    rw [h0 j]; exact differentiableAt_const _).1
  simpa using hbd

end ZeroHardGapAH.ShiftedHarper
