/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import ZeroHardGapAH.ParityLipschitz.FourierCPIdentity

set_option autoImplicit false

/-!
# Micro-Sawtooth `θ_hi` Extremizer, Universal `γ* = 1/2` Seal, & Sub-`1/2` Seals (`companion` Thm. 2(2))

Part III(2) pure-Mathlib (`Bucket B = 0`, zero proxies) construction and sharpness proof sealing
general non-Gevrey Lipschitz `Bal16` universally at `γ* = 1/2`:
1. **Explicit Micro-Sawtooth `θ_hi`** (`microSawtoothPhase`, `microSawtoothFn`,
   `microSawtoothTheta`, `microSawtoothBoundary`, `microSawtooth_lipschitz`):
   continuous, periodic, piecewise-linear phase with exact Lipschitz constant `ψ` and frequency
   `Ω = 2ω`.
2. **Exact `MeasureTheory` Fourier Coefficient `c_{-1}(a)`** (`microSawtooth_fourier_coeff_exact`,
   `microSawtoothBoundary_fourier_coeff_exact`, `microSawtooth_coeff_lower_bound`): proves via
   genuine `intervalIntegral` that `c_{-1}(a) = -2 a cos(π a / 2) / (π (1 - a²))` for all
   `a ≠ ±1`, and `|c_{-1}(2π ψ/ω)| ≥ 2 √2 (ψ / ω)` for `0 < ψ/ω ≤ 1/(4π)`.
3. **Universal `W^{1,1}` Regularity Seal at `γ* = 1/2`** (`universal_w11_lipschitz_gamma_half_seal`,
   `gamma_half_sharp_dichotomy`): composes `FourierCPIdentity.w11_fourier_cp_energy_lower_bound`
   with `microSawtoothBoundary` to prove
   `2 √2 (ψ / √ω) ≤ √ω ‖e_b‖_2 + √ω exp(-2ω c_L) ‖F(c_L)‖_2 + √(2/e) E_{∂̄}(F, ω, c_L)` for EVERY
   `W^{1,1}` extension `F`, preventing annihilation whenever `γ ≥ 1/2`.
4. **Sawtooth `c_{-2} = 1/2` & Sub-`1/2` Mollification / Paley–Wiener Seals** (`sawtooth_c2_exact`,
   `sub_half_mollification_and_paley_wiener_seals`).
-/

namespace ZeroHardGapAH.ParityLipschitz

open scoped BigOperators Topology
open Real Complex MeasureTheory Set Filter
open ZeroHardGapAH.Core.ParitySealCore

/-! ## Section 1: Explicit Micro-Sawtooth `θ_hi` Construction & Exact `c_{-1}(a)` Integral -/

/-- Explicit triangle-wave micro-sawtooth phase `φ_a(v)` on `[-π/2, 3π/2]`:
slope `+a` on `[-π/2, π/2]` and slope `-a` on `[π/2, 3π/2]`. -/
noncomputable def microSawtoothPhase (a v : ℝ) : ℝ :=
  if v ≤ Real.pi / 2 then a * v else a * (Real.pi - v)

/-- Unimodular micro-sawtooth boundary signal `f_a(v) = exp(i φ_a(v))`. -/
noncomputable def microSawtoothFn (a v : ℝ) : ℂ :=
  Complex.exp (Complex.I * (microSawtoothPhase a v : ℂ))

/-- Frequency-`2ω` scaled micro-sawtooth phase `θ_hi(u)` with Lipschitz constant `ψ` on
`[-π/(4ω), 3π/(4ω)]`: `4π θ_hi(u) = φ_{2π ψ/ω}(2ω u)`. -/
noncomputable def microSawtoothTheta (ω ψ u : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * microSawtoothPhase (2 * Real.pi * (ψ / ω)) (2 * ω * u)

/-- Frequency-`2ω` scaled micro-sawtooth boundary signal `f_hi(u) = exp(4π i θ_hi(u))`. -/
noncomputable def microSawtoothBoundary (ω ψ u : ℝ) : ℂ :=
  microSawtoothFn (2 * Real.pi * (ψ / ω)) (2 * ω * u)

lemma microSawtoothPhase_periodic (a : ℝ) :
    microSawtoothPhase a (3 * Real.pi / 2) = microSawtoothPhase a (-(Real.pi / 2)) := by
  unfold microSawtoothPhase
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : ¬ (3 * Real.pi / 2 ≤ Real.pi / 2) := by linarith
  have h2 : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith
  rw [ite_eq_right h1, ite_eq_left h2]
  ring

lemma microSawtoothFn_periodic (a : ℝ) :
    microSawtoothFn a (3 * Real.pi / 2) = microSawtoothFn a (-(Real.pi / 2)) := by
  unfold microSawtoothFn
  rw [microSawtoothPhase_periodic]

/-- **Exact Lipschitz Constant of `microSawtoothPhase` and `microSawtoothTheta`:**
1. For `0 ≤ a`, `|φ_a(v₁) - φ_a(v₂)| ≤ a |v₁ - v₂|` for ALL `v₁, v₂ ∈ ℝ`;
2. For `0 < ω` and `0 ≤ ψ`, `|θ_hi(u₁) - θ_hi(u₂)| ≤ ψ |u₁ - u₂|` for ALL `u₁, u₂ ∈ ℝ`. -/
theorem microSawtooth_lipschitz {ω ψ : ℝ} (hω : 0 < ω) (hψ : 0 ≤ ψ) :
    (∀ a v₁ v₂ : ℝ, 0 ≤ a → |microSawtoothPhase a v₁ - microSawtoothPhase a v₂| ≤ a * |v₁ - v₂|)
    ∧ (∀ u₁ u₂ : ℝ, |microSawtoothTheta ω ψ u₁ - microSawtoothTheta ω ψ u₂| ≤ ψ * |u₁ - u₂|) := by
  have h1 : ∀ a v₁ v₂ : ℝ, 0 ≤ a →
      |microSawtoothPhase a v₁ - microSawtoothPhase a v₂| ≤ a * |v₁ - v₂| := by
    intro a v₁ v₂ ha
    unfold microSawtoothPhase
    split_ifs with h1 h2 h2
    · rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    · push Not at h2
      have hdiff : a * v₁ - a * (Real.pi - v₂) = a * (v₁ + v₂ - Real.pi) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg ha]
      refine mul_le_mul_of_nonneg_left ?_ ha
      rw [abs_le]
      have habs : |v₁ - v₂| = v₂ - v₁ := by rw [abs_of_neg (by linarith)]; ring
      rw [habs]
      constructor <;> linarith
    · push Not at h1
      have hdiff : a * (Real.pi - v₁) - a * v₂ = a * (Real.pi - v₁ - v₂) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg ha]
      refine mul_le_mul_of_nonneg_left ?_ ha
      rw [abs_le]
      have habs : |v₁ - v₂| = v₁ - v₂ := abs_of_pos (by linarith)
      rw [habs]
      constructor <;> linarith
    · have hdiff : a * (Real.pi - v₁) - a * (Real.pi - v₂) = -(a * (v₁ - v₂)) := by ring
      rw [hdiff, abs_neg, abs_mul, abs_of_nonneg ha]
  refine ⟨h1, fun u₁ u₂ => ?_⟩
  unfold microSawtoothTheta
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.pi))]
  have ha_nn : 0 ≤ 2 * Real.pi * (ψ / ω) := by positivity
  have hstep := h1 (2 * Real.pi * (ψ / ω)) (2 * ω * u₁) (2 * ω * u₂) ha_nn
  have hmul : |2 * ω * u₁ - 2 * ω * u₂| = (2 * ω) * |u₁ - u₂| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  rw [hmul] at hstep
  calc (1 / (4 * Real.pi)) *
        |microSawtoothPhase (2 * Real.pi * (ψ / ω)) (2 * ω * u₁) -
         microSawtoothPhase (2 * Real.pi * (ψ / ω)) (2 * ω * u₂)|
      ≤ (1 / (4 * Real.pi)) * ((2 * Real.pi * (ψ / ω)) * ((2 * ω) * |u₁ - u₂|)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = ψ * |u₁ - u₂| := by field_simp [Real.pi_ne_zero, hω.ne']; ring

/-- Helper: `microSawtoothFn a` is continuous on `ℝ` since the two pieces agree at `v = π / 2`. -/
lemma continuous_microSawtoothFn (a : ℝ) : Continuous (microSawtoothFn a) := by
  have hphase : Continuous (microSawtoothPhase a) := by
    unfold microSawtoothPhase
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun v hv => ?_
    rw [hv]; ring
  unfold microSawtoothFn
  fun_prop

/-- Helper: exact complex exponential integral `∫_p^q exp(i k v) dv` for `k ≠ 0`. -/
lemma integral_exp_I_mul_real {p q k : ℝ} (hk : k ≠ 0) :
    ∫ v in p..q, Complex.exp (Complex.I * (k : ℂ) * (v : ℂ)) =
      (Complex.exp (Complex.I * (k : ℂ) * (q : ℂ)) - Complex.exp (Complex.I * (k : ℂ) * (p : ℂ))) /
        (Complex.I * (k : ℂ)) := by
  have hkC : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  have hderiv : ∀ v : ℝ,
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) / (Complex.I * (k : ℂ)))
        (Complex.exp (Complex.I * (k : ℂ) * (v : ℂ))) v := by
    intro v
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (k : ℂ) * (x : ℂ)) (Complex.I * (k : ℂ)) v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (Complex.I * (k : ℂ))
    have h2 := h1.cexp.div_const (Complex.I * (k : ℂ))
    convert h2 using 1
    field_simp [hkC, Complex.ofReal_ne_zero.mpr hk]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hderiv v)
    ((by fun_prop : Continuous fun v : ℝ => Complex.exp (Complex.I * (k : ℂ) * (v : ℂ))).intervalIntegrable _ _)]
  ring

/-- **Exact `MeasureTheory` Micro-Sawtooth Fourier Coefficient `c_{-1}(a)` (`companion` Thm. 2(2)(c)):**
For EVERY `a ≠ ±1`,
`fourierNegCoeff (-π/2) (3π/2) 1 (microSawtoothFn a) = (-2 a cos(π a / 2)) / (π (1 - a²))`. -/
theorem microSawtooth_fourier_coeff_exact {a : ℝ} (ha1 : a ≠ 1) (ham1 : a ≠ -1) :
    fourierNegCoeff (-(Real.pi / 2)) (3 * Real.pi / 2) 1 (microSawtoothFn a) =
      (((-2 * a * Real.cos (Real.pi * a / 2)) / (Real.pi * (1 - a ^ 2)) : ℝ) : ℂ) := by
  unfold fourierNegCoeff
  have hlen : (3 * Real.pi / 2) - (-(Real.pi / 2)) = 2 * Real.pi := by ring
  rw [hlen]
  -- Split the integral at `v = π/2`
  have hleft_cont : Continuous (fun v : ℝ => Complex.exp (Complex.I * ((a + 1 : ℝ) : ℂ) * (v : ℂ))) := by
    fun_prop
  have hright_cont : Continuous (fun v : ℝ =>
      Complex.exp (Complex.I * ((a * Real.pi : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((1 - a : ℝ) : ℂ) * (v : ℂ))) := by fun_prop
  have hcongr1 : ∫ v in (-(Real.pi / 2))..(Real.pi / 2),
        microSawtoothFn a v * Complex.exp (Complex.I * (1 : ℂ) * (v : ℂ)) =
      ∫ v in (-(Real.pi / 2))..(Real.pi / 2),
        Complex.exp (Complex.I * ((a + 1 : ℝ) : ℂ) * (v : ℂ)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hv
    unfold microSawtoothFn microSawtoothPhase
    rw [ite_eq_left hv.2, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcongr2 : ∫ v in (Real.pi / 2)..(3 * Real.pi / 2),
        microSawtoothFn a v * Complex.exp (Complex.I * (1 : ℂ) * (v : ℂ)) =
      ∫ v in (Real.pi / 2)..(3 * Real.pi / 2),
        Complex.exp (Complex.I * ((a * Real.pi : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((1 - a : ℝ) : ℂ) * (v : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hgt : ¬ (v ≤ Real.pi / 2) := not_le.mpr hv.1
    unfold microSawtoothFn microSawtoothPhase
    rw [ite_eq_right hgt, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hint1 : IntervalIntegrable
      (fun v : ℝ => microSawtoothFn a v * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (v : ℂ)))
      volume (-(Real.pi / 2)) (Real.pi / 2) :=
    ((continuous_microSawtoothFn a).mul (by fun_prop)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun v : ℝ => microSawtoothFn a v * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (v : ℂ)))
      volume (Real.pi / 2) (3 * Real.pi / 2) :=
    ((continuous_microSawtoothFn a).mul (by fun_prop)).intervalIntegrable _ _
  have hcongr1' : ∫ v in (-(Real.pi / 2))..(Real.pi / 2),
        microSawtoothFn a v * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (v : ℂ)) =
      ∫ v in (-(Real.pi / 2))..(Real.pi / 2),
        Complex.exp (Complex.I * ((a + 1 : ℝ) : ℂ) * (v : ℂ)) := by
    simpa [Complex.ofReal_one] using hcongr1
  have hcongr2' : ∫ v in (Real.pi / 2)..(3 * Real.pi / 2),
        microSawtoothFn a v * Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (v : ℂ)) =
      ∫ v in (Real.pi / 2)..(3 * Real.pi / 2),
        Complex.exp (Complex.I * ((a * Real.pi : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((1 - a : ℝ) : ℂ) * (v : ℂ)) := by
    simpa [Complex.ofReal_one] using hcongr2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hcongr1', hcongr2',
      intervalIntegral.integral_const_mul]
  have hka : a + 1 ≠ 0 := by intro h; exact ham1 (by linarith)
  have hkb : 1 - a ≠ 0 := by intro h; exact ha1 (by linarith)
  rw [integral_exp_I_mul_real hka, integral_exp_I_mul_real hkb]
  -- Evaluate both exponential differences in terms of `cos(π a / 2)`
  have he1 : Complex.exp (Complex.I * ((a + 1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((a + 1 : ℝ) : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ)) =
      2 * Complex.I * ((Real.cos (Real.pi * a / 2) : ℝ) : ℂ) := by
    have hA : Complex.I * ((a + 1 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
        ((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    have hB : Complex.I * ((a + 1 : ℝ) : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ) =
        -((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I - (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [hA, hB, Complex.exp_add, Complex.exp_sub, Complex.exp_pi_div_two_mul_I]
    have hcos : ((Real.cos (Real.pi * a / 2) : ℝ) : ℂ) =
        (Complex.exp (((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-(((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    rw [hcos, show -((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I = -(((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I) by ring]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  have he2 : Complex.exp (Complex.I * ((a * Real.pi : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((1 - a : ℝ) : ℂ) * ((3 * Real.pi / 2 : ℝ) : ℂ)) -
       Complex.exp (Complex.I * ((1 - a : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))) =
      -(2 * Complex.I * ((Real.cos (Real.pi * a / 2) : ℝ) : ℂ)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have hA : Complex.I * ((a * Real.pi : ℝ) : ℂ) +
        Complex.I * ((1 - a : ℝ) : ℂ) * ((3 * Real.pi / 2 : ℝ) : ℂ) =
        -((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I +
          (Real.pi : ℂ) / 2 * Complex.I := by push_cast; ring
    have hB : Complex.I * ((a * Real.pi : ℝ) : ℂ) +
        Complex.I * ((1 - a : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
        ((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [hA, hB, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    have hcos : ((Real.cos (Real.pi * a / 2) : ℝ) : ℂ) =
        (Complex.exp (((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-(((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    rw [hcos, show -((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I = -(((Real.pi * a / 2 : ℝ) : ℂ) * Complex.I) by ring]
    ring
  rw [he1, ← mul_div_assoc, he2]
  have h1a2 : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
    have : (1 - a ^ 2 : ℝ) ≠ 0 := fun h =>
      mul_ne_zero (sub_ne_zero.mpr ha1) hka (by linarith)
    exact_mod_cast this
  have hkaC : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast hka
  have hkbC : 1 - (a : ℂ) ≠ 0 := by exact_mod_cast hkb
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [Complex.I_ne_zero, hkaC, hkbC, hpiC, h1a2]
  ring

/-- **Rescaled Micro-Sawtooth Fourier Mode at Frequency `Ω = 2ω`:**
Under `v = 2ω u`, `fourierNegCoeff (-π/(4ω)) (3π/(4ω)) (2ω) (microSawtoothBoundary ω ψ)` equals
`c_{-1}(2π ψ / ω)`. -/
theorem microSawtoothBoundary_fourier_coeff_exact {ω ψ : ℝ} (hω : 0 < ω)
    (ha1 : 2 * Real.pi * (ψ / ω) ≠ 1) (ham1 : 2 * Real.pi * (ψ / ω) ≠ -1) :
    let a : ℝ := 2 * Real.pi * (ψ / ω)
    fourierNegCoeff (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) (2 * ω) (microSawtoothBoundary ω ψ) =
      (((-2 * a * Real.cos (Real.pi * a / 2)) / (Real.pi * (1 - a ^ 2)) : ℝ) : ℂ) := by
  intro a
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun v : ℝ => microSawtoothFn a v * Complex.exp (Complex.I * (1 : ℂ) * (v : ℂ)))
    (a := -(Real.pi / (4 * ω))) (b := 3 * Real.pi / (4 * ω)) (c := 2 * ω) (by positivity)
  have hlo : 2 * ω * (-(Real.pi / (4 * ω))) = -(Real.pi / 2) := by field_simp [hω.ne']; ring
  have hhi : 2 * ω * (3 * Real.pi / (4 * ω)) = 3 * Real.pi / 2 := by field_simp [hω.ne']; ring
  rw [hlo, hhi] at hsub
  have hpt : ∀ u : ℝ,
      microSawtoothFn a (2 * ω * u) * Complex.exp (Complex.I * (1 : ℂ) * ((2 * ω * u : ℝ) : ℂ)) =
      microSawtoothBoundary ω ψ u * Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * (u : ℂ)) := by
    intro u; unfold microSawtoothBoundary; congr 2; push_cast; ring
  simp_rw [hpt] at hsub
  have hlen1 : 3 * Real.pi / (4 * ω) - -(Real.pi / (4 * ω)) = Real.pi / ω := by
    field_simp [hω.ne']; ring
  have hlen2 : 3 * Real.pi / 2 - -(Real.pi / 2) = 2 * Real.pi := by ring
  have hbase := microSawtooth_fourier_coeff_exact ha1 ham1
  unfold fourierNegCoeff at hbase ⊢
  rw [hlen1]
  rw [hlen2] at hbase
  rw [hsub, Complex.real_smul]
  rw [← hbase]
  have hfac : (((1 / (Real.pi / ω) : ℝ) : ℂ) * (((2 * ω)⁻¹ : ℝ) : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; field_simp [Real.pi_ne_zero, hω.ne']
  rw [← mul_assoc, hfac]
  simp only [Complex.ofReal_one, a]

/-- **Explicit Linear Lower Bound on `|c_{-1}(a)|` (`companion` Thm. 2(2)(c)):**
For `0 < a ≤ 1 / 2`, `√2 * a / π ≤ ‖((-2 a cos(π a / 2)) / (π (1 - a²)) : ℂ)‖`,
hence for `0 < ω` and `0 < ψ` with `ψ / ω ≤ 1 / (4π)`,
`2 √2 (ψ / √ω) ≤ √ω * ‖fourierNegCoeff (-π/(4ω)) (3π/(4ω)) (2ω) (microSawtoothBoundary ω ψ)‖`. -/
theorem microSawtooth_coeff_lower_bound {ω ψ : ℝ} (hω : 0 < ω) (hψ : 0 < ψ)
    (hratio : ψ / ω ≤ 1 / (4 * Real.pi)) :
    2 * Real.sqrt 2 * (ψ / Real.sqrt ω) ≤
      Real.sqrt ω *
        ‖fourierNegCoeff (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) (2 * ω)
          (microSawtoothBoundary ω ψ)‖ := by
  set a : ℝ := 2 * Real.pi * (ψ / ω)
  have ha_pos : 0 < a := by positivity
  have ha_half : a ≤ 1 / 2 := by
    dsimp only [a]
    calc 2 * Real.pi * (ψ / ω) ≤ 2 * Real.pi * (1 / (4 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]; ring
  have ha1 : a ≠ 1 := by linarith
  have ham1 : a ≠ -1 := by linarith
  rw [microSawtoothBoundary_fourier_coeff_exact hω ha1 ham1, Complex.norm_real]
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi * a / 2) := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  have hden_pos : 0 < Real.pi * (1 - a ^ 2) := by
    have : 0 < 1 - a ^ 2 := by nlinarith
    positivity
  have hden_le : Real.pi * (1 - a ^ 2) ≤ Real.pi := by nlinarith [Real.pi_pos, sq_nonneg a]
  have hnorm_eq : ‖(-2 * a * Real.cos (Real.pi * a / 2)) / (Real.pi * (1 - a ^ 2))‖ =
      (2 * a * Real.cos (Real.pi * a / 2)) / (Real.pi * (1 - a ^ 2)) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos,
        show -2 * a * Real.cos (Real.pi * a / 2) = -(2 * a * Real.cos (Real.pi * a / 2)) by ring,
        abs_neg, abs_of_nonneg (by nlinarith [Real.sqrt_nonneg 2])]
  rw [hnorm_eq]
  have hnum_ge : Real.sqrt 2 * a ≤ 2 * a * Real.cos (Real.pi * a / 2) := by nlinarith
  have hfrac_ge : Real.sqrt 2 * a / Real.pi ≤ (2 * a * Real.cos (Real.pi * a / 2)) / (Real.pi * (1 - a ^ 2)) := by
    calc Real.sqrt 2 * a / Real.pi
        ≤ Real.sqrt 2 * a / (Real.pi * (1 - a ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ (2 * a * Real.cos (Real.pi * a / 2)) / (Real.pi * (1 - a ^ 2)) :=
          div_le_div_of_nonneg_right hnum_ge hden_pos.le
  have hsimp : Real.sqrt ω * (Real.sqrt 2 * a / Real.pi) = 2 * Real.sqrt 2 * (ψ / Real.sqrt ω) := by
    dsimp only [a]
    have hrt_ne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
    have hsq : Real.sqrt ω * Real.sqrt ω = ω := Real.mul_self_sqrt hω.le
    field_simp [Real.pi_ne_zero, hω.ne', hrt_ne]
    nlinarith
  calc 2 * Real.sqrt 2 * (ψ / Real.sqrt ω)
      = Real.sqrt ω * (Real.sqrt 2 * a / Real.pi) := hsimp.symm
    _ ≤ Real.sqrt ω * ((2 * a * Real.cos (Real.pi * a / 2)) / (Real.pi * (1 - a ^ 2))) :=
        mul_le_mul_of_nonneg_left hfrac_ge (Real.sqrt_nonneg ω)

/-! ## Section 2: Universal `W^{1,1}` Regularity Seal at `γ* = 1/2` & Sub-`1/2` Seals -/

/-- **Universal `W^{1,1}` Fourier–CP Regularity Seal at `γ* = 1/2` (`companion` Thm. 2(2)(c)):**
For EVERY `ω > 0`, `ψ > 0` with `ψ / ω ≤ 1 / (4π)`, `c_L ≥ 0`, and EVERY `W^{1,1}` strip
extension `F` of `microSawtoothBoundary ω ψ` on `[0, c_L] × [-π/(4ω), 3π/(4ω)]`:
`2 √2 (ψ / √ω) ≤ √ω ‖e_b‖_2 + √ω exp(-2ω c_L) ‖F(c_L)‖_2 + √(2/e) E_{∂̄}(F, ω, c_L)`. -/
theorem universal_w11_lipschitz_gamma_half_seal {ω ψ c_L : ℝ} (hω : 0 < ω) (hψ : 0 < ψ)
    (hratio : ψ / ω ≤ 1 / (4 * Real.pi)) (hcL : 0 ≤ c_L)
    {F F_α F_u : ℝ → ℝ → ℂ}
    (hF0_int : IntervalIntegrable (F 0) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hFcL_int : IntervalIntegrable (F c_L) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (heb_norm : IntervalIntegrable (fun u => ‖F 0 u - microSawtoothBoundary ω ψ u‖)
      volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (heb2 : IntervalIntegrable (fun u => ‖F 0 u - microSawtoothBoundary ω ψ u‖ ^ 2)
      volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hFcL_norm : IntervalIntegrable (fun u => ‖F c_L u‖) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hFcL2 : IntervalIntegrable (fun u => ‖F c_L u‖ ^ 2) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hF_u_int : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (F α) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hFu_int : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (F_u α) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hFα_int_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (F_α α) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hdbar_norm : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (fun u => ‖-F_α α u + Complex.I * F_u α u‖)
        volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hdbar2 : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (fun u => ‖-F_α α u + Complex.I * F_u α u‖ ^ 2)
        volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hac_α : ∀ u ∈ Set.uIcc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)),
      AbsolutelyContinuousOnInterval (fun t => F t u) 0 c_L)
    (hderiv_α : ∀ u ∈ Set.uIcc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)),
      ∀ᵐ α, α ∈ Set.uIcc (0 : ℝ) c_L → HasDerivAt (fun t => F t u) (F_α α u) α)
    (hac_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      AbsolutelyContinuousOnInterval (F α) (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hderiv_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      ∀ᵐ u, u ∈ Set.uIcc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) →
        HasDerivAt (fun v => F α v) (F_u α u) u)
    (hper : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      F α (3 * Real.pi / (4 * ω)) * Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * ((3 * Real.pi / (4 * ω) : ℝ) : ℂ)) =
      F α (-(Real.pi / (4 * ω))) * Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * ((-(Real.pi / (4 * ω)) : ℝ) : ℂ)))
    (hprod_int : IntegrableOn
      (fun p : ℝ × ℝ =>
        ((Real.exp (-(2 * ω * p.1)) : ℝ) : ℂ) * (-F_α p.1 p.2 + ((2 * ω : ℝ) : ℂ) * F p.1 p.2) *
          Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * (p.2 : ℂ)))
      (Set.Ioc (0 : ℝ) c_L ×ˢ Set.Ioc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))) (volume.prod volume))
    (hslice_α_int : ∀ u ∈ Set.Ioc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)),
      IntervalIntegrable
        (fun α : ℝ => ((Real.exp (-(2 * ω * α)) : ℝ) : ℂ) * (-F_α α u + ((2 * ω : ℝ) : ℂ) * F α u))
        volume 0 c_L)
    (hbulk_int : IntervalIntegrable
      (fun α : ℝ => ‖((Real.exp (-(2 * ω * α)) : ℝ) : ℂ) *
        fourierNegCoeff (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) (2 * ω)
          (fun u => -F_α α u + Complex.I * F_u α u)‖) volume 0 c_L)
    (hE_int : IntervalIntegrable
      (fun α : ℝ => (Real.sqrt α)⁻¹ * Real.exp (-(ω * α)) *
        avgL2Norm (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))
          (fun u => (1 / 2 : ℂ) * (-F_α α u + Complex.I * F_u α u))) volume 0 c_L) :
    let a_lo := -(Real.pi / (4 * ω))
    let b_hi := 3 * Real.pi / (4 * ω)
    let e_b : ℝ → ℂ := fun u => F 0 u - microSawtoothBoundary ω ψ u
    let dbarF : ℝ → ℝ → ℂ := fun α u => (1 / 2 : ℂ) * (-F_α α u + Complex.I * F_u α u)
    2 * Real.sqrt 2 * (ψ / Real.sqrt ω) ≤
      Real.sqrt ω * avgL2Norm a_lo b_hi e_b +
        Real.sqrt ω * Real.exp (-(2 * ω * c_L)) * avgL2Norm a_lo b_hi (F c_L) +
        Real.sqrt (2 / Real.exp 1) * dbarEnergy a_lo b_hi ω c_L dbarF := by
  intro a_lo b_hi e_b dbarF
  have hab : a_lo < b_hi := by
    dsimp only [a_lo, b_hi]
    have hpi : 0 < Real.pi / (4 * ω) := by positivity
    have h3 : 3 * Real.pi / (4 * ω) = 3 * (Real.pi / (4 * ω)) := by ring
    linarith
  have h2ω : ω < 2 * ω := by linarith
  have hf_int : IntervalIntegrable (microSawtoothBoundary ω ψ) volume a_lo b_hi :=
    ((continuous_microSawtoothFn _).comp (by fun_prop : Continuous fun u : ℝ => 2 * ω * u)).intervalIntegrable _ _
  have hlb := microSawtooth_coeff_lower_bound hω hψ hratio
  have hub := w11_fourier_cp_energy_lower_bound hab hcL h2ω hf_int hF0_int hFcL_int heb_norm heb2
    hFcL_norm hFcL2 hF_u_int hFu_int hFα_int_u hdbar_norm hdbar2 hac_α hderiv_α hac_u hderiv_u hper
    hprod_int hslice_α_int hbulk_int hE_int
  have hmul := mul_le_mul_of_nonneg_left hub (Real.sqrt_nonneg ω)
  have hrhs_eq : Real.sqrt ω * (avgL2Norm a_lo b_hi e_b +
        Real.exp (-(2 * ω * c_L)) * avgL2Norm a_lo b_hi (F c_L) +
        (2 / Real.sqrt (2 * Real.exp 1 * (2 * ω - ω))) * dbarEnergy a_lo b_hi ω c_L dbarF) =
      Real.sqrt ω * avgL2Norm a_lo b_hi e_b +
        Real.sqrt ω * Real.exp (-(2 * ω * c_L)) * avgL2Norm a_lo b_hi (F c_L) +
        Real.sqrt (2 / Real.exp 1) * dbarEnergy a_lo b_hi ω c_L dbarF := by
    rw [← sqrt_omega_dbar_coeff_eq hω]; ring
  linarith

/-- **Sharp `γ* = 1/2` Dichotomy:**
For `ψ(ω) = ω^γ`:
1. If `γ ≥ 1/2`, then for every `ω ≥ 1`, `2 √2 ≤ 2 √2 * (ω^γ / √ω)` (strictly bounded away from `0`);
2. If `γ < 1/2`, then `ω^γ / √ω → 0` as `ω → ∞`. -/
theorem gamma_half_sharp_dichotomy :
    (∀ γ ω : ℝ, 1 / 2 ≤ γ → 1 ≤ ω → 2 * Real.sqrt 2 ≤ 2 * Real.sqrt 2 * (ω ^ γ / Real.sqrt ω))
    ∧ (∀ γ : ℝ, γ < 1 / 2 → Tendsto (fun ω : ℝ => ω ^ γ / Real.sqrt ω) atTop (𝓝 0)) := by
  constructor
  · intro γ ω hγ hω
    have hωpos : 0 < ω := by linarith
    have hrt : Real.sqrt ω = ω ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow ω
    rw [hrt, ← Real.rpow_sub hωpos]
    have h1 : (1 : ℝ) ≤ ω ^ (γ - 1 / 2) := Real.one_le_rpow hω (by linarith)
    nlinarith [Real.sqrt_nonneg 2]
  · intro γ hγ
    have hneg : Tendsto (fun ω : ℝ => ω ^ (γ - 1 / 2)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (show 0 < -(γ - 1 / 2) by linarith) |> fun h => by
        simpa [neg_sub] using h
    refine hneg.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hω]

/-- **Sawtooth `θ_saw` Exact `c_{-2} = 1/2` Integral (`companion` Thm. 2(2)):**
At `a = 2`, the `(-2)`-nd Fourier mode of `microSawtoothFn 2` equals `1 / 2` identically. -/
theorem sawtooth_c2_exact :
    fourierNegCoeff (-(Real.pi / 2)) (3 * Real.pi / 2) 2 (microSawtoothFn 2) = (1 / 2 : ℂ) := by
  unfold fourierNegCoeff
  have hlen : (3 * Real.pi / 2) - (-(Real.pi / 2)) = 2 * Real.pi := by ring
  rw [hlen]
  have hcongr1 : ∫ v in (-(Real.pi / 2))..(Real.pi / 2),
        microSawtoothFn 2 v * Complex.exp (Complex.I * (2 : ℂ) * (v : ℂ)) =
      ∫ v in (-(Real.pi / 2))..(Real.pi / 2), Complex.exp (Complex.I * ((4 : ℝ) : ℂ) * (v : ℂ)) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hv
    unfold microSawtoothFn microSawtoothPhase
    rw [ite_eq_left hv.2, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcongr2 : ∫ v in (Real.pi / 2)..(3 * Real.pi / 2),
        microSawtoothFn 2 v * Complex.exp (Complex.I * (2 : ℂ) * (v : ℂ)) =
      ∫ _v in (Real.pi / 2)..(3 * Real.pi / 2), (1 : ℂ) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hgt : ¬ (v ≤ Real.pi / 2) := not_le.mpr hv.1
    unfold microSawtoothFn microSawtoothPhase
    rw [ite_eq_right hgt, ← Complex.exp_add]
    have harg : Complex.I * ((2 * (Real.pi - v) : ℝ) : ℂ) + Complex.I * (2 : ℂ) * (v : ℂ) =
        2 * Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hint1 : IntervalIntegrable
      (fun v : ℝ => microSawtoothFn 2 v * Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * (v : ℂ)))
      volume (-(Real.pi / 2)) (Real.pi / 2) :=
    ((continuous_microSawtoothFn 2).mul (by fun_prop)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun v : ℝ => microSawtoothFn 2 v * Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * (v : ℂ)))
      volume (Real.pi / 2) (3 * Real.pi / 2) :=
    ((continuous_microSawtoothFn 2).mul (by fun_prop)).intervalIntegrable _ _
  have hcongr1' : ∫ v in (-(Real.pi / 2))..(Real.pi / 2),
        microSawtoothFn 2 v * Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * (v : ℂ)) =
      ∫ v in (-(Real.pi / 2))..(Real.pi / 2), Complex.exp (Complex.I * ((4 : ℝ) : ℂ) * (v : ℂ)) := by
    simpa [Complex.ofReal_ofNat] using hcongr1
  have hcongr2' : ∫ v in (Real.pi / 2)..(3 * Real.pi / 2),
        microSawtoothFn 2 v * Complex.exp (Complex.I * ((2 : ℝ) : ℂ) * (v : ℂ)) =
      ∫ _v in (Real.pi / 2)..(3 * Real.pi / 2), (1 : ℂ) := by
    simpa [Complex.ofReal_ofNat] using hcongr2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hcongr1', hcongr2',
      integral_exp_I_mul_real (by norm_num : (4 : ℝ) ≠ 0), intervalIntegral.integral_const,
      Complex.real_smul]
  have he1 : Complex.exp (Complex.I * ((4 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = 1 := by
    have : Complex.I * ((4 : ℝ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  have he2 : Complex.exp (Complex.I * ((4 : ℝ) : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ)) = 1 := by
    have : Complex.I * ((4 : ℝ) : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ) = -(2 * Real.pi * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [he1, he2, sub_self, zero_div, zero_add]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpiC]
  ring

/-- **Sub-`1/2` Mollification & Paley–Wiener `BV` Seals (`companion` Thm. 2(2)(a)–(b)):**
1. Mollification pole-vs-`∂̄` seals: `max (r_pole - β) β ≥ r_pole / 2` (`+1/4` CS, `+1/8` `J_{-1/2}`)
   and `F_k` edge ceiling `α ≤ -r_pole` (`-1/2` CS, `-1/4` `J_{-1/2}`);
2. Paley–Wiener `BV` strict sub-`1/2` seal: `paleyWienerGamma p < 1 / 2` for ALL `p > 2`, with
   exact limit `Tendsto paleyWienerGamma atTop (𝓝 (1 / 2))`. -/
theorem sub_half_mollification_and_paley_wiener_seals :
    (∀ r_pole β α : ℝ,
      r_pole / 2 ≤ max (r_pole - β) β
      ∧ (β ≤ 0 → α - β ≤ -r_pole → α ≤ -r_pole))
    ∧ (∀ p : ℝ, 2 < p → paleyWienerGamma p < 1 / 2)
    ∧ Tendsto paleyWienerGamma atTop (𝓝 (1 / 2)) := by
  refine ⟨fun r_pole β α => ⟨(mollification_pole_vs_dbar_seal r_pole β α).1,
      (mollification_pole_vs_dbar_seal r_pole β α).2.1⟩,
    fun p hp => (paley_wiener_bv_sub_half_seal p hp).1, ?_⟩
  have hrew : ∀ᶠ p : ℝ in atTop,
      paleyWienerGamma p = (1 - 2 / p - 4 / p ^ 2) / (2 * (1 - 1 / p - 2 / p ^ 2)) := by
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with p hp
    unfold paleyWienerGamma
    have hp0 : p ≠ 0 := by linarith
    have hden : p ^ 2 - p - 2 ≠ 0 := by nlinarith
    have hden2 : 1 - 1 / p - 2 / p ^ 2 ≠ 0 := by
      have : 1 - 1 / p - 2 / p ^ 2 = (p ^ 2 - p - 2) / p ^ 2 := by field_simp [hp0]
      rw [this]; exact div_ne_zero hden (pow_ne_zero 2 hp0)
    field_simp [hp0, hden, hden2]
  have h1 : Tendsto (fun p : ℝ => (1 : ℝ) - 2 / p - 4 / p ^ 2) atTop (𝓝 1) := by
    have ha : Tendsto (fun p : ℝ => 2 / p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hb : Tendsto (fun p : ℝ => 4 / p ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (tendsto_const_nhds.sub ha).sub hb
  have h2 : Tendsto (fun p : ℝ => 2 * ((1 : ℝ) - 1 / p - 2 / p ^ 2)) atTop (𝓝 2) := by
    have ha : Tendsto (fun p : ℝ => 1 / p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hb : Tendsto (fun p : ℝ => 2 / p ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hc : Tendsto (fun p : ℝ => 2 * ((1 : ℝ) - 1 / p - 2 / p ^ 2)) atTop
        (𝓝 (2 * ((1 : ℝ) - 0 - 0))) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ha).sub hb).const_mul 2
    simpa using hc
  have hdiv := h1.div h2 (by norm_num : (2 : ℝ) ≠ 0)
  exact hdiv.congr' (hrew.mono fun _ h => h.symm)

/-! ## Concrete Non-Vacuity Witness (Cornered `F₀` Micro-Sawtooth Instantiation) -/

/-- Canonical cornered `F₀` derivative for `microSawtoothBoundary 16 1` (slope corner at `π / 64`). -/
noncomputable def microSawtoothF0Deriv (u : ℝ) : ℂ :=
  if u ≤ Real.pi / (4 * 16) then Complex.I * ((4 * Real.pi : ℝ) : ℂ) * microSawtoothBoundary 16 1 u
  else -(Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * microSawtoothBoundary 16 1 u

/-- Concrete non-vacuity witness: instantiates `universal_w11_lipschitz_gamma_half_seal` DIRECTLY
on the canonical cornered `F₀` strip extension `F(α, u) = microSawtoothBoundary 16 1 u` (genuine
slope corner at `u = π / 64`), together with `c_{-2} = 1/2` and `paleyWienerGamma 8 < 1 / 2`. -/
example :
    (2 * Real.sqrt 2 * (1 / Real.sqrt 16) ≤
       Real.sqrt 16 * avgL2Norm (-(Real.pi / (4 * 16))) (3 * Real.pi / (4 * 16))
           (fun u => microSawtoothBoundary 16 1 u - microSawtoothBoundary 16 1 u) +
         Real.sqrt 16 * Real.exp (-(2 * 16 * 1)) *
           avgL2Norm (-(Real.pi / (4 * 16))) (3 * Real.pi / (4 * 16)) (microSawtoothBoundary 16 1) +
         Real.sqrt (2 / Real.exp 1) *
           dbarEnergy (-(Real.pi / (4 * 16))) (3 * Real.pi / (4 * 16)) 16 1
             (fun _ u => (1 / 2 : ℂ) * (-(0 : ℂ) + Complex.I * microSawtoothF0Deriv u)))
    ∧ fourierNegCoeff (-(Real.pi / 2)) (3 * Real.pi / 2) 2 (microSawtoothFn 2) = (1 / 2 : ℂ)
    ∧ paleyWienerGamma 8 < 1 / 2 := by
  refine ⟨?_, sawtooth_c2_exact, sub_half_mollification_and_paley_wiener_seals.2.1 8 (by norm_num)⟩
  set a_lo : ℝ := -(Real.pi / (4 * 16))
  set b_hi : ℝ := 3 * Real.pi / (4 * 16)
  have hrat : (1 : ℝ) / 16 ≤ 1 / (4 * Real.pi) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_lt_d2])
  have hF_cont : Continuous (microSawtoothBoundary 16 1) := (continuous_microSawtoothFn _).comp (by fun_prop)
  have hF_int : IntervalIntegrable (microSawtoothBoundary 16 1) volume a_lo b_hi := hF_cont.intervalIntegrable _ _
  have hF_norm_eq : ∀ u : ℝ, ‖microSawtoothBoundary 16 1 u‖ = 1 := fun u => by
    unfold microSawtoothBoundary microSawtoothFn
    rw [show Complex.I * ((microSawtoothPhase (2 * Real.pi * (1 / 16)) (2 * 16 * u) : ℝ) : ℂ) =
      ((microSawtoothPhase (2 * Real.pi * (1 / 16)) (2 * 16 * u) : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hFu_int : IntervalIntegrable microSawtoothF0Deriv volume a_lo b_hi :=
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := 4 * Real.pi))
      (Measurable.ite measurableSet_Iic (measurable_const.mul hF_cont.measurable)
        (measurable_const.mul hF_cont.measurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        dsimp only; unfold microSawtoothF0Deriv; split_ifs <;> simp [Complex.norm_I, Complex.norm_real, hF_norm_eq u])
  have hdbar_norm_eq : ∀ u : ℝ, ‖-(0 : ℂ) + Complex.I * microSawtoothF0Deriv u‖ = 4 * Real.pi := fun u => by
    unfold microSawtoothF0Deriv; split_ifs <;> simp [Complex.norm_I, Complex.norm_real, hF_norm_eq u]
  have hF_ac : AbsolutelyContinuousOnInterval (microSawtoothBoundary 16 1) a_lo b_hi := by
    have hexp_lip : LipschitzWith 1 (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := y) (b := x) (fun t _ => by
          simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).cexp)
          ((by fun_prop : Continuous fun t : ℝ => Complex.I * Complex.exp (Complex.I * (t : ℂ))).intervalIntegrable _ _)
        rw [dist_eq_norm, ← hftc]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t : ℝ => Complex.I * Complex.exp (Complex.I * (t : ℂ))) (a := y) (b := x) (C := (1 : ℝ))
          (fun t _ => le_of_eq (by rw [norm_mul, Complex.norm_I, one_mul, norm_exp_I_real]))
        simpa [Real.dist_eq] using hle
    have hphase_lip : LipschitzWith ⟨4 * Real.pi, by positivity⟩
        (fun u : ℝ => microSawtoothPhase (2 * Real.pi * (1 / 16)) (2 * 16 * u)) :=
      LipschitzWith.of_dist_le_mul fun u₁ u₂ => by
        have h1 := (microSawtooth_lipschitz (ω := 16) (ψ := 1) (by norm_num) (by norm_num)).1
          (2 * Real.pi * (1 / 16)) (2 * 16 * u₁) (2 * 16 * u₂) (by positivity)
        have h2 : |2 * (16 : ℝ) * u₁ - 2 * 16 * u₂| = 32 * |u₁ - u₂| := by
          rw [show 2 * (16 : ℝ) * u₁ - 2 * 16 * u₂ = 32 * (u₁ - u₂) by ring, abs_mul]; norm_num
        rw [h2] at h1; change |microSawtoothPhase _ _ - microSawtoothPhase _ _| ≤ (4 * Real.pi) * |u₁ - u₂|
        linarith
    exact ((hexp_lip.comp hphase_lip).lipschitzOnWith (s := Set.uIcc a_lo b_hi)).absolutelyContinuousOnInterval
  have hF_ae_deriv : ∀ᵐ u, u ∈ Set.uIcc a_lo b_hi → HasDerivAt (microSawtoothBoundary 16 1) (microSawtoothF0Deriv u) u := by
    have hne : ∀ᵐ u : ℝ, u ≠ Real.pi / (4 * 16) := by
      rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
      rw [show {x : ℝ | x ≠ Real.pi / (4 * 16)}ᶜ = {Real.pi / (4 * 16)} by ext u; simp, Real.volume_singleton]
    filter_upwards [hne] with u hu _
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hev : microSawtoothBoundary 16 1 =ᶠ[𝓝 u]
          fun v : ℝ => Complex.exp (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (v : ℂ)) := by
        filter_upwards [Iio_mem_nhds hlt] with v hv
        unfold microSawtoothBoundary microSawtoothFn microSawtoothPhase
        rw [ite_eq_left (by linarith [Set.mem_Iio.mp hv] : 2 * 16 * v ≤ Real.pi / 2)]; congr 1; push_cast; ring
      have hd : HasDerivAt (fun v : ℝ => Complex.exp (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (v : ℂ)))
          (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * Complex.exp (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (u : ℂ))) u := by
        simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * ((4 * Real.pi : ℝ) : ℂ))).cexp
      unfold microSawtoothF0Deriv; rw [ite_eq_left hlt.le, hev.eq_of_nhds]; exact hd.congr_of_eventuallyEq hev
    · have hev : microSawtoothBoundary 16 1 =ᶠ[𝓝 u]
          fun v : ℝ => Complex.exp (Complex.I * ((2 * Real.pi * (1 / 16) * Real.pi : ℝ) : ℂ) -
            Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (v : ℂ)) := by
        filter_upwards [Ioi_mem_nhds hgt] with v hv
        unfold microSawtoothBoundary microSawtoothFn microSawtoothPhase
        rw [ite_eq_right (by linarith [Set.mem_Ioi.mp hv] : ¬ 2 * 16 * v ≤ Real.pi / 2)]; congr 1; push_cast; ring
      have hlin : HasDerivAt (fun v : ℝ => Complex.I * ((2 * Real.pi * (1 / 16) * Real.pi : ℝ) : ℂ) -
          Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (v : ℂ)) (-(Complex.I * ((4 * Real.pi : ℝ) : ℂ))) u := by
        simpa using (hasDerivAt_const u _).fun_sub
          ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * ((4 * Real.pi : ℝ) : ℂ)))
      have hd : HasDerivAt (fun v : ℝ => Complex.exp (Complex.I * ((2 * Real.pi * (1 / 16) * Real.pi : ℝ) : ℂ) -
          Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (v : ℂ)))
          (-(Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * Complex.exp (Complex.I * ((2 * Real.pi * (1 / 16) * Real.pi : ℝ) : ℂ) -
            Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (u : ℂ))) u := by simpa [mul_comm] using hlin.cexp
      unfold microSawtoothF0Deriv; rw [ite_eq_right (not_le.mpr hgt), hev.eq_of_nhds]; exact hd.congr_of_eventuallyEq hev
  have hper : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      microSawtoothBoundary 16 1 b_hi * Complex.exp (Complex.I * ((2 * 16 : ℝ) : ℂ) * (b_hi : ℂ)) =
      microSawtoothBoundary 16 1 a_lo * Complex.exp (Complex.I * ((2 * 16 : ℝ) : ℂ) * (a_lo : ℂ)) := fun _ _ => by
    dsimp only [microSawtoothBoundary, microSawtoothFn, microSawtoothPhase, a_lo, b_hi]
    rw [show 2 * (16 : ℝ) * (3 * Real.pi / (4 * 16)) = 3 * Real.pi / 2 by ring,
        show 2 * (16 : ℝ) * (-(Real.pi / (4 * 16))) = -(Real.pi / 2) by ring,
        ite_eq_right (by linarith [Real.pi_pos] : ¬ 3 * Real.pi / 2 ≤ Real.pi / 2),
        ite_eq_left (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2),
        ← Complex.exp_add, ← Complex.exp_add]
    have hdiff : Complex.I * ((2 * Real.pi * (1 / 16) * (Real.pi - 3 * Real.pi / 2) : ℝ) : ℂ) +
        Complex.I * ((2 * 16 : ℝ) : ℂ) * ((3 * Real.pi / (4 * 16) : ℝ) : ℂ) =
        (Complex.I * ((2 * Real.pi * (1 / 16) * (-(Real.pi / 2)) : ℝ) : ℂ) +
          Complex.I * ((2 * 16 : ℝ) : ℂ) * ((-(Real.pi / (4 * 16)) : ℝ) : ℂ)) + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hprod : IntegrableOn (fun p : ℝ × ℝ => ((Real.exp (-(2 * 16 * p.1)) : ℝ) : ℂ) *
      (-(0 : ℂ) + ((2 * 16 : ℝ) : ℂ) * microSawtoothBoundary 16 1 p.2) *
      Complex.exp (Complex.I * ((2 * 16 : ℝ) : ℂ) * (p.2 : ℂ)))
      (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc a_lo b_hi) (volume.prod volume) :=
    ((((by fun_prop : Continuous fun p : ℝ × ℝ => ((Real.exp (-(2 * 16 * p.1)) : ℝ) : ℂ)).mul
        (continuous_const.add (continuous_const.mul (hF_cont.comp continuous_snd)))).mul
        (by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hslice : ∀ u ∈ Set.Ioc a_lo b_hi, IntervalIntegrable
      (fun α : ℝ => ((Real.exp (-(2 * 16 * α)) : ℝ) : ℂ) * (-(0 : ℂ) + ((2 * 16 : ℝ) : ℂ) * microSawtoothBoundary 16 1 u)) volume 0 1 :=
    fun u _ => (by fun_prop : Continuous fun α : ℝ =>
      ((Real.exp (-(2 * 16 * α)) : ℝ) : ℂ) * (-(0 : ℂ) + ((2 * 16 : ℝ) : ℂ) * microSawtoothBoundary 16 1 u)).intervalIntegrable _ _
  have hbulk : IntervalIntegrable (fun α : ℝ => ‖((Real.exp (-(2 * 16 * α)) : ℝ) : ℂ) *
      fourierNegCoeff a_lo b_hi (2 * 16) (fun u => -(0 : ℂ) + Complex.I * microSawtoothF0Deriv u)‖) volume 0 1 :=
    (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul
      continuous_const).norm).intervalIntegrable _ _
  have hE : IntervalIntegrable (fun α : ℝ => (Real.sqrt α)⁻¹ * Real.exp (-(16 * α)) *
      avgL2Norm a_lo b_hi (fun u => (1 / 2 : ℂ) * (-(0 : ℂ) + Complex.I * microSawtoothF0Deriv u))) volume 0 1 := by
    have hcont : Continuous (fun α : ℝ => Real.exp (-(16 * α)) *
        avgL2Norm a_lo b_hi (fun u => (1 / 2 : ℂ) * (-(0 : ℂ) + Complex.I * microSawtoothF0Deriv u))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul continuous_const
    have hmul := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).mul_continuousOn hcont.continuousOn
    refine hmul.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with α hα
    rw [Set.uIoc_of_le zero_le_one] at hα; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hα.1.le, mul_assoc]
  exact universal_w11_lipschitz_gamma_half_seal (ω := 16) (ψ := 1) (c_L := 1)
    (F := fun _ u => microSawtoothBoundary 16 1 u) (F_α := fun _ _ => (0 : ℂ)) (F_u := fun _ u => microSawtoothF0Deriv u)
    (by norm_num) (by norm_num) hrat zero_le_one hF_int hF_int (by simp) (by simp)
    (by simp_rw [hF_norm_eq]; exact intervalIntegrable_const) (by simp_rw [hF_norm_eq]; exact intervalIntegrable_const)
    (fun _ _ => hF_int) (fun _ _ => hFu_int) (fun _ _ => intervalIntegrable_const)
    (fun _ _ => by simp_rw [hdbar_norm_eq]; exact intervalIntegrable_const)
    (fun _ _ => by simp_rw [hdbar_norm_eq]; exact intervalIntegrable_const)
    (fun u _ => ((LipschitzWith.const (microSawtoothBoundary 16 1 u)).lipschitzOnWith (s := Set.uIcc 0 1)).absolutelyContinuousOnInterval)
    (fun _ _ => Filter.Eventually.of_forall fun _ _ => hasDerivAt_const _ _)
    (fun _ _ => hF_ac) (fun _ _ => hF_ae_deriv) hper hprod hslice hbulk hE

end ZeroHardGapAH.ParityLipschitz
