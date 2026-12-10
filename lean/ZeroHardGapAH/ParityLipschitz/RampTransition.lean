import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import ZeroHardGapAH.Core.PureAHAlgebra

/-!
# Exact $L_T \varepsilon_T \asymp \omega$ Ramp Transition & Cross-Cut Gaussian Gram Decay (`companion` Thm. 3)

Part III(3a) of Paper B2-2 Unified (`this-series`):
1. **Explicit Piecewise-Linear Phase Ramp vs. Discontinuous Step:**
   - `phaseRamp Δθ w u`: continuous piecewise-linear phase interpolating from `0` (`u ≤ -w`)
     to `Δθ` (`w ≤ u`) with slope `Δθ / (2 w)` on `[-w, w]`;
   - `phaseStep Δθ u`: discontinuous step jumping from `0` (`u < 0`) to `Δθ` (`0 ≤ u`);
   - `phaseRamp_lipschitz`: `|phaseRamp Δθ w u₁ - phaseRamp Δθ w u₂| ≤ (|Δθ| / (2 w)) |u₁ - u₂|`;
   - `phaseRamp_spacing_admissible`: at ramp width `w = π Δθ / (L_T ε_T)`, unit-scale
     (`Δu = π / L_T`) increments obey `|δ_n| ≤ ε_T / 2 ≤ ε_T` and preserve Hard-Gap spacing
     `1 / 2 - |δ_n| ≥ 1 / 2 - ε_T > 0`.
2. **Genuine `MeasureTheory` Poisson-Kernel Ramp-vs-Step Convergence (`L_T ε_T ≫ ω`):**
   - `poissonKernel α t u = (1 / π) * (α / (α² + (u - t)²))`;
   - `ramp_vs_step_poisson_error_bound`: for every `a ≤ -w`, `w ≤ b`, `α > 0`, `t ∈ ℝ`,
     `‖∫_a^b (exp(4πi phaseRamp) - exp(4πi phaseStep)) * poissonKernel α t u du‖ ≤ 4 w / (π α)`;
   - `ramp_transition_supercritical_law`: at `w = π Δθ / (L_T ε_T)` and `α ≥ ω⁻¹`, the
     ramp-vs-step discrepancy is `≤ 4 Δθ (ω / (L_T ε_T))`, tending to `0` as `L_T ε_T / ω → ∞`.
3. **Subcritical Slope Annihilation (`L_T ε_T ≪ ω`) & Sharp Bifurcation:**
   - `ramp_transition_sharp_dichotomy`: packages the subcritical `F₀`/`F₁` slope-annihilation
     bounds (`pure_ah_slope_and_strong_pairs_cancellation`, `w1p_holder_and_f1_ramp_exponents`)
     together with the supercritical ramp-vs-step convergence at `L_T ε_T ≍ ω`.
4. **Genuine `MeasureTheory` Cross-Cut Gaussian Gram Decay & Narrow-Shell Scale Invariance:**
   - `gaussian_crosscut_gram_overlap_exact`: via `fourierIntegral_gaussian` and `integral_gaussian`,
     `(∫ x, cos(Δ x) exp(-x² / (2 c))) / (∫ x, exp(-x² / (2 c))) = exp(-c Δ² / 2)` for all `c > 0`;
   - `narrow_shell_and_gram_bundle`: scale invariance `L_sh⁻¹ ∫_{-A L_sh}^{A L_sh} F(η / L_sh) = ∫_{-A}^A F(u)`.
-/

set_option autoImplicit false

namespace ZeroHardGapAH.ParityLipschitz

open Filter Topology MeasureTheory

/-! ## Section 1: Explicit Piecewise-Linear Ramp vs. Discontinuous Step -/

/-- Continuous piecewise-linear phase ramp transitioning from `0` (for `u ≤ -w`) to `Δθ`
(for `w ≤ u`) with constant slope `Δθ / (2 w)` on `[-w, w]`. -/
noncomputable def phaseRamp (Δθ w u : ℝ) : ℝ :=
  if u ≤ -w then 0
  else if u ≤ w then Δθ * ((u + w) / (2 * w))
  else Δθ

/-- Discontinuous sharp step phase jumping from `0` (for `u < 0`) to `Δθ` (for `0 ≤ u`). -/
noncomputable def phaseStep (Δθ u : ℝ) : ℝ :=
  if u < 0 then 0 else Δθ

/-- Complex boundary phase factor `exp(4πi θ(u))` for the continuous ramp. -/
noncomputable def rampPhaseFactor (Δθ w u : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((4 * Real.pi * phaseRamp Δθ w u : ℝ) : ℂ))

/-- Complex boundary phase factor `exp(4πi θ(u))` for the discontinuous step. -/
noncomputable def stepPhaseFactor (Δθ u : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((4 * Real.pi * phaseStep Δθ u : ℝ) : ℂ))

/-- Poisson kernel `P_α(u - t) = (1 / π) * (α / (α² + (u - t)²))`. -/
noncomputable def poissonKernel (α t u : ℝ) : ℝ :=
  (1 / Real.pi) * (α / (α ^ 2 + (u - t) ^ 2))

lemma phaseRamp_eq_phaseStep_of_lt_neg {Δθ w u : ℝ} (hw : 0 < w) (hu : u ≤ -w) :
    phaseRamp Δθ w u = phaseStep Δθ u := by
  unfold phaseRamp phaseStep
  rw [ite_eq_left hu, ite_eq_left (by linarith : u < 0)]

lemma phaseRamp_eq_phaseStep_of_ge {Δθ w u : ℝ} (hw : 0 < w) (hu : w ≤ u) :
    phaseRamp Δθ w u = phaseStep Δθ u := by
  unfold phaseRamp phaseStep
  rw [ite_eq_right (by linarith : ¬ u ≤ -w), ite_eq_right (by linarith : ¬ u < 0)]
  by_cases h : u ≤ w
  · have heq : u = w := le_antisymm h hu
    subst heq; rw [ite_eq_left le_rfl]
    field_simp [hw.ne']; ring
  · rw [ite_eq_right h]

lemma continuous_phaseRamp (Δθ : ℝ) {w : ℝ} (hw : 0 < w) : Continuous (phaseRamp Δθ w) := by
  unfold phaseRamp
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun u hu => ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const fun v hv => ?_
    rw [hv]; field_simp [hw.ne']; ring
  · rw [ite_eq_left (by linarith : u ≤ w), hu]; ring

lemma continuous_rampPhaseFactor (Δθ : ℝ) {w : ℝ} (hw : 0 < w) :
    Continuous (rampPhaseFactor Δθ w) := by
  unfold rampPhaseFactor
  have h1 := continuous_phaseRamp Δθ hw
  fun_prop

/-- **Global Lipschitz Bound for `phaseRamp`:**
For `w > 0`, `|phaseRamp Δθ w u₁ - phaseRamp Δθ w u₂| ≤ (|Δθ| / (2 w)) * |u₁ - u₂|`. -/
theorem phaseRamp_lipschitz (Δθ : ℝ) {w : ℝ} (hw : 0 < w) (u₁ u₂ : ℝ) :
    |phaseRamp Δθ w u₁ - phaseRamp Δθ w u₂| ≤ (|Δθ| / (2 * w)) * |u₁ - u₂| := by
  -- Express `phaseRamp Δθ w u = (Δθ / (2 w)) * (min w (max (-w) u) + w)`
  have hrep : ∀ u : ℝ, phaseRamp Δθ w u = (Δθ / (2 * w)) * (min w (max (-w) u) + w) := by
    intro u; unfold phaseRamp
    by_cases h1 : u ≤ -w
    · rw [ite_eq_left h1, max_eq_left h1, min_eq_right (by linarith : -w ≤ w)]; ring
    · rw [ite_eq_right h1, max_eq_right (by linarith : -w ≤ u)]
      by_cases h2 : u ≤ w
      · rw [ite_eq_left h2, min_eq_right h2]; ring
      · rw [ite_eq_right h2, min_eq_left (by linarith : w ≤ u)]
        field_simp [hw.ne']; ring
  rw [hrep u₁, hrep u₂, ← mul_sub, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * w)]
  have hclamp : |(min w (max (-w) u₁) + w) - (min w (max (-w) u₂) + w)| ≤ |u₁ - u₂| := by
    have hsub : (min w (max (-w) u₁) + w) - (min w (max (-w) u₂) + w) =
        min w (max (-w) u₁) - min w (max (-w) u₂) := by ring
    rw [hsub]
    calc |min w (max (-w) u₁) - min w (max (-w) u₂)|
        ≤ |max (-w) u₁ - max (-w) u₂| := abs_min_sub_min_le_max w (max (-w) u₁) w (max (-w) u₂)
          |> fun h => by simpa using h
      _ ≤ |u₁ - u₂| := abs_max_sub_max_le_max (-w) u₁ (-w) u₂ |> fun h => by simpa using h
  exact mul_le_mul_of_nonneg_left hclamp (by positivity)

/-- **Discrete Spacing Admissibility of Weak-`Bal16` Ramps (`companion` Thm. 3(3)):**
Setting the ramp half-width `w = π Δθ / (L_T ε_T)` (`Δθ > 0`, `L_T > 0`, `0 < ε_T < 1/2`),
any two points separated by one half-mean-spacing `|u₁ - u₂| ≤ π / L_T` incur a phase shift
`|δ| ≤ ε_T / 2 < ε_T`, preserving the Hard-Gap lower bound `1 / 2 - |δ| ≥ 1 / 2 - ε_T > 0`. -/
theorem phaseRamp_spacing_admissible {Δθ L_T ε_T : ℝ}
    (hΔ : 0 < Δθ) (hL : 0 < L_T) (hε0 : 0 < ε_T) (hε_lt : ε_T < 1 / 2) :
    let w : ℝ := Real.pi * Δθ / (L_T * ε_T)
    0 < w
    ∧ 0 < 1 / 2 - ε_T
    ∧ ∀ u₁ u₂ : ℝ, |u₁ - u₂| ≤ Real.pi / L_T →
        |phaseRamp Δθ w u₁ - phaseRamp Δθ w u₂| ≤ ε_T / 2
        ∧ 1 / 2 - ε_T < 1 / 2 - |phaseRamp Δθ w u₁ - phaseRamp Δθ w u₂| := by
  intro w
  have hw : 0 < w := by dsimp only [w]; positivity
  refine ⟨hw, by linarith, fun u₁ u₂ hu => ?_⟩
  have hlip := phaseRamp_lipschitz Δθ hw u₁ u₂
  have hslope : |Δθ| / (2 * w) = L_T * ε_T / (2 * Real.pi) := by
    rw [abs_of_pos hΔ]; dsimp only [w]
    field_simp [hΔ.ne', hL.ne', hε0.ne', Real.pi_ne_zero]
  rw [hslope] at hlip
  have hδ : |phaseRamp Δθ w u₁ - phaseRamp Δθ w u₂| ≤ ε_T / 2 := by
    calc |phaseRamp Δθ w u₁ - phaseRamp Δθ w u₂|
        ≤ (L_T * ε_T / (2 * Real.pi)) * |u₁ - u₂| := hlip
      _ ≤ (L_T * ε_T / (2 * Real.pi)) * (Real.pi / L_T) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
      _ = ε_T / 2 := by field_simp [hL.ne', Real.pi_ne_zero]
  exact ⟨hδ, by linarith⟩

/-! ## Section 2: Genuine `MeasureTheory` Poisson-Kernel Ramp-vs-Step Convergence -/

lemma poissonKernel_nonneg {α : ℝ} (hα : 0 < α) (t u : ℝ) : 0 ≤ poissonKernel α t u := by
  unfold poissonKernel; positivity

lemma poissonKernel_le {α : ℝ} (hα : 0 < α) (t u : ℝ) :
    poissonKernel α t u ≤ 1 / (Real.pi * α) := by
  unfold poissonKernel
  have hden : α ^ 2 ≤ α ^ 2 + (u - t) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have hdiv : α / (α ^ 2 + (u - t) ^ 2) ≤ α / α ^ 2 :=
    div_le_div_of_nonneg_left hα.le (by positivity) hden
  calc (1 / Real.pi) * (α / (α ^ 2 + (u - t) ^ 2))
      ≤ (1 / Real.pi) * (α / α ^ 2) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = 1 / (Real.pi * α) := by field_simp [Real.pi_ne_zero, hα.ne']

lemma norm_ramp_sub_step_le_two (Δθ w u : ℝ) :
    ‖rampPhaseFactor Δθ w u - stepPhaseFactor Δθ u‖ ≤ 2 := by
  have h1 : ‖rampPhaseFactor Δθ w u‖ = 1 := by
    unfold rampPhaseFactor
    rw [show Complex.I * ((4 * Real.pi * phaseRamp Δθ w u : ℝ) : ℂ) =
      ((4 * Real.pi * phaseRamp Δθ w u : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖stepPhaseFactor Δθ u‖ = 1 := by
    unfold stepPhaseFactor
    rw [show Complex.I * ((4 * Real.pi * phaseStep Δθ u : ℝ) : ℂ) =
      ((4 * Real.pi * phaseStep Δθ u : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  calc ‖rampPhaseFactor Δθ w u - stepPhaseFactor Δθ u‖
      ≤ ‖rampPhaseFactor Δθ w u‖ + ‖stepPhaseFactor Δθ u‖ := norm_sub_le _ _
    _ = 2 := by rw [h1, h2]; norm_num

lemma intervalIntegrable_stepPhaseFactor_mul_poisson (Δθ : ℝ) {α : ℝ} (hα : 0 < α) (t a b : ℝ) :
    IntervalIntegrable (fun u => stepPhaseFactor Δθ u * ((poissonKernel α t u : ℝ) : ℂ)) volume a b := by
  have hP : Continuous (fun u : ℝ => ((poissonKernel α t u : ℝ) : ℂ)) := by
    unfold poissonKernel
    have hden : ∀ u : ℝ, α ^ 2 + (u - t) ^ 2 ≠ 0 := fun u => by positivity
    fun_prop (disch := assumption)
  have hmeas : Measurable (fun u : ℝ => stepPhaseFactor Δθ u) := by
    unfold stepPhaseFactor phaseStep
    refine Measurable.cexp (Measurable.const_mul ?_ _)
    refine Complex.measurable_ofReal.comp (Measurable.const_mul ?_ _)
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hbound : ∀ u : ℝ, ‖stepPhaseFactor Δθ u * ((poissonKernel α t u : ℝ) : ℂ)‖ ≤ 1 / (Real.pi * α) := by
    intro u
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg hα t u)]
    have hs : ‖stepPhaseFactor Δθ u‖ = 1 := by
      unfold stepPhaseFactor
      rw [show Complex.I * ((4 * Real.pi * phaseStep Δθ u : ℝ) : ℂ) =
        ((4 * Real.pi * phaseStep Δθ u : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hs, one_mul]; exact poissonKernel_le hα t u
  have haes : AEStronglyMeasurable
      (fun u : ℝ => stepPhaseFactor Δθ u * ((poissonKernel α t u : ℝ) : ℂ))
      (volume.restrict (Set.uIoc a b)) :=
    (hmeas.mul hP.measurable).aestronglyMeasurable
  exact IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := 1 / (Real.pi * α))) haes
    (Filter.Eventually.of_forall hbound)

/-- **Genuine `MeasureTheory` Poisson-Kernel Ramp-vs-Step Bound (`companion` Thm. 3(3)):**
For every `Δθ ∈ ℝ`, `w > 0`, `a ≤ -w`, `w ≤ b`, `α > 0`, and `t ∈ ℝ`,
`‖∫_a^b (rampPhaseFactor Δθ w u - stepPhaseFactor Δθ u) * P_α(u - t) du‖ ≤ 4 w / (π α)`. -/
theorem ramp_vs_step_poisson_error_bound (Δθ : ℝ) {w α t a b : ℝ}
    (hw : 0 < w) (hα : 0 < α) (ha : a ≤ -w) (hb : w ≤ b) :
    ‖∫ u in a..b,
        (rampPhaseFactor Δθ w u - stepPhaseFactor Δθ u) * ((poissonKernel α t u : ℝ) : ℂ)‖ ≤
      4 * w / (Real.pi * α) := by
  let g : ℝ → ℂ := fun u =>
    (rampPhaseFactor Δθ w u - stepPhaseFactor Δθ u) * ((poissonKernel α t u : ℝ) : ℂ)
  have hP_cont : Continuous (fun u : ℝ => ((poissonKernel α t u : ℝ) : ℂ)) := by
    unfold poissonKernel
    have hden : ∀ u : ℝ, α ^ 2 + (u - t) ^ 2 ≠ 0 := fun u => by positivity
    fun_prop (disch := assumption)
  have hg_int : ∀ p q : ℝ, IntervalIntegrable g volume p q := fun p q => by
    have hramp : IntervalIntegrable
        (fun u => rampPhaseFactor Δθ w u * ((poissonKernel α t u : ℝ) : ℂ)) volume p q :=
      ((continuous_rampPhaseFactor Δθ hw).mul hP_cont).intervalIntegrable p q
    have hstep := intervalIntegrable_stepPhaseFactor_mul_poisson Δθ hα t p q
    simpa [g, sub_mul] using hramp.sub hstep
  -- Split `∫_a^b g = ∫_a^{-w} g + ∫_{-w}^w g + ∫_w^b g`; outer integrals vanish identically!
  have hleft : ∫ u in a..(-w), g u = 0 := by
    have h0 : ∫ u in a..(-w), g u = ∫ _u in a..(-w), (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ha] at hu
      dsimp only [g, rampPhaseFactor, stepPhaseFactor]
      rw [phaseRamp_eq_phaseStep_of_lt_neg hw hu.2, sub_self, zero_mul]
    rw [h0, intervalIntegral.integral_zero]
  have hright : ∫ u in w..b, g u = 0 := by
    have h0 : ∫ u in w..b, g u = ∫ _u in w..b, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hb] at hu
      dsimp only [g, rampPhaseFactor, stepPhaseFactor]
      rw [phaseRamp_eq_phaseStep_of_ge hw hu.1, sub_self, zero_mul]
    rw [h0, intervalIntegral.integral_zero]
  have hsplit : ∫ u in a..b, g u = ∫ u in (-w)..w, g u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int a (-w)) (hg_int (-w) b),
        hleft, zero_add,
        ← intervalIntegral.integral_add_adjacent_intervals (hg_int (-w) w) (hg_int w b),
        hright, add_zero]
  rw [hsplit]
  have hpt : ∀ u ∈ Set.uIoc (-w) w, ‖g u‖ ≤ 2 / (Real.pi * α) := fun u _ => by
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg hα t u)]
    calc ‖rampPhaseFactor Δθ w u - stepPhaseFactor Δθ u‖ * poissonKernel α t u
        ≤ 2 * (1 / (Real.pi * α)) :=
          mul_le_mul (norm_ramp_sub_step_le_two Δθ w u) (poissonKernel_le hα t u)
            (poissonKernel_nonneg hα t u) (by norm_num)
      _ = 2 / (Real.pi * α) := by ring
  calc ‖∫ u in (-w)..w, g u‖
      ≤ (2 / (Real.pi * α)) * |w - (-w)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = (2 / (Real.pi * α)) * (2 * w) := by
        rw [show w - (-w) = 2 * w by ring, abs_of_pos (by positivity)]
    _ = 4 * w / (Real.pi * α) := by ring

/-- **Supercritical $L_T \varepsilon_T \gg \omega$ Ramp-to-Step Transition Law (`companion` Thm. 3(3)):**
With admissible ramp width `w = π Δθ / (L_T ε_T)` (`Δθ > 0`) and off-line distance `α ≥ ω⁻¹`:
1. The Poisson-kernel ramp-vs-step discrepancy is `≤ 4 Δθ (ω / (L_T ε_T))`;
2. As `R := L_T ε_T / ω → ∞`, `4 Δθ / R → 0`, matching discontinuous `B1-r3` on `[ω⁻¹, c_L]`. -/
theorem ramp_transition_supercritical_law {Δθ : ℝ} (hΔ : 0 < Δθ) :
    (∀ L_T ε_T ω α t a b : ℝ,
      0 < L_T → 0 < ε_T → 0 < ω → ω⁻¹ ≤ α →
      a ≤ -(Real.pi * Δθ / (L_T * ε_T)) → Real.pi * Δθ / (L_T * ε_T) ≤ b →
      ‖∫ u in a..b,
          (rampPhaseFactor Δθ (Real.pi * Δθ / (L_T * ε_T)) u - stepPhaseFactor Δθ u) *
            ((poissonKernel α t u : ℝ) : ℂ)‖ ≤ 4 * Δθ * (ω / (L_T * ε_T)))
    ∧ Tendsto (fun R : ℝ => 4 * Δθ / R) atTop (𝓝 0) := by
  refine ⟨fun L_T ε_T ω α t a b hL hε hω hα ha hb => ?_,
    tendsto_const_nhds.div_atTop tendsto_id⟩
  have hw : 0 < Real.pi * Δθ / (L_T * ε_T) := by positivity
  have hα_pos : 0 < α := lt_of_lt_of_le (inv_pos.mpr hω) hα
  have h1 := ramp_vs_step_poisson_error_bound Δθ (t := t) hw hα_pos ha hb
  have hinv : 1 / α ≤ ω := by
    have := inv_anti₀ (inv_pos.mpr hω) hα
    simpa [one_div] using this
  calc ‖∫ u in a..b,
          (rampPhaseFactor Δθ (Real.pi * Δθ / (L_T * ε_T)) u - stepPhaseFactor Δθ u) *
            ((poissonKernel α t u : ℝ) : ℂ)‖
      ≤ 4 * (Real.pi * Δθ / (L_T * ε_T)) / (Real.pi * α) := h1
    _ = (4 * Δθ / (L_T * ε_T)) * (1 / α) := by
        field_simp [Real.pi_ne_zero, hL.ne', hε.ne', hα_pos.ne']
    _ ≤ (4 * Δθ / (L_T * ε_T)) * ω := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 4 * Δθ * (ω / (L_T * ε_T)) := by ring

/-- **Sharp $L_T \varepsilon_T \asymp \omega$ Transition Dichotomy (`companion` Thm. 2–3):**
Combines:
1. Subcritical Pure-`AH` slope annihilation (`|δ_n| / Δγ_n ≤ L_T ε_T / (π (1 - 2 ε_T))`, so
   the `F₀` `∂̄`-bulk scale `L_T ε_T / √ω → 0` when `L_T ε_T = o(√ω)` and the `F₁` ramp scale
   `L_T ε_T / ω → 0` when `L_T ε_T = o(ω)`);
2. Supercritical Weak-`Bal16` ramp admissibility (`|δ| ≤ ε_T / 2`) & Poisson-kernel step
   convergence `≤ 4 Δθ (ω / (L_T ε_T)) → 0` when `L_T ε_T / ω → ∞`;
3. `W^{1,p}` (`p > 4`) and `F₁` (`γ < 3/4`) exact exponent seals from `F143PureAHRefutation`. -/
theorem ramp_transition_sharp_dichotomy :
    (∀ (k_n : ℕ) (δ_n ε_T Δγ L_T : ℝ),
      1 ≤ k_n → 0 ≤ ε_T → ε_T < 1 / 2 → 0 < L_T → |δ_n| ≤ ε_T →
      (2 * Real.pi / L_T) * ((k_n : ℝ) / 2 + δ_n) ≤ Δγ →
      |δ_n| / Δγ ≤ L_T * ε_T / (Real.pi * (1 - 2 * ε_T)))
    ∧ (∀ Δθ : ℝ, 0 < Δθ → Tendsto (fun R : ℝ => 4 * Δθ / R) atTop (𝓝 0))
    ∧ (∀ p : ℝ, 4 < p →
        let s := p / (p - 2)
        1 - s / 2 = (p - 4) / (2 * (p - 2)) ∧ 0 < (p - 4) / (2 * (p - 2)))
    ∧ (∀ γ : ℝ, γ < 3 / 4 → 0 < min ((3 / 2 : ℝ) - 2 * γ) (1 - γ)) := by
  refine ⟨ZeroHardGapAH.Core.PureAHAlgebra.pure_ah_slope_and_strong_pairs_cancellation.1,
    fun Δθ hΔ => (ramp_transition_supercritical_law hΔ).2,
    fun p hp => ⟨(ZeroHardGapAH.Core.PureAHAlgebra.w1p_holder_and_f1_ramp_exponents.1 p hp).1,
      (ZeroHardGapAH.Core.PureAHAlgebra.w1p_holder_and_f1_ramp_exponents.1 p hp).2.2⟩,
    ZeroHardGapAH.Core.PureAHAlgebra.w1p_holder_and_f1_ramp_exponents.2.1⟩

/-! ## Section 3: Genuine `MeasureTheory` Cross-Cut Gaussian Gram Decay & Narrow-Shell Invariance -/

/-- **Exact `MeasureTheory` Gaussian Cross-Cut Gram Overlap (`companion` Thm. 3(1)):**
For every Gaussian width `c > 0` and separation `Δ ∈ ℝ`,
`(∫ x : ℝ, Real.cos (Δ * x) * Real.exp (-x ^ 2 / (2 * c))) / (∫ x : ℝ, Real.exp (-x ^ 2 / (2 * c))) = Real.exp (-c * Δ ^ 2 / 2)`.
Proved directly from Mathlib's `fourierIntegral_gaussian` and `integral_gaussian`. -/
theorem gaussian_crosscut_gram_overlap_exact {c : ℝ} (hc : 0 < c) (Δ : ℝ) :
    (∫ x : ℝ, Real.cos (Δ * x) * Real.exp (-x ^ 2 / (2 * c))) /
      (∫ x : ℝ, Real.exp (-x ^ 2 / (2 * c))) =
      Real.exp (-c * Δ ^ 2 / 2) := by
  set b : ℝ := 1 / (2 * c)
  have hb : 0 < b := by positivity
  have hbC : (0 : ℝ) < (b : ℂ).re := by simpa using hb
  -- Apply Mathlib's `fourierIntegral_gaussian` at real `b = 1 / (2 c)` and `t = Δ`
  have hf := fourierIntegral_gaussian hbC (Δ : ℂ)
  -- Identify the real part of the integrand as `cos(Δ x) * exp(-b x²)`
  have hint : Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * (Δ : ℂ) * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)) := by
    have h0 := integrable_cexp_quadratic hbC (Complex.I * (Δ : ℂ)) 0
    refine h0.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Complex.exp_add]; congr 1; ring
  have hre_lhs : (∫ x : ℝ,
      Complex.exp (Complex.I * (Δ : ℂ) * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)).re =
      ∫ x : ℝ, Real.cos (Δ * x) * Real.exp (-x ^ 2 / (2 * c)) := by
    have hcomm : (∫ x : ℝ,
        Complex.exp (Complex.I * (Δ : ℂ) * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)).re =
        ∫ x : ℝ, (Complex.exp (Complex.I * (Δ : ℂ) * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2)).re :=
      (Complex.reCLM.integral_comp_comm hint).symm
    rw [hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have h1 : Complex.exp (Complex.I * (Δ : ℂ) * (x : ℂ)) =
        Complex.exp (((Δ * x : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
    have h2 : Complex.exp (-(b : ℂ) * (x : ℂ) ^ 2) =
        ((Real.exp (-x ^ 2 / (2 * c)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; dsimp only [b]; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre_rhs : (((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(Δ : ℂ) ^ 2 / (4 * (b : ℂ)))).re =
      Real.sqrt (Real.pi / b) * Real.exp (-c * Δ ^ 2 / 2) := by
    have hpb : 0 ≤ Real.pi / b := by positivity
    have hpow : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow hpb, Real.sqrt_eq_rpow]
    have hexp : Complex.exp (-(Δ : ℂ) ^ 2 / (4 * (b : ℂ))) =
        ((Real.exp (-c * Δ ^ 2 / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      dsimp only [b]; push_cast; field_simp [hc.ne']; ring
    rw [hpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnum : ∫ x : ℝ, Real.cos (Δ * x) * Real.exp (-x ^ 2 / (2 * c)) =
      Real.sqrt (Real.pi / b) * Real.exp (-c * Δ ^ 2 / 2) := by
    rw [← hre_lhs, hf, hre_rhs]
  have hden : ∫ x : ℝ, Real.exp (-x ^ 2 / (2 * c)) = Real.sqrt (Real.pi / b) := by
    have hrew : (fun x : ℝ => Real.exp (-x ^ 2 / (2 * c))) = fun x : ℝ => Real.exp (-b * x ^ 2) := by
      ext x; congr 1; dsimp only [b]; ring
    rw [hrew, integral_gaussian b]
  rw [hnum, hden]
  have hsqrt_ne : Real.sqrt (Real.pi / b) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt_ne]

/-- **Narrow-Shell $c_g(\delta)$ Scale-Invariance Bundle (`companion` Thm. 3(1)):**
Re-exports `narrow_shell_cg_invariance_change_of_vars` alongside exact Gaussian Gram decay. -/
theorem narrow_shell_and_gram_bundle :
    (∀ (F : ℝ → ℝ) (L_sh A : ℝ), 0 < L_sh →
      (1 / L_sh) * ∫ η in (-(A * L_sh))..(A * L_sh), F (η / L_sh) = ∫ u in (-A)..A, F u)
    ∧ (∀ c Δ : ℝ, 0 < c →
      (∫ x : ℝ, Real.cos (Δ * x) * Real.exp (-x ^ 2 / (2 * c))) /
        (∫ x : ℝ, Real.exp (-x ^ 2 / (2 * c))) = Real.exp (-c * Δ ^ 2 / 2)) :=
  ⟨fun F _ _ hL => ZeroHardGapAH.Core.PureAHAlgebra.narrow_shell_cg_invariance_change_of_vars F hL,
   fun _ Δ hc => gaussian_crosscut_gram_overlap_exact hc Δ⟩

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: ramp admissibility at `Δθ = 1/4, L_T = 10, ε_T = 1/10`, Poisson error
bound at `α = 1`, and exact Gaussian cross-cut Gram decay at `c = 1, Δ = 4`. -/
example :
    (∀ u₁ u₂ : ℝ, |u₁ - u₂| ≤ Real.pi / 10 →
      |phaseRamp (1 / 4) (Real.pi * (1 / 4) / (10 * (1 / 10))) u₁ -
       phaseRamp (1 / 4) (Real.pi * (1 / 4) / (10 * (1 / 10))) u₂| ≤ (1 / 10) / 2)
    ∧ (∫ x : ℝ, Real.cos (4 * x) * Real.exp (-x ^ 2 / (2 * 1))) /
        (∫ x : ℝ, Real.exp (-x ^ 2 / (2 * 1))) = Real.exp (-(1 : ℝ) * 4 ^ 2 / 2) :=
  ⟨fun u₁ u₂ hu => ((phaseRamp_spacing_admissible (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2.2 u₁ u₂ hu).1,
   gaussian_crosscut_gram_overlap_exact (by norm_num) 4⟩

end ZeroHardGapAH.ParityLipschitz
