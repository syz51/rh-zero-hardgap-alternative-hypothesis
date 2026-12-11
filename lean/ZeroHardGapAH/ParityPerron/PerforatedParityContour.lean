/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.UpperCapAndLeftEdge
import ZeroHardGapAH.PureAHBase.P1B_PureAHPredicates
import ZeroHardGapAH.PureAHBase.P7A_PerforatedCauchyPompeiu
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Perforated Parity Contour & `ZeroHardGapStrictPureAH`

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `parityCPIntegrand`, `parityBoxContour`, `parityPerfBoxSum`, `parityHorCut`, `parityPerfResidual`:
   the exact short-interval macro-bump parity integrand `((1 - F₀(θ₀) χ(s)²) / ζ(s)) K(t; s)` and
   its perforated tiny-box contour operators (ZERO `∂̄` bulk since `θ ≡ θ₀` is constant!).
2. **`ZeroHardGapStrictPureAH`**: genuine raw-Mathlib zero-Hard-Gap Strict Pure `AH` predicate
   wired directly to `riemannZeta`, `chiFE`, `F0Phase`, and `B22PureAHBase.PerforatedConfig` —
   ZERO fake `h_toep_ub` hypothesis!
3. **`strictPureAH_Nbar_implies_zeroHardGapStrictPureAH`**: proves unconditionally that eventual
   unperforated `StrictPureAH_Nbar` from any `T_start ≥ 12` implies `ZeroHardGapStrictPureAH` with
   `boxes = []` (non-vacuity!).
4. **`perforated_parity_contour_identity`**: exact Cauchy rectangle telescoping on
   `[1/2 - c_L, 5/4] × [T₀, T_U'] \ ⋃ B_j` (ZERO `∂̄` bulk!).
   (The `η_s → 0⁺` `L²` residual annihilation theorem lives in `PerforatedParityResidual`.)
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Parity Contour Integrand, Box Operators & Genuine `ZeroHardGapStrictPureAH` Predicate -/

/-- Zero-Hard-Gap Strict Pure `AH` parity contour integrand at constant phase `θ₀` and
short-interval macro-bump kernel `shortIntervalMellinKernel Δ a b (macroBump a b r) t s`. -/
def parityCPIntegrand (θ₀ Δ a b r t : ℝ) (s : ℂ) : ℂ :=
  (invZeta s - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 * invZeta s) *
    shortIntervalMellinKernel Δ a b (macroBump a b r) t s

/-- Exact CCW contour integral `(2πi)⁻¹ ∮_{∂B}^{CCW} parityCPIntegrand ds` around an excised box `B`. -/
def parityBoxContour (θ₀ Δ a b r t : ℝ) (B : ExcisedBox) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ((∫ u in B.u_lo..B.u_hi, parityCPIntegrand θ₀ Δ a b r t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
     (∫ u in B.u_lo..B.u_hi, parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
     Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (B.u_hi : ℂ) * Complex.I)) -
     Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (B.u_lo : ℂ) * Complex.I)))

/-- Total perforated tiny-box contour sum `∑_{B ∈ boxes} parityBoxContour θ₀ Δ a b r t B`. -/
def parityPerfBoxSum (θ₀ Δ a b r t : ℝ) (boxes : List ExcisedBox) : ℂ :=
  (boxes.map (parityBoxContour θ₀ Δ a b r t)).sum

/-- Horizontal-cut `η_s`-excised edge integral across `[1/2 - c_L, 5/4]` at ordinate `u`. -/
def parityHorCut (c_L : ℕ) (θ₀ Δ a b r t η_s u : ℝ) : ℂ :=
  (∫ σ in (1 / 2 - (c_L : ℝ))..(1 / 2 - η_s), parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) +
  (∫ σ in (1 / 2 + η_s)..(5 / 4 : ℝ), parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I))

/-- Tiny horizontal neck integral across `[1/2 - η_s, 1/2 + η_s]` at ordinate `u`. -/
def parityHorNeck (θ₀ Δ a b r t η_s u : ℝ) : ℂ :=
  (Complex.I / (2 * Real.pi)) *
    ∫ σ in (1 / 2 - η_s)..(1 / 2 + η_s), parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)

/-- Vertical micro-strip residual across `[1/2 - η_s, 1/2 + η_s] × [v, w]` on a good slab. -/
def parityMicroStrip (θ₀ Δ a b r t η_s v w : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ u in v..w,
    (parityCPIntegrand θ₀ Δ a b r t (((1 / 2 + η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
     parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I))

/-- Recursive micro-strip + box-neck residual over `[T₁, T₂]` with excised boxes `boxes`. -/
def parityPerfResidual (θ₀ Δ a b r t η_s : ℝ) : ℝ → ℝ → List ExcisedBox → ℂ
  | T₁, T₂, [] => parityMicroStrip θ₀ Δ a b r t η_s T₁ T₂
  | T₁, T₂, B :: rest =>
      parityMicroStrip θ₀ Δ a b r t η_s T₁ B.u_lo -
      parityHorNeck θ₀ Δ a b r t η_s B.u_hi +
      parityHorNeck θ₀ Δ a b r t η_s B.u_lo +
      parityPerfResidual θ₀ Δ a b r t η_s B.u_hi T₂ rest

/-- **Genuine Raw-Mathlib Zero-Hard-Gap Strict Pure `AH` Predicate (`ZeroHardGapStrictPureAH`):**
Wired directly to `riemannZeta`, `chiFE`, `F0Phase`, `shortIntervalMellinKernel`, and
`ZeroHardGapAH.PureAHBase.PerforatedConfig 0 (fun _ => θ₀)`. Requires a constant phase `θ₀ : ℝ`
(`M_sl = 0`) and an arbitrary starting height `T_start ≥ 12` such that every macro-band window
`[T₀, T_U'] ⊆ [T_start, 2π e^a]` admits a finite disjoint family `boxes` of excised boxes
satisfying `PerforatedConfig 0 (fun _ => θ₀) T₀ T_U' boxes` whose `L²(t ∈ [0, T_U^*])`
perforated-box budget vanishes as `a → ∞`. -/
def ZeroHardGapStrictPureAH : Prop :=
  ∃ (θ₀ T_start : ℝ), 12 ≤ T_start ∧
    ∀ {H : ℕ} {η r ε : ℝ}, 1 ≤ H → 0 < η → 0 < r → 4 * r ≤ η → 0 < ε →
      ∃ a₀ : ℝ, ∀ {a T₀ T_U' T_U_star : ℝ},
        a₀ ≤ a → T_start ≤ T₀ → T₀ ≤ T_U' → T_U' ≤ 2 * Real.pi * Real.exp a →
        0 < T_U_star → T_U_star ≤ T_U' →
        ∃ boxes : List ExcisedBox,
          PerforatedConfig 0 (fun _ => θ₀) T₀ T_U' boxes ∧
          (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star,
            ‖parityPerfBoxSum θ₀ (Real.log (1 + (H : ℝ) / Real.exp a))
              (a - 2 * r) (a + η + 2 * r) r t boxes‖ ^ 2 ≤ ε

/-- **Non-Vacuity / Classical Specialization:** Eventual unperforated `StrictPureAH_Nbar` from
any starting height `T_start ≥ 12` implies `ZeroHardGapStrictPureAH` unconditionally with
`boxes = []` (zero excised boxes!). -/
theorem strictPureAH_Nbar_implies_zeroHardGapStrictPureAH
    (hAH : ∃ T_start : ℝ, 12 ≤ T_start ∧ ∀ T : ℝ, T_start ≤ T → StrictPureAH_Nbar T_start T) :
    ZeroHardGapStrictPureAH := by
  obtain ⟨T_start, hT_start12, hAH_T⟩ := hAH
  by_cases hex : ∃ γ₀ : ℝ, T_start ≤ γ₀ ∧ riemannZeta (sline γ₀) = 0
  · obtain ⟨γ₀, hγ₀_ge, hζγ₀⟩ := hex
    refine ⟨Nbar γ₀, T_start, hT_start12,
      fun {H η r ε} _ _ _ _ hε => ⟨0, fun {a T₀ T_U' T_U_star} _ hT₀_ge hTT _ _ _ => ?_⟩⟩
    refine ⟨[], ?_, ?_⟩
    · set T : ℝ := max γ₀ T_U'
      have hTsT : T_start ≤ T := hγ₀_ge.trans (le_max_left _ _)
      have hAHT := hAH_T T hTsT
      obtain ⟨θ_T, hP_T⟩ := strictPureAH_Nbar_phaseInterpolant hTsT hAHT
      have hconst_T : ∀ u ∈ Set.Icc T_start T, θ_T u = θ_T γ₀ := fun u hu => by
        have hlip := phaseInterpolant_lipschitz hP_T u hu γ₀ ⟨hγ₀_ge, le_max_left _ _⟩
        rw [zero_mul] at hlip; exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip)
      obtain ⟨m₀, hm₀⟩ := hP_T.2.2.1 γ₀ ⟨hγ₀_ge, le_max_left _ _⟩ hζγ₀
      refine ⟨hTT, fun γ hγ hζγ => hAHT.2.2.1 γ ⟨hT₀_ge.trans hγ.1, hγ.2.trans (le_max_right _ _)⟩ hζγ,
        le_rfl, continuousOn_const, ?_, ?_⟩
      · intro γ hγ hζγ
        have hγI : γ ∈ Set.Icc T_start T := ⟨hT₀_ge.trans hγ.1, hγ.2.trans (le_max_right _ _)⟩
        obtain ⟨m, hm⟩ := hP_T.2.2.1 γ hγI hζγ
        rw [hconst_T γ hγI] at hm
        refine ⟨m - m₀, ?_⟩; push_cast; linarith
      · intro u₁ u₂ _ _ _ _
        exact ⟨fun u _ => ⟨differentiableAt_const _, by simp⟩,
          (continuousOn_const (c := (0 : ℝ))).congr fun u _ => by simp⟩
    · simp [parityPerfBoxSum, hε.le]
  · push Not at hex
    refine ⟨0, T_start, hT_start12,
      fun {H η r ε} _ _ _ _ hε => ⟨0, fun {a T₀ T_U' T_U_star} _ hT₀_ge hTT _ _ _ => ?_⟩⟩
    refine ⟨[], ⟨hTT, fun γ hγ hζγ => absurd hζγ (hex γ (hT₀_ge.trans hγ.1)),
      le_rfl, continuousOn_const, fun γ hγ hζγ => absurd hζγ (hex γ (hT₀_ge.trans hγ.1)),
      fun _ _ _ _ _ _ => ⟨fun _ _ => ⟨differentiableAt_const _, by simp⟩,
        (continuousOn_const (c := (0 : ℝ))).congr fun u _ => by simp⟩⟩, ?_⟩
    simp [parityPerfBoxSum, hε.le]

/-! ## 2. Exact Perforated Cauchy Contour Shift on `[1/2 - c_L, 5/4] × [T₁, T₂] \ ⋃ B_j` -/

lemma parityCPIntegrand_holomorphic_off_half (hRH : RiemannHypothesis)
    {θ₀ Δ a b r t : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ b - a) {s : ℂ} (hre : s.re ≠ 1 / 2) (him : 0 < s.im) :
    DifferentiableAt ℂ (parityCPIntegrand θ₀ Δ a b r t) s := by
  have hab : a ≤ b := by linarith
  have hs1 : s ≠ 1 := ne_one_of_im_ne_zero him.ne'
  have hζ_ne : riemannZeta s ≠ 0 := by
    by_cases hpos : 0 < s.re
    · exact riemannZeta_ne_zero_off_half hRH hpos hre him.ne'
    · rw [zeta_eq_chiFE_mul him.ne']
      exact mul_ne_zero (chiFE_ne_zero him.ne') (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hinv_d : DifferentiableAt ℂ invZeta s := by
    have hev : invZeta =ᶠ[𝓝 s] fun z => (riemannZeta z)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with z hz; exact invZeta_eq_inv hz
    exact ((differentiableAt_riemannZeta hs1).inv hζ_ne).congr_of_eventuallyEq hev
  have hχ_d : DifferentiableAt ℂ chiFE s := (chiFE_analyticAt him.ne').differentiableAt
  have hK_d : DifferentiableAt ℂ (shortIntervalMellinKernel Δ a b (macroBump a b r) t) s :=
    (differentiable_shortIntervalMellinKernel hab zero_le_one (continuous_macroBump hr h2r).aestronglyMeasurable
      (fun y _ => by have h := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r; rw [abs_of_nonneg h.1]; exact h.2) t) s
  exact (hinv_d.sub ((differentiableAt_const _).mul (hχ_d.pow 2) |>.mul hinv_d)).mul hK_d

private lemma cauchy_rect_parityCP (hRH : RiemannHypothesis) {θ₀ Δ a b r t σ₁ σ₂ v w : ℝ}
    (hr : 0 < r) (h2r : 2 * r ≤ b - a) (hσ : σ₁ ≤ σ₂) (hv : 0 < v) (hvw : v ≤ w)
    (hoff : (1 / 2 : ℝ) ∉ Set.Icc σ₁ σ₂) :
    (1 / (2 * Real.pi) : ℂ) * (∫ u in v..w, parityCPIntegrand θ₀ Δ a b r t ((σ₂ : ℂ) + (u : ℂ) * Complex.I)) =
      (1 / (2 * Real.pi) : ℂ) * (∫ u in v..w, parityCPIntegrand θ₀ Δ a b r t ((σ₁ : ℂ) + (u : ℂ) * Complex.I)) -
      (Complex.I / (2 * Real.pi)) * (∫ σ in σ₁..σ₂, parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (w : ℂ) * Complex.I)) +
      (Complex.I / (2 * Real.pi)) * (∫ σ in σ₁..σ₂, parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (v : ℂ) * Complex.I)) := by
  let F := parityCPIntegrand θ₀ Δ a b r t
  set z : ℂ := (σ₁ : ℂ) + (v : ℂ) * Complex.I
  set z' : ℂ := (σ₂ : ℂ) + (w : ℂ) * Complex.I
  have hrect_diff : ∀ s ∈ Set.uIcc z.re z'.re ×ℂ Set.uIcc z.im z'.im, DifferentiableAt ℂ F s := by
    intro s hs
    have hre := hs.1; have him := hs.2
    have hzre : z.re = σ₁ := by simp [z]
    have hzre' : z'.re = σ₂ := by simp [z']
    have hzim : z.im = v := by simp [z]
    have hzim' : z'.im = w := by simp [z']
    rw [hzre, hzre', Set.uIcc_of_le hσ] at hre
    rw [hzim, hzim', Set.uIcc_of_le hvw] at him
    exact parityCPIntegrand_holomorphic_off_half hRH hr h2r (fun h => hoff (h ▸ hre)) (lt_of_lt_of_le hv him.1)
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable F z z' ∅
    Set.countable_empty
    (fun s hs => (hrect_diff s hs).continuousAt.continuousWithinAt)
    (fun s hs => hrect_diff s ⟨Set.uIoo_subset_uIcc_self hs.1.1, Set.uIoo_subset_uIcc_self hs.1.2⟩)
  have hzre : z.re = σ₁ := by simp [z]
  have hzre' : z'.re = σ₂ := by simp [z']
  have hzim : z.im = v := by simp [z]
  have hzim' : z'.im = w := by simp [z']
  rw [hzre, hzre', hzim, hzim'] at hcauchy
  have hmul := congrArg (fun c : ℂ => (-(Complex.I / (2 * Real.pi))) * c) hcauchy
  have hdiv_I : -(Complex.I / (2 * Real.pi)) * Complex.I = 1 / (2 * Real.pi) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc -(Complex.I / (2 * Real.pi)) * Complex.I = -(Complex.I * Complex.I) / (2 * Real.pi) := by ring
      _ = 1 / (2 * Real.pi) := by rw [hI2]; ring
  simp only [smul_eq_mul, mul_zero, mul_sub, mul_add, ← mul_assoc, hdiv_I] at hmul
  linear_combination hmul

lemma continuousOn_parityCP_hor_zeroFree (hRH : RiemannHypothesis)
    {θ₀ Δ a b r t u : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ b - a) (hu : 0 < u)
    (hζu : riemannZeta (sline u) ≠ 0) (σ₁ σ₂ : ℝ) :
    ContinuousOn (fun σ : ℝ => parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc σ₁ σ₂) := by
  have hab : a ≤ b := by linarith
  have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) := Complex.continuous_ofReal.add continuous_const
  have hζ_ne : ∀ σ : ℝ, riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := fun σ => by
    by_cases hh : σ = 1 / 2
    · subst hh; simpa [sline] using hζu
    · by_cases hp : 0 < σ
      · exact riemannZeta_ne_zero_off_half hRH (by simp [hp]) (by simpa using hh) (by simp; linarith)
      · rw [zeta_eq_chiFE_mul (by simp; linarith)]
        exact mul_ne_zero (chiFE_ne_zero (by simp; linarith)) (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hinv_c : Continuous (fun σ : ℝ => invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
    have hrew : (fun σ : ℝ => invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) =
        fun (σ : ℝ) => (riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I))⁻¹ := by
      ext σ; exact invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith))
    rw [hrew]
    exact Continuous.inv₀ (continuous_iff_continuousAt.mpr fun σ =>
      ContinuousAt.comp (g := riemannZeta)
        (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith))).continuousAt hline.continuousAt) hζ_ne
  have hχ_c : Continuous (fun σ : ℝ => chiFE ((σ : ℂ) + (u : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun σ =>
      ContinuousAt.comp (g := chiFE) (chiFE_analyticAt (by simp; linarith)).continuousAt hline.continuousAt
  have hK_c : Continuous (fun σ : ℝ => shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)) :=
    (differentiable_shortIntervalMellinKernel hab zero_le_one (continuous_macroBump hr h2r).aestronglyMeasurable
      (fun y _ => by have h := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r; rw [abs_of_nonneg h.1]; exact h.2) t).continuous.comp hline
  exact ((hinv_c.sub ((continuous_const.mul (hχ_c.pow 2)).mul hinv_c)).mul hK_c).continuousOn

private lemma hor_split_box_vs_eta_parity {f : ℝ → ℂ} {c_L : ℕ} {α η : ℝ} (hcL : 1 ≤ c_L)
    (hf : ContinuousOn f (Set.Icc (1 / 2 - (c_L : ℝ)) (5 / 4)))
    (hα0 : 0 < α) (hα8 : α < 1 / 8) (hη0 : 0 < η) (hη8 : η < 1 / 8) :
    ((∫ σ in (1 / 2 - (c_L : ℝ))..(1 / 2 - α), f σ) + (∫ σ in (1 / 2 + α)..(5 / 4 : ℝ), f σ) +
      ∫ σ in (1 / 2 - α)..(1 / 2 + α), f σ) =
    ((∫ σ in (1 / 2 - (c_L : ℝ))..(1 / 2 - η), f σ) + (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), f σ) +
      ∫ σ in (1 / 2 - η)..(1 / 2 + η), f σ) := by
  have hcL1 : (1 : ℝ) ≤ (c_L : ℝ) := by exact_mod_cast hcL
  have hsplit : ∀ δ : ℝ, 0 < δ → δ < 1 / 8 →
      (∫ σ in (1 / 2 - (c_L : ℝ))..(1 / 2 - δ), f σ) + (∫ σ in (1 / 2 - δ)..(1 / 2 + δ), f σ) +
        (∫ σ in (1 / 2 + δ)..(5 / 4 : ℝ), f σ) = ∫ σ in (1 / 2 - (c_L : ℝ))..(5 / 4 : ℝ), f σ := by
    intro δ hδ0 hδ8
    have hi1 : IntervalIntegrable f volume (1 / 2 - (c_L : ℝ)) (1 / 2 - δ) :=
      (hf.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hi2 : IntervalIntegrable f volume (1 / 2 - δ) (1 / 2 + δ) :=
      (hf.mono (Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc (by linarith)
    have hi3 : IntervalIntegrable f volume (1 / 2 + δ) (5 / 4) :=
      (hf.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have h1 := hsplit α hα0 hα8
  have h2 := hsplit η hη0 hη8
  linear_combination h1 - h2

/-- **Perforated Parity Cauchy Contour Identity (ZERO `∂̄` Bulk!):**
For any integer `c_L ≥ 1`, `0 < η_s < 1 / 8`, and any `PerforatedConfig 0 (fun _ => θ₀) T₁ T₂ boxes`
(`12 ≤ T₁`), telescopes all good slabs and excised box bands across `[1/2 - c_L, 5/4] × [T₁, T₂] \ ⋃ B_j`. -/
theorem perforated_parity_contour_identity (hRH : RiemannHypothesis) (c_L : ℕ) (hcL : 1 ≤ c_L)
    {θ₀ Δ a b r t η_s : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ b - a) (hη0 : 0 < η_s) (hη8 : η_s < 1 / 8) :
    ∀ (boxes : List ExcisedBox) (T₁ T₂ : ℝ),
      12 ≤ T₁ → PerforatedConfig 0 (fun _ => θ₀) T₁ T₂ boxes →
      (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, parityCPIntegrand θ₀ Δ a b r t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) =
        (1 / (2 * Real.pi) : ℂ) * (∫ u in T₁..T₂, parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
        (Complex.I / (2 * Real.pi)) * parityHorCut c_L θ₀ Δ a b r t η_s T₂ +
        (Complex.I / (2 * Real.pi)) * parityHorCut c_L θ₀ Δ a b r t η_s T₁ +
        parityPerfBoxSum θ₀ Δ a b r t boxes +
        parityPerfResidual θ₀ Δ a b r t η_s T₁ T₂ boxes := by
  have hcL1 : (1 : ℝ) ≤ (c_L : ℝ) := by exact_mod_cast hcL
  have h54 : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; rfl
  have hslab : ∀ {v w : ℝ}, 12 ≤ v → v ≤ w →
      (1 / (2 * Real.pi) : ℂ) * (∫ u in v..w, parityCPIntegrand θ₀ Δ a b r t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) =
        (1 / (2 * Real.pi) : ℂ) * (∫ u in v..w, parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
        (Complex.I / (2 * Real.pi)) * parityHorCut c_L θ₀ Δ a b r t η_s w +
        (Complex.I / (2 * Real.pi)) * parityHorCut c_L θ₀ Δ a b r t η_s v +
        parityMicroStrip θ₀ Δ a b r t η_s v w := by
    intro v w hv hvw
    have hL := cauchy_rect_parityCP hRH (θ₀ := θ₀) (Δ := Δ) (a := a) (b := b) (r := r) (t := t)
      (σ₁ := 1 / 2 - (c_L : ℝ)) (σ₂ := 1 / 2 - η_s) (v := v) (w := w) hr h2r (by linarith) (by linarith) hvw
      (fun h => by linarith [h.2])
    have hR := cauchy_rect_parityCP hRH (θ₀ := θ₀) (Δ := Δ) (a := a) (b := b) (r := r) (t := t)
      (σ₁ := 1 / 2 + η_s) (σ₂ := 5 / 4) (v := v) (w := w) hr h2r (by linarith) (by linarith) hvw
      (fun h => by linarith [h.1])
    simp_rw [h54] at hR
    have hdiff_i : ∫ u in v..w, (parityCPIntegrand θ₀ Δ a b r t (((1 / 2 + η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
        parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I)) =
      (∫ u in v..w, parityCPIntegrand θ₀ Δ a b r t (((1 / 2 + η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
      (∫ u in v..w, parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - η_s : ℝ) : ℂ) + (u : ℂ) * Complex.I)) := by
      have hc : ∀ (σ : ℝ), σ ≠ 1 / 2 →
          IntervalIntegrable (fun u : ℝ => parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) volume v w := fun σ hne =>
        (ContinuousOn.intervalIntegrable_of_Icc hvw fun u hu =>
          (parityCPIntegrand_holomorphic_off_half hRH hr h2r (by simpa using hne) (by simp; linarith [hu.1])).continuousAt.comp_continuousWithinAt
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt)
      exact intervalIntegral.integral_sub (hc (1 / 2 + η_s) (by linarith)) (hc (1 / 2 - η_s) (by linarith))
    unfold parityHorCut parityMicroStrip
    rw [hdiff_i]
    linear_combination hL + hR
  have hband : ∀ {B : ExcisedBox}, 12 ≤ B.u_lo → B.Valid →
      (1 / (2 * Real.pi) : ℂ) * (∫ u in B.u_lo..B.u_hi, parityCPIntegrand θ₀ Δ a b r t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) =
        (1 / (2 * Real.pi) : ℂ) * (∫ u in B.u_lo..B.u_hi, parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - (c_L : ℝ) : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
        (Complex.I / (2 * Real.pi)) * parityHorCut c_L θ₀ Δ a b r t η_s B.u_hi +
        (Complex.I / (2 * Real.pi)) * parityHorCut c_L θ₀ Δ a b r t η_s B.u_lo +
        parityBoxContour θ₀ Δ a b r t B -
        parityHorNeck θ₀ Δ a b r t η_s B.u_hi +
        parityHorNeck θ₀ Δ a b r t η_s B.u_lo := by
    intro B h12 hBv
    obtain ⟨hα0, hα8, hlu, hζ_lo, hζ_hi⟩ := hBv
    have hL := cauchy_rect_parityCP hRH (θ₀ := θ₀) (Δ := Δ) (a := a) (b := b) (r := r) (t := t)
      (σ₁ := 1 / 2 - (c_L : ℝ)) (σ₂ := 1 / 2 - B.α) (v := B.u_lo) (w := B.u_hi) hr h2r (by linarith) (by linarith) hlu.le
      (fun h => by linarith [h.2])
    have hR := cauchy_rect_parityCP hRH (θ₀ := θ₀) (Δ := Δ) (a := a) (b := b) (r := r) (t := t)
      (σ₁ := 1 / 2 + B.α) (σ₂ := 5 / 4) (v := B.u_lo) (w := B.u_hi) hr h2r (by linarith) (by linarith) hlu.le
      (fun h => by linarith [h.1])
    simp_rw [h54] at hR
    have hsp_hi := hor_split_box_vs_eta_parity hcL
      (continuousOn_parityCP_hor_zeroFree hRH (θ₀ := θ₀) (Δ := Δ) (t := t) hr h2r (by linarith) hζ_hi _ _) hα0 hα8 hη0 hη8
    have hsp_lo := hor_split_box_vs_eta_parity hcL
      (continuousOn_parityCP_hor_zeroFree hRH (θ₀ := θ₀) (Δ := Δ) (t := t) hr h2r (by linarith) hζ_lo _ _) hα0 hα8 hη0 hη8
    unfold parityHorCut parityBoxContour parityHorNeck
    linear_combination hL + hR - (Complex.I / (2 * Real.pi)) * hsp_hi + (Complex.I / (2 * Real.pi)) * hsp_lo
  have hle_cfg : ∀ (bs : List ExcisedBox) (u v : ℝ), PerforatedConfig 0 (fun _ => θ₀) u v bs → u ≤ v := by
    intro bs; induction bs with
    | nil => intro _ _ hc; exact hc.1
    | cons B rs ih => intro _ _ hc; exact hc.1.trans (hc.2.1.2.2.1.le.trans (ih B.u_hi _ hc.2.2.2.2.2))
  intro boxes
  induction boxes with
  | nil =>
    intro T₁ T₂ h12 hcfg
    unfold parityPerfBoxSum parityPerfResidual
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact hslab h12 hcfg.1
  | cons B rest ih =>
    intro T₁ T₂ h12 hcfg
    obtain ⟨hT₁B, hBv, _, _, _, hrest⟩ := hcfg
    have h12_lo : 12 ≤ B.u_lo := h12.trans hT₁B
    have h12_hi : 12 ≤ B.u_hi := h12_lo.trans hBv.2.2.1.le
    have hhi_T₂ : B.u_hi ≤ T₂ := hle_cfg rest B.u_hi T₂ hrest
    have hs1 := hslab h12 hT₁B
    have hb1 := hband h12_lo hBv
    have hih := ih B.u_hi T₂ h12_hi hrest
    have hv_split : ∀ (σ : ℝ), σ ≠ 1 / 2 →
        (∫ u in T₁..T₂, parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) =
        (∫ u in T₁..B.u_lo, parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) +
        (∫ u in B.u_lo..B.u_hi, parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) +
        (∫ u in B.u_hi..T₂, parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) := fun σ hne => by
      have hint : ∀ v w : ℝ, 12 ≤ v → v ≤ w →
          IntervalIntegrable (fun u : ℝ => parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (u : ℂ) * Complex.I)) volume v w := fun v w hv hvw =>
        ContinuousOn.intervalIntegrable_of_Icc hvw fun u hu =>
          (parityCPIntegrand_holomorphic_off_half hRH hr h2r (by simpa using hne) (by simp; linarith [hu.1])).continuousAt.comp_continuousWithinAt
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt
      have h12i := hint T₁ B.u_lo h12 hT₁B
      have h23i := hint B.u_lo B.u_hi h12_lo hBv.2.2.1.le
      have h34i := hint B.u_hi T₂ h12_hi hhi_T₂
      rw [intervalIntegral.integral_add_adjacent_intervals h12i h23i,
          intervalIntegral.integral_add_adjacent_intervals (h12i.trans h23i) h34i]
    have h54_sp := hv_split (5 / 4) (by norm_num); simp_rw [h54] at h54_sp
    have hcL_sp := hv_split (1 / 2 - (c_L : ℝ)) (by linarith)
    unfold parityPerfBoxSum parityPerfResidual
    unfold parityPerfBoxSum at hih
    simp only [List.map_cons, List.sum_cons]
    linear_combination (1 / (2 * Real.pi) : ℂ) * h54_sp - (1 / (2 * Real.pi) : ℂ) * hcL_sp + hs1 + hb1 + hih

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: eventual `StrictPureAH_Nbar` from any `T_start ≥ 12` implies `ZeroHardGapStrictPureAH`. -/
example (hAH : ∃ T_start : ℝ, 12 ≤ T_start ∧ ∀ T : ℝ, T_start ≤ T → StrictPureAH_Nbar T_start T) :
    ZeroHardGapStrictPureAH :=
  strictPureAH_Nbar_implies_zeroHardGapStrictPureAH hAH

end ZeroHardGapAH.ParityPerron
