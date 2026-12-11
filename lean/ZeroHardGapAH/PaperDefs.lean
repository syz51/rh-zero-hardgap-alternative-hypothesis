/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Shared Statement-Surface Definitions (`ZeroHardGapAH.PaperDefs`)

Zero-local-import, proof-free definitions used on the user-facing statement surface of
`StatementTinyBoxClumps.lean`, `StatementParityShiftedHarper.lean`, `StatementLipschitzSeal.lean`,
and `Headline.lean`. Every nontrivial-zero set, multiplicity weight, bulk predicate, perforated
Cauchy–Pompeiu contour, Möbius shell energy, and `W^{1,1}` Fourier functional is expressed directly
in standard Mathlib primitives (`riemannZeta`, `deriv riemannZeta`, `analyticOrderAt`, `tsum`,
`finsum`, `ArithmeticFunction.moebius`, `Complex.Gammaℝ`, `MeasureTheory.integral`, and
`AbsolutelyContinuousOnInterval`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set

namespace ZeroHardGapAH.PaperDefs

noncomputable section

/-! ## 1. Logarithmic Scales, Critical-Line Primitives & Multiscale Bulk Sets -/

/-- Dyadic-scale zero-density logarithm `L_T(T) = log (T / (2π))`. -/
def L_T (T : ℝ) : ℝ := Real.log (T / (2 * Real.pi))

/-- Double logarithm `L_2(T) = log (log T)`. -/
def L_2 (T : ℝ) : ℝ := Real.log (Real.log T)

/-- Triple logarithm `L_3(T) = log (L_2(T))`. -/
def L_3 (T : ℝ) : ℝ := Real.log (L_2 T)

/-- Unit mean zero spacing `α₀(T) = 2π / L_T(T)`. -/
def alpha0 (T : ℝ) : ℝ := 2 * Real.pi / L_T T

/-- Multi-scale shift ceiling `b_max(T) = L_T(T) / (2π L_2(T))`. -/
def b_max (T : ℝ) : ℝ := L_T T / (2 * Real.pi * L_2 T)

/-- Critical-line parameterization `sline t = 1/2 + i t`. -/
def sline (t : ℝ) : ℂ := 1 / 2 + t * Complex.I

/-- Functional-equation ratio `χ(s) = Γ_ℝ(1 - s) / Γ_ℝ(s)`. -/
def chiFE (s : ℂ) : ℂ := Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s

/-- Logarithmic derivative `gG t = (Γ_ℝ' / Γ_ℝ)(1/2 + i t)` on the critical line. -/
def gG (t : ℝ) : ℂ := logDeriv Complex.Gammaℝ (sline t)

/-- Riemann–Siegel smooth phase `ϑ(t) = ∫_0^t Re gG(y) dy`. -/
def rsTheta (t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, (gG y).re

/-- Smooth zero-counting function `N̄(t) = ϑ(t) / π + 1`. -/
def Nbar (t : ℝ) : ℝ := rsTheta t / Real.pi + 1

/-- Desingularized reciprocal zeta function `invZeta s` (`0` at `s = 1`, `(ζ(s))⁻¹` elsewhere). -/
def invZeta (s : ℂ) : ℂ :=
  if s = 1 then 0 else (riemannZeta s)⁻¹

/-- Multiplicity of a critical-line point `1/2 + i γ` as a zero of `riemannZeta`. -/
def zeroMultAt (γ : ℝ) : ℕ :=
  (analyticOrderAt riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)).toNat

/-- Raw-Mathlib Hadamard local repulsion log-product
`log C_n(1) = ∑'_{ρ ≠ ρ₀} m_ρ * log (1 + α₀(T)² / (Im ρ₀ - Im ρ)²)`. -/
def logC1 (T : ℝ) (ρ₀ : ℂ) : ℝ :=
  ∑' ρ : ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ),
    if (ρ : ℂ) = ρ₀ then (0 : ℝ)
    else ((analyticOrderAt riemannZeta (ρ : ℂ)).toNat : ℝ) *
      Real.log (1 + (alpha0 T) ^ 2 / (ρ₀.im - (ρ : ℂ).im) ^ 2)

/-- Raw-Mathlib Hadamard local repulsion product `C_n(1) = exp (log C_n(1))`. -/
def C1 (T : ℝ) (ρ₀ : ℂ) : ℝ := Real.exp (logC1 T ρ₀)

/-- Raw-Mathlib shifted Hadamard log-ratio `H_n(b)`. -/
def H_shift (T b : ℝ) (ρ₀ : ℂ) : ℝ :=
  (∑' ρ : ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ),
    ((analyticOrderAt riemannZeta (ρ : ℂ)).toNat : ℝ) *
      ((1 / 2 : ℝ) * Real.log ((((1 + b) * alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2) /
        ((alpha0 T) ^ 2 + (ρ₀.im - (ρ : ℂ).im) ^ 2)))) - Real.pi * b

/-- Raw-Mathlib repulsion-product bulk `B_2(T; C₀) = {simple ρ : C_n(1) ≤ C₀}`. -/
def B_2 (T C₀ : ℝ) : Set ℂ :=
  {ρ | ((riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) ∧
    (analyticOrderAt riemannZeta ρ).toNat = 1) ∧ C1 T ρ ≤ C₀}

/-- Raw-Mathlib multi-scale linear-shift bulk `B_L(T; C₀, C₁)`. -/
def B_L (T C₀ C₁ : ℝ) : Set ℂ :=
  {ρ | ρ ∈ B_2 T C₀ ∧ ∀ b : ℝ, 1 ≤ b → b ≤ b_max T → H_shift T b ρ / b ≤ C₁}

/-- Continuous vertical-line multiscale bulk `B_L_cont(T; C₁) ⊆ [T, 2 T]`. -/
def B_L_cont (T C₁ : ℝ) : Set ℝ :=
  {u : ℝ | u ∈ Set.Icc T (2 * T) ∧
    ∀ b : ℝ, 1 ≤ b → b ≤ (3 / (4 * Real.pi)) * L_T T →
      H_shift T b (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) / b ≤ C₁}

/-- Subset-restricted continuous negative moment
`I_{-k}(δ; T, S) = (1 / T) ∫_{[T, 2T] ∩ S} ‖ζ(1/2 + δ + i t)‖^{-2k} dt`. -/
def I_neg_subset (k δ T : ℝ) (S : Set ℝ) : ℝ :=
  (1 / T) * ∫ t in Set.Icc T (2 * T) ∩ S,
    ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k))

/-- Continuous shifted two-point negative moment on `G ∩ (G - Δ)` inside `[T₀, 2 T₀]`. -/
def I_neg_two_point (p α Δ T₀ : ℝ) (G : Set ℝ) : ℝ :=
  (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀) ∩ G ∩ (fun x => x + Δ) ⁻¹' G,
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (-p) *
    ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + ((u + Δ : ℝ) : ℂ) * Complex.I)‖ ^ (-p)

/-- Clamped logarithmic scale `logScale T₀ α = min (log T₀) (1 / max α (1 / log T₀))`. -/
def logScale (T₀ α : ℝ) : ℝ :=
  min (Real.log T₀) (1 / max α (1 / Real.log T₀))

/-- Shifted-Harper two-point correlation scale factor. -/
def pairScale (k T₀ α Δ : ℝ) : ℝ :=
  (logScale T₀ α) ^ (k ^ 2 / 2) * (min (logScale T₀ α) (|Δ|⁻¹)) ^ (k ^ 2 / 2)

/-! ## 2. Zero-Hard-Gap Excision, Vitali Bulk & Perforated Tiny-Box Cauchy–Pompeiu -/

/-- Weighted bad-zero mass of `E` inside `[a, b]`. -/
def badMass (E : Finset ℝ) (m : ℝ → ℕ) (a b : ℝ) : ℝ :=
  ∑ γ ∈ E.filter (fun γ => a ≤ γ ∧ γ ≤ b), (m γ : ℝ)

/-- Total weighted mass `∑_{γ ∈ E} m(γ)` of an excised zero set `E`. -/
def totalBadMass (E : Finset ℝ) (m : ℝ → ℕ) : ℝ :=
  ∑ γ ∈ E, (m γ : ℝ)

/-- Hardy–Littlewood maximal-function exceedance predicate `M μ_E(u) > τ`. -/
def hlExceeds (E : Finset ℝ) (m : ℝ → ℕ) (τ u : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ 2 * τ * r < badMass E m (u - r) (u + r)

/-- Hardy–Littlewood bad set `U(λ) = {u : M μ_E(u) > λ L_T(T) / (2π)}`. -/
def hlBadSet (E : Finset ℝ) (m : ℝ → ℕ) (T lam : ℝ) : Set ℝ :=
  {u : ℝ | hlExceeds E m (lam * L_T T / (2 * Real.pi)) u}

/-- Hardy–Littlewood good bulk `[T, 2T] \ U(λ)`. -/
def hlGoodBulk (E : Finset ℝ) (m : ℝ → ℕ) (T lam : ℝ) : Set ℝ :=
  Set.Icc T (2 * T) \ hlBadSet E m T lam

/-- Zero-Hard-Gap zero split on `[T₀ / 2, 3 T₀]`: outside the finite exceptional set `E` (which
carries zero spacing and zero simplicity hypotheses), the complementary zeros are simple and
pairwise `δ`-separated. -/
def ZeroHardGapSplit (δ T₀ : ℝ) (E : Finset ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 / 2 ∧ 4 * Real.pi < T₀ ∧
    (∀ γ ∈ E, T₀ / 2 ≤ γ ∧ γ ≤ 3 * T₀ ∧
      riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0) ∧
    (∀ γ : ℝ, T₀ / 2 ≤ γ → γ ≤ 3 * T₀ →
      riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 → γ ∉ E →
      zeroMultAt γ = 1 ∧ deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) ≠ 0) ∧
    (∀ γ₁ γ₂ : ℝ, T₀ / 2 ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ 3 * T₀ →
      riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I) = 0 →
      riemannZeta ((1 / 2 : ℂ) + (γ₂ : ℂ) * Complex.I) = 0 →
      γ₁ ∉ E → γ₂ ∉ E →
      2 * Real.pi * δ / Real.log (γ₂ / (2 * Real.pi)) ≤ γ₂ - γ₁)

/-- Good-gap vertical heights separated from all non-excised zeros by at least `δ/4` mean spacings. -/
def E_good_gap (δ T₀ : ℝ) (E : Finset ℝ) : Set ℝ :=
  {t : ℝ | T₀ ≤ t ∧ t ≤ 2 * T₀ ∧
    ∀ γ : ℝ, riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 → γ ∉ E →
      (1 / 4 : ℝ) * (2 * Real.pi * δ / Real.log (t / (2 * Real.pi))) ≤ |t - γ|}

/-- Vitali–Hardy–Littlewood good bulk `G_bulk(E, T₀, λ) ⊆ [T₀, 2 T₀]`. -/
def G_bulk (E : Finset ℝ) (T₀ lam : ℝ) : Set ℝ :=
  hlGoodBulk E zeroMultAt T₀ lam

/-- Closed axis-aligned rectangle `[a, b] × [c, d]` in `ℂ`. -/
def rectC (a b c d : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d}

/-- Sharp dyadic Mellin kernel `Ψ_{X₁, X₂, t}(s) = ∫_{log X₁}^{log X₂} exp((s - 1/2 - i t) x) dx`. -/
def psiSharp (X₁ X₂ t : ℝ) (s : ℂ) : ℂ :=
  ∫ x in (Real.log X₁)..(Real.log X₂),
    Complex.exp ((s - (1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (x : ℂ))

/-- Boundary phase factor `F_0(θ; u) = exp(4π i θ(u))`. -/
def F0Phase (θ : ℝ → ℝ) (u : ℝ) : ℂ :=
  Complex.exp (((4 * Real.pi * θ u : ℝ) : ℂ) * Complex.I)

/-- Cauchy–Pompeiu prefactor `(1 - F_0(θ; Im s) χ(s)²) / ζ(s)`. -/
def cpPref (θ : ℝ → ℝ) (s : ℂ) : ℂ :=
  (1 - F0Phase θ s.im * chiFE s ^ 2) / riemannZeta s

/-- Cauchy–Pompeiu integrand `((1 - F_0(θ; Im s) χ(s)²) / ζ(s)) Ψ_{X₁, X₂, t}(s)`. -/
def cpIntegrand (θ : ℝ → ℝ) (X₁ X₂ t : ℝ) (s : ℂ) : ℂ :=
  ((1 - F0Phase θ s.im * chiFE s ^ 2) / riemannZeta s) * psiSharp X₁ X₂ t s

/-- Simplicity of all critical-line zeros of `ζ` on `[T₁, T₂]`. -/
def SimpleZerosOn (T₁ T₂ : ℝ) : Prop :=
  ∀ γ ∈ Set.Icc T₁ T₂, riemannZeta (sline γ) = 0 →
    (analyticOrderAt riemannZeta (sline γ)).toNat = 1 ∧ deriv riemannZeta (sline γ) ≠ 0

/-- Smooth phase interpolant `θ` matching `N̄(γ) - θ(γ) ∈ (1/2) ℤ` at critical-line zeros on `[T₁, T₂]`. -/
def PhaseInterpolantOn (T₁ T₂ M_sl : ℝ) (θ : ℝ → ℝ) : Prop :=
  0 ≤ M_sl ∧
  ContinuousOn θ (Set.Icc T₁ T₂) ∧
  (∀ γ ∈ Set.Icc T₁ T₂, riemannZeta (sline γ) = 0 → ∃ k : ℤ, 2 * (Nbar γ - θ γ) = (k : ℝ)) ∧
  (∀ a b : ℝ, T₁ ≤ a → a < b → b ≤ T₂ →
    (∀ u ∈ Set.Ioo a b, riemannZeta (sline u) ≠ 0) →
    (∀ u ∈ Set.Ioo a b, DifferentiableAt ℝ θ u ∧ |deriv θ u| ≤ M_sl) ∧
    ContinuousOn (deriv θ) (Set.Ioo a b))

/-- Excised rectangular box `(α, u_lo, u_hi)` representing `[1/2 - α, 1/2 + α] × [u_lo, u_hi]`. -/
abbrev ExcisedBox := ℝ × ℝ × ℝ

/-- Half-width `α` of an excised box. -/
def ExcisedBox.α (B : ExcisedBox) : ℝ := B.1

/-- Lower height `u_lo` of an excised box. -/
def ExcisedBox.u_lo (B : ExcisedBox) : ℝ := B.2.1

/-- Upper height `u_hi` of an excised box. -/
def ExcisedBox.u_hi (B : ExcisedBox) : ℝ := B.2.2

/-- Validity of an excised box (positive half-width `< 1/8`, non-empty vertical span, zero-free
horizontal boundary heights). -/
def ExcisedBox.Valid (B : ExcisedBox) : Prop :=
  0 < B.α ∧ B.α < 1 / 8 ∧ B.u_lo < B.u_hi ∧
    riemannZeta (sline B.u_lo) ≠ 0 ∧ riemannZeta (sline B.u_hi) ≠ 0

/-- Regularity of the phase function `θ` across an excised box `[u_lo, u_hi]`. -/
def BoxRegularPhase (u_lo u_hi M_sl : ℝ) (θ : ℝ → ℝ) : Prop :=
  0 ≤ M_sl ∧
  ContinuousOn θ (Set.Icc u_lo u_hi) ∧
  (∀ u ∈ Set.Ioo u_lo u_hi, DifferentiableAt ℝ θ u ∧ |deriv θ u| ≤ M_sl) ∧
  ContinuousOn (deriv θ) (Set.Ioo u_lo u_hi)

/-- Counterclockwise boundary contour integral `(1 / (2π i)) ∮_{∂ B} cpIntegrand ds`. -/
def boxContourIntegral (θ : ℝ → ℝ) (X₁ X₂ t : ℝ) (B : ExcisedBox) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ((∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ X₂ t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
     (∫ u in B.u_lo..B.u_hi, cpIntegrand θ X₁ X₂ t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
     Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (B.u_hi : ℂ) * Complex.I)) -
     Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (B.u_lo : ℂ) * Complex.I)))

/-- Perforated horizontal cut integral at height `u` avoiding the `η`-slit around `Re s = 1/2`. -/
def horCutIntegral (θ : ℝ → ℝ) (X₁ X₂ t η u : ℝ) : ℂ :=
  (∫ σ in (1 / 4 : ℝ)..(1 / 2 - η), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)) +
  (∫ σ in (1 / 2 + η)..(5 / 4 : ℝ), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I))

/-- Horizontal neck residual across `[1/2 - η, 1/2 + η]` at height `u`. -/
def horNeckResidual (θ : ℝ → ℝ) (X₁ X₂ t η u : ℝ) : ℂ :=
  (Complex.I / (2 * Real.pi)) *
    ∫ σ in (1 / 2 - η)..(1 / 2 + η), cpIntegrand θ X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)

/-- Vertical micro-strip residual across `Re s = 1/2 ± η` over `[v, w]`. -/
def microStripResidual (θ : ℝ → ℝ) (X₁ X₂ t η v w : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ u in v..w,
    (cpIntegrand θ X₁ X₂ t (((1 / 2 + η : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
     cpIntegrand θ X₁ X₂ t (((1 / 2 - η : ℝ) : ℂ) + (u : ℂ) * Complex.I))

/-- Area `∂̄`-integral over the left and right slabs `([1/4, 1/2 - α] ∪ [1/2 + α, 5/4]) × [v, w]`. -/
def dbarSlabIntegral (θ : ℝ → ℝ) (X₁ X₂ t α v w : ℝ) : ℂ :=
  2 * (∫ σ in (1 / 4 : ℝ)..(1 / 2 - α), ∫ u in v..w,
        ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
          ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
            psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I))) +
  2 * (∫ σ in (1 / 2 + α)..(5 / 4 : ℝ), ∫ u in v..w,
        ((deriv θ u : ℝ) : ℂ) * F0Phase θ u *
          ((chiFE ((σ : ℂ) + (u : ℂ) * Complex.I) ^ 2 / riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)) *
            psiSharp X₁ X₂ t ((σ : ℂ) + (u : ℂ) * Complex.I)))

/-- Total perforated `∂̄`-area integral outside `boxes` on `[T₁, T₂]`. -/
def perfDbarIntegral (θ : ℝ → ℝ) (X₁ X₂ t η : ℝ) : ℝ → ℝ → List ExcisedBox → ℂ
  | T₁, T₂, [] => dbarSlabIntegral θ X₁ X₂ t η T₁ T₂
  | T₁, T₂, B :: rest =>
      dbarSlabIntegral θ X₁ X₂ t η T₁ B.u_lo +
      dbarSlabIntegral θ X₁ X₂ t B.α B.u_lo B.u_hi +
      perfDbarIntegral θ X₁ X₂ t η B.u_hi T₂ rest

/-- Total micro-strip & horizontal-neck residual on `[T₁, T₂]` with `boxes` excised. -/
def perfResidual (θ : ℝ → ℝ) (X₁ X₂ t η : ℝ) : ℝ → ℝ → List ExcisedBox → ℂ
  | T₁, T₂, [] => microStripResidual θ X₁ X₂ t η T₁ T₂
  | T₁, T₂, B :: rest =>
      microStripResidual θ X₁ X₂ t η T₁ B.u_lo -
      horNeckResidual θ X₁ X₂ t η B.u_hi +
      horNeckResidual θ X₁ X₂ t η B.u_lo +
      perfResidual θ X₁ X₂ t η B.u_hi T₂ rest

/-- Sum of boundary contour integrals over `boxes`. -/
def perfBoxSum (θ : ℝ → ℝ) (X₁ X₂ t : ℝ) (boxes : List ExcisedBox) : ℂ :=
  (boxes.map (boxContourIntegral θ X₁ X₂ t)).sum

/-- Admissible perforated configuration of ordered excised boxes inside `[T₁, T₂]`. -/
def PerforatedConfig (M_sl : ℝ) (θ : ℝ → ℝ) : ℝ → ℝ → List ExcisedBox → Prop
  | T₁, T₂, [] => T₁ ≤ T₂ ∧ SimpleZerosOn T₁ T₂ ∧ PhaseInterpolantOn T₁ T₂ M_sl θ
  | T₁, T₂, B :: rest =>
      T₁ ≤ B.u_lo ∧ B.Valid ∧
      SimpleZerosOn T₁ B.u_lo ∧ PhaseInterpolantOn T₁ B.u_lo M_sl θ ∧
      BoxRegularPhase B.u_lo B.u_hi M_sl θ ∧
      PerforatedConfig M_sl θ B.u_hi T₂ rest

/-- Analytic close-pair residue sum `(H(ρ₀ + i d) - H(ρ₀ - i d)) / (2 i d)` (continuously extended
by `deriv H ρ₀` at `d = 0`). -/
def pairResSum (H : ℂ → ℂ) (ρ₀ : ℂ) (d : ℝ) : ℂ :=
  if d = 0 then deriv H ρ₀
  else (H (ρ₀ + (d : ℂ) * Complex.I) - H (ρ₀ - (d : ℂ) * Complex.I)) / (2 * (d : ℂ) * Complex.I)

/-- Model tiny-box contour integral around a coalescing zero pair `ρ₀ ± i d`. -/
def pairBoxContour (g : ℂ → ℂ) (ρ₀ : ℂ) (α h d : ℝ) : ℂ :=
  let F : ℂ → ℂ := fun s => g s / ((s - ρ₀) ^ 2 + (d : ℂ) ^ 2)
  (1 / (2 * Real.pi) : ℂ) *
    ((∫ u in (ρ₀.im - h)..(ρ₀.im + h), F (((ρ₀.re + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
     (∫ u in (ρ₀.im - h)..(ρ₀.im + h), F (((ρ₀.re - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
     Complex.I * (∫ σ in (ρ₀.re - α)..(ρ₀.re + α), F ((σ : ℂ) + ((ρ₀.im + h : ℝ) : ℂ) * Complex.I)) -
     Complex.I * (∫ σ in (ρ₀.re - α)..(ρ₀.re + α), F ((σ : ℂ) + ((ρ₀.im - h : ℝ) : ℂ) * Complex.I)))

/-! ## 3. Calderón–Zygmund Merged Clumps & Perforated-Box Shell Energies -/

/-- Unfolded interval width `(b - a) / α₀(T) = (b - a) L_T(T) / (2π)`. -/
def unfoldedWidth (T a b : ℝ) : ℝ :=
  (b - a) / alpha0 T

/-- Exact Calderón–Zygmund roof constant `C_roof = 2 + π / 2`. -/
def C_roof : ℝ := 2 + Real.pi / 2

/-- Roof-shifted Hadamard log-ratio `H_roof_shift T a_J b u`. -/
def H_roof_shift (T a_J b u : ℝ) : ℝ :=
  (∑' ρ : ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} : Set ℂ),
    ((analyticOrderAt riemannZeta (ρ : ℂ)).toNat : ℝ) *
      ((1 / 2 : ℝ) * Real.log ((((a_J + b) * alpha0 T) ^ 2 + (u - (ρ : ℂ).im) ^ 2) /
        ((a_J * alpha0 T) ^ 2 + (u - (ρ : ℂ).im) ^ 2)))) - Real.pi * b

/-- Horizontal-wall shift exponent `2 M₀ log (3 (M₀ + 1)) + π M₀ + C_w`. -/
def czWallShiftExp (M₀ C_w : ℝ) : ℝ :=
  2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w

/-- Optimal growing Calderón–Zygmund density threshold `M₀^*(p, T) = L_2^{1/(2p+1)} L_3^{-9/(2p+1)}`. -/
def optimalM0Star (p T : ℝ) : ℝ :=
  (L_2 T) ^ (1 / (2 * p + 1)) * (L_3 T) ^ (-(9 / (2 * p + 1)))

/-- Elementary nonnegative Fejér triangle window on `[0, 1]` with unit integral and maximum `2`. -/
def fejerWindow (y : ℝ) : ℝ :=
  max 0 (2 - 4 * |y - 1 / 2|)

/-- Dyadic shell Möbius Dirichlet polynomial `∑_{X₁ < n ≤ X₂} μ(n) n^{-1/2 - i t}`. -/
def shellPoly (X₁ X₂ t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊X₁⌋₊ ⌊X₂⌋₊,
    (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (n : ℂ) ^ (-(Complex.I * (t : ℂ)))

/-- Fejér-windowed dyadic Möbius shell energy on `[T₀, 2 T₀]`. -/
def shellEnergySmooth (c₀ T₀ : ℝ) : ℝ :=
  ∫ t in T₀..(2 * T₀),
    (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
      ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2

/-- Unweighted dyadic Möbius shell energy on `[T₀, 2 T₀]`. -/
def shellEnergyUnweighted (c₀ T₀ : ℝ) : ℝ :=
  (1 / T₀) * ∫ t in T₀..(2 * T₀),
    ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2

/-- Unweighted perforated-box shell energy `(1 / T₀) ∫_{T₀}^{2 T₀} ‖perfBoxSum‖² dt`. -/
def perfBoxShellEnergy (θ : ℝ → ℝ) (c₀ T₀ : ℝ) (boxes : List ExcisedBox) : ℝ :=
  let X₁ := c₀ * T₀ / (2 * Real.pi)
  (1 / T₀) * ∫ t in T₀..(2 * T₀), ‖perfBoxSum θ X₁ (2 * X₁) t boxes‖ ^ 2

/-- Fejér-smoothed perforated-box shell energy on `[T₀, 2 T₀]`. -/
def perfBoxShellEnergySmooth (θ : ℝ → ℝ) (c₀ T₀ : ℝ) (boxes : List ExcisedBox) : ℝ :=
  let X₁ := c₀ * T₀ / (2 * Real.pi)
  ∫ t in T₀..(2 * T₀),
    (1 / T₀) * fejerWindow ((t - T₀) / T₀) * ‖perfBoxSum θ X₁ (2 * X₁) t boxes‖ ^ 2

/-- Vertical-wall `L¹` reciprocal-zeta amplitude of an excised box `B`. -/
def vertWallAmp (B : ExcisedBox) : ℝ :=
  ∫ u in B.u_lo..B.u_hi, ‖riemannZeta (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹

/-- Horizontal-wall `L¹` reciprocal-zeta amplitude across the top and bottom walls of `B`. -/
def horWallAmp (B : ExcisedBox) : ℝ :=
  (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹) +
  (∫ β in (0 : ℝ)..B.α, ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹)

/-- Total boundary amplitude `vertWallAmp B + horWallAmp B`. -/
def boxAmp (B : ExcisedBox) : ℝ :=
  vertWallAmp B + horWallAmp B

/-- Vertical separation gap between two excised boxes `B₁` and `B₂`. -/
def boxGap (B₁ B₂ : ExcisedBox) : ℝ :=
  max 0 (max (B₁.u_lo - B₂.u_hi) (B₂.u_lo - B₁.u_hi))

/-- Shell-admissible excised box inside `[T₀ / 2, 5 T₀ / 2]` of vertical height `≤ 1`. -/
def ValidShellBox (T₀ : ℝ) (B : ExcisedBox) : Prop :=
  B.Valid ∧ T₀ / 2 ≤ B.u_lo ∧ B.u_hi ≤ 5 / 2 * T₀ ∧ B.u_hi - B.u_lo ≤ 1

/-- Vertical union `⋃_{B ∈ boxes} [B.u_lo, B.u_hi]`. -/
def boxesUnion (boxes : List ExcisedBox) : Set ℝ :=
  ⋃ B ∈ boxes, Set.Icc B.u_lo B.u_hi

/-- Fourier transform coefficient of the boundary contour of an excised box `B`. -/
def boxFourierCoeff (θ : ℝ → ℝ) (B : ExcisedBox) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ((∫ u in B.u_lo..B.u_hi, cpPref θ (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
        Complex.exp (((B.α : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ))) -
     (∫ u in B.u_lo..B.u_hi, cpPref θ (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
        Complex.exp ((((-B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I) * (x : ℂ))) +
     Complex.I * (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I) *
        Complex.exp (((β : ℂ) + (B.u_hi : ℂ) * Complex.I) * (x : ℂ))) +
     Complex.I * (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I) *
        Complex.exp ((((-β : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I) * (x : ℂ))) -
     Complex.I * (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 + β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I) *
        Complex.exp (((β : ℂ) + (B.u_lo : ℂ) * Complex.I) * (x : ℂ))) -
     Complex.I * (∫ β in (0 : ℝ)..B.α, cpPref θ (((1 / 2 - β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I) *
        Complex.exp ((((-β : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I) * (x : ℂ))))

/-- Fejér cross-term between two excised boxes at scale `c₀`. -/
def fejerBoxCross (θ : ℝ → ℝ) (c₀ T₀ : ℝ) (B₁ B₂ : ExcisedBox) : ℂ :=
  let x₀ := Real.log (c₀ * T₀ / (2 * Real.pi)) - Real.log 2 / 2
  ∫ y in (0 : ℝ)..1,
    (fejerWindow y : ℂ) *
      boxFourierCoeff θ B₁ (x₀ + 2 * Real.log 2 * y) *
      starRingEnd ℂ (boxFourierCoeff θ B₂ (x₀ + 2 * Real.log 2 * y))

/-- Dyadic `ω`-averaged Fejér cross-term between two excised boxes across `ω ∈ [ω_m / 2, ω_m]`. -/
def fejerBoxCrossOmegaAvg (θ : ℝ → ℝ) (ω_m T₀ : ℝ) (B₁ B₂ : ExcisedBox) : ℂ :=
  ((2 / ω_m : ℝ) : ℂ) * ∫ ω in (ω_m / 2)..ω_m, fejerBoxCross θ (Real.exp ω) T₀ B₁ B₂

/-! ## 4. Chowla-Free Strict Pure AH, Mirsky Parity & Gevrey-`G^σ` Strip Operators -/

/-- `ε_T`-approximate Pure Alternative Hypothesis on `[T₁, T₂]` in `N̄`-unfolded coordinates. -/
def EpsPureAH (ε_T T₁ T₂ : ℝ) : Prop :=
  0 ≤ ε_T ∧ ε_T ≤ 1 / 5 ∧ SimpleZerosOn T₁ T₂ ∧
  ∀ γ₁ γ₂ : ℝ, T₁ ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ T₂ →
    riemannZeta (sline γ₁) = 0 → riemannZeta (sline γ₂) = 0 →
    (∀ u ∈ Set.Ioo γ₁ γ₂, riemannZeta (sline u) ≠ 0) →
    ∃ k : ℕ, 1 ≤ k ∧ |Nbar γ₂ - Nbar γ₁ - (k : ℝ) / 2| ≤ ε_T

/-- Strict Pure Alternative Hypothesis (`ε_T = 0`) on `[T₁, T₂]`. -/
def StrictPureAH_Nbar (T₁ T₂ : ℝ) : Prop :=
  EpsPureAH 0 T₁ T₂

/-- Quintic `C²` step polynomial `10 v³ - 15 v⁴ + 6 v⁵`. -/
def smoothStep5 (v : ℝ) : ℝ :=
  10 * v ^ 3 - 15 * v ^ 4 + 6 * v ^ 5

/-- Compactly supported `C²` macro-bump on `[a, b]` with ramp width `r`. -/
def macroBump (a b r y : ℝ) : ℝ :=
  if y ≤ a then 0
  else if y ≤ a + r then smoothStep5 ((y - a) / r)
  else if y ≤ b - r then 1
  else if y ≤ b then smoothStep5 ((b - y) / r)
  else 0

/-- Short-interval difference Mellin factor `∫_0^Δ exp(s w) dw`. -/
def shortIntervalDiffFactor (Δ : ℝ) (s : ℂ) : ℂ :=
  ∫ w in (0 : ℝ)..Δ, Complex.exp (s * (w : ℂ))

/-- Bump Mellin transform `∫_a^b φ(y) exp((s - i t) y) dy`. -/
def bumpMellinTransform (a b : ℝ) (φ : ℝ → ℝ) (t : ℝ) (s : ℂ) : ℂ :=
  ∫ y in a..b, (φ y : ℂ) * Complex.exp ((s - (t : ℂ) * Complex.I) * (y : ℂ))

/-- Short-interval bump Mellin kernel. -/
def shortIntervalMellinKernel (Δ a b : ℝ) (φ : ℝ → ℝ) (t : ℝ) (s : ℂ) : ℂ :=
  shortIntervalDiffFactor Δ s * bumpMellinTransform a b φ t s

/-- Parity Cauchy–Pompeiu integrand with constant phase `θ₀`. -/
def parityCPIntegrand (θ₀ Δ a b r t : ℝ) (s : ℂ) : ℂ :=
  (invZeta s - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 * invZeta s) *
    shortIntervalMellinKernel Δ a b (macroBump a b r) t s

/-- Counterclockwise excised-box contour integral for `parityCPIntegrand`. -/
def parityBoxContour (θ₀ Δ a b r t : ℝ) (B : ExcisedBox) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ((∫ u in B.u_lo..B.u_hi, parityCPIntegrand θ₀ Δ a b r t (((1 / 2 + B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
     (∫ u in B.u_lo..B.u_hi, parityCPIntegrand θ₀ Δ a b r t (((1 / 2 - B.α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) +
     Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (B.u_hi : ℂ) * Complex.I)) -
     Complex.I * (∫ σ in (1 / 2 - B.α)..(1 / 2 + B.α), parityCPIntegrand θ₀ Δ a b r t ((σ : ℂ) + (B.u_lo : ℂ) * Complex.I)))

/-- Total perforated-box contour sum for the parity contour. -/
def parityPerfBoxSum (θ₀ Δ a b r t : ℝ) (boxes : List ExcisedBox) : ℂ :=
  (boxes.map (parityBoxContour θ₀ Δ a b r t)).sum

/-- Zero-Hard-Gap Strict Pure Alternative Hypothesis predicate: admits a constant phase `θ₀` and
an arbitrary starting height `T_start ≥ 12` such that every macro-band strip
`[T₀, T_U'] ⊆ [T_start, 2π e^a]` admits a finite perforated box configuration with vanishing `L²`
box-contour energy (generalizing eventual `StrictPureAH_Nbar` from any `T_start ≥ 12` with
`boxes = []`). This `L²` box-contour condition is non-circular: for a rigid lattice (`boxes = []`),
`parityPerfBoxSum` is identically `0` so the energy bound holds trivially, while the generalized
predicate simply allows excising arbitrary non-lattice zero clusters (without spacing or simplicity
hypotheses) whenever their contour energy stays `o(1)`. -/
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

/-- Short-interval Möbius sum `∑_{k=1}^H μ(x + k)`. -/
def mobiusShortSum (H x : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (x + k) : ℤ)

/-- Normalized short-interval Möbius variance `(1 / (H (X + 1))) ∑_{x=0}^X (∑_{k=1}^H μ(x+k))²`. -/
def mobiusShortVariance (X H : ℕ) : ℝ :=
  (∑ x ∈ Finset.range (X + 1), ((mobiusShortSum H x : ℝ) ^ 2)) /
    ((H : ℝ) * (((X + 1 : ℕ) : ℝ)))

/-- Narrow-band Toeplitz `c_L = 2` upper-bound constant `2 / π² + 2 ζ(5) / (3 π² ζ(10))`. -/
def C_toep_cL2 : ℝ :=
  2 / Real.pi ^ 2 + 2 * ((riemannZeta 5).re / (riemannZeta 10).re) / (3 * Real.pi ^ 2)

/-- Local Euler factor `1 - 2 / p²` in Mirsky's squarefree pair-correlation constant. -/
def mirskyFactor (p : ℕ) : ℝ := 1 - 2 / ((p : ℝ) ^ 2)

/-- Partial Euler product `∏_{p ≤ P} (1 - 2 / p²)`. -/
def mirskyPrimeProd (P : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, mirskyFactor p

/-- Mirsky's squarefree pair-correlation constant `P_2 = ∏_p (1 - 2 / p²)`. -/
def mirskyP2 : ℝ := ⨅ P : ℕ, mirskyPrimeProd P

/-- Mirsky squarefree odd-parity variance floor `M_sqf = 6 / π² - P_2 ≈ 0.285293`. -/
def M_sqf : ℝ := 6 / Real.pi ^ 2 - mirskyP2

/-- Gevrey-`G^σ` smoothness class on an interval `I` with drift parameter `ψ > 0`. -/
def IsGevreyClass (σ ψ : ℝ) (θ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  1 < σ ∧ 0 < ψ ∧
  (∀ (j : ℕ) (u : ℝ), u ∈ I → DifferentiableAt ℝ (iteratedDeriv j θ) u) ∧
  (∀ (j : ℕ), 1 ≤ j → ∀ u ∈ I, |iteratedDeriv j θ u| ≤ ((Nat.factorial j : ℝ) ^ σ) * ψ ^ j)

/-- Order-`k` Taylor-jet pseudo-analytic extension of `θ` into the strip. -/
def gevreyThetaExt (k : ℕ) (θ : ℝ → ℝ) (α u : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    (((-Complex.I * (α : ℂ)) ^ j) / (Nat.factorial j : ℂ)) * ((iteratedDeriv j θ u : ℝ) : ℂ)

/-- Order-`k` Gevrey phase extension `exp(4π i gevreyThetaExt k θ α u)`. -/
def gevreyPhaseExt (k : ℕ) (θ : ℝ → ℝ) (α u : ℝ) : ℂ :=
  Complex.exp ((4 * Real.pi : ℂ) * Complex.I * gevreyThetaExt k θ α u)

/-- Optimal strip width `c_L'(σ, ψ, k) = (2 e k^{σ - 1} ψ)⁻¹` for the order-`k` Gevrey jet. -/
def gevreyStripWidth (σ ψ : ℝ) (k : ℕ) : ℝ :=
  (2 * Real.exp 1 * (k : ℝ) ^ (σ - 1) * ψ)⁻¹

/-- Twice the Wirtinger `∂̄`-derivative (`-∂_α + i ∂_u = 2 ∂̄_s` in coordinates `s = 1/2 - α + i u`)
of the order-`k` Gevrey phase extension; the factor of `2` is compensated by the `1 / (2π)`
prefactor in `gevreyPerfDbarOp` (matching Cauchy–Pompeiu's `1/π` area weight on `∂̄_s`). -/
def gevreyPhaseDbar (k : ℕ) (θ : ℝ → ℝ) (α u : ℝ) : ℂ :=
  -(deriv (fun a : ℝ => gevreyPhaseExt k θ (-a) u) α) +
    Complex.I * deriv (fun v : ℝ => gevreyPhaseExt k θ (-α) v) u

/-- Perforated bulk Gevrey `∂̄`-area operator over `[α_box, c_L'] × ([T₀, 2 T₀] ∩ G)`. -/
def gevreyPerfDbarOp (k : ℕ) (θ : ℝ → ℝ) (X₁ X₂ α_box c_L' T₀ : ℝ) (G : Set ℝ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ α in α_box..c_L', ∫ u in Set.Icc T₀ (2 * T₀) ∩ G,
    (gevreyPhaseDbar k θ α u * chiFE (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2 /
      riemannZeta (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
    psiSharp X₁ X₂ t (((1 / 2 - α : ℝ) : ℂ) + (u : ℂ) * Complex.I)

/-- Perforated bulk Gevrey left-edge operator along `Re s = 1/2 - c_L'`. -/
def gevreyPerfEdgeOp (k : ℕ) (θ : ℝ → ℝ) (X₁ X₂ c_L' T₀ : ℝ) (G : Set ℝ) (t : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ u in Set.Icc T₀ (2 * T₀) ∩ G,
      ((1 - gevreyPhaseExt k θ (-c_L') u * chiFE (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I) ^ 2) /
        riemannZeta (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
      psiSharp X₁ X₂ t (((1 / 2 - c_L' : ℝ) : ℂ) + (u : ℂ) * Complex.I)

/-- Unweighted Gevrey perforated-strip `L²` energy on `[T₀, 2 T₀]`. -/
def gevreyPerfStripEnergy (k : ℕ) (θ : ℝ → ℝ) (c₀ α_box c_L' T₀ : ℝ) (G : Set ℝ) : ℝ :=
  let X₁ := c₀ * T₀ / (2 * Real.pi)
  (1 / T₀) * ∫ t in T₀..(2 * T₀),
    ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t +
     gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2

/-- Fejér-smoothed Gevrey perforated-strip `L²` energy on `[T₀, 2 T₀]`. -/
def gevreyPerfStripEnergySmooth (k : ℕ) (θ : ℝ → ℝ) (c₀ α_box c_L' T₀ : ℝ) (G : Set ℝ) : ℝ :=
  let X₁ := c₀ * T₀ / (2 * Real.pi)
  ∫ t in T₀..(2 * T₀),
    (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
      ‖gevreyPerfDbarOp k θ X₁ (2 * X₁) α_box c_L' T₀ G t +
       gevreyPerfEdgeOp k θ X₁ (2 * X₁) c_L' T₀ G t‖ ^ 2

/-! ## 5. Universal `W^{1,1}` Fourier–CP Regularity Seal Primitives -/

/-- Normalized negative-frequency Fourier coefficient `(1 / (b - a)) ∫_a^b g(u) e^{i Ω u} du`. -/
def fourierNegCoeff (a b Ω : ℝ) (g : ℝ → ℂ) : ℂ :=
  ((1 / (b - a) : ℝ) : ℂ) * ∫ u in a..b, g u * Complex.exp (Complex.I * (Ω : ℂ) * (u : ℂ))

/-- Interval-averaged `L²` norm `√((1 / (b - a)) ∫_a^b ‖g(u)‖² du)`. -/
def avgL2Norm (a b : ℝ) (g : ℝ → ℂ) : ℝ :=
  Real.sqrt ((1 / (b - a)) * ∫ u in a..b, ‖g u‖ ^ 2)

/-- Weighted `∂̄`-energy functional `∫_0^{c_L} α^{-1/2} e^{-ω α} ‖∂̄ F(α, ·)‖_{L²} dα`. -/
def dbarEnergy (a b ω c_L : ℝ) (dbarF : ℝ → ℝ → ℂ) : ℝ :=
  ∫ α in (0 : ℝ)..c_L, (Real.sqrt α)⁻¹ * Real.exp (-(ω * α)) * avgL2Norm a b (dbarF α)

/-- Symmetric triangle micro-sawtooth phase `a v` on `[-π/2, π/2]` and `a (π - v)` on `[π/2, 3π/2]`. -/
def microSawtoothPhase (a v : ℝ) : ℝ :=
  if v ≤ Real.pi / 2 then a * v else a * (Real.pi - v)

/-- Unimodular micro-sawtooth phase function `exp(i microSawtoothPhase a v)`. -/
def microSawtoothFn (a v : ℝ) : ℂ :=
  Complex.exp (Complex.I * (microSawtoothPhase a v : ℂ))

/-- Rescaled micro-sawtooth boundary datum at frequency `2 ω` and Lipschitz slope `ψ`. -/
def microSawtoothBoundary (ω ψ u : ℝ) : ℂ :=
  microSawtoothFn (2 * Real.pi * (ψ / ω)) (2 * ω * u)

end

end ZeroHardGapAH.PaperDefs
