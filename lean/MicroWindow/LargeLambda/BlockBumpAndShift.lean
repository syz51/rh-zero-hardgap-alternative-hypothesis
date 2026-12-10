/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BlockSteinhaus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# companion Large-Λ — Strictly Disjoint Grid, Bump Expectation & Prime-Shift MVT (`BlockBumpAndShift`)
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate Classical
open Complex Real Finset MeasureTheory Set Polynomial
open MicroWindow.RationalMVT
open MicroWindow.Localization

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 3. Strictly Disjoint Widened Grid Intervals, Bump Expectation & Prime-Shift MVT -/

/-- Closed widened intervals `[u_n - (5/2) Δ⁻⁴, u_n + Δ⁻¹ + (5/2) Δ⁻⁴]` are strictly pairwise
disjoint (gap `Δ⁻⁴ > 0`), so any point `y` lies in at most ONE interval! -/
lemma grid_disjoint_closed_card_le_one {Δ τ y : ℝ} (hΔ : 0 < Δ) (s : Finset ℤ) :
    (s.filter fun n => y ∈ Set.Icc (gridPoint Δ τ n - (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
      (gridPoint Δ τ n + Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))).card ≤ 1 := by
  have hstep : gridStep Δ = Δ⁻¹ + 6 * Δ ^ (-4 : ℤ) := rfl
  have hpos : 0 < gridStep Δ := gridStep_pos hΔ
  have hd4 : 0 < Δ ^ (-4 : ℤ) := zpow_pos hΔ _
  rw [Finset.card_le_one]
  intro n₁ hn₁ n₂ hn₂
  by_contra hne
  have hy1 := (Finset.mem_filter.mp hn₁).2
  have hy2 := (Finset.mem_filter.mp hn₂).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : (1 : ℝ) ≤ (n₂ : ℝ) - (n₁ : ℝ) := by
      have : n₁ + 1 ≤ n₂ := by omega
      have : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast this
      linarith
    have hgap : gridPoint Δ τ n₁ + gridStep Δ ≤ gridPoint Δ τ n₂ := by unfold gridPoint; nlinarith
    linarith [hy1.2, hy2.1, hstep, hd4]
  · have hdiff : (1 : ℝ) ≤ (n₁ : ℝ) - (n₂ : ℝ) := by
      have : n₂ + 1 ≤ n₁ := by omega
      have : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast this
      linarith
    have hgap : gridPoint Δ τ n₂ + gridStep Δ ≤ gridPoint Δ τ n₁ := by unfold gridPoint; nlinarith
    linarith [hy2.2, hy1.1, hstep, hd4]

/-- Single-block bump expectation bound for `steinhausPrimeBlockSum` with active interval
`[-(5/2) Δ⁻⁴, Δ⁻¹ + (5/2) Δ⁻⁴]`. -/
theorem steinhaus_block_bump_expect_le {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) {Δ X a : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) (ha : 0 ≤ a) (u : ℝ) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let W := ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2
    ∫ ω : SteinhausSpace M, (bfhBumpSq Δ X).eval (Ŷ ω - u) ∂(steinhausMeasure M) ≤
      (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
        (∫ ω : SteinhausSpace M,
          (if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
            then (1 : ℝ) else 0) ∂(steinhausMeasure M)) +
      Real.exp (-Δ ^ 2) +
      8 * Δ ^ 32 * Real.exp ((4 * Real.pi * Δ ^ 8 + a) * |u| - a * (2 * X) +
        (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * W) := by
  intro Ŷ W
  have hY_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  have hd4_pos : 0 < Δ ^ (-4 : ℤ) := zpow_pos (by linarith) _
  have hpt : ∀ ω : SteinhausSpace M, (bfhBumpSq Δ X).eval (Ŷ ω - u) ≤
      (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
        (if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
          then (1 : ℝ) else 0) +
      Real.exp (-Δ ^ 2) +
      4 * Δ ^ 32 *
        (if 2 * X < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0) := fun ω => by
    set z := Ŷ ω - u
    by_cases h2X : |z| ≤ 2 * X
    · by_cases hin : z ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
      · have hin' : z ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) :=
          ⟨by linarith [hin.1, hd4_pos], by linarith [hin.2, hd4_pos]⟩
        have hb := bfhBumpSq_le_one_add_exp hΔ hX h2X
        simp only [hin', ↓reduceIte, mul_one, not_lt.mpr h2X, mul_zero, add_zero]
        linarith [Real.exp_pos (-Δ ^ 2)]
      · have hoff := (bfhBumpSq_off_support_le hΔ hX h2X hin).2
        have h1_nn : 0 ≤ (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
            (if z ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
              then (1 : ℝ) else 0) := by
          split_ifs <;> positivity
        simp only [not_lt.mpr h2X, ↓reduceIte, mul_zero, add_zero]
        linarith
    · have hgt : 2 * X < |z| := lt_of_not_ge h2X
      have hD := bfhBumpPoly_global_bound (X := X) hΔ z
      have hbd : (bfhBumpSq Δ X).eval z ≤ 4 * Δ ^ 32 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) := by
        have hP : (bfhBumpSq Δ X).eval z = ((bfhBumpPoly Δ X).eval z) ^ 2 := by
          unfold bfhBumpSq; rw [Polynomial.eval_pow]
        rw [hP, ← sq_abs]
        calc |(bfhBumpPoly Δ X).eval z| ^ 2
            ≤ (2 * Δ ^ 16 * Real.exp (2 * Real.pi * Δ ^ 8 * |z|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hD 2
          _ = 4 * Δ ^ 32 * (Real.exp (2 * Real.pi * Δ ^ 8 * |z|) * Real.exp (2 * Real.pi * Δ ^ 8 * |z|)) := by ring
          _ = 4 * Δ ^ 32 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) := by rw [← Real.exp_add]; congr 2; ring
      have h1_nn : 0 ≤ (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
          (if z ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
            then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      simp only [hgt, ↓reduceIte]
      linarith [Real.exp_pos (-Δ ^ 2)]
  have hint_l : Integrable (fun ω => (bfhBumpSq Δ X).eval (Ŷ ω - u)) (steinhausMeasure M) :=
    ((bfhBumpSq Δ X).continuous.comp (hY_cont.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_a : Integrable (fun ω =>
      if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
        then (1 : ℝ) else 0) (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M |
        Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))} :=
      measurableSet_Icc.preimage (hY_cont.sub continuous_const).measurable
    exact ((integrable_const (1 : ℝ)).indicator hm).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hint_t : Integrable (fun ω =>
      if 2 * X < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0)
      (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M | 2 * X < |Ŷ ω - u|} :=
      measurableSet_Ioi.preimage (hY_cont.sub continuous_const).abs.measurable
    have hc : Integrable (fun ω => Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|)) (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul (hY_cont.sub continuous_const).abs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hc.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hR1 : Integrable (fun ω => (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
      (if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
        then (1 : ℝ) else 0) + Real.exp (-Δ ^ 2)) (steinhausMeasure M) :=
    (hint_a.const_mul _).add (integrable_const _)
  have hR : Integrable (fun ω => (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
      (if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
        then (1 : ℝ) else 0) + Real.exp (-Δ ^ 2) +
      4 * Δ ^ 32 * (if 2 * X < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0))
      (steinhausMeasure M) := hR1.add (hint_t.const_mul _)
  have hmono := MeasureTheory.integral_mono hint_l hR hpt
  rw [MeasureTheory.integral_add hR1 (hint_t.const_mul _),
    MeasureTheory.integral_add (hint_a.const_mul _) (integrable_const _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const, probReal_univ, one_smul] at hmono
  have htail := steinhausPrimeBlockSum_hoeffding_tail S hS v w u (2 * X) (lam0 := 4 * Real.pi * Δ ^ 8) (by positivity) ha
  have h4 := mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℝ) ≤ 4 * Δ ^ 32)
  linarith

private lemma fourier_one_add_half' (x : AddCircle (1 : ℝ)) :
    fourier (1 : ℤ) (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = -fourier (1 : ℤ) x := by
  have hmul : fourier (1 : ℤ) (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
      fourier (1 : ℤ) x * fourier (1 : ℤ) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_add]; congr 1; push_cast; ring
  have hhalf : fourier (1 : ℤ) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = -1 := by
    rw [fourier_coe_apply]
    have harg : 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        ↑Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hmul, hhalf, mul_neg_one]

private lemma fourier_two_add_half' (x : AddCircle (1 : ℝ)) :
    fourier (2 : ℤ) (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = fourier (2 : ℤ) x := by
  have hmul : fourier (2 : ℤ) (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
      fourier (2 : ℤ) x * fourier (2 : ℤ) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_add]; congr 1; push_cast; ring
  have hhalf : fourier (2 : ℤ) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 1 := by
    rw [fourier_coe_apply]
    have harg : 2 * ↑Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        2 * ↑Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  rw [hmul, hhalf, mul_one]

/-- **Prime-Shift `θ_p ↦ θ_p + π` MVT + Lemma 3.1 Bound for `steinhausPrimeBlockSum`:**
Since `fourier 2 (ω_p + 1/2) = fourier 2 ω_p` is invariant under the half-turn, `w p` cancels
identically and `2 * ‖v p‖ ≤ (1/2) Δ⁻⁴` yields the disjoint widened interval `[-(5/2) Δ⁻⁴, Δ⁻¹ + (5/2) Δ⁻⁴]`. -/
theorem prime_shift_block_mvt_bound_sq {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) {p : ℕ} (hp : p ∈ S) {Δ X a : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) (ha : 0 ≤ a)
    (hstep : 2 * ‖v p‖ ≤ (1 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (u : ℝ) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let P := bfhBumpSq Δ X
    let d := (bfhBumpPoly Δ X).natDegree
    let W := ∑ q ∈ S, (‖v q‖ + ‖w q‖) ^ 2
    |∫ ω : SteinhausSpace M,
        P.eval (Ŷ ω - u) * (fourier (1 : ℤ) (ω ⟨p, hS hp⟩)).re ∂(steinhausMeasure M)| ≤
      ‖v p‖ *
        (800 * Δ ^ 12 *
            (∫ ω : SteinhausSpace M,
              (if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
                then (1 : ℝ) else 0) ∂(steinhausMeasure M)) +
          2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
          32 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
            Real.exp ((4 * Real.pi * Δ ^ 8 + a) * |u| - a * (X - 1) +
              (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * W)) := by
  intro Ŷ P d W
  let q₀ : {q : ℕ // q ∈ primesUpTo M} := ⟨p, hS hp⟩
  let flip : SteinhausSpace M → SteinhausSpace M :=
    fun ω q => if q = q₀ then ω q + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else ω q
  have hflip_mp : MeasurePreserving flip (steinhausMeasure M) (steinhausMeasure M) := by
    unfold steinhausMeasure
    let f : {q : ℕ // q ∈ primesUpTo M} → AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
      fun q x => if q = q₀ then x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else x
    have hf : ∀ q, MeasurePreserving (f q) (@AddCircle.haarAddCircle (1 : ℝ) _)
        (@AddCircle.haarAddCircle (1 : ℝ) _) := fun q => by
      dsimp only [f]; split_ifs
      · exact MeasureTheory.measurePreserving_add_right (@AddCircle.haarAddCircle (1 : ℝ) _) _
      · exact MeasurePreserving.id _
    exact MeasureTheory.measurePreserving_pi _ _ hf
  have hflip_cont : Continuous flip := continuous_pi fun q => by
    dsimp only [flip]; split_ifs
    · exact (continuous_apply q).add continuous_const
    · exact continuous_apply q
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  have hŶ_flip : ∀ ω : SteinhausSpace M,
      Ŷ (flip ω) = Ŷ ω - 2 * (v p * fourier (1 : ℤ) (ω q₀)).re := fun ω => by
    have hexp : ∀ ω', Ŷ ω' = ∑ r ∈ S.attach,
        (v r.1 * fourier (1 : ℤ) (ω' ⟨r.1, hS r.2⟩) + w r.1 * fourier (2 : ℤ) (ω' ⟨r.1, hS r.2⟩)).re := fun ω' => by
      unfold Ŷ steinhausPrimeBlockSum; rw [Complex.re_sum]
    rw [hexp (flip ω), hexp ω]
    have hmem : (⟨p, hp⟩ : {r : ℕ // r ∈ S}) ∈ S.attach := Finset.mem_attach _ _
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ r ∈ S.attach.erase ⟨p, hp⟩,
          (v r.1 * fourier (1 : ℤ) (flip ω ⟨r.1, hS r.2⟩) + w r.1 * fourier (2 : ℤ) (flip ω ⟨r.1, hS r.2⟩)).re =
        ∑ r ∈ S.attach.erase ⟨p, hp⟩,
          (v r.1 * fourier (1 : ℤ) (ω ⟨r.1, hS r.2⟩) + w r.1 * fourier (2 : ℤ) (ω ⟨r.1, hS r.2⟩)).re := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : (⟨r.1, hS r.2⟩ : {q : ℕ // q ∈ primesUpTo M}) ≠ q₀ := fun h => by
        have hrp : r.1 = p := congrArg Subtype.val h
        exact (Finset.mem_erase.mp hr).1 (Subtype.ext hrp)
      simp only [flip, hne, ↓reduceIte]
    have hp_term : (v p * fourier (1 : ℤ) (flip ω q₀) + w p * fourier (2 : ℤ) (flip ω q₀)).re =
        -(v p * fourier (1 : ℤ) (ω q₀)).re + (w p * fourier (2 : ℤ) (ω q₀)).re := by
      simp only [flip, ↓reduceIte, fourier_one_add_half', fourier_two_add_half', mul_neg,
        Complex.add_re, Complex.neg_re]
    rw [hrest]; change (v p * fourier (1 : ℤ) (flip ω q₀) + w p * fourier (2 : ℤ) (flip ω q₀)).re + _ = _
    rw [hp_term, Complex.add_re]; ring
  let g : SteinhausSpace M → ℝ := fun ω => P.eval (Ŷ ω - u) * (fourier (1 : ℤ) (ω q₀)).re
  have hflip_int : ∫ ω, g ω ∂(steinhausMeasure M) =
      -∫ ω, P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re ∂(steinhausMeasure M) := by
    have hinv : Function.Involutive flip := fun ω => by
      ext q; dsimp only [flip]; split_ifs
      · rw [add_assoc, ← QuotientAddGroup.mk_add]; norm_num
      · rfl
    let eFlip : MeasurableEquiv (SteinhausSpace M) (SteinhausSpace M) :=
      { toFun := flip
        invFun := flip
        left_inv := hinv
        right_inv := hinv
        measurable_toFun := hflip_cont.measurable
        measurable_invFun := hflip_cont.measurable }
    have heq := (show MeasurePreserving eFlip (steinhausMeasure M) (steinhausMeasure M) from hflip_mp).integral_comp' (g := g)
    rw [← heq]
    have hfun : (fun ω => g (flip ω)) = fun ω => -(P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re) := by
      ext ω; dsimp only [g]; simp only [flip, ↓reduceIte, fourier_one_add_half', Complex.neg_re]; ring
    change ∫ ω, g (flip ω) ∂(steinhausMeasure M) = _
    rw [hfun, MeasureTheory.integral_neg]
  have hint_g : Integrable g (steinhausMeasure M) :=
    ((P.continuous.comp (hŶ_cont.sub continuous_const)).mul
      (Complex.continuous_re.comp ((fourier (1 : ℤ)).continuous.comp (continuous_apply q₀)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_g2 : Integrable (fun ω => P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re) (steinhausMeasure M) :=
    ((P.continuous.comp ((hŶ_cont.comp hflip_cont).sub continuous_const)).mul
      (Complex.continuous_re.comp ((fourier (1 : ℤ)).continuous.comp (continuous_apply q₀)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2int : 2 * ∫ ω, g ω ∂(steinhausMeasure M) =
      ∫ ω, (P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re ∂(steinhausMeasure M) := by
    have hsub := MeasureTheory.integral_sub hint_g hint_g2
    have hfun : (fun ω => g ω - P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re) =
        fun ω => (P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re := by
      ext ω; dsimp only [g]; ring
    rw [hfun] at hsub; linarith [hflip_int, hsub]
  have hΔ4_le1 : (1 / 2 : ℝ) * Δ ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg]; norm_cast
    have : (1 : ℝ) ≤ Δ ^ 4 := one_le_pow₀ (by linarith)
    have : (Δ ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  have hpt : ∀ ω : SteinhausSpace M,
      |(P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re| ≤
        2 * ‖v p‖ *
          (800 * Δ ^ 12 *
              (if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
                then (1 : ℝ) else 0) +
            2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
            16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
              (if X - 1 < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0)) := fun ω => by
    set z := Ŷ ω - u
    set z' := Ŷ (flip ω) - u
    have hf1 := norm_fourier_int' 1 (ω q₀)
    have hre1 : |(fourier (1 : ℤ) (ω q₀)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hf1
    have hdiff_le : |z - z'| ≤ 2 * ‖v p‖ := by
      have hsub : z - z' = 2 * (v p * fourier (1 : ℤ) (ω q₀)).re := by dsimp only [z, z']; rw [hŶ_flip ω]; ring
      rw [hsub, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, hf1, mul_one])) (by norm_num)
    have hderiv_bd : ∃ ξ : ℝ, |ξ - z| ≤ 2 * ‖v p‖ ∧
        |P.eval z - P.eval z'| ≤ 2 * ‖v p‖ * |P.derivative.eval ξ| := by
      rcases lt_trichotomy z z' with hlt | heq | hgt
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x)
          (fun x => P.derivative.eval x) hlt P.continuous.continuousOn (fun x _ => P.hasDerivAt x)
        refine ⟨ξ, by rw [abs_le]; constructor <;> linarith [hξ_mem.1, hξ_mem.2, (abs_le.mp hdiff_le).1, (abs_le.mp hdiff_le).2], ?_⟩
        have hne : z' - z ≠ 0 := by linarith
        have hval : P.eval z' - P.eval z = P.derivative.eval ξ * (z' - z) := by rw [hξ_eq]; field_simp [hne]
        rw [abs_sub_comm, hval, abs_mul, abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)).trans_eq (mul_comm _ _)
      · exact ⟨z, by simp [norm_nonneg], by rw [heq, sub_self, abs_zero]; positivity⟩
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x)
          (fun x => P.derivative.eval x) hgt P.continuous.continuousOn (fun x _ => P.hasDerivAt x)
        refine ⟨ξ, by rw [abs_le]; constructor <;> linarith [hξ_mem.1, hξ_mem.2, (abs_le.mp hdiff_le).1, (abs_le.mp hdiff_le).2], ?_⟩
        have hne : z - z' ≠ 0 := by linarith
        have hval : P.eval z - P.eval z' = P.derivative.eval ξ * (z - z') := by rw [hξ_eq]; field_simp [hne]
        rw [hval, abs_mul]
        exact (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)).trans_eq (mul_comm _ _)
    obtain ⟨ξ, hξ_dist, hP_mvt⟩ := hderiv_bd
    have hlem := f141_lemma31_bernstein_deriv hΔ hX ξ
    have h1 : (if ξ ∈ Set.Icc (-2 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 2 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) ≤
        800 * Δ ^ 12 * (if z ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) := by
      split_ifs with hξm hzm
      · ring_nf; exact le_rfl
      · exfalso; apply hzm
        have hd := abs_le.mp (hξ_dist.trans hstep)
        exact ⟨by linarith [hξm.1, hd.1, hd.2], by linarith [hξm.2, hd.1, hd.2]⟩
      · positivity
      · simp
    have h2 : (if |ξ| ≤ X then 2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) else 0) ≤
        2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) := by split_ifs <;> [exact le_rfl; positivity]
    have h3 : (if X < |ξ| then 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * |ξ|) else 0) ≤
        16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
          (if X - 1 < |z| then Real.exp (4 * Real.pi * Δ ^ 8 * |z|) else 0) := by
      split_ifs with hξX hzX
      · have hξ_abs : |ξ| ≤ |z| + 1 := by
          have := abs_sub_abs_le_abs_sub ξ z
          linarith [hξ_dist.trans (hstep.trans hΔ4_le1)]
        calc 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * |ξ|)
            ≤ 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * (|z| + 1)) := by gcongr
          _ = 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) := by
              rw [show 4 * Real.pi * Δ ^ 8 * (|z| + 1) = 4 * Real.pi * Δ ^ 8 + 4 * Real.pi * Δ ^ 8 * |z| by ring,
                Real.exp_add]; ring
      · exfalso; apply hzX
        have := abs_sub_abs_le_abs_sub ξ z
        linarith [hξ_dist.trans (hstep.trans hΔ4_le1)]
      · positivity
      · simp
    rw [abs_mul]
    calc |P.eval z - P.eval z'| * |(fourier (1 : ℤ) (ω q₀)).re|
        ≤ |P.eval z - P.eval z'| * 1 := mul_le_mul_of_nonneg_left hre1 (abs_nonneg _)
      _ = |P.eval z - P.eval z'| := mul_one _
      _ ≤ 2 * ‖v p‖ * |P.derivative.eval ξ| := hP_mvt
      _ ≤ 2 * ‖v p‖ * _ := mul_le_mul_of_nonneg_left (by linarith [hlem, h1, h2, h3]) (by positivity)
  have hint_a : Integrable (fun ω =>
      if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
        then (1 : ℝ) else 0) (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M |
        Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))} :=
      measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
    exact ((integrable_const (1 : ℝ)).indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hint_t : Integrable (fun ω =>
      if X - 1 < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0) (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M | X - 1 < |Ŷ ω - u|} :=
      measurableSet_Ioi.preimage (hŶ_cont.sub continuous_const).abs.measurable
    have hc : Integrable (fun ω => Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|)) (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul (hŶ_cont.sub continuous_const).abs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hc.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hint_lhs : Integrable (fun ω =>
      |(P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re|) (steinhausMeasure M) :=
    ((((P.continuous.comp (hŶ_cont.sub continuous_const)).sub
        (P.continuous.comp ((hŶ_cont.comp hflip_cont).sub continuous_const))).mul
      (Complex.continuous_re.comp ((fourier (1 : ℤ)).continuous.comp (continuous_apply q₀)))).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR1 : Integrable (fun ω : SteinhausSpace M =>
      800 * Δ ^ 12 *
        (if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
          then (1 : ℝ) else 0) + 2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2)) (steinhausMeasure M) :=
    (hint_a.const_mul _).add (integrable_const _)
  have hR : Integrable (fun ω : SteinhausSpace M =>
      800 * Δ ^ 12 *
        (if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
          then (1 : ℝ) else 0) + 2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
      16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
        (if X - 1 < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0)) (steinhausMeasure M) :=
    hR1.add (hint_t.const_mul _)
  have hmono := MeasureTheory.integral_mono hint_lhs (hR.const_mul (2 * ‖v p‖)) hpt
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hR1 (hint_t.const_mul _),
    MeasureTheory.integral_add (hint_a.const_mul _) (integrable_const _),
    MeasureTheory.integral_const, probReal_univ, one_smul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  have htail := steinhausPrimeBlockSum_hoeffding_tail S hS v w u (X - 1) (lam0 := 4 * Real.pi * Δ ^ 8) (by positivity) ha
  have h3 := mul_le_mul_of_nonneg_left htail
    (by positivity : (0 : ℝ) ≤ 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8))
  have h2abs : 2 * |∫ ω, g ω ∂(steinhausMeasure M)| ≤
      ∫ ω, |(P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re| ∂(steinhausMeasure M) := by
    have h1 : |2 * ∫ ω, g ω ∂(steinhausMeasure M)| = 2 * |∫ ω, g ω ∂(steinhausMeasure M)| := by
      rw [abs_mul, abs_of_pos two_pos]
    rw [← h1, h2int]
    exact MeasureTheory.abs_integral_le_integral_abs
  have hsum_bd : 800 * Δ ^ 12 *
        (∫ ω : SteinhausSpace M,
          (if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
            then (1 : ℝ) else 0) ∂(steinhausMeasure M)) +
      2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
      16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
        (∫ ω : SteinhausSpace M,
          (if X - 1 < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0) ∂(steinhausMeasure M)) ≤
      800 * Δ ^ 12 *
        (∫ ω : SteinhausSpace M,
          (if Ŷ ω - u ∈ Set.Icc (-(5 / 2 : ℝ) * Δ ^ (-4 : ℤ)) (Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
            then (1 : ℝ) else 0) ∂(steinhausMeasure M)) +
      2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
      32 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
        Real.exp ((4 * Real.pi * Δ ^ 8 + a) * |u| - a * (X - 1) + (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * W) := by
    have h3' : 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
        (∫ ω : SteinhausSpace M,
          (if X - 1 < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0) ∂(steinhausMeasure M)) ≤
        32 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
          Real.exp ((4 * Real.pi * Δ ^ 8 + a) * |u| - a * (X - 1) + (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * W) :=
      h3.trans_eq (by ring)
    linarith only [h3']
  have hfinal := h2abs.trans (hmono.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity)))
  linarith only [hfinal]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `haar_primeBlock_mean_and_var` at `v = 1, w = 2` and
`grid_disjoint_closed_card_le_one` at `Δ = 10, τ = 0, y = 0`. -/
example :
    (∫ x : AddCircle (1 : ℝ), ((1 : ℂ) * fourier (1 : ℤ) x + (2 : ℂ) * fourier (2 : ℤ) x).re
      ∂(@AddCircle.haarAddCircle (1 : ℝ) _) = 0) ∧
    (∫ x : AddCircle (1 : ℝ), (((1 : ℂ) * fourier (1 : ℤ) x + (2 : ℂ) * fourier (2 : ℤ) x).re) ^ 2
      ∂(@AddCircle.haarAddCircle (1 : ℝ) _) = (‖(1 : ℂ)‖ ^ 2 + ‖(2 : ℂ)‖ ^ 2) / 2) ∧
    (({(0 : ℤ), 1} : Finset ℤ).filter fun n => (0 : ℝ) ∈ Set.Icc
      (gridPoint 10 0 n - (5 / 2 : ℝ) * (10 : ℝ) ^ (-4 : ℤ))
      (gridPoint 10 0 n + (10 : ℝ)⁻¹ + (5 / 2 : ℝ) * (10 : ℝ) ^ (-4 : ℤ))).card ≤ 1 :=
  ⟨(haar_primeBlock_mean_and_var 1 2).1, (haar_primeBlock_mean_and_var 1 2).2,
   grid_disjoint_closed_card_le_one (by norm_num) _⟩

end MicroWindow.LargeLambda
