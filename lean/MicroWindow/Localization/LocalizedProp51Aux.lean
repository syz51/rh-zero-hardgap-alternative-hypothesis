/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Localization.BFHBump
import MicroWindow.Localization.BernsteinDeriv
import MicroWindow.Localization.SteinhausFactorization
import MicroWindow.Localization.TiltingBerryEsseen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# companion Localization — Prime-Shift MVT + Lemma 3.1 & Single-Block Bump Expectation Bounds

100% pure-Mathlib single-block localization bounds for Proposition 3.2 (`S01` Prop. 2.2)
(`this-series`, Wave 2A-1):
1. `prime_shift_block_mvt_bound`: Haar translation `ω_p ↦ ω_p + 1/2` + MVT +
   `f141_lemma31_bernstein_deriv` bounding `|E_r[P_m(Ŷ_m - u_m) Re(e(ω_p))]|` for `p ∈ S_m`.
2. `steinhaus_exp_tail_bound`: Hoeffding exponential tail bound for Steinhaus prime sums.
3. `steinhaus_bump_expect_le`: single-block bump expectation bound separating the active window
   `[-Δ⁻⁴, Δ⁻¹ + Δ⁻⁴]`, off-support `exp(-Δ²)`, and Hoeffding tail `|Ŷ - u| > 2 X`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT

namespace MicroWindow.Localization

noncomputable section

/-! ## 1. Prime-Shift `θ_p ↦ θ_p + π` MVT + Lemma 3.1 Bound -/

private lemma fourier_one_add_half (x : AddCircle (1 : ℝ)) :
    fourier (1 : ℤ) (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = -fourier (1 : ℤ) x := by
  have hmul : fourier (1 : ℤ) (x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
      fourier (1 : ℤ) x * fourier (1 : ℤ) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
        ← Complex.exp_add]
      congr 1; push_cast; ring
  have hhalf : fourier (1 : ℤ) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = -1 := by
    rw [fourier_coe_apply]
    have harg : 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        ↑Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hmul, hhalf, mul_neg_one]

/-- **Prime-Shift `θ_p ↦ θ_p + π` MVT + Lemma 3.1 Bound (`prime_shift_block_mvt_bound`):**
For `p ∈ S ⊆ primesUpTo M`, `Δ ≥ 10`, `X ≥ 1`, `u : ℝ`, and `2 * ‖v p‖ ≤ Δ⁻⁴`:
`|E_r[P(Ŷ - u) Re(e(ω_p))]| ≤ ‖v p‖ * (800 Δ¹² P_r(Ŷ - u ∈ [-3Δ⁻⁴, Δ⁻¹+3Δ⁻⁴]) + 2 d Δ⁴ e^{-Δ²} + 16π Δ⁴⁰ E_r[e^{4π Δ⁸ (|Ŷ-u|+1)} 1_{|Ŷ-u| > X-1}])`. -/
theorem prime_shift_block_mvt_bound {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v : ℕ → ℂ) {p : ℕ} (hp : p ∈ S) {Δ X : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X)
    (hstep : 2 * ‖v p‖ ≤ Δ ^ (-4 : ℤ)) (u : ℝ) :
    let Ŷ := steinhausPrimeRealSum M S hS v
    let P := bfhBumpSq Δ X
    let d := (bfhBumpPoly Δ X).natDegree
    |∫ ω : SteinhausSpace M,
        P.eval (Ŷ ω - u) * (fourier (1 : ℤ) (ω ⟨p, hS hp⟩)).re ∂(steinhausMeasure M)| ≤
      ‖v p‖ *
        (800 * Δ ^ 12 *
            (∫ ω : SteinhausSpace M,
              (if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
                then (1 : ℝ) else 0) ∂(steinhausMeasure M)) +
          2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
          16 * Real.pi * Δ ^ 40 *
            (∫ ω : SteinhausSpace M,
              (if X - 1 < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * (|Ŷ ω - u| + 1)) else 0)
              ∂(steinhausMeasure M))) := by
  intro Ŷ P d
  let q₀ : {q : ℕ // q ∈ primesUpTo M} := ⟨p, hS hp⟩
  let flip : SteinhausSpace M → SteinhausSpace M :=
    fun ω q => if q = q₀ then ω q + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else ω q
  have hflip_mp : MeasurePreserving flip (steinhausMeasure M) (steinhausMeasure M) := by
    unfold steinhausMeasure
    let f : {q : ℕ // q ∈ primesUpTo M} → AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
      fun q x => if q = q₀ then x + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else x
    have hf : ∀ q, MeasurePreserving (f q) (@AddCircle.haarAddCircle (1 : ℝ) _)
        (@AddCircle.haarAddCircle (1 : ℝ) _) := fun q => by
      dsimp only [f]
      split_ifs
      · exact MeasureTheory.measurePreserving_add_right (@AddCircle.haarAddCircle (1 : ℝ) _) _
      · exact MeasurePreserving.id _
    exact MeasureTheory.measurePreserving_pi _ _ hf
  have hflip_cont : Continuous flip := continuous_pi fun q => by
    dsimp only [flip]
    split_ifs
    · exact (continuous_apply q).add continuous_const
    · exact continuous_apply q
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeRealSum S hS v
  have hfourier_flip : ∀ ω : SteinhausSpace M,
      (fourier (1 : ℤ) (flip ω q₀)).re = -(fourier (1 : ℤ) (ω q₀)).re := fun ω => by
    simp only [flip, ↓reduceIte, fourier_one_add_half, Complex.neg_re]
  have hŶ_flip : ∀ ω : SteinhausSpace M,
      Ŷ (flip ω) = Ŷ ω - 2 * (v p * fourier (1 : ℤ) (ω q₀)).re := fun ω => by
    have hexpand : ∀ ω' : SteinhausSpace M,
        Ŷ ω' = ∑ r ∈ S.attach, (v r.1 * fourier (1 : ℤ) (ω' ⟨r.1, hS r.2⟩)).re := fun ω' => by
      unfold Ŷ steinhausPrimeRealSum steinhausPrimeBlockSum; simp only [zero_mul, add_zero, Complex.re_sum]
    rw [hexpand (flip ω), hexpand ω]
    have hmem : (⟨p, hp⟩ : {r : ℕ // r ∈ S}) ∈ S.attach := Finset.mem_attach _ _
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ r ∈ S.attach.erase ⟨p, hp⟩,
          (v r.1 * fourier (1 : ℤ) (flip ω ⟨r.1, hS r.2⟩)).re =
        ∑ r ∈ S.attach.erase ⟨p, hp⟩,
          (v r.1 * fourier (1 : ℤ) (ω ⟨r.1, hS r.2⟩)).re := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : (⟨r.1, hS r.2⟩ : {q : ℕ // q ∈ primesUpTo M}) ≠ q₀ := fun h => by
        have hrp : r.1 = p := congrArg Subtype.val h
        exact (Finset.mem_erase.mp hr).1 (Subtype.ext hrp)
      simp only [flip, hne, ↓reduceIte]
    have hp_term : (v p * fourier (1 : ℤ) (flip ω q₀)).re = -(v p * fourier (1 : ℤ) (ω q₀)).re := by
      simp only [flip, ↓reduceIte, fourier_one_add_half, mul_neg, Complex.neg_re]
    rw [hrest]
    change (v p * fourier (1 : ℤ) (flip ω q₀)).re + _ = _
    rw [hp_term]; ring
  let g : SteinhausSpace M → ℝ := fun ω => P.eval (Ŷ ω - u) * (fourier (1 : ℤ) (ω q₀)).re
  have hg_cont : Continuous g :=
    (P.continuous.comp (hŶ_cont.sub continuous_const)).mul
      (Complex.continuous_re.comp ((fourier (1 : ℤ)).continuous.comp (continuous_apply q₀)))
  have hflip_int : ∫ ω, g ω ∂(steinhausMeasure M) =
      -∫ ω, P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re ∂(steinhausMeasure M) := by
    have hinv : Function.Involutive flip := fun ω => by
      ext q; dsimp only [flip]; split_ifs
      · rw [add_assoc, ← QuotientAddGroup.mk_add]
        norm_num
      · rfl
    let eFlip : MeasurableEquiv (SteinhausSpace M) (SteinhausSpace M) :=
      { toFun := flip
        invFun := flip
        left_inv := hinv
        right_inv := hinv
        measurable_toFun := hflip_cont.measurable
        measurable_invFun := hflip_cont.measurable }
    have heq := (show MeasurePreserving eFlip (steinhausMeasure M) (steinhausMeasure M) from hflip_mp).integral_comp'
      (g := g)
    rw [← heq]
    have hfun : (fun ω => g (flip ω)) = fun ω => -(P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re) := by
      ext ω; dsimp only [g]; rw [hfourier_flip ω]; ring
    change ∫ ω, g (flip ω) ∂(steinhausMeasure M) = _
    rw [hfun, MeasureTheory.integral_neg]
  have hint_g : Integrable g (steinhausMeasure M) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_g2 : Integrable (fun ω => P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re)
      (steinhausMeasure M) :=
    ((P.continuous.comp ((hŶ_cont.comp hflip_cont).sub continuous_const)).mul
      (Complex.continuous_re.comp ((fourier (1 : ℤ)).continuous.comp (continuous_apply q₀)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2int : 2 * ∫ ω, g ω ∂(steinhausMeasure M) =
      ∫ ω, (P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re
        ∂(steinhausMeasure M) := by
    have hsub := MeasureTheory.integral_sub hint_g hint_g2
    have hfun : (fun ω => g ω - P.eval (Ŷ (flip ω) - u) * (fourier (1 : ℤ) (ω q₀)).re) =
        fun ω => (P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re := by
      ext ω; dsimp only [g]; ring
    rw [hfun] at hsub
    linarith [hflip_int, hsub]
  have hΔ4_le1 : Δ ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg]; norm_cast
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hpt : ∀ ω : SteinhausSpace M,
      |(P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re| ≤
        2 * ‖v p‖ *
          ((if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
              then 800 * Δ ^ 12 else 0) +
            2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
            (if X - 1 < |Ŷ ω - u| then
              16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * (|Ŷ ω - u| + 1)) else 0)) := fun ω => by
    set z := Ŷ ω - u
    set z' := Ŷ (flip ω) - u
    have hf1 : ‖fourier (1 : ℤ) (ω q₀)‖ = 1 := by
      have h1 : ((‖fourier (1 : ℤ) (ω q₀)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← fourier_neg, ← fourier_add]; simp
      have h2 : ‖fourier (1 : ℤ) (ω q₀)‖ ^ 2 = 1 := by exact_mod_cast h1
      nlinarith [norm_nonneg (fourier (1 : ℤ) (ω q₀))]
    have hre1 : |(fourier (1 : ℤ) (ω q₀)).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hf1
    have hdiff_le : |z - z'| ≤ 2 * ‖v p‖ := by
      have hsub : z - z' = 2 * (v p * fourier (1 : ℤ) (ω q₀)).re := by
        dsimp only [z, z']; rw [hŶ_flip ω]; ring
      rw [hsub, abs_mul, abs_of_pos two_pos]
      refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
      rw [norm_mul, hf1, mul_one]
    have hderiv_bd : ∃ ξ : ℝ, |ξ - z| ≤ 2 * ‖v p‖ ∧
        |P.eval z - P.eval z'| ≤ 2 * ‖v p‖ * |P.derivative.eval ξ| := by
      rcases lt_trichotomy z z' with hlt | heq | hgt
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x)
          (fun x => P.derivative.eval x) hlt P.continuous.continuousOn
          (fun x _ => P.hasDerivAt x)
        refine ⟨ξ, ?_, ?_⟩
        · rw [abs_le]; constructor <;> linarith [hξ_mem.1, hξ_mem.2, (abs_le.mp hdiff_le).1, (abs_le.mp hdiff_le).2]
        · have hne : z' - z ≠ 0 := by linarith
          have hval : P.eval z' - P.eval z = P.derivative.eval ξ * (z' - z) := by
            rw [hξ_eq]; field_simp [hne]
          rw [abs_sub_comm, hval, abs_mul, abs_sub_comm]
          exact (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)).trans_eq (mul_comm _ _)
      · refine ⟨z, by simp [norm_nonneg], by rw [heq, sub_self, abs_zero]; positivity⟩
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x)
          (fun x => P.derivative.eval x) hgt P.continuous.continuousOn
          (fun x _ => P.hasDerivAt x)
        refine ⟨ξ, ?_, ?_⟩
        · rw [abs_le]; constructor <;> linarith [hξ_mem.1, hξ_mem.2, (abs_le.mp hdiff_le).1, (abs_le.mp hdiff_le).2]
        · have hne : z - z' ≠ 0 := by linarith
          have hval : P.eval z - P.eval z' = P.derivative.eval ξ * (z - z') := by
            rw [hξ_eq]; field_simp [hne]
          rw [hval, abs_mul]
          exact (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)).trans_eq (mul_comm _ _)
    obtain ⟨ξ, hξ_dist, hP_mvt⟩ := hderiv_bd
    have hlem := f141_lemma31_bernstein_deriv hΔ hX ξ
    have h1 : (if ξ ∈ Set.Icc (-2 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 2 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) ≤
        (if z ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) := by
      split_ifs with hξm hzm
      · exact le_rfl
      · exfalso; apply hzm
        have hd := abs_le.mp (hξ_dist.trans hstep)
        exact ⟨by linarith [hξm.1, hd.1, hd.2], by linarith [hξm.2, hd.1, hd.2]⟩
      · positivity
      · exact le_rfl
    have h2 : (if |ξ| ≤ X then 2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) else 0) ≤
        2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) := by
      split_ifs
      · exact le_rfl
      · positivity
    have h3 : (if X < |ξ| then 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * |ξ|) else 0) ≤
        (if X - 1 < |z| then
          16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * (|z| + 1)) else 0) := by
      split_ifs with hξX hzX
      · have hξ_abs : |ξ| ≤ |z| + 1 := by
          have := abs_sub_abs_le_abs_sub ξ z
          linarith [hξ_dist.trans (hstep.trans hΔ4_le1)]
        gcongr
      · exfalso; apply hzX
        have := abs_sub_abs_le_abs_sub ξ z
        linarith [hξ_dist.trans (hstep.trans hΔ4_le1)]
      · positivity
      · exact le_rfl
    rw [abs_mul]
    calc |P.eval z - P.eval z'| * |(fourier (1 : ℤ) (ω q₀)).re|
        ≤ |P.eval z - P.eval z'| * 1 := mul_le_mul_of_nonneg_left hre1 (abs_nonneg _)
      _ = |P.eval z - P.eval z'| := mul_one _
      _ ≤ 2 * ‖v p‖ * |P.derivative.eval ξ| := hP_mvt
      _ ≤ 2 * ‖v p‖ * _ := mul_le_mul_of_nonneg_left (by linarith [hlem, h1, h2, h3]) (by positivity)
  have hI1_int : Integrable
      (fun ω : SteinhausSpace M =>
        if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0)
      (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M |
        Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))} :=
      measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
    exact ((integrable_const (1 : ℝ)).indicator hm).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hI3_int : Integrable
      (fun ω : SteinhausSpace M =>
        if X - 1 < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * (|Ŷ ω - u| + 1)) else 0)
      (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M | X - 1 < |Ŷ ω - u|} :=
      measurableSet_Ioi.preimage (hŶ_cont.sub continuous_const).abs.measurable
    have hc : Integrable (fun ω : SteinhausSpace M => Real.exp (4 * Real.pi * Δ ^ 8 * (|Ŷ ω - u| + 1)))
        (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul
        ((hŶ_cont.sub continuous_const).abs.add continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hc.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hRHS_eq : ∀ ω : SteinhausSpace M,
      (if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) +
        2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
        (if X - 1 < |Ŷ ω - u| then
          16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * (|Ŷ ω - u| + 1)) else 0) =
      800 * Δ ^ 12 * (if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) +
        2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
        16 * Real.pi * Δ ^ 40 *
          (if X - 1 < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * (|Ŷ ω - u| + 1)) else 0) := fun ω => by
    split_ifs <;> ring
  have hR_int1 : Integrable (fun ω =>
      800 * Δ ^ 12 * (if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) +
        2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2)) (steinhausMeasure M) :=
    (hI1_int.const_mul _).add (integrable_const _)
  have hR_int : Integrable (fun ω =>
      800 * Δ ^ 12 * (if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) +
        2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
        16 * Real.pi * Δ ^ 40 *
          (if X - 1 < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * (|Ŷ ω - u| + 1)) else 0))
      (steinhausMeasure M) := hR_int1.add (hI3_int.const_mul _)
  have hLHS_int : Integrable (fun ω =>
      |(P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re|)
      (steinhausMeasure M) :=
    ((((P.continuous.comp (hŶ_cont.sub continuous_const)).sub
        (P.continuous.comp ((hŶ_cont.comp hflip_cont).sub continuous_const))).mul
      (Complex.continuous_re.comp ((fourier (1 : ℤ)).continuous.comp (continuous_apply q₀)))).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := MeasureTheory.integral_mono hLHS_int (hR_int.const_mul (2 * ‖v p‖)) fun ω => by
    rw [← hRHS_eq ω]; exact hpt ω
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add hR_int1 (hI3_int.const_mul _),
    MeasureTheory.integral_add (hI1_int.const_mul _) (integrable_const _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const, probReal_univ, one_smul] at hmono
  have habs_int : |2 * ∫ ω, g ω ∂(steinhausMeasure M)| ≤
      ∫ ω, |(P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re|
        ∂(steinhausMeasure M) := by
    rw [h2int]
    exact MeasureTheory.norm_integral_le_integral_norm
      (fun ω => (P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)) * (fourier (1 : ℤ) (ω q₀)).re)
  rw [abs_mul, abs_of_pos two_pos] at habs_int
  dsimp only [g] at habs_int
  linarith

/-! ## 2. Hoeffding Exponential Tail Bound & Single-Block Bump Expectation Bound -/

/-- **Hoeffding Exponential Tail Bound for Steinhaus Prime Sums:**
For any `S ⊆ primesUpTo M`, `v : ℕ → ℂ`, `R : ℝ`, `u : ℝ`, `lam0 : ℝ`, `a ≥ 0`:
`E_r[1_{|Ŷ - u| > R} * exp(lam0 * |Ŷ - u|)] ≤ 2 * exp((lam0 + a) * |u| - a * R + (lam0 + a)² / 2 * ∑_{p ∈ S} ‖v p‖²)`. -/
theorem steinhaus_exp_tail_bound {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v : ℕ → ℂ) (u R : ℝ) {lam0 a : ℝ} (ha : 0 ≤ a) :
    let Ŷ := steinhausPrimeRealSum M S hS v
    let V := ∑ p ∈ S, ‖v p‖ ^ 2
    ∫ ω : SteinhausSpace M,
        (if R < |Ŷ ω - u| then Real.exp (lam0 * |Ŷ ω - u|) else 0) ∂(steinhausMeasure M) ≤
      2 * Real.exp ((lam0 + a) * |u| - a * R + (lam0 + a) ^ 2 / 2 * V) := by
  intro Ŷ V
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeRealSum S hS v
  have hŶ_eq : Ŷ = fun ω => ∑ p ∈ S.attach, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hS p.2⟩)).re := by
    ext ω; unfold Ŷ steinhausPrimeRealSum steinhausPrimeBlockSum; simp only [zero_mul, add_zero, Complex.re_sum]
  set t := lam0 + a
  have hpt : ∀ ω : SteinhausSpace M,
      (if R < |Ŷ ω - u| then Real.exp (lam0 * |Ŷ ω - u|) else 0) ≤
        Real.exp (-a * R) * (Real.exp (t * |u|) * (Real.exp (t * Ŷ ω) + Real.exp (-t * Ŷ ω))) := fun ω => by
    by_cases hR : R < |Ŷ ω - u|
    · simp only [hR, ↓reduceIte]
      have h1 : lam0 * |Ŷ ω - u| ≤ -a * R + t * |Ŷ ω - u| := by dsimp only [t]; nlinarith
      have h2 : Real.exp (lam0 * |Ŷ ω - u|) ≤ Real.exp (-a * R) * Real.exp (t * |Ŷ ω - u|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h1
      have h3 : Real.exp (t * |Ŷ ω - u|) ≤ Real.exp (t * |u|) * (Real.exp (t * Ŷ ω) + Real.exp (-t * Ŷ ω)) := by
        have habs_tri : |Ŷ ω - u| ≤ |Ŷ ω| + |u| := by have := abs_sub (Ŷ ω) u; linarith
        rcases le_total 0 t with ht0 | ht0
        · have hle : Real.exp (t * |Ŷ ω - u|) ≤ Real.exp (t * |u|) * Real.exp (t * |Ŷ ω|) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          have hpm : Real.exp (t * |Ŷ ω|) ≤ Real.exp (t * Ŷ ω) + Real.exp (-t * Ŷ ω) := by
            rcases le_total 0 (Ŷ ω) with h0 | h0
            · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-t * Ŷ ω)]
            · rw [abs_of_nonpos h0, show t * -(Ŷ ω) = -t * Ŷ ω by ring]
              linarith [Real.exp_pos (t * Ŷ ω)]
          exact hle.trans (mul_le_mul_of_nonneg_left hpm (Real.exp_pos _).le)
        · have hle : t * |Ŷ ω - u| ≤ t * |u| + max (t * Ŷ ω) (-t * Ŷ ω) := by
            have h3' : |u| ≤ |Ŷ ω - u| + |Ŷ ω| := by
              have h := abs_sub_abs_le_abs_sub u (Ŷ ω); rw [abs_sub_comm] at h; linarith
            have h4 : -t * |Ŷ ω| ≤ max (t * Ŷ ω) (-t * Ŷ ω) := by
              rcases le_total 0 (Ŷ ω) with h0 | h0
              · rw [abs_of_nonneg h0]; exact le_max_right _ _
              · rw [abs_of_nonpos h0, show -t * -(Ŷ ω) = t * Ŷ ω by ring]; exact le_max_left _ _
            nlinarith
          have hpm : Real.exp (max (t * Ŷ ω) (-t * Ŷ ω)) ≤ Real.exp (t * Ŷ ω) + Real.exp (-t * Ŷ ω) := by
            rcases le_total (t * Ŷ ω) (-t * Ŷ ω) with h | h
            · rw [max_eq_right h]; linarith [Real.exp_pos (t * Ŷ ω)]
            · rw [max_eq_left h]; linarith [Real.exp_pos (-t * Ŷ ω)]
          calc Real.exp (t * |Ŷ ω - u|)
              ≤ Real.exp (t * |u| + max (t * Ŷ ω) (-t * Ŷ ω)) := Real.exp_le_exp.mpr hle
            _ = Real.exp (t * |u|) * Real.exp (max (t * Ŷ ω) (-t * Ŷ ω)) := Real.exp_add _ _
            _ ≤ Real.exp (t * |u|) * (Real.exp (t * Ŷ ω) + Real.exp (-t * Ŷ ω)) :=
                mul_le_mul_of_nonneg_left hpm (Real.exp_pos _).le
      exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
    · simp only [hR, ↓reduceIte]; positivity
  have hL_int : Integrable (fun ω => if R < |Ŷ ω - u| then Real.exp (lam0 * |Ŷ ω - u|) else 0)
      (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M | R < |Ŷ ω - u|} :=
      measurableSet_Ioi.preimage (hŶ_cont.sub continuous_const).abs.measurable
    have hc : Integrable (fun ω => Real.exp (lam0 * |Ŷ ω - u|)) (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul (hŶ_cont.sub continuous_const).abs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hc.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hp_int : Integrable (fun ω => Real.exp (t * Ŷ ω)) (steinhausMeasure M) :=
    (Real.continuous_exp.comp (continuous_const.mul hŶ_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm_int : Integrable (fun ω => Real.exp (-t * Ŷ ω)) (steinhausMeasure M) :=
    (Real.continuous_exp.comp (continuous_const.mul hŶ_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_int : Integrable (fun ω => Real.exp (t * Ŷ ω) + Real.exp (-t * Ŷ ω)) (steinhausMeasure M) :=
    hp_int.add hm_int
  have hmono := MeasureTheory.integral_mono hL_int ((hsum_int.const_mul _).const_mul _) hpt
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add hp_int hm_int] at hmono
  have hmgf : ∀ s : ℝ, ∫ ω : SteinhausSpace M, Real.exp (s * Ŷ ω) ∂(steinhausMeasure M) ≤
      Real.exp ((s ^ 2 / 2) * V) := fun s => by
    rw [hŶ_eq]
    exact steinhaus_hoeffding_mgf_bound S hS (fun p x => (v p * fourier (1 : ℤ) x).re) (fun p => ‖v p‖)
      (fun p _ => Complex.continuous_re.comp (continuous_const.mul (fourier (1 : ℤ)).continuous))
      (fun _ _ => norm_nonneg _)
      (fun p _ => (haar_fourier_re_mean_and_var (v p)).1)
      (fun p _ x => (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul]
        have hf1 : ‖fourier (1 : ℤ) x‖ = 1 := by
          have h1 : ((‖fourier (1 : ℤ) x‖ ^ 2 : ℝ) : ℂ) = 1 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← fourier_neg, ← fourier_add]; simp
          have h2 : ‖fourier (1 : ℤ) x‖ ^ 2 = 1 := by exact_mod_cast h1
          nlinarith [norm_nonneg (fourier (1 : ℤ) x)]
        rw [hf1, mul_one])) s
  have h1 := hmgf t
  have h2 : ∫ ω : SteinhausSpace M, Real.exp (-t * Ŷ ω) ∂(steinhausMeasure M) ≤
      Real.exp ((t ^ 2 / 2) * V) := by simpa [neg_sq] using hmgf (-t)
  refine hmono.trans ?_
  calc Real.exp (-a * R) * (Real.exp (t * |u|) *
          ((∫ ω, Real.exp (t * Ŷ ω) ∂(steinhausMeasure M)) +
            ∫ ω, Real.exp (-t * Ŷ ω) ∂(steinhausMeasure M)))
      ≤ Real.exp (-a * R) * (Real.exp (t * |u|) *
          (Real.exp ((t ^ 2 / 2) * V) + Real.exp ((t ^ 2 / 2) * V))) := by gcongr
    _ = 2 * (Real.exp (-a * R) * Real.exp (t * |u|) * Real.exp ((t ^ 2 / 2) * V)) := by ring
    _ = 2 * Real.exp (t * |u| - a * R + t ^ 2 / 2 * V) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- **Single-Block Bump Expectation Upper Bound (`steinhaus_bump_expect_le`):**
For `S ⊆ primesUpTo M`, `Δ ≥ 10`, `X ≥ 1`, `u : ℝ`:
`E_r[P(Ŷ - u)] ≤ (1 + 5 e^{-Δ²/2}) P_r(Ŷ - u ∈ [-Δ⁻⁴, Δ⁻¹+Δ⁻⁴]) + e^{-Δ²} + 4 Δ³² E_r[1_{|Ŷ-u| > 2X} e^{4π Δ⁸ |Ŷ-u|}]`. -/
theorem steinhaus_bump_expect_le {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v : ℕ → ℂ) {Δ X : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) (u : ℝ) :
    let Ŷ := steinhausPrimeRealSum M S hS v
    let P := bfhBumpSq Δ X
    ∫ ω : SteinhausSpace M, P.eval (Ŷ ω - u) ∂(steinhausMeasure M) ≤
      (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
        (∫ ω : SteinhausSpace M,
          (if Ŷ ω - u ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0)
          ∂(steinhausMeasure M)) +
      Real.exp (-Δ ^ 2) +
      4 * Δ ^ 32 *
        (∫ ω : SteinhausSpace M,
          (if 2 * X < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0)
          ∂(steinhausMeasure M)) := by
  intro Ŷ P
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeRealSum S hS v
  have hpt : ∀ ω : SteinhausSpace M, P.eval (Ŷ ω - u) ≤
      (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
        (if Ŷ ω - u ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) +
      Real.exp (-Δ ^ 2) +
      4 * Δ ^ 32 *
        (if 2 * X < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0) := fun ω => by
    set z := Ŷ ω - u
    have hnn1 : 0 ≤ (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
        (if z ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) := by
      split_ifs <;> positivity
    have hnn2 : 0 ≤ Real.exp (-Δ ^ 2) := (Real.exp_pos _).le
    have hnn3 : 0 ≤ 4 * Δ ^ 32 *
        (if 2 * X < |z| then Real.exp (4 * Real.pi * Δ ^ 8 * |z|) else 0) := by
      split_ifs <;> positivity
    by_cases hz2X : |z| ≤ 2 * X
    · by_cases hmem : z ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
      · have hle := bfhBumpSq_le_one_add_exp hΔ hX hz2X
        simp only [hmem, ↓reduceIte, mul_one]; linarith
      · have hle := (bfhBumpSq_off_support_le hΔ hX hz2X hmem).2
        linarith
    · have hgt : 2 * X < |z| := lt_of_not_ge hz2X
      have hD := bfhBumpPoly_global_bound (X := X) hΔ z
      have hP : P.eval z = ((bfhBumpPoly Δ X).eval z) ^ 2 := by
        dsimp only [P, bfhBumpSq]; rw [Polynomial.eval_pow]
      have hsq : P.eval z ≤ 4 * Δ ^ 32 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) := by
        rw [hP, ← sq_abs]
        calc |(bfhBumpPoly Δ X).eval z| ^ 2
            ≤ (2 * Δ ^ 16 * Real.exp (2 * Real.pi * Δ ^ 8 * |z|)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hD 2
          _ = 4 * Δ ^ 32 * (Real.exp (2 * Real.pi * Δ ^ 8 * |z|) * Real.exp (2 * Real.pi * Δ ^ 8 * |z|)) := by ring
          _ = 4 * Δ ^ 32 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) := by
              rw [← Real.exp_add]; congr 2; ring
      simp only [hgt, ↓reduceIte]; linarith
  have hI1 : Integrable (fun ω : SteinhausSpace M =>
      if Ŷ ω - u ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0)
      (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M |
        Ŷ ω - u ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))} :=
      measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
    exact ((integrable_const (1 : ℝ)).indicator hm).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hI3 : Integrable (fun ω : SteinhausSpace M =>
      if 2 * X < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0)
      (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M | 2 * X < |Ŷ ω - u|} :=
      measurableSet_Ioi.preimage (hŶ_cont.sub continuous_const).abs.measurable
    have hc : Integrable (fun ω : SteinhausSpace M => Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|))
        (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul (hŶ_cont.sub continuous_const).abs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hc.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hL : Integrable (fun ω => P.eval (Ŷ ω - u)) (steinhausMeasure M) :=
    (P.continuous.comp (hŶ_cont.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR1 : Integrable (fun ω =>
      (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
        (if Ŷ ω - u ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) +
      Real.exp (-Δ ^ 2)) (steinhausMeasure M) := (hI1.const_mul _).add (integrable_const _)
  have hR : Integrable (fun ω =>
      (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
        (if Ŷ ω - u ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) +
      Real.exp (-Δ ^ 2) +
      4 * Δ ^ 32 *
        (if 2 * X < |Ŷ ω - u| then Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0))
      (steinhausMeasure M) := hR1.add (hI3.const_mul _)
  have hmono := MeasureTheory.integral_mono hL hR hpt
  rw [MeasureTheory.integral_add hR1 (hI3.const_mul _),
    MeasureTheory.integral_add (hI1.const_mul _) (integrable_const _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const, probReal_univ, one_smul] at hmono
  exact hmono

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Hoeffding exponential tail bound on `{2}` at `v 2 = 1, u = 0, R = 1, lam0 = 1, a = 1`. -/
example :
    ∫ ω : SteinhausSpace 2,
        (if (1 : ℝ) < |steinhausPrimeRealSum 2 {2}
            (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
            (fun _ => 1) ω - 0|
          then Real.exp (1 * |steinhausPrimeRealSum 2 {2}
            (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
            (fun _ => 1) ω - 0|) else 0) ∂(steinhausMeasure 2) ≤
      2 * Real.exp ((1 + 1) * |(0 : ℝ)| - 1 * 1 + (1 + 1) ^ 2 / 2 * ∑ p ∈ ({2} : Finset ℕ), ‖(1 : ℂ)‖ ^ 2) :=
  steinhaus_exp_tail_bound {2}
    (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
    (fun _ => 1) 0 1 (lam0 := 1) (a := 1) zero_le_one

end MicroWindow.Localization
