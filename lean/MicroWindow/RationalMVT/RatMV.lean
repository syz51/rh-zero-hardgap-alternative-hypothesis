/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.RatDefs
import MicroWindow.Core
import FormalMath.MV.Final
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# companion Theorem 3(1) — Unconditional Rational Montgomery–Vaughan Mean-Value Theorem

100% pure-Mathlib proof of Proposition 1.1 / Theorem 3(1) of `companion` (`this-series`),
combining `F141MicroWindow.rational_mv_frequency_gap_lb` (`1 / (X₁ X₂) ≤ |log r₁ - log r₂|`)
with `Zeta23.MV.mvDiag_thirteen` (`MVDiag 13`):
- `rational_mv_integral_bound`:
  `|(∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖²) - T * ratDiag X₁ X₂ c| ≤ 26 * (X₁ * X₂) * ratDiag X₁ X₂ c`.
- `rational_mv_mvt`:
  `|(1 / T) * (∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖²) - ratDiag X₁ X₂ c| ≤ 26 * ((X₁ * X₂) / T) * ratDiag X₁ X₂ c`
  for all `1 ≤ X₁`, `1 ≤ X₂`, `0 < T`, and arbitrary `c : ℕ × ℕ → ℂ`.
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate
open Complex Real Finset MeasureTheory Set

namespace MicroWindow.RationalMVT

noncomputable section

private lemma integral_exp_neg_mul_I {ω : ℝ} (hω : ω ≠ 0) (T : ℝ) :
    ∫ t in T..(2 * T), Complex.exp (-((t * ω : ℝ) : ℂ) * Complex.I) =
      Complex.I * (Complex.exp (-((2 * T * ω : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((T * ω : ℝ) : ℂ) * Complex.I)) / (ω : ℂ) := by
  let k : ℂ := -((ω : ℂ) * Complex.I)
  have hk : k ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero)
  have hprim : ∀ t ∈ uIcc T (2 * T),
      HasDerivAt (fun u : ℝ => Complex.exp (k * (u : ℂ)) / k) (Complex.exp (k * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => k * (u : ℂ)) k t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul k
    convert (h1.cexp).div_const k using 1; field_simp [hk]
  have heq : (fun t : ℝ => Complex.exp (-((t * ω : ℝ) : ℂ) * Complex.I)) =
      fun t : ℝ => Complex.exp (k * (t : ℂ)) := by
    ext t; congr 1; dsimp only [k]; push_cast; ring
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable T (2 * T))]
  have h2T : k * ((2 * T : ℝ) : ℂ) = -((2 * T * ω : ℝ) : ℂ) * Complex.I := by
    dsimp only [k]; push_cast; ring
  have hT : k * (T : ℂ) = -((T * ω : ℝ) : ℂ) * Complex.I := by
    dsimp only [k]; push_cast; ring
  rw [h2T, hT]
  dsimp only [k]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  set E : ℂ := Complex.exp (-((2 * T * ω : ℝ) : ℂ) * Complex.I) -
    Complex.exp (-((T * ω : ℝ) : ℂ) * Complex.I)
  rw [show Complex.exp (-((2 * T * ω : ℝ) : ℂ) * Complex.I) / -((ω : ℂ) * Complex.I) -
      Complex.exp (-((T * ω : ℝ) : ℂ) * Complex.I) / -((ω : ℂ) * Complex.I) =
      E / -((ω : ℂ) * Complex.I) by rw [sub_div]]
  field_simp [hωc, Complex.I_ne_zero]
  linear_combination -E * hI

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (T : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume T (2 * T)) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume T (2 * T) ∧
      ∫ t in T..(2 * T), (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in T..(2 * T), f i t := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨intervalIntegrable_const, by simp⟩
  | cons a t ha ih =>
      obtain ⟨ht_int, ht_eq⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
      have ha_int := hf a (Finset.mem_cons_self a t)
      simp_rw [Finset.sum_cons]
      exact ⟨ha_int.add ht_int, by rw [intervalIntegral.integral_add ha_int ht_int, ht_eq]⟩

/-- **Unconditional Rational Montgomery–Vaughan Integral Bound:**
For all `1 ≤ X₁`, `1 ≤ X₂`, all `T : ℝ`, and arbitrary `c : ℕ × ℕ → ℂ`,
`|(∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖²) - T * ratDiag X₁ X₂ c| ≤ 26 * (X₁ * X₂) * ratDiag X₁ X₂ c`. -/
theorem rational_mv_integral_bound {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂)
    (T : ℝ) (c : ℕ × ℕ → ℂ) :
    |(∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2) - T * ratDiag X₁ X₂ c| ≤
      26 * ((X₁ : ℝ) * (X₂ : ℝ)) * ratDiag X₁ X₂ c := by
  let ι := {r : ℕ × ℕ // r ∈ ratSet X₁ X₂}
  let freq : ι → ℝ := fun r => Real.log (ratVal r.1)
  let δ : ι → ℝ := fun _ => (1 : ℝ) / ((X₁ : ℝ) * (X₂ : ℝ))
  have hX₁pos : (0 : ℝ) < (X₁ : ℝ) := by exact_mod_cast (by omega : 0 < X₁)
  have hX₂pos : (0 : ℝ) < (X₂ : ℝ) := by exact_mod_cast (by omega : 0 < X₂)
  have hδ_pos : ∀ r : ι, 0 < δ r := fun _ => by dsimp only [δ]; positivity
  have hfreq_inj : Function.Injective freq := fun r₁ r₂ h =>
    Subtype.ext (log_ratVal_injOn X₁ X₂ r₁.2 r₂.2 h)
  have hsep : ∀ r₁ r₂ : ι, r₁ ≠ r₂ → δ r₁ ≤ |freq r₁ - freq r₂| := fun r₁ r₂ hne => by
    have hne_val : r₁.1 ≠ r₂.1 := fun h => hne (Subtype.ext h)
    have hcross : r₁.1.1 * r₂.1.2 ≠ r₂.1.1 * r₁.1.2 := fun h =>
      hne_val ((coprime_cross_mul_eq_iff (ratSet_coprime r₁.2) (ratSet_coprime r₂.2)).mp h)
    exact F141MicroWindow.rational_mv_frequency_gap_lb
      r₁.1.1 r₂.1.1 r₁.1.2 r₂.1.2 X₁ X₂
      (ratSet_pos_fst r₁.2) (ratSet_pos_fst r₂.2)
      (ratSet_pos_snd r₁.2) (ratSet_pos_snd r₂.2)
      (ratSet_le_fst r₁.2) (ratSet_le_fst r₂.2)
      (ratSet_le_snd r₁.2) (ratSet_le_snd r₂.2)
      hcross
  -- Rewrite sums over `ratSet X₁ X₂` as sums over `ι`
  have hpoly_eq : ∀ t : ℝ, ratPoly X₁ X₂ c t =
      ∑ r : ι, c r.1 * Complex.exp (-((t * freq r : ℝ) : ℂ) * Complex.I) := fun t => by
    rw [ratPoly_eq_exp_sum, ← Finset.sum_attach (ratSet X₁ X₂)]
    rfl
  have hdiag_eq : ratDiag X₁ X₂ c = ∑ r : ι, ‖c r.1‖ ^ 2 := by
    unfold ratDiag
    rw [← Finset.sum_attach (ratSet X₁ X₂)]
    rfl
  -- Expand `‖ratPoly‖²` as a double sum over `ι`
  have hexp : ∀ t : ℝ, ((‖ratPoly X₁ X₂ c t‖ ^ 2 : ℝ) : ℂ) =
      ∑ r₁ : ι, ∑ r₂ : ι, (c r₁.1 * starRingEnd ℂ (c r₂.1)) *
        Complex.exp (-((t * (freq r₁ - freq r₂) : ℝ) : ℂ) * Complex.I) := fun t => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hpoly_eq t, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, neg_neg]
    have hmul : c r₁.1 * Complex.exp (-(((t * freq r₁ : ℝ) : ℂ) * Complex.I)) *
        (starRingEnd ℂ (c r₂.1) * Complex.exp (((t * freq r₂ : ℝ) : ℂ) * Complex.I)) =
        (c r₁.1 * starRingEnd ℂ (c r₂.1)) *
          (Complex.exp (-(((t * freq r₁ : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((t * freq r₂ : ℝ) : ℂ) * Complex.I)) := by ring
    rw [hmul, ← Complex.exp_add]; congr 2; push_cast; ring
  have hint_c : (((∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ r₁ : ι, ∑ r₂ : ι, (c r₁.1 * starRingEnd ℂ (c r₂.1)) *
        ∫ t in T..(2 * T), Complex.exp (-((t * (freq r₁ - freq r₂) : ℝ) : ℂ) * Complex.I) := by
    have hterm : ∀ r₁ r₂ : ι, IntervalIntegrable (fun t : ℝ => (c r₁.1 * starRingEnd ℂ (c r₂.1)) *
        Complex.exp (-((t * (freq r₁ - freq r₂) : ℝ) : ℂ) * Complex.I)) volume T (2 * T) :=
      fun r₁ r₂ =>
        (continuous_const.mul (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul
            continuous_const))).intervalIntegrable T (2 * T)
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hexp]
    refine (intervalIntegral_finset_sum Finset.univ
      (fun r₁ t => ∑ r₂ : ι, (c r₁.1 * starRingEnd ℂ (c r₂.1)) *
        Complex.exp (-((t * (freq r₁ - freq r₂) : ℝ) : ℂ) * Complex.I)) T
      (fun r₁ _ => (intervalIntegral_finset_sum Finset.univ _ T (fun r₂ _ => hterm r₁ r₂)).1)).2.trans ?_
    refine Finset.sum_congr rfl fun r₁ _ =>
      (intervalIntegral_finset_sum Finset.univ _ T (fun r₂ _ => hterm r₁ r₂)).2.trans ?_
    exact Finset.sum_congr rfl fun r₂ _ => intervalIntegral.integral_const_mul _ _
  -- Split diagonal (`r₁ = r₂`) and off-diagonal (`r₁ ≠ r₂`)
  let x2T : ι → ℂ := fun r => c r.1 * Complex.exp (-((2 * T * freq r : ℝ) : ℂ) * Complex.I)
  let xT : ι → ℂ := fun r => c r.1 * Complex.exp (-((T * freq r : ℝ) : ℂ) * Complex.I)
  have hdiff_eq : (((∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2) - T * ratDiag X₁ X₂ c : ℝ) : ℂ) =
      Complex.I * (∑ r₁ : ι, ∑ r₂ : ι,
        if r₁ = r₂ then (0 : ℂ) else x2T r₁ * starRingEnd ℂ (x2T r₂) / ((freq r₁ - freq r₂ : ℝ) : ℂ)) -
      Complex.I * (∑ r₁ : ι, ∑ r₂ : ι,
        if r₁ = r₂ then (0 : ℂ) else xT r₁ * starRingEnd ℂ (xT r₂) / ((freq r₁ - freq r₂ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, hint_c, hdiag_eq, Complex.ofReal_mul, Complex.ofReal_sum]
    conv_lhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hdiag_term : (T : ℂ) * ((‖c r₁.1‖ ^ 2 : ℝ) : ℂ) =
        ∑ r₂ : ι, if r₁ = r₂ then (c r₁.1 * starRingEnd ℂ (c r₂.1)) *
          ∫ t in T..(2 * T), Complex.exp (-((t * (freq r₁ - freq r₂) : ℝ) : ℂ) * Complex.I) else 0 := by
      rw [Finset.sum_ite_eq Finset.univ r₁]
      simp only [Finset.mem_univ, ↓reduceIte, sub_self, mul_zero, Complex.ofReal_zero, neg_zero,
        zero_mul, Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hdiag_term, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    by_cases h12 : r₁ = r₂
    · subst h12; simp
    · simp only [h12, ↓reduceIte, sub_zero]
      have hω : freq r₁ - freq r₂ ≠ 0 := sub_ne_zero.mpr fun h => h12 (hfreq_inj h)
      rw [integral_exp_neg_mul_I hω T]
      dsimp only [x2T, xT]
      simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, neg_mul, neg_neg]
      have he1 : Complex.exp (-(((2 * T * (freq r₁ - freq r₂) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-(((2 * T * freq r₁ : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((2 * T * freq r₂ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (-(((T * (freq r₁ - freq r₂) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-(((T * freq r₁ : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((T * freq r₂ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he1, he2]; ring
  -- Apply `Zeta23.MV.mvDiag_thirteen` to `x2T` and `xT`
  have hmv2T := Zeta23.MV.mvDiag_thirteen ι freq δ x2T hfreq_inj hδ_pos hsep
  have hmvT := Zeta23.MV.mvDiag_thirteen ι freq δ xT hfreq_inj hδ_pos hsep
  have hN2_eq : ∀ (y : ι → ℂ), (∀ r, ‖y r‖ = ‖c r.1‖) →
      ∑ r : ι, ‖y r‖ ^ 2 / δ r = ((X₁ : ℝ) * (X₂ : ℝ)) * ratDiag X₁ X₂ c := fun y hy => by
    rw [hdiag_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hy r]; dsimp only [δ]; field_simp
  have hN2_2T := hN2_eq x2T fun r => by
    dsimp only [x2T]
    rw [norm_mul,
      show -((2 * T * freq r : ℝ) : ℂ) * Complex.I = ((-(2 * T * freq r) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hN2_T := hN2_eq xT fun r => by
    dsimp only [xT]
    rw [norm_mul,
      show -((T * freq r : ℝ) : ℂ) * Complex.I = ((-(T * freq r) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hN2_2T] at hmv2T
  rw [hN2_T] at hmvT
  have habs : |(∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2) - T * ratDiag X₁ X₂ c| =
      ‖(((∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2) - T * ratDiag X₁ X₂ c : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hdiff_eq]
  have htri := norm_sub_le
    (Complex.I * (∑ r₁ : ι, ∑ r₂ : ι,
      if r₁ = r₂ then (0 : ℂ) else x2T r₁ * starRingEnd ℂ (x2T r₂) / ((freq r₁ - freq r₂ : ℝ) : ℂ)))
    (Complex.I * (∑ r₁ : ι, ∑ r₂ : ι,
      if r₁ = r₂ then (0 : ℂ) else xT r₁ * starRingEnd ℂ (xT r₂) / ((freq r₁ - freq r₂ : ℝ) : ℂ)))
  rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul] at htri
  linarith

/-- **Theorem 3(1) (`companion` Prop. 1.1 — Unconditional Rational Montgomery–Vaughan MVT):**
For all `1 ≤ X₁`, `1 ≤ X₂`, all `T > 0`, and arbitrary `c : ℕ × ℕ → ℂ`,
`|(1 / T) * ∫_T^{2T} |H(t)|² dt - C₂| ≤ 26 * ((X₁ * X₂) / T) * C₂`. -/
theorem rational_mv_mvt {X₁ X₂ : ℕ} (hX₁ : 1 ≤ X₁) (hX₂ : 1 ≤ X₂)
    {T : ℝ} (hT : 0 < T) (c : ℕ × ℕ → ℂ) :
    |(1 / T) * (∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2) - ratDiag X₁ X₂ c| ≤
      26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T) * ratDiag X₁ X₂ c := by
  have hbd := rational_mv_integral_bound hX₁ hX₂ T c
  have hlhs : (1 / T) * (∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2) - ratDiag X₁ X₂ c =
      ((∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2) - T * ratDiag X₁ X₂ c) / T := by
    field_simp [hT.ne']
  rw [hlhs, abs_div, abs_of_pos hT]
  calc |(∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2) - T * ratDiag X₁ X₂ c| / T
      ≤ (26 * ((X₁ : ℝ) * (X₂ : ℝ)) * ratDiag X₁ X₂ c) / T :=
        div_le_div_of_nonneg_right hbd hT.le
    _ = 26 * (((X₁ : ℝ) * (X₂ : ℝ)) / T) * ratDiag X₁ X₂ c := by ring

/-- Existential form of Theorem 3(1) with explicit absolute constant `C_MV = 26 > 0`. -/
theorem rational_mv_mvt_exists :
    ∃ C_MV : ℝ, 0 < C_MV ∧ ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
      1 ≤ X₁ → 1 ≤ X₂ → 0 < T →
      |(1 / T) * (∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c t‖ ^ 2) - ratDiag X₁ X₂ c| ≤
        C_MV * (((X₁ : ℝ) * (X₂ : ℝ)) / T) * ratDiag X₁ X₂ c :=
  ⟨26, by norm_num, fun _ _ _ c hX₁ hX₂ hT => rational_mv_mvt hX₁ hX₂ hT c⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Theorem 3(1) instantiated at `X₁ = 3, X₂ = 2, T = 100` with
genuine nonzero complex coefficients `c (1, 1) = 1`, `c (3, 2) = I`. -/
example :
    |(1 / (100 : ℝ)) * (∫ t in (100 : ℝ)..(2 * 100),
        ‖ratPoly 3 2 (fun r => if r = (1, 1) then 1 else if r = (3, 2) then Complex.I else 0) t‖ ^ 2) -
      ratDiag 3 2 (fun r => if r = (1, 1) then 1 else if r = (3, 2) then Complex.I else 0)| ≤
      26 * (((3 : ℝ) * (2 : ℝ)) / 100) *
        ratDiag 3 2 (fun r => if r = (1, 1) then 1 else if r = (3, 2) then Complex.I else 0) :=
  rational_mv_mvt (X₁ := 3) (X₂ := 2) (by norm_num) (by norm_num) (by norm_num) _

end MicroWindow.RationalMVT
