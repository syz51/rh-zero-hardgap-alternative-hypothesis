/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BlockRatPoly
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# companion Large-Λ — Steinhaus Primitives, Disjoint Grid & Prime-Shift MVT for `primeBlockSum`
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate Classical
open Complex Real Finset MeasureTheory Set Polynomial
open MicroWindow.RationalMVT
open MicroWindow.Localization

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 2. Continuity, Support, Exact Mean/Variance & MGF Bounds for `steinhausPrimeBlockSum` -/

lemma norm_fourier_int' (k : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier k x‖ = 1 := by
  have h1 : ((‖fourier k x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← fourier_neg, ← fourier_add]; simp
  have h2 : ‖fourier k x‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (fourier k x)]

lemma continuous_steinhausPrimeBlockSum {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) : Continuous (steinhausPrimeBlockSum M S hS v w) := by
  unfold steinhausPrimeBlockSum
  have hgen : ∀ s : Finset {p : ℕ // p ∈ S},
      Continuous (fun ω : SteinhausSpace M =>
        ∑ p ∈ s, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hS p.2⟩) +
          w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hS p.2⟩))) := fun s => by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a t _ ih =>
      simp_rw [Finset.sum_cons]
      exact ((continuous_const.mul ((fourier (1 : ℤ)).continuous.comp
          (continuous_apply (⟨a.1, hS a.2⟩ : {q : ℕ // q ∈ primesUpTo M})))).add
        (continuous_const.mul ((fourier (2 : ℤ)).continuous.comp
          (continuous_apply (⟨a.1, hS a.2⟩ : {q : ℕ // q ∈ primesUpTo M}))))).add ih
  exact Complex.continuous_re.comp (hgen S.attach)

lemma steinhausPrimeBlockSum_depends_on {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) : DependsOnPrimes M S (steinhausPrimeBlockSum M S hS v w) := by
  intro ω₁ ω₂ h
  unfold steinhausPrimeBlockSum
  congr 1; refine Finset.sum_congr rfl fun p _ => ?_
  rw [h ⟨p.1, hS p.2⟩ p.2]

/-- Exact mean `0` and variance `½ (‖v‖² + ‖w‖²)` of `(v e(x) + w e(2x)).re` under Haar measure. -/
lemma haar_primeBlock_mean_and_var (v w : ℂ) :
    let μ := @AddCircle.haarAddCircle (1 : ℝ) _
    (∫ x : AddCircle (1 : ℝ), (v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re ∂μ = 0) ∧
    (∫ x : AddCircle (1 : ℝ), ((v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re) ^ 2 ∂μ =
      (‖v‖ ^ 2 + ‖w‖ ^ 2) / 2) := by
  intro μ
  have hint_f : ∀ k : ℤ, Integrable (fun x : AddCircle (1 : ℝ) => fourier k x) μ := fun k =>
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ x : AddCircle (1 : ℝ), (v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re ∂μ = 0 := by
    have hcont : Continuous (fun x : AddCircle (1 : ℝ) => v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x) :=
      (continuous_const.mul (fourier (1 : ℤ)).continuous).add (continuous_const.mul (fourier (2 : ℤ)).continuous)
    have hint : Integrable (fun x : AddCircle (1 : ℝ) => v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x) μ :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomm := Complex.reCLM.integral_comp_comm hint
    have heq : ∫ x, (v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x) ∂μ = 0 := by
      rw [MeasureTheory.integral_add ((hint_f 1).const_mul v) ((hint_f 2).const_mul w),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_fourier_haarAddCircle, integral_fourier_haarAddCircle]
      simp
    change ∫ x, Complex.reCLM (v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x) ∂μ = 0
    rw [hcomm, heq, map_zero]
  refine ⟨hmean, ?_⟩
  have hpt : ∀ x : AddCircle (1 : ℝ),
      ((((v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re) ^ 2 : ℝ) : ℂ) =
      (1 / 4 : ℂ) * (v ^ 2 * fourier (2 : ℤ) x) +
      (1 / 4 : ℂ) * ((starRingEnd ℂ v) ^ 2 * fourier (-2 : ℤ) x) +
      (1 / 4 : ℂ) * (w ^ 2 * fourier (4 : ℤ) x) +
      (1 / 4 : ℂ) * ((starRingEnd ℂ w) ^ 2 * fourier (-4 : ℤ) x) +
      (1 / 2 : ℂ) * (v * w * fourier (3 : ℤ) x) +
      (1 / 2 : ℂ) * (starRingEnd ℂ v * starRingEnd ℂ w * fourier (-3 : ℤ) x) +
      (1 / 2 : ℂ) * (starRingEnd ℂ v * w * fourier (1 : ℤ) x) +
      (1 / 2 : ℂ) * (v * starRingEnd ℂ w * fourier (-1 : ℤ) x) +
      ((((‖v‖ ^ 2 + ‖w‖ ^ 2) / 2 : ℝ) : ℂ)) := fun x => by
    set e1 := fourier (1 : ℤ) x
    set e2 := fourier (2 : ℤ) x
    have hre_eq : (((v * e1 + w * e2).re : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (v * e1 + starRingEnd ℂ v * starRingEnd ℂ e1 +
          w * e2 + starRingEnd ℂ w * starRingEnd ℂ e2) := by
      have hc := Complex.add_conj (v * e1 + w * e2)
      simp only [map_add, map_mul] at hc
      push_cast at hc; linear_combination (1 / 2 : ℂ) * hc.symm
    have hce1 : starRingEnd ℂ e1 = fourier (-1 : ℤ) x := by rw [fourier_neg]
    have hce2 : starRingEnd ℂ e2 = fourier (-2 : ℤ) x := by rw [fourier_neg]
    have h11 : e1 * e1 = fourier (2 : ℤ) x := by rw [← fourier_add]; norm_num
    have h1n1 : e1 * fourier (-1 : ℤ) x = 1 := by rw [← fourier_add]; simp
    have hn1n1 : fourier (-1 : ℤ) x * fourier (-1 : ℤ) x = fourier (-2 : ℤ) x := by rw [← fourier_add]; norm_num
    have h22 : e2 * e2 = fourier (4 : ℤ) x := by rw [← fourier_add]; norm_num
    have h2n2 : e2 * fourier (-2 : ℤ) x = 1 := by rw [← fourier_add]; simp
    have hn2n2 : fourier (-2 : ℤ) x * fourier (-2 : ℤ) x = fourier (-4 : ℤ) x := by rw [← fourier_add]; norm_num
    have h12 : e1 * e2 = fourier (3 : ℤ) x := by rw [← fourier_add]; norm_num
    have hn1n2 : fourier (-1 : ℤ) x * fourier (-2 : ℤ) x = fourier (-3 : ℤ) x := by rw [← fourier_add]; norm_num
    have hn12 : fourier (-1 : ℤ) x * e2 = fourier (1 : ℤ) x := by rw [← fourier_add]; norm_num
    have h1n2 : e1 * fourier (-2 : ℤ) x = fourier (-1 : ℤ) x := by rw [← fourier_add]; norm_num
    have hnv : v * starRingEnd ℂ v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnw : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_pow, hre_eq, hce1, hce2]
    push_cast at hnv hnw ⊢
    linear_combination (1 / 4 : ℂ) * v ^ 2 * h11 + (1 / 4 : ℂ) * (starRingEnd ℂ v) ^ 2 * hn1n1 +
      (1 / 4 : ℂ) * w ^ 2 * h22 + (1 / 4 : ℂ) * (starRingEnd ℂ w) ^ 2 * hn2n2 +
      (1 / 2 : ℂ) * v * w * h12 + (1 / 2 : ℂ) * starRingEnd ℂ v * starRingEnd ℂ w * hn1n2 +
      (1 / 2 : ℂ) * starRingEnd ℂ v * w * hn12 + (1 / 2 : ℂ) * v * starRingEnd ℂ w * h1n2 +
      (1 / 2 : ℂ) * v * starRingEnd ℂ v * h1n1 + (1 / 2 : ℂ) * w * starRingEnd ℂ w * h2n2 +
      (1 / 2 : ℂ) * hnv + (1 / 2 : ℂ) * hnw
  have hc : ((∫ x : AddCircle (1 : ℝ), ((v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re) ^ 2 ∂μ : ℝ) : ℂ) =
      (((‖v‖ ^ 2 + ‖w‖ ^ 2) / 2 : ℝ) : ℂ) := by
    have hre_int : Integrable (fun x : AddCircle (1 : ℝ) => ((v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re) ^ 2) μ :=
      ((Complex.continuous_re.comp ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
        (continuous_const.mul (fourier (2 : ℤ)).continuous))).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hre_int]
    simp only [Complex.ofRealCLM_apply]
    have hint_t : ∀ (c : ℂ) (k : ℤ), Integrable (fun x : AddCircle (1 : ℝ) => c * fourier k x) μ :=
      fun c k => (hint_f k).const_mul c
    have hzero : ∀ (c : ℂ) (k : ℤ), k ≠ 0 → ∫ x : AddCircle (1 : ℝ), c * fourier k x ∂μ = 0 := by
      intro c k hk; rw [MeasureTheory.integral_const_mul, integral_fourier_haarAddCircle]; simp [hk]
    have heq_int : ∫ x : AddCircle (1 : ℝ),
        ((((v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re) ^ 2 : ℝ) : ℂ) ∂μ =
      ∫ x : AddCircle (1 : ℝ),
        ((((((((((1 / 4 : ℂ) * v ^ 2 * fourier (2 : ℤ) x +
         (1 / 4 : ℂ) * (starRingEnd ℂ v) ^ 2 * fourier (-2 : ℤ) x) +
         (1 / 4 : ℂ) * w ^ 2 * fourier (4 : ℤ) x) +
         (1 / 4 : ℂ) * (starRingEnd ℂ w) ^ 2 * fourier (-4 : ℤ) x) +
         (1 / 2 : ℂ) * (v * w) * fourier (3 : ℤ) x) +
         (1 / 2 : ℂ) * (starRingEnd ℂ v * starRingEnd ℂ w) * fourier (-3 : ℤ) x) +
         (1 / 2 : ℂ) * (starRingEnd ℂ v * w) * fourier (1 : ℤ) x) +
         (1 / 2 : ℂ) * (v * starRingEnd ℂ w) * fourier (-1 : ℤ) x) +
         ((((‖v‖ ^ 2 + ‖w‖ ^ 2) / 2 : ℝ) : ℂ)))) ∂μ :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hpt x]; ring)
    rw [heq_int]
    have hadd : ∀ {f g : AddCircle (1 : ℝ) → ℂ}, Integrable f μ → Integrable g μ →
        Integrable (fun x => f x + g x) μ := fun hf hg => hf.add hg
    have hi1 := hadd (hint_t ((1 / 4 : ℂ) * v ^ 2) 2) (hint_t ((1 / 4 : ℂ) * (starRingEnd ℂ v) ^ 2) (-2))
    have hi2 := hadd hi1 (hint_t ((1 / 4 : ℂ) * w ^ 2) 4)
    have hi3 := hadd hi2 (hint_t ((1 / 4 : ℂ) * (starRingEnd ℂ w) ^ 2) (-4))
    have hi4 := hadd hi3 (hint_t ((1 / 2 : ℂ) * (v * w)) 3)
    have hi5 := hadd hi4 (hint_t ((1 / 2 : ℂ) * (starRingEnd ℂ v * starRingEnd ℂ w)) (-3))
    have hi6 := hadd hi5 (hint_t ((1 / 2 : ℂ) * (starRingEnd ℂ v * w)) 1)
    have hi7 := hadd hi6 (hint_t ((1 / 2 : ℂ) * (v * starRingEnd ℂ w)) (-1))
    rw [MeasureTheory.integral_add hi7 (integrable_const _),
      MeasureTheory.integral_add hi6 (hint_t ((1 / 2 : ℂ) * (v * starRingEnd ℂ w)) (-1)),
      MeasureTheory.integral_add hi5 (hint_t ((1 / 2 : ℂ) * (starRingEnd ℂ v * w)) 1),
      MeasureTheory.integral_add hi4 (hint_t ((1 / 2 : ℂ) * (starRingEnd ℂ v * starRingEnd ℂ w)) (-3)),
      MeasureTheory.integral_add hi3 (hint_t ((1 / 2 : ℂ) * (v * w)) 3),
      MeasureTheory.integral_add hi2 (hint_t ((1 / 4 : ℂ) * (starRingEnd ℂ w) ^ 2) (-4)),
      MeasureTheory.integral_add hi1 (hint_t ((1 / 4 : ℂ) * w ^ 2) 4),
      MeasureTheory.integral_add (hint_t ((1 / 4 : ℂ) * v ^ 2) 2) (hint_t ((1 / 4 : ℂ) * (starRingEnd ℂ v) ^ 2) (-2)),
      hzero _ 2 (by decide), hzero _ (-2) (by decide), hzero _ 4 (by decide),
      hzero _ (-4) (by decide), hzero _ 3 (by decide), hzero _ (-3) (by decide),
      hzero _ 1 (by decide), hzero _ (-1) (by decide),
      MeasureTheory.integral_const, probReal_univ, one_smul]
    simp
  exact Complex.ofReal_injective hc

/-- Elementary Jensen lower bound `1 ≤ E_r[exp(lam * Ŷ)]` (since `1 + x ≤ exp x` and `E_r[Ŷ] = 0`). -/
lemma steinhausPrimeBlockSum_integral_exp_ge_one {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) (lam : ℝ) :
    1 ≤ ∫ ω : SteinhausSpace M, Real.exp (lam * steinhausPrimeBlockSum M S hS v w ω)
      ∂(steinhausMeasure M) := by
  let f : ℕ → AddCircle (1 : ℝ) → ℝ := fun p x => (v p * fourier (1 : ℤ) x + w p * fourier (2 : ℤ) x).re
  have hY : ∀ ω, steinhausPrimeBlockSum M S hS v w ω = ∑ p ∈ S.attach, f p.1 (ω ⟨p.1, hS p.2⟩) := fun ω => by
    unfold steinhausPrimeBlockSum; rw [Complex.re_sum]
  have hmean0 : ∫ ω : SteinhausSpace M, steinhausPrimeBlockSum M S hS v w ω ∂(steinhausMeasure M) = 0 := by
    have hgen : ∀ s : Finset {p : ℕ // p ∈ S},
        Integrable (fun ω : SteinhausSpace M => ∑ p ∈ s, f p.1 (ω ⟨p.1, hS p.2⟩)) (steinhausMeasure M) ∧
        ∫ ω : SteinhausSpace M, (∑ p ∈ s, f p.1 (ω ⟨p.1, hS p.2⟩)) ∂(steinhausMeasure M) = 0 := fun s => by
      induction s using Finset.cons_induction with
      | empty => exact ⟨integrable_zero _ _ _, by simp⟩
      | cons p t _ ih =>
        have hp_int : Integrable (fun ω : SteinhausSpace M => f p.1 (ω ⟨p.1, hS p.2⟩)) (steinhausMeasure M) :=
          (Complex.continuous_re.comp
            ((continuous_const.mul ((fourier (1 : ℤ)).continuous.comp
              (continuous_apply (⟨p.1, hS p.2⟩ : {q : ℕ // q ∈ primesUpTo M})))).add
              (continuous_const.mul ((fourier (2 : ℤ)).continuous.comp
                (continuous_apply (⟨p.1, hS p.2⟩ : {q : ℕ // q ∈ primesUpTo M})))))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hp_zero : ∫ ω : SteinhausSpace M, f p.1 (ω ⟨p.1, hS p.2⟩) ∂(steinhausMeasure M) = 0 := by
          have hprod : ∀ ω : SteinhausSpace M, f p.1 (ω ⟨p.1, hS p.2⟩) =
              ∏ q : {q : ℕ // q ∈ primesUpTo M}, (if q = ⟨p.1, hS p.2⟩ then f p.1 (ω q) else (1 : ℝ)) := fun ω => by
            rw [Finset.prod_eq_single ⟨p.1, hS p.2⟩]
            · simp
            · intro q _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hprod]; unfold steinhausMeasure
          rw [MeasureTheory.integral_fintype_prod_eq_prod
            (f := fun (q : {q : ℕ // q ∈ primesUpTo M}) (x : AddCircle (1 : ℝ)) =>
              if q = ⟨p.1, hS p.2⟩ then f p.1 x else (1 : ℝ)),
            Finset.prod_eq_single ⟨p.1, hS p.2⟩]
          · simp only [↓reduceIte]; exact (haar_primeBlock_mean_and_var (v p.1) (w p.1)).1
          · intro q _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [Finset.sum_cons]
        exact ⟨hp_int.add ih.1, by rw [MeasureTheory.integral_add hp_int ih.1, hp_zero, ih.2, add_zero]⟩
    simp_rw [hY]; exact (hgen S.attach).2
  have hint_c : Integrable (fun _ : SteinhausSpace M => (1 : ℝ)) (steinhausMeasure M) := integrable_const (1 : ℝ)
  have hint_y : Integrable (fun ω => lam * steinhausPrimeBlockSum M S hS v w ω) (steinhausMeasure M) :=
    (continuous_const.mul (continuous_steinhausPrimeBlockSum S hS v w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_exp : Integrable (fun ω => Real.exp (lam * steinhausPrimeBlockSum M S hS v w ω)) (steinhausMeasure M) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_steinhausPrimeBlockSum S hS v w))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono : ∫ ω, ((1 : ℝ) + lam * steinhausPrimeBlockSum M S hS v w ω) ∂(steinhausMeasure M) ≤
      ∫ ω, Real.exp (lam * steinhausPrimeBlockSum M S hS v w ω) ∂(steinhausMeasure M) :=
    MeasureTheory.integral_mono (hint_c.add hint_y) hint_exp fun ω => by
      dsimp only; linarith [Real.add_one_le_exp (lam * steinhausPrimeBlockSum M S hS v w ω)]
  have hlin : ∫ ω, ((1 : ℝ) + lam * steinhausPrimeBlockSum M S hS v w ω) ∂(steinhausMeasure M) = 1 := by
    rw [MeasureTheory.integral_add hint_c hint_y,
      MeasureTheory.integral_const, probReal_univ, one_smul,
      MeasureTheory.integral_const_mul, hmean0, mul_zero, add_zero]
  exact hlin.symm.trans_le hmono

/-- Cubic MGF bound for `steinhausPrimeBlockSum M S hS v w` when `|lam| * B_max ≤ 1`. -/
theorem steinhausPrimeBlockSum_cubic_mgf {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) {B_max lam : ℝ}
    (hbdd : ∀ p ∈ S, ‖v p‖ + ‖w p‖ ≤ B_max) (hlam : |lam| * B_max ≤ 1) :
    ∫ ω : SteinhausSpace M, Real.exp (lam * steinhausPrimeBlockSum M S hS v w ω)
      ∂(steinhausMeasure M) ≤
      Real.exp ((lam ^ 2 / 2) * ((1 / 2 : ℝ) * ∑ p ∈ S, (‖v p‖ ^ 2 + ‖w p‖ ^ 2)) +
        (|lam| ^ 3 / 2) * ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 3) := by
  let f : ℕ → AddCircle (1 : ℝ) → ℝ := fun p x => (v p * fourier (1 : ℤ) x + w p * fourier (2 : ℤ) x).re
  have hY : ∀ ω, steinhausPrimeBlockSum M S hS v w ω = ∑ p ∈ S.attach, f p.1 (ω ⟨p.1, hS p.2⟩) := fun ω => by
    unfold steinhausPrimeBlockSum; rw [Complex.re_sum]
  have hf_bdd : ∀ p ∈ S, ∀ x, |f p x| ≤ ‖v p‖ + ‖w p‖ := fun p _ x =>
    (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul, norm_fourier_int' 1, norm_fourier_int' 2, mul_one, mul_one]))
  simp_rw [hY]
  have hmgf := steinhaus_cubic_mgf_bound S hS f (B_max := B_max) (lam := lam)
    (fun p _ => Complex.continuous_re.comp
      ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
        (continuous_const.mul (fourier (2 : ℤ)).continuous)))
    (fun p _ => (haar_primeBlock_mean_and_var (v p) (w p)).1)
    (fun p hp x => (hf_bdd p hp x).trans (hbdd p hp)) hlam
  refine hmgf.trans (Real.exp_le_exp.mpr ?_)
  have hvar_eq : ∑ p ∈ S, ∫ x : AddCircle (1 : ℝ), (f p x) ^ 2 ∂(@AddCircle.haarAddCircle (1 : ℝ) _) =
      (1 / 2 : ℝ) * ∑ p ∈ S, (‖v p‖ ^ 2 + ‖w p‖ ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [(haar_primeBlock_mean_and_var (v p) (w p)).2]; ring
  have hm3_le : ∑ p ∈ S, ∫ x : AddCircle (1 : ℝ), |f p x| ^ 3 ∂(@AddCircle.haarAddCircle (1 : ℝ) _) ≤
      ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 3 := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hint : Integrable (fun x : AddCircle (1 : ℝ) => |f p x| ^ 3) (@AddCircle.haarAddCircle (1 : ℝ) _) :=
      (((Complex.continuous_re.comp
        ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
          (continuous_const.mul (fourier (2 : ℤ)).continuous))).abs).pow 3).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hm := MeasureTheory.integral_mono hint (integrable_const ((‖v p‖ + ‖w p‖) ^ 3)) fun x =>
      pow_le_pow_left₀ (abs_nonneg _) (hf_bdd p hp x) 3
    simpa using hm
  rw [hvar_eq]
  gcongr

/-- Hoeffding exponential tail bound for `steinhausPrimeBlockSum M S hS v w`. -/
theorem steinhausPrimeBlockSum_hoeffding_tail {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) (u R : ℝ) {lam0 a : ℝ} (hlam0 : 0 ≤ lam0) (ha : 0 ≤ a) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let W := ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2
    ∫ ω : SteinhausSpace M,
        (if R < |Ŷ ω - u| then Real.exp (lam0 * |Ŷ ω - u|) else 0) ∂(steinhausMeasure M) ≤
      2 * Real.exp ((lam0 + a) * |u| - a * R + (lam0 + a) ^ 2 / 2 * W) := by
  intro Ŷ W
  let f : ℕ → AddCircle (1 : ℝ) → ℝ := fun p x => (v p * fourier (1 : ℤ) x + w p * fourier (2 : ℤ) x).re
  have hY : ∀ ω, Ŷ ω = ∑ p ∈ S.attach, f p.1 (ω ⟨p.1, hS p.2⟩) := fun ω => by
    unfold Ŷ steinhausPrimeBlockSum; rw [Complex.re_sum]
  have hf_cont : ∀ p ∈ S, Continuous (f p) := fun p _ => Complex.continuous_re.comp
    ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
      (continuous_const.mul (fourier (2 : ℤ)).continuous))
  have hf_bdd : ∀ p ∈ S, ∀ x, |f p x| ≤ ‖v p‖ + ‖w p‖ := fun p _ x =>
    (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul, norm_fourier_int' 1, norm_fourier_int' 2, mul_one, mul_one]))
  have hY_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  have hpt : ∀ ω : SteinhausSpace M,
      (if R < |Ŷ ω - u| then Real.exp (lam0 * |Ŷ ω - u|) else 0) ≤
        Real.exp ((lam0 + a) * |u| - a * R) *
          (Real.exp ((lam0 + a) * Ŷ ω) + Real.exp (-(lam0 + a) * Ŷ ω)) := fun ω => by
    split_ifs with hR
    · have h1 : lam0 * |Ŷ ω - u| ≤ (lam0 + a) * |Ŷ ω - u| - a * R := by nlinarith
      have h2 : |Ŷ ω - u| ≤ |Ŷ ω| + |u| := by
        simpa [sub_eq_add_neg] using abs_add_le (Ŷ ω) (-u)
      have h3 : (lam0 + a) * |Ŷ ω - u| - a * R ≤
          (lam0 + a) * |u| - a * R + |(lam0 + a) * Ŷ ω| := by
        have hpos : 0 ≤ lam0 + a := by linarith
        rw [abs_mul, abs_of_nonneg hpos]; nlinarith
      have h4 : Real.exp |(lam0 + a) * Ŷ ω| ≤
          Real.exp ((lam0 + a) * Ŷ ω) + Real.exp (-(lam0 + a) * Ŷ ω) := by
        rcases le_total 0 ((lam0 + a) * Ŷ ω) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(lam0 + a) * Ŷ ω)]
        · rw [abs_of_nonpos h, neg_mul]; linarith [Real.exp_pos ((lam0 + a) * Ŷ ω)]
      calc Real.exp (lam0 * |Ŷ ω - u|)
          ≤ Real.exp ((lam0 + a) * |u| - a * R + |(lam0 + a) * Ŷ ω|) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp ((lam0 + a) * |u| - a * R) * Real.exp |(lam0 + a) * Ŷ ω| := Real.exp_add _ _
        _ ≤ Real.exp ((lam0 + a) * |u| - a * R) *
            (Real.exp ((lam0 + a) * Ŷ ω) + Real.exp (-(lam0 + a) * Ŷ ω)) :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    · positivity
  have hint_lhs : Integrable (fun ω : SteinhausSpace M =>
      if R < |Ŷ ω - u| then Real.exp (lam0 * |Ŷ ω - u|) else 0) (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M | R < |Ŷ ω - u|} :=
      measurableSet_Ioi.preimage (hY_cont.sub continuous_const).abs.measurable
    have hc : Integrable (fun ω : SteinhausSpace M => Real.exp (lam0 * |Ŷ ω - u|)) (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul (hY_cont.sub continuous_const).abs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hc.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hint_p : Integrable (fun ω => Real.exp ((lam0 + a) * Ŷ ω)) (steinhausMeasure M) :=
    (Real.continuous_exp.comp (continuous_const.mul hY_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_m : Integrable (fun ω => Real.exp (-(lam0 + a) * Ŷ ω)) (steinhausMeasure M) :=
    (Real.continuous_exp.comp (continuous_const.mul hY_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_pm : Integrable (fun ω => Real.exp ((lam0 + a) * |u| - a * R) *
      (Real.exp ((lam0 + a) * Ŷ ω) + Real.exp (-(lam0 + a) * Ŷ ω))) (steinhausMeasure M) :=
    (hint_p.add hint_m).const_mul _
  have hmono := MeasureTheory.integral_mono hint_lhs hint_pm hpt
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint_p hint_m] at hmono
  have hmgf_p : ∫ ω, Real.exp ((lam0 + a) * Ŷ ω) ∂(steinhausMeasure M) ≤
      Real.exp ((lam0 + a) ^ 2 / 2 * W) := by
    simp_rw [hY]
    exact steinhaus_hoeffding_mgf_bound S hS f (fun p => ‖v p‖ + ‖w p‖) hf_cont
      (fun _ _ => by positivity) (fun p _ => (haar_primeBlock_mean_and_var (v p) (w p)).1) hf_bdd (lam0 + a)
  have hmgf_m : ∫ ω, Real.exp (-(lam0 + a) * Ŷ ω) ∂(steinhausMeasure M) ≤
      Real.exp ((lam0 + a) ^ 2 / 2 * W) := by
    simp_rw [hY]
    have h := steinhaus_hoeffding_mgf_bound S hS f (fun p => ‖v p‖ + ‖w p‖) hf_cont
      (fun _ _ => by positivity) (fun p _ => (haar_primeBlock_mean_and_var (v p) (w p)).1) hf_bdd (-(lam0 + a))
    have hsq : (-(lam0 + a)) ^ 2 / 2 * W = (lam0 + a) ^ 2 / 2 * W := by ring
    exact h.trans_eq (congrArg Real.exp hsq)
  calc ∫ ω, (if R < |Ŷ ω - u| then Real.exp (lam0 * |Ŷ ω - u|) else 0) ∂(steinhausMeasure M)
      ≤ Real.exp ((lam0 + a) * |u| - a * R) *
          (Real.exp ((lam0 + a) ^ 2 / 2 * W) + Real.exp ((lam0 + a) ^ 2 / 2 * W)) :=
        hmono.trans (mul_le_mul_of_nonneg_left (add_le_add hmgf_p hmgf_m) (Real.exp_pos _).le)
    _ = 2 * Real.exp ((lam0 + a) * |u| - a * R + (lam0 + a) ^ 2 / 2 * W) := by
        rw [Real.exp_add]; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `haar_primeBlock_mean_and_var` at `v = 1, w = 2`. -/
example :
    (∫ x : AddCircle (1 : ℝ), ((1 : ℂ) * fourier (1 : ℤ) x + (2 : ℂ) * fourier (2 : ℤ) x).re
      ∂(@AddCircle.haarAddCircle (1 : ℝ) _) = 0) ∧
    (∫ x : AddCircle (1 : ℝ), (((1 : ℂ) * fourier (1 : ℤ) x + (2 : ℂ) * fourier (2 : ℤ) x).re) ^ 2
      ∂(@AddCircle.haarAddCircle (1 : ℝ) _) = (‖(1 : ℂ)‖ ^ 2 + ‖(2 : ℂ)‖ ^ 2) / 2) :=
  haar_primeBlock_mean_and_var 1 2

end MicroWindow.LargeLambda
