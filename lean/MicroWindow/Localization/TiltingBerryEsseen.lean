/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Localization.TiltingBerryEsseenAux

/-!
# companion Localization — Tilted & Untilted Steinhaus Local Small-Ball / Berry–Esseen Bounds

100% pure-Mathlib Fourier proof of local small-ball and tilted Gaussian local bounds for sums of
independent bounded Steinhaus prime variables (`this-series`, Wave 2A-1):
1. `steinhaus_local_small_ball_general`: tilted local interval bound `P_λ(S ∈ [a, a + 1]) ≤ C · σ⁻¹`
   for general independent Steinhaus sums `S(ω) = ∑_{p ∈ B} f_p(ω_p)`.
2. `steinhaus_local_small_ball_tilted` & `steinhaus_local_small_ball`: exact specialization to
   `S(ω) = Re(∑_{p ∈ B} v_p e(ω_p))` with `σ² = ½ ∑ ‖v_p‖²`.
3. `steinhaus_tilted_gaussian_local_bound`: tilted Gaussian local bound
   `P_r(S ∈ [u - m, u + m]) ≤ C · m · σ⁻¹ · exp(-u² / (2 σ²))` for Prop. 3.2.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT

namespace MicroWindow.Localization

noncomputable section

/-! ## 1. General Tilted Steinhaus Local Small-Ball / Berry–Esseen Bound -/

private lemma norm_fourier_one (x : AddCircle (1 : ℝ)) : ‖fourier (1 : ℤ) x‖ = 1 := by
  have h1 : ((‖fourier (1 : ℤ) x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← fourier_neg, ← fourier_add]
    simp
  have h2 : ‖fourier (1 : ℤ) x‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (fourier (1 : ℤ) x)]

private lemma integral_finset_sum_steinhaus_real {ι : Type*} (M : ℕ) (s : Finset ι)
    (f : ι → SteinhausSpace M → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) (steinhausMeasure M)) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) (steinhausMeasure M) ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂(steinhausMeasure M) =
        ∑ i ∈ s, ∫ ω, f i ω ∂(steinhausMeasure M) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | cons a t ha ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have ha_int := hf a (Finset.mem_cons_self a t)
    simp_rw [Finset.sum_cons]
    exact ⟨ha_int.add ht_int, by rw [MeasureTheory.integral_add ha_int ht_int, ht_eq]⟩

/-- **General Tilted Steinhaus Local Small-Ball / Berry–Esseen Bound:**
For any finite prime block `B ⊆ primesUpTo M`, continuous bounded `f : ℕ → AddCircle 1 → ℝ`
(`|f p x| ≤ B_max`, `0 < B_max`), `S(ω) = ∑_{p ∈ B} f_p(ω_p)`, variance
`σ² = ∑_{p ∈ B} (E₀[f_p²] - (E₀[f_p])²)` (`σ > 0`), tilt `lam : ℝ`, `Z_S = E_r[exp(lam * S)]`,
and ANY `a : ℝ`:
`P_λ(S ∈ [a, a + 1]) ≤ (π² / 2) * max 1 (2 B_max) * √π * exp(2 |λ| B_max) * σ⁻¹`. -/
theorem steinhaus_local_small_ball_general {M : ℕ} (B : Finset ℕ) (hB : B ⊆ primesUpTo M)
    (f : ℕ → AddCircle (1 : ℝ) → ℝ) {B_max σ lam : ℝ}
    (hBmax : 0 < B_max) (hσ : 0 < σ)
    (hcont : ∀ p ∈ B, Continuous (f p))
    (hbdd : ∀ p ∈ B, ∀ x, |f p x| ≤ B_max)
    (hvar : σ ^ 2 ≤ ∑ p ∈ B,
      ((∫ x : AddCircle (1 : ℝ), (f p x) ^ 2 ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) -
        (∫ x : AddCircle (1 : ℝ), f p x ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) ^ 2))
    (a : ℝ) :
    let S : SteinhausSpace M → ℝ := fun ω => ∑ p ∈ B.attach, f p.1 (ω ⟨p.1, hB p.2⟩)
    let Z_S := ∫ ω : SteinhausSpace M, Real.exp (lam * S ω) ∂(steinhausMeasure M)
    ∫ ω : SteinhausSpace M,
        (if S ω ∈ Set.Icc a (a + 1) then Real.exp (lam * S ω) / Z_S else 0) ∂(steinhausMeasure M) ≤
      (Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi *
        Real.exp (2 * |lam| * B_max) * σ⁻¹ := by
  intro S Z_S
  let μ := @AddCircle.haarAddCircle (1 : ℝ) _
  have hS_cont : Continuous S := by
    dsimp only [S]
    have hgen : ∀ (s : Finset {p : ℕ // p ∈ B}),
        Continuous (fun ω : SteinhausSpace M => ∑ p ∈ s, f p.1 (ω ⟨p.1, hB p.2⟩)) := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons c u _ ih =>
        simp_rw [Finset.sum_cons]
        exact ((hcont c.1 c.2).comp (continuous_apply (⟨c.1, hB c.2⟩ : {q : ℕ // q ∈ primesUpTo M}))).add ih
    exact hgen B.attach
  have hZ_pos : 0 < Z_S := by
    dsimp only [Z_S]
    have hlo : Real.exp (-(|lam| * ((B.card : ℝ) * B_max))) ≤ Z_S := by
      have hpt : ∀ ω : SteinhausSpace M, Real.exp (-(|lam| * ((B.card : ℝ) * B_max))) ≤
          Real.exp (lam * S ω) := fun ω => Real.exp_le_exp.mpr (by
        have hS_bd : |S ω| ≤ (B.card : ℝ) * B_max := by
          calc |S ω| ≤ ∑ p ∈ B.attach, |f p.1 (ω ⟨p.1, hB p.2⟩)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p ∈ B.attach, B_max := Finset.sum_le_sum fun p _ => hbdd p.1 p.2 _
            _ = (B.card : ℝ) * B_max := by simp
        have h1 : |lam * S ω| ≤ |lam| * ((B.card : ℝ) * B_max) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hS_bd (abs_nonneg _)
        linarith [(abs_le.mp h1).1])
      have hint : Integrable (fun ω => Real.exp (lam * S ω)) (steinhausMeasure M) :=
        (Real.continuous_exp.comp (continuous_const.mul hS_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simpa using MeasureTheory.integral_mono (integrable_const _) hint hpt
    exact lt_of_lt_of_le (Real.exp_pos _) hlo
  set R : ℝ := min 1 (1 / (2 * B_max))
  have hR_pos : 0 < R := lt_min one_pos (by positivity)
  have hR_le1 : R ≤ 1 := min_le_left _ _
  have hR_leB : R ≤ 1 / (2 * B_max) := min_le_right _ _
  have hinv_R : 1 / R = max 1 (2 * B_max) := by
    dsimp only [R]
    rcases le_total 1 (2 * B_max) with h | h
    · have hmin : min 1 (1 / (2 * B_max)) = 1 / (2 * B_max) :=
        min_eq_right ((div_le_one (by positivity)).mpr h)
      rw [hmin, max_eq_right h, one_div_one_div]
    · have hmin : min 1 (1 / (2 * B_max)) = 1 :=
        min_eq_left ((one_le_div (by positivity)).mpr h)
      rw [hmin, max_eq_left h, div_one]
  set c_mid : ℝ := a + 1 / 2
  have hpt_esseen : ∀ ω : SteinhausSpace M,
      (if S ω ∈ Set.Icc a (a + 1) then Real.exp (lam * S ω) / Z_S else 0) ≤
        (Real.pi ^ 2 / (4 * R)) *
          ((Real.exp (lam * S ω) / Z_S) *
            (∫ t in (-R)..R, ((1 - |t| / R : ℝ) : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * ((S ω - c_mid : ℝ) : ℂ))).re) := fun ω => by
    have hes := esseen_fejer_fourier hR_pos (S ω - c_mid)
    have hw_nn : 0 ≤ Real.exp (lam * S ω) / Z_S := div_nonneg (Real.exp_pos _).le hZ_pos.le
    by_cases hmem : S ω ∈ Set.Icc a (a + 1)
    · simp only [hmem, ↓reduceIte]
      have hRx : |R * (S ω - c_mid)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hR_pos]
        have hdiff : |S ω - c_mid| ≤ 1 / 2 := abs_le.mpr
          ⟨by dsimp only [c_mid]; linarith [hmem.1], by dsimp only [c_mid]; linarith [hmem.2]⟩
        nlinarith
      have hlb := hes.2 hRx
      have h1 : 1 ≤ (Real.pi ^ 2 / (4 * R)) * (∫ t in (-R)..R, ((1 - |t| / R : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((S ω - c_mid : ℝ) : ℂ))).re := by
        have hmul := mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ Real.pi ^ 2 / (4 * R))
        have hcancel : (Real.pi ^ 2 / (4 * R)) * ((4 / Real.pi ^ 2) * R) = 1 := by
          field_simp [hR_pos.ne', Real.pi_ne_zero]
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hw_nn
      linarith [show Real.exp (lam * S ω) / Z_S * ((Real.pi ^ 2 / (4 * R)) * _) =
        (Real.pi ^ 2 / (4 * R)) * ((Real.exp (lam * S ω) / Z_S) * _) by ring]
    · simp only [hmem, ↓reduceIte]
      exact mul_nonneg (by positivity) (mul_nonneg hw_nn hes.1)
  let G : SteinhausSpace M → ℝ → ℂ := fun ω t =>
    ((Real.exp (lam * S ω) / Z_S : ℝ) : ℂ) *
      ((1 - |t| / R : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * ((S ω - c_mid : ℝ) : ℂ))
  have hG_cont : Continuous (Function.uncurry G) := by
    have h1 : Continuous (fun p : SteinhausSpace M × ℝ => ((Real.exp (lam * S p.1) / Z_S : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul (hS_cont.comp continuous_fst))).div_const Z_S)
    have h2 : Continuous (fun p : SteinhausSpace M × ℝ => ((1 - |p.2| / R : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub ((continuous_abs.comp continuous_snd).div_const R))
    have h3 : Continuous (fun p : SteinhausSpace M × ℝ =>
        Complex.exp (Complex.I * (p.2 : ℂ) * ((S p.1 - c_mid : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp ((hS_cont.comp continuous_fst).sub continuous_const)))
    exact (h1.mul h2).mul h3
  have hG_int : Integrable (Function.uncurry G)
      ((steinhausMeasure M).prod (volume.restrict (Set.Ioc (-R) R))) := by
    have hcomp : IsCompact ((Set.univ : Set (SteinhausSpace M)) ×ˢ Set.Icc (-R) R) :=
      isCompact_univ.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hG_cont.continuousOn
    have : Fact (volume (Set.Ioc (-R) R) < ⊤) := ⟨by simp⟩
    refine (integrable_const (max C 0)).mono' hG_cont.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : SteinhausSpace M × ℝ ∂((steinhausMeasure M).prod (volume.restrict (Set.Ioc (-R) R))),
        p.2 ∈ Set.Ioc (-R) R := by
      rw [MeasureTheory.ae_iff]
      have hset : {p : SteinhausSpace M × ℝ | ¬p.2 ∈ Set.Ioc (-R) R} =
          (Set.univ : Set (SteinhausSpace M)) ×ˢ (Set.Ioc (-R) R)ᶜ := by ext p; simp
      rw [hset, Measure.prod_prod]
      have : volume.restrict (Set.Ioc (-R) R) (Set.Ioc (-R) R)ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioc.compl]; simp
      simp [this]
    refine hae.mono fun p hp => ?_
    exact (hC p ⟨Set.mem_univ _, ⟨le_of_lt hp.1, hp.2⟩⟩).trans (le_max_left C 0)
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hLHS_int : Integrable (fun ω => if S ω ∈ Set.Icc a (a + 1) then Real.exp (lam * S ω) / Z_S else 0)
      (steinhausMeasure M) := by
    have hmeas : MeasurableSet {ω : SteinhausSpace M | S ω ∈ Set.Icc a (a + 1)} :=
      measurableSet_Icc.preimage hS_cont.measurable
    have hcont_w : Integrable (fun ω => Real.exp (lam * S ω) / Z_S) (steinhausMeasure M) :=
      ((Real.continuous_exp.comp (continuous_const.mul hS_cont)).div_const Z_S).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hcont_w.indicator hmeas).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hRHS_eq : ∀ ω : SteinhausSpace M,
      (Real.exp (lam * S ω) / Z_S) *
        (∫ t in (-R)..R, ((1 - |t| / R : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((S ω - c_mid : ℝ) : ℂ))).re =
      (∫ t in Set.Ioc (-R) R, G ω t).re := fun ω => by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      ← Complex.re_ofReal_mul, ← MeasureTheory.integral_const_mul]
    congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [G]; ring
  have hRHS_int : Integrable (fun ω => (∫ t in Set.Ioc (-R) R, G ω t).re) (steinhausMeasure M) :=
    Complex.reCLM.integrable_comp hG_int.integral_prod_left
  have hmono_int :
      ∫ ω, (if S ω ∈ Set.Icc a (a + 1) then Real.exp (lam * S ω) / Z_S else 0) ∂(steinhausMeasure M) ≤
      (Real.pi ^ 2 / (4 * R)) * (∫ t in Set.Ioc (-R) R, ∫ ω, G ω t ∂(steinhausMeasure M)).re := by
    have h1 := MeasureTheory.integral_mono hLHS_int (hRHS_int.const_mul (Real.pi ^ 2 / (4 * R)))
      fun ω => by rw [← hRHS_eq ω]; exact hpt_esseen ω
    rw [MeasureTheory.integral_const_mul] at h1
    have hre_pull : ∫ ω, (∫ t in Set.Ioc (-R) R, G ω t).re ∂(steinhausMeasure M) =
        (∫ ω, (∫ t in Set.Ioc (-R) R, G ω t) ∂(steinhausMeasure M)).re := by
      change ∫ ω, Complex.reCLM (∫ t in Set.Ioc (-R) R, G ω t) ∂(steinhausMeasure M) =
        Complex.reCLM (∫ ω, (∫ t in Set.Ioc (-R) R, G ω t) ∂(steinhausMeasure M))
      exact Complex.reCLM.integral_comp_comm hG_int.integral_prod_left
    rw [hre_pull, hswap] at h1
    exact h1
  have hZ_factor : Z_S = ∏ q : {q : ℕ // q ∈ primesUpTo M},
      (if q.1 ∈ B then ∫ x : AddCircle (1 : ℝ), Real.exp (lam * f q.1 x) ∂μ else 1) := by
    dsimp only [Z_S, S]
    have hpt_z : ∀ ω : SteinhausSpace M,
        Real.exp (lam * ∑ p ∈ B.attach, f p.1 (ω ⟨p.1, hB p.2⟩)) =
          ∏ q : {q : ℕ // q ∈ primesUpTo M},
            (if q.1 ∈ B then Real.exp (lam * f q.1 (ω q)) else 1) := fun ω => by
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter]
      refine Finset.prod_bij (fun p _ => (⟨p.1, hB p.2⟩ : {q : ℕ // q ∈ primesUpTo M})) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
      · intro p₁ _ p₂ _ h
        exact Subtype.ext (congrArg (fun x : {q : ℕ // q ∈ primesUpTo M} => x.1) h)
      · intro q hq
        exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      · intro p _; rfl
    simp_rw [hpt_z]
    unfold steinhausMeasure
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (q : {q : ℕ // q ∈ primesUpTo M}) (x : AddCircle (1 : ℝ)) =>
        if q.1 ∈ B then Real.exp (lam * f q.1 x) else 1)]
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases hqB : q.1 ∈ B <;> simp [hqB, μ]
  have hchar_bd : ∀ t ∈ Set.Ioc (-R) R,
      ‖∫ ω, G ω t ∂(steinhausMeasure M)‖ ≤
        Real.exp (-(1 / 4 : ℝ) * Real.exp (-4 * |lam| * B_max) * σ ^ 2 * t ^ 2) := fun t ht => by
    have ht_abs : |t| ≤ R := abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩
    have htB : |t| * B_max ≤ 1 / 2 := by
      calc |t| * B_max ≤ R * B_max := mul_le_mul_of_nonneg_right ht_abs hBmax.le
        _ ≤ (1 / (2 * B_max)) * B_max := mul_le_mul_of_nonneg_right hR_leB hBmax.le
        _ = 1 / 2 := by field_simp [hBmax.ne']
    have h1t : |1 - |t| / R| ≤ 1 := by
      have h0 : 0 ≤ |t| / R := div_nonneg (abs_nonneg t) hR_pos.le
      have h1 : |t| / R ≤ 1 := (div_le_one hR_pos).mpr ht_abs
      rw [abs_of_nonneg (by linarith)]; linarith
    have hfactor_G : ∫ ω, G ω t ∂(steinhausMeasure M) =
        ((1 - |t| / R : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (c_mid : ℂ)) *
        ∏ q : {q : ℕ // q ∈ primesUpTo M},
          (if q.1 ∈ B then
            ∫ x : AddCircle (1 : ℝ),
              ((Real.exp (lam * f q.1 x) /
                (∫ y, Real.exp (lam * f q.1 y) ∂μ) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (t : ℂ) * (f q.1 x : ℂ)) ∂μ
          else 1) := by
      have hpt_G : ∀ ω : SteinhausSpace M, G ω t =
          (((1 - |t| / R : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (c_mid : ℂ))) *
            ∏ q : {q : ℕ // q ∈ primesUpTo M},
              (if q.1 ∈ B then
                ((Real.exp (lam * f q.1 (ω q)) /
                  (∫ y, Real.exp (lam * f q.1 y) ∂μ) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (t : ℂ) * (f q.1 (ω q) : ℂ))
              else 1) := fun ω => by
        dsimp only [G]
        have hexp_split : Complex.exp (Complex.I * (t : ℂ) * ((S ω - c_mid : ℝ) : ℂ)) =
            Complex.exp (-Complex.I * (t : ℂ) * (c_mid : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (S ω : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hS_prod : ((Real.exp (lam * S ω) / Z_S : ℝ) : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * (S ω : ℂ)) =
            ∏ q : {q : ℕ // q ∈ primesUpTo M},
              (if q.1 ∈ B then
                ((Real.exp (lam * f q.1 (ω q)) /
                  (∫ y, Real.exp (lam * f q.1 y) ∂μ) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (t : ℂ) * (f q.1 (ω q) : ℂ))
              else 1) := by
          have hnum : ((Real.exp (lam * S ω) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (S ω : ℂ)) =
              ∏ q : {q : ℕ // q ∈ primesUpTo M},
                (if q.1 ∈ B then ((Real.exp (lam * f q.1 (ω q)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (t : ℂ) * (f q.1 (ω q) : ℂ)) else 1) := by
            dsimp only [S]
            rw [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod, Complex.ofReal_sum,
              Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_filter]
            refine Finset.prod_bij (fun p _ => (⟨p.1, hB p.2⟩ : {q : ℕ // q ∈ primesUpTo M})) ?_ ?_ ?_ ?_
            · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
            · intro p₁ _ p₂ _ h
              exact Subtype.ext (congrArg (fun x : {q : ℕ // q ∈ primesUpTo M} => x.1) h)
            · intro q hq
              exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
            · intro p _; rfl
          rw [Complex.ofReal_div, div_mul_eq_mul_div, hnum, hZ_factor, Complex.ofReal_prod,
            ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun q _ => ?_
          by_cases hqB : q.1 ∈ B
          · simp only [hqB, ↓reduceIte, Complex.ofReal_div]; ring
          · simp [hqB]
        rw [hexp_split]
        linear_combination ((1 - |t| / R : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (c_mid : ℂ)) * hS_prod
      simp_rw [hpt_G]
      rw [MeasureTheory.integral_const_mul]
      congr 1
      unfold steinhausMeasure
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (q : {q : ℕ // q ∈ primesUpTo M}) (x : AddCircle (1 : ℝ)) =>
          if q.1 ∈ B then
            ((Real.exp (lam * f q.1 x) / (∫ y, Real.exp (lam * f q.1 y) ∂μ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * (f q.1 x : ℂ))
          else 1)]
      refine Finset.prod_congr rfl fun q _ => ?_
      by_cases hqB : q.1 ∈ B <;> simp [hqB, μ]
    rw [hfactor_G, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -Complex.I * (t : ℂ) * (c_mid : ℂ) = ((-(t * c_mid) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, norm_prod]
    have hprod_bd :
        ∏ q : {q : ℕ // q ∈ primesUpTo M},
          ‖if q.1 ∈ B then
            ∫ x : AddCircle (1 : ℝ),
              ((Real.exp (lam * f q.1 x) /
                (∫ y, Real.exp (lam * f q.1 y) ∂μ) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (t : ℂ) * (f q.1 x : ℂ)) ∂μ
          else 1‖ ≤
        Real.exp (-(1 / 4 : ℝ) * Real.exp (-4 * |lam| * B_max) * σ ^ 2 * t ^ 2) := by
      have h1 : ∏ q : {q : ℕ // q ∈ primesUpTo M},
            ‖if q.1 ∈ B then
              ∫ x : AddCircle (1 : ℝ),
                ((Real.exp (lam * f q.1 x) /
                  (∫ y, Real.exp (lam * f q.1 y) ∂μ) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (t : ℂ) * (f q.1 x : ℂ)) ∂μ
            else 1‖ ≤
          ∏ q : {q : ℕ // q ∈ primesUpTo M},
            (if q.1 ∈ B then
              Real.exp (-(1 / 4 : ℝ) * Real.exp (-4 * |lam| * B_max) * t ^ 2 *
                ((∫ x, (f q.1 x) ^ 2 ∂μ) - (∫ x, f q.1 x ∂μ) ^ 2))
            else 1) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun q _ => ?_
        by_cases hqB : q.1 ∈ B
        · simp only [hqB, ↓reduceIte]
          exact haar_charfun_decay_tilted (hcont q.1 hqB) (hbdd q.1 hqB) htB
        · simp [hqB]
      refine h1.trans ?_
      rw [← Finset.prod_filter, ← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hsum_eq :
          ∑ q ∈ Finset.univ.filter (fun q : {q : ℕ // q ∈ primesUpTo M} => q.1 ∈ B),
            -(1 / 4 : ℝ) * Real.exp (-4 * |lam| * B_max) * t ^ 2 *
              ((∫ x, (f q.1 x) ^ 2 ∂μ) - (∫ x, f q.1 x ∂μ) ^ 2) =
          -(1 / 4 : ℝ) * Real.exp (-4 * |lam| * B_max) * t ^ 2 *
            ∑ p ∈ B, ((∫ x, (f p x) ^ 2 ∂μ) - (∫ x, f p x ∂μ) ^ 2) := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
        · intro q hq; exact (Finset.mem_filter.mp hq).2
        · intro q₁ _ q₂ _ h; exact Subtype.ext h
        · intro p hp; exact ⟨⟨p, hB hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
        · intro q _; rfl
      rw [hsum_eq]
      have hpos : 0 ≤ (1 / 4 : ℝ) * Real.exp (-4 * |lam| * B_max) * t ^ 2 := by positivity
      nlinarith [hvar]
    calc |1 - |t| / R| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1t (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = _ := one_mul _
      _ ≤ _ := hprod_bd
  set c_g : ℝ := (1 / 4 : ℝ) * Real.exp (-4 * |lam| * B_max) * σ ^ 2
  have hcg_pos : 0 < c_g := by positivity
  have hint_bd : (∫ t in Set.Ioc (-R) R, ∫ ω, G ω t ∂(steinhausMeasure M)).re ≤
      Real.sqrt (Real.pi / c_g) := by
    refine (Complex.re_le_norm _).trans ((MeasureTheory.norm_integral_le_integral_norm _).trans ?_)
    have hnorm_int : IntegrableOn (fun t => ‖∫ ω, G ω t ∂(steinhausMeasure M)‖) (Set.Ioc (-R) R) volume :=
      hG_int.integral_prod_right.norm
    have hmono_g := MeasureTheory.setIntegral_mono_on hnorm_int
      (integrable_exp_neg_mul_sq hcg_pos).integrableOn measurableSet_Ioc fun t ht =>
        (hchar_bd t ht).trans_eq (by dsimp only [c_g]; congr 1; ring)
    refine hmono_g.trans ?_
    have hfull := MeasureTheory.setIntegral_le_integral (s := Set.Ioc (-R) R)
      (integrable_exp_neg_mul_sq hcg_pos) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    rw [integral_gaussian] at hfull
    exact hfull
  have hsqrt_eq : Real.sqrt (Real.pi / c_g) =
      2 * Real.sqrt Real.pi * Real.exp (2 * |lam| * B_max) * σ⁻¹ := by
    have hdiv : Real.pi / c_g = (4 * Real.pi) * (Real.exp (2 * |lam| * B_max)) ^ 2 * (σ⁻¹) ^ 2 := by
      rw [div_eq_iff hcg_pos.ne']
      dsimp only [c_g]
      have hexp : (Real.exp (2 * |lam| * B_max)) ^ 2 * Real.exp (-4 * |lam| * B_max) = 1 := by
        rw [sq, ← Real.exp_add]
        have : 2 * |lam| * B_max + 2 * |lam| * B_max + -4 * |lam| * B_max = 0 := by ring
        rw [← Real.exp_add, this, Real.exp_zero]
      have hσinv : (σ⁻¹) ^ 2 * σ ^ 2 = 1 := by rw [inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hσ).ne']
      calc Real.pi = Real.pi * 1 * 1 := by ring
        _ = Real.pi * ((Real.exp (2 * |lam| * B_max)) ^ 2 * Real.exp (-4 * |lam| * B_max)) *
              ((σ⁻¹) ^ 2 * σ ^ 2) := by rw [hexp, hσinv]
        _ = 4 * Real.pi * Real.exp (2 * |lam| * B_max) ^ 2 * (σ⁻¹) ^ 2 *
              (1 / 4 * Real.exp (-4 * |lam| * B_max) * σ ^ 2) := by ring
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.exp_pos _).le,
      Real.sqrt_sq (inv_nonneg.mpr hσ.le)]
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  calc _ ≤ (Real.pi ^ 2 / (4 * R)) * Real.sqrt (Real.pi / c_g) :=
        hmono_int.trans (mul_le_mul_of_nonneg_left hint_bd (by positivity))
    _ = (Real.pi ^ 2 / 4) * (1 / R) * (2 * Real.sqrt Real.pi * Real.exp (2 * |lam| * B_max) * σ⁻¹) := by
        rw [hsqrt_eq]; ring
    _ = (Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi *
          Real.exp (2 * |lam| * B_max) * σ⁻¹ := by rw [hinv_R]; ring

/-! ## 2. Exact Specializations to Steinhaus Prime Sums `Re(∑ v_p e(ω_p))` -/

/-- **Tilted Steinhaus Prime-Sum Local Small-Ball / Berry–Esseen Bound:**
For `S(ω) = Re(∑_{p ∈ B} v_p e(ω_p))` with `σ² = (1/2) ∑_{p ∈ B} ‖v_p‖² > 0` and `‖v_p‖ ≤ B_max`:
`P_λ(S ∈ [a, a + 1]) ≤ (π² / 2) * max 1 (2 B_max) * √π * exp(2 |λ| B_max) * σ⁻¹`. -/
theorem steinhaus_local_small_ball_tilted {M : ℕ} (B : Finset ℕ) (hB : B ⊆ primesUpTo M)
    (v : ℕ → ℂ) {B_max σ lam : ℝ} (hBmax : 0 < B_max) (hσ : 0 < σ)
    (hbdd : ∀ p ∈ B, ‖v p‖ ≤ B_max)
    (hvar : σ ^ 2 ≤ (1 / 2 : ℝ) * ∑ p ∈ B, ‖v p‖ ^ 2) (a : ℝ) :
    let S := steinhausPrimeRealSum M B hB v
    let Z_S := ∫ ω : SteinhausSpace M, Real.exp (lam * S ω) ∂(steinhausMeasure M)
    ∫ ω : SteinhausSpace M,
        (if S ω ∈ Set.Icc a (a + 1) then Real.exp (lam * S ω) / Z_S else 0) ∂(steinhausMeasure M) ≤
      (Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi *
        Real.exp (2 * |lam| * B_max) * σ⁻¹ := by
  intro S Z_S
  have hS_eq : S = fun ω => ∑ p ∈ B.attach, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hB p.2⟩)).re := by
    ext ω; unfold S steinhausPrimeRealSum steinhausPrimeBlockSum
    simp only [zero_mul, add_zero, Complex.re_sum]
  have hvar' : σ ^ 2 ≤ ∑ p ∈ B,
      ((∫ x : AddCircle (1 : ℝ), ((v p * fourier (1 : ℤ) x).re) ^ 2 ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) -
        (∫ x : AddCircle (1 : ℝ), (v p * fourier (1 : ℤ) x).re ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) ^ 2) := by
    refine hvar.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [(haar_fourier_re_mean_and_var (v p)).1, (haar_fourier_re_mean_and_var (v p)).2]; ring
  have hmain := steinhaus_local_small_ball_general B hB (fun p x => (v p * fourier (1 : ℤ) x).re)
    (lam := lam) hBmax hσ (fun p _ => Complex.continuous_re.comp (continuous_const.mul (fourier (1 : ℤ)).continuous))
    (fun p hp x => (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, norm_fourier_one, mul_one]; exact hbdd p hp))
    hvar' a
  dsimp only [Z_S]
  rw [hS_eq]
  exact hmain

/-- **Untilted Steinhaus Prime-Sum Local Small-Ball / Berry–Esseen Bound (`λ = 0`):**
`P_r(S ∈ [a, a + 1]) ≤ (π² / 2) * max 1 (2 B_max) * √π * σ⁻¹`. -/
theorem steinhaus_local_small_ball {M : ℕ} (B : Finset ℕ) (hB : B ⊆ primesUpTo M)
    (v : ℕ → ℂ) {B_max σ : ℝ} (hBmax : 0 < B_max) (hσ : 0 < σ)
    (hbdd : ∀ p ∈ B, ‖v p‖ ≤ B_max)
    (hvar : σ ^ 2 ≤ (1 / 2 : ℝ) * ∑ p ∈ B, ‖v p‖ ^ 2) (a : ℝ) :
    ∫ ω : SteinhausSpace M,
        (if steinhausPrimeRealSum M B hB v ω ∈ Set.Icc a (a + 1) then (1 : ℝ) else 0)
        ∂(steinhausMeasure M) ≤
      (Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi * σ⁻¹ := by
  have h := steinhaus_local_small_ball_tilted B hB v hBmax hσ hbdd hvar a (lam := 0)
  simpa using h

/-- **Tilted Gaussian Local Bound for Steinhaus Prime Sums (for Prop. 3.2):**
At `λ = u / σ²` with `|λ| * B_max ≤ 1`, `σ² = ½ ∑ ‖v_p‖² > 0`, and integer radius `m ≥ 1`:
`P_r(S ∈ [u - m, u + m]) ≤ (2 m) * (π² / 2) * max 1 (2 B_max) * √π * exp(2 + |λ| m + ½ |λ|³ ∑ ‖v_p‖³) * σ⁻¹ * exp(-u² / (2 σ²))`. -/
theorem steinhaus_tilted_gaussian_local_bound {M : ℕ} (B : Finset ℕ) (hB : B ⊆ primesUpTo M)
    (v : ℕ → ℂ) {B_max σ u : ℝ} (hBmax : 0 < B_max) (hσ : 0 < σ)
    (hbdd : ∀ p ∈ B, ‖v p‖ ≤ B_max)
    (hvar : σ ^ 2 = (1 / 2 : ℝ) * ∑ p ∈ B, ‖v p‖ ^ 2)
    (hlam : |u / σ ^ 2| * B_max ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    let lam := u / σ ^ 2
    let M3 := ∑ p ∈ B, ‖v p‖ ^ 3
    ∫ ω : SteinhausSpace M,
        (if steinhausPrimeRealSum M B hB v ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ))
          then (1 : ℝ) else 0) ∂(steinhausMeasure M) ≤
      (2 * (m : ℝ)) * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi) *
        Real.exp (2 + |lam| * (m : ℝ) + |lam| ^ 3 / 2 * M3) * σ⁻¹ *
        Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by
  intro lam M3
  let S := steinhausPrimeRealSum M B hB v
  have hS_eq : S = fun ω => ∑ p ∈ B.attach, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hB p.2⟩)).re := by
    ext ω; unfold S steinhausPrimeRealSum steinhausPrimeBlockSum
    simp only [zero_mul, add_zero, Complex.re_sum]
  have hS_cont : Continuous S := by
    rw [hS_eq]
    have hgen : ∀ (s : Finset {p : ℕ // p ∈ B}),
        Continuous (fun ω : SteinhausSpace M => ∑ p ∈ s, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hB p.2⟩)).re) :=
      fun s => by
        induction s using Finset.cons_induction with
        | empty => simpa using continuous_const
        | cons c t _ ih =>
          simp_rw [Finset.sum_cons]
          exact (Complex.continuous_re.comp (continuous_const.mul
            ((fourier (1 : ℤ)).continuous.comp
              (continuous_apply (⟨c.1, hB c.2⟩ : {q : ℕ // q ∈ primesUpTo M}))))).add ih
    exact hgen B.attach
  set Z_S := ∫ ω : SteinhausSpace M, Real.exp (lam * S ω) ∂(steinhausMeasure M)
  have hZ_ub : Z_S ≤ Real.exp (lam ^ 2 / 2 * σ ^ 2 + |lam| ^ 3 / 2 * M3) := by
    have hc := steinhaus_cubic_mgf_bound B hB (fun p x => (v p * fourier (1 : ℤ) x).re)
      (fun p _ => Complex.continuous_re.comp (continuous_const.mul (fourier (1 : ℤ)).continuous))
      (fun p _ => (haar_fourier_re_mean_and_var (v p)).1)
      (fun p hp x => (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul, norm_fourier_one, mul_one]; exact hbdd p hp))
      hlam
    have hZ_eq : Z_S = ∫ ω : SteinhausSpace M,
        Real.exp (lam * ∑ p ∈ B.attach, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hB p.2⟩)).re)
        ∂(steinhausMeasure M) := by dsimp only [Z_S]; rw [hS_eq]
    rw [hZ_eq]
    refine hc.trans (Real.exp_le_exp.mpr ?_)
    have hv_sum : ∑ p ∈ B, ∫ x : AddCircle (1 : ℝ), ((v p * fourier (1 : ℤ) x).re) ^ 2
        ∂(@AddCircle.haarAddCircle (1 : ℝ) _) = σ ^ 2 := by
      rw [hvar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by rw [(haar_fourier_re_mean_and_var (v p)).2]; ring
    have hm3_le : ∑ p ∈ B, ∫ x : AddCircle (1 : ℝ), |(v p * fourier (1 : ℤ) x).re| ^ 3
        ∂(@AddCircle.haarAddCircle (1 : ℝ) _) ≤ M3 := by
      dsimp only [M3]
      refine Finset.sum_le_sum fun p _ => ?_
      have hpt : ∀ x : AddCircle (1 : ℝ), |(v p * fourier (1 : ℤ) x).re| ^ 3 ≤ ‖v p‖ ^ 3 := fun x =>
        pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, norm_fourier_one, mul_one])) 3
      have hint : Integrable (fun x : AddCircle (1 : ℝ) => |(v p * fourier (1 : ℤ) x).re| ^ 3)
          (@AddCircle.haarAddCircle (1 : ℝ) _) :=
        (((Complex.continuous_re.comp (continuous_const.mul (fourier (1 : ℤ)).continuous)).abs).pow 3).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simpa using MeasureTheory.integral_mono hint (integrable_const _) hpt
    rw [hv_sum]
    have : 0 ≤ |lam| ^ 3 / 2 := by positivity
    nlinarith
  have hZ_pos : 0 < Z_S := by
    dsimp only [Z_S]
    have hcont_e : Integrable (fun ω => Real.exp (lam * S ω)) (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul hS_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hbd_e : Real.exp (-(|lam| * ((B.card : ℝ) * B_max))) ≤ Z_S := by
      have hpt : ∀ ω : SteinhausSpace M, Real.exp (-(|lam| * ((B.card : ℝ) * B_max))) ≤
          Real.exp (lam * S ω) := fun ω => Real.exp_le_exp.mpr (by
        have hS_bd : |S ω| ≤ (B.card : ℝ) * B_max := by
          rw [hS_eq]
          calc |∑ p ∈ B.attach, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hB p.2⟩)).re|
              ≤ ∑ p ∈ B.attach, |(v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hB p.2⟩)).re| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p ∈ B.attach, B_max := Finset.sum_le_sum fun p _ =>
                (Complex.abs_re_le_norm _).trans (by
                  rw [norm_mul, norm_fourier_one, mul_one]; exact hbdd p.1 p.2)
            _ = (B.card : ℝ) * B_max := by simp
        have h1 : |lam * S ω| ≤ |lam| * ((B.card : ℝ) * B_max) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hS_bd (abs_nonneg _)
        linarith [(abs_le.mp h1).1])
      simpa [Z_S] using MeasureTheory.integral_mono (integrable_const _) hcont_e hpt
    exact lt_of_lt_of_le (Real.exp_pos _) hbd_e
  -- Step 2: Cover `[u - m, u + m]` by `2 m` unit intervals `[u - m + k, u - m + k + 1]`
  have hunit_sum :
      ∫ ω : SteinhausSpace M,
          (if S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ)) then Real.exp (lam * S ω) / Z_S else 0)
          ∂(steinhausMeasure M) ≤
        (2 * (m : ℝ)) * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi *
          Real.exp (2 * |lam| * B_max) * σ⁻¹) := by
    let g : ℕ → SteinhausSpace M → ℝ := fun k ω =>
      if S ω ∈ Set.Icc (u - (m : ℝ) + (k : ℝ)) (u - (m : ℝ) + (k : ℝ) + 1)
        then Real.exp (lam * S ω) / Z_S else 0
    have hw_int : Integrable (fun ω => Real.exp (lam * S ω) / Z_S) (steinhausMeasure M) :=
      ((Real.continuous_exp.comp (continuous_const.mul hS_cont)).div_const Z_S).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hg_int : ∀ k : ℕ, Integrable (g k) (steinhausMeasure M) := fun k => by
      have hmeas : MeasurableSet {ω : SteinhausSpace M |
          S ω ∈ Set.Icc (u - (m : ℝ) + (k : ℝ)) (u - (m : ℝ) + (k : ℝ) + 1)} :=
        measurableSet_Icc.preimage hS_cont.measurable
      exact (hw_int.indicator hmeas).congr (Filter.Eventually.of_forall fun ω => by simp [g, Set.indicator])
    have hL_int : Integrable
        (fun ω => if S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ)) then Real.exp (lam * S ω) / Z_S else 0)
        (steinhausMeasure M) := by
      have hmeas : MeasurableSet {ω : SteinhausSpace M | S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ))} :=
        measurableSet_Icc.preimage hS_cont.measurable
      exact (hw_int.indicator hmeas).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
    have hpt_cov : ∀ ω : SteinhausSpace M,
        (if S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ)) then Real.exp (lam * S ω) / Z_S else 0) ≤
          ∑ k ∈ Finset.range (2 * m), g k ω := fun ω => by
      by_cases hmem : S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ))
      · simp only [hmem, ↓reduceIte]
        set k₀ : ℕ := min (2 * m - 1) ⌊S ω - (u - (m : ℝ))⌋₊
        have hk₀_mem : k₀ ∈ Finset.range (2 * m) := Finset.mem_range.mpr (by omega)
        have hS_in : S ω ∈ Set.Icc (u - (m : ℝ) + (k₀ : ℝ)) (u - (m : ℝ) + (k₀ : ℝ) + 1) := by
          have hdiff_nn : 0 ≤ S ω - (u - (m : ℝ)) := by linarith [hmem.1]
          have hdiff_le : S ω - (u - (m : ℝ)) ≤ ((2 * m : ℕ) : ℝ) := by push_cast; linarith [hmem.2]
          by_cases hfl : ⌊S ω - (u - (m : ℝ))⌋₊ ≤ 2 * m - 1
          · have hk₀_eq : k₀ = ⌊S ω - (u - (m : ℝ))⌋₊ := min_eq_right hfl
            rw [hk₀_eq]
            exact ⟨by linarith [Nat.floor_le hdiff_nn], by linarith [Nat.lt_floor_add_one (S ω - (u - (m : ℝ)))]⟩
          · have hk₀_eq : k₀ = 2 * m - 1 := min_eq_left (by omega)
            have hge : 2 * m ≤ ⌊S ω - (u - (m : ℝ))⌋₊ := by omega
            have hgeR : ((2 * m : ℕ) : ℝ) ≤ S ω - (u - (m : ℝ)) := (Nat.le_floor_iff hdiff_nn).mp hge
            push_cast at hgeR hdiff_le
            have hcast : (k₀ : ℝ) = 2 * (m : ℝ) - 1 := by
              rw [hk₀_eq, Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
            rw [hcast]; exact ⟨by linarith, by linarith⟩
        have hsingle := Finset.single_le_sum (f := fun k => g k ω)
          (fun k _ => by dsimp only [g]; split_ifs <;> positivity) hk₀_mem
        simpa only [g, hS_in, ↓reduceIte] using hsingle
      · simp only [hmem, ↓reduceIte]
        exact Finset.sum_nonneg fun k _ => by dsimp only [g]; split_ifs <;> positivity
    obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_steinhaus_real M (Finset.range (2 * m)) g
      fun k _ => hg_int k
    have hmono := MeasureTheory.integral_mono hL_int hsum_int hpt_cov
    rw [hsum_eq] at hmono
    refine hmono.trans ?_
    calc ∑ k ∈ Finset.range (2 * m), ∫ ω, g k ω ∂(steinhausMeasure M)
        ≤ ∑ _k ∈ Finset.range (2 * m),
            ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi *
              Real.exp (2 * |lam| * B_max) * σ⁻¹) :=
          Finset.sum_le_sum fun k _ =>
            steinhaus_local_small_ball_tilted B hB v hBmax hσ hbdd (le_of_eq hvar) (u - (m : ℝ) + (k : ℝ))
      _ = (2 * (m : ℝ)) * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi *
            Real.exp (2 * |lam| * B_max) * σ⁻¹) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  -- Step 3: Exponential tilt `1_{[u-m, u+m]}(S) ≤ exp(-λ u + |λ| m) * Z_S * (exp(λ S) / Z_S * 1_{[u-m, u+m]})`
  have htilt_pt : ∀ ω : SteinhausSpace M,
      (if S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ)) then (1 : ℝ) else 0) ≤
        (Real.exp (-lam * u + |lam| * (m : ℝ)) * Z_S) *
          (if S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ)) then Real.exp (lam * S ω) / Z_S else 0) := fun ω => by
    by_cases hmem : S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ))
    · simp only [hmem, ↓reduceIte]
      have hdiff : |S ω - u| ≤ (m : ℝ) := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hlam_diff : -(|lam| * (m : ℝ)) ≤ lam * (S ω - u) := by
        have h1 : |lam * (S ω - u)| ≤ |lam| * (m : ℝ) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        exact (abs_le.mp h1).1
      have harg : 0 ≤ (-lam * u + |lam| * (m : ℝ)) + lam * S ω := by linarith
      have hexp1 : 1 ≤ Real.exp (-lam * u + |lam| * (m : ℝ)) * Real.exp (lam * S ω) := by
        rw [← Real.exp_add]; exact Real.one_le_exp harg
      have hcancel : Real.exp (-lam * u + |lam| * (m : ℝ)) * Z_S * (Real.exp (lam * S ω) / Z_S) =
          Real.exp (-lam * u + |lam| * (m : ℝ)) * Real.exp (lam * S ω) := by
        field_simp [hZ_pos.ne']
      linarith
    · simp [hmem]
  have h1_int : Integrable
      (fun ω => if S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ)) then (1 : ℝ) else 0)
      (steinhausMeasure M) := by
    have hmeas : MeasurableSet {ω : SteinhausSpace M | S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ))} :=
      measurableSet_Icc.preimage hS_cont.measurable
    exact ((integrable_const (1 : ℝ)).indicator hmeas).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have h2_int : Integrable
      (fun ω => if S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ)) then Real.exp (lam * S ω) / Z_S else 0)
      (steinhausMeasure M) := by
    have hmeas : MeasurableSet {ω : SteinhausSpace M | S ω ∈ Set.Icc (u - (m : ℝ)) (u + (m : ℝ))} :=
      measurableSet_Icc.preimage hS_cont.measurable
    have hw_int : Integrable (fun ω => Real.exp (lam * S ω) / Z_S) (steinhausMeasure M) :=
      ((Real.continuous_exp.comp (continuous_const.mul hS_cont)).div_const Z_S).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hw_int.indicator hmeas).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hmono_t := MeasureTheory.integral_mono h1_int (h2_int.const_mul _) htilt_pt
  rw [MeasureTheory.integral_const_mul] at hmono_t
  have hconst_nn : 0 ≤ (2 * (m : ℝ)) * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi) * σ⁻¹ := by
    have hmax1 : (0 : ℝ) ≤ max 1 (2 * B_max) := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hexp_comb :
      Real.exp (-lam * u + |lam| * (m : ℝ)) * Z_S * Real.exp (2 * |lam| * B_max) ≤
        Real.exp (2 + |lam| * (m : ℝ) + |lam| ^ 3 / 2 * M3) * Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by
    have hZ_mul : Real.exp (-lam * u + |lam| * (m : ℝ)) * Z_S ≤
        Real.exp (-lam * u + |lam| * (m : ℝ)) * Real.exp (lam ^ 2 / 2 * σ ^ 2 + |lam| ^ 3 / 2 * M3) :=
      mul_le_mul_of_nonneg_left hZ_ub (Real.exp_pos _).le
    have h2 : Real.exp (-lam * u + |lam| * (m : ℝ)) * Z_S * Real.exp (2 * |lam| * B_max) ≤
        Real.exp (-lam * u + |lam| * (m : ℝ)) * Real.exp (lam ^ 2 / 2 * σ ^ 2 + |lam| ^ 3 / 2 * M3) *
          Real.exp (2 * |lam| * B_max) :=
      mul_le_mul_of_nonneg_right hZ_mul (Real.exp_pos _).le
    refine h2.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hquad : -lam * u + lam ^ 2 / 2 * σ ^ 2 = -u ^ 2 / (2 * σ ^ 2) := by
      dsimp only [lam]; field_simp [hσ.ne']; ring
    linarith [hlam]
  have hstep1 := hmono_t.trans (mul_le_mul_of_nonneg_left hunit_sum
    (mul_nonneg (Real.exp_pos _).le hZ_pos.le))
  have hstep2 :
      Real.exp (-lam * u + |lam| * (m : ℝ)) * Z_S *
        ((2 * (m : ℝ)) * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi *
          Real.exp (2 * |lam| * B_max) * σ⁻¹)) =
      ((2 * (m : ℝ)) * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi) * σ⁻¹) *
        (Real.exp (-lam * u + |lam| * (m : ℝ)) * Z_S * Real.exp (2 * |lam| * B_max)) := by ring
  rw [hstep2] at hstep1
  refine hstep1.trans ?_
  calc _ ≤ ((2 * (m : ℝ)) * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi) * σ⁻¹) *
            (Real.exp (2 + |lam| * (m : ℝ) + |lam| ^ 3 / 2 * M3) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp_comb hconst_nn
    _ = (2 * (m : ℝ)) * ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi) *
          Real.exp (2 + |lam| * (m : ℝ) + |lam| ^ 3 / 2 * M3) * σ⁻¹ *
          Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: untilted Steinhaus local small-ball bound on `{2}` (`v 2 = 1`, `σ = 1/√2`). -/
example :
    ∫ ω : SteinhausSpace 2,
        (if steinhausPrimeRealSum 2 {2}
            (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
            (fun _ => 1) ω ∈ Set.Icc (0 : ℝ) (0 + 1) then (1 : ℝ) else 0)
        ∂(steinhausMeasure 2) ≤
      (Real.pi ^ 2 / 2) * max 1 (2 * (1 : ℝ)) * Real.sqrt Real.pi * (Real.sqrt (1 / 2))⁻¹ := by
  refine steinhaus_local_small_ball {2}
    (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
    (fun _ => 1) one_pos (Real.sqrt_pos.mpr (by norm_num))
    (fun _ _ => by simp) ?_ 0
  rw [Real.sq_sqrt (by norm_num)]; simp

end MicroWindow.Localization
