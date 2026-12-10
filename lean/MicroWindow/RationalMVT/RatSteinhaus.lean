/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.RatDefs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Nat.Factorization.Basic

/-!
# companion Theorem 3 — Steinhaus Random Model, Unique Factorization & Prime-Power Shifts

Pure-Mathlib Steinhaus random model on the finite prime torus `(ℝ / ℤ)^{π(M)}` with product
Haar probability measure `steinhausMeasure M`:
1. `ratPrimeExp_shift_iff`: unique factorization in `ℚ_{>0}` characterizing prime-power
   ratios `r₂ = p^k r₁` (and equality `r₁ = r₂` at `k = 0`) by signed prime exponents.
2. `steinhaus_second_moment`: `E_r[|Ĥ|²] = ratDiag X₁ X₂ c` for all `max X₁ X₂ ≤ M`.
3. `steinhaus_prime_power_shift`:
   `E_r[|Ĥ|² · Re(X(p)^k)] = Re (∑_{r₁, r₂ ∈ ratSet X₁ X₂, r₂ = p^k r₁} c r₁ * conj(c r₂))`.
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate
open Complex Real Finset MeasureTheory

namespace MicroWindow.RationalMVT

noncomputable section

/-! ## 1. Finite Prime Torus & Product Haar Probability Measure -/

/-- Finite set of primes `p ≤ M`. -/
def primesUpTo (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter Nat.Prime

/-- Steinhaus sample space `(AddCircle 1)^{primesUpTo M}`. -/
abbrev SteinhausSpace (M : ℕ) : Type :=
  {p : ℕ // p ∈ primesUpTo M} → AddCircle (1 : ℝ)

/-- Product Haar probability measure on `SteinhausSpace M`. -/
def steinhausMeasure (M : ℕ) : Measure (SteinhausSpace M) :=
  Measure.pi (fun _ => @AddCircle.haarAddCircle (1 : ℝ) _)

instance instIsProbabilityMeasure_steinhausMeasure (M : ℕ) :
    IsProbabilityMeasure (steinhausMeasure M) := by
  unfold steinhausMeasure
  infer_instance

/-- Signed `p`-adic valuation `v_p(m) - v_p(n)` of a pair `r = (m, n)`. -/
def ratPrimeExp (r : ℕ × ℕ) (p : ℕ) : ℤ :=
  (r.1.factorization p : ℤ) - (r.2.factorization p : ℤ)

/-- Steinhaus random multiplicative character on reduced rationals `r = m / n`:
`X(m) conj(X(n)) = ∏_{p ≤ M} e( (v_p(m) - v_p(n)) θ_p )`. -/
def steinhausRat (M : ℕ) (r : ℕ × ℕ) (ω : SteinhausSpace M) : ℂ :=
  ∏ p : {p : ℕ // p ∈ primesUpTo M}, fourier (ratPrimeExp r p.1) (ω p)

/-- Steinhaus random model `Ĥ(ω) = ∑_{r ∈ ratSet X₁ X₂} c_r X(r)` of `ratPoly X₁ X₂ c`. -/
def steinhausRatPoly (M X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) (ω : SteinhausSpace M) : ℂ :=
  ∑ r ∈ ratSet X₁ X₂, c r * steinhausRat M r ω

lemma mem_primesUpTo {M p : ℕ} : p ∈ primesUpTo M ↔ p ≤ M ∧ Nat.Prime p := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ => ⟨hle, hp⟩, fun ⟨hle, hp⟩ => ⟨⟨hp.one_lt.le, hle⟩, hp⟩⟩

/-! ## 2. Orthogonality of Torus Characters -/

lemma integral_fourier_haarAddCircle (k : ℤ) :
    ∫ x : AddCircle (1 : ℝ), fourier k x ∂(@AddCircle.haarAddCircle (1 : ℝ) _) =
      if k = 0 then 1 else 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, fourier_zero, integral_const, probReal_univ, one_smul]
  · simp only [hk, ↓reduceIte]
    have horth : inner ℂ (@fourierLp (1 : ℝ) _ 2 _ 0) (@fourierLp (1 : ℝ) _ 2 _ k) = 0 :=
      (@orthonormal_fourier (1 : ℝ) _).2 (show (0 : ℤ) ≠ k from fun h => hk h.symm)
    rw [MeasureTheory.L2.inner_def] at horth
    have hae : (fun x : AddCircle (1 : ℝ) =>
        inner ℂ ((@fourierLp (1 : ℝ) _ 2 _ 0 : AddCircle (1 : ℝ) → ℂ) x)
          ((@fourierLp (1 : ℝ) _ 2 _ k : AddCircle (1 : ℝ) → ℂ) x)) =ᵐ[@AddCircle.haarAddCircle (1 : ℝ) _]
        fun x => fourier k x := by
      filter_upwards [@coeFn_fourierLp (1 : ℝ) _ 2 _ 0, @coeFn_fourierLp (1 : ℝ) _ 2 _ k] with x h0 hk'
      rw [h0, hk', fourier_zero, RCLike.inner_apply, map_one, mul_one]
    rw [← MeasureTheory.integral_congr_ae hae]
    exact horth

lemma integral_steinhaus_prod_fourier (M : ℕ) (e : {p : ℕ // p ∈ primesUpTo M} → ℤ) :
    ∫ ω : SteinhausSpace M, (∏ p, fourier (e p) (ω p)) ∂(steinhausMeasure M) =
      if ∀ p, e p = 0 then 1 else 0 := by
  unfold steinhausMeasure
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun p x => fourier (e p) x)]
  simp_rw [integral_fourier_haarAddCircle]
  by_cases h : ∀ p, e p = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨p₀, hp₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hp₀])

lemma continuous_prod_fourier (M : ℕ) (e : {p : ℕ // p ∈ primesUpTo M} → ℤ) :
    Continuous (fun ω : SteinhausSpace M => ∏ p, fourier (e p) (ω p)) := by
  have hgen : ∀ (s : Finset {p : ℕ // p ∈ primesUpTo M}),
      Continuous (fun ω : SteinhausSpace M => ∏ p ∈ s, fourier (e p) (ω p)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a t _ ih =>
        simp_rw [Finset.prod_cons]
        exact ((fourier (e a)).continuous.comp (continuous_apply a)).mul ih
  exact hgen Finset.univ

lemma continuous_steinhausRat (M : ℕ) (r : ℕ × ℕ) : Continuous (steinhausRat M r) :=
  continuous_prod_fourier M _

lemma continuous_steinhausRatPoly (M X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) :
    Continuous (steinhausRatPoly M X₁ X₂ c) := by
  unfold steinhausRatPoly
  induction (ratSet X₁ X₂) using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t _ ih =>
      simp_rw [Finset.sum_cons]
      exact (continuous_const.mul (continuous_steinhausRat M a)).add ih

lemma integrable_prod_fourier (M : ℕ) (e : {p : ℕ // p ∈ primesUpTo M} → ℤ) :
    Integrable (fun ω : SteinhausSpace M => ∏ p, fourier (e p) (ω p)) (steinhausMeasure M) :=
  (continuous_prod_fourier M e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integral_finset_sum_steinhaus {ι : Type*} (M : ℕ) (s : Finset ι)
    (f : ι → SteinhausSpace M → ℂ)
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

/-! ## 3. Unique Factorization in `ℚ_{>0}` -/

/-- **Unique Factorization in `ℚ_{>0}` (shifted form):** For reduced rationals `r₁, r₂ ∈ ratSet X₁ X₂`
with `max X₁ X₂ ≤ M` and prime `p ≤ M`, the signed prime-exponent equation
`v_q(r₁) - v_q(r₂) + k · δ_{q, p} = 0` holds for all primes `q ≤ M` if and only if
`r₂.1 * r₁.2 = p ^ k * (r₁.1 * r₂.2)` (i.e. `r₂ = p^k r₁`). -/
lemma ratPrimeExp_shift_iff {M X₁ X₂ : ℕ} (hM : max X₁ X₂ ≤ M)
    {r₁ r₂ : ℕ × ℕ} (hr₁ : r₁ ∈ ratSet X₁ X₂) (hr₂ : r₂ ∈ ratSet X₁ X₂)
    {p : ℕ} (hp : p ∈ primesUpTo M) (k : ℕ) :
    (∀ q : {q : ℕ // q ∈ primesUpTo M},
      ratPrimeExp r₁ q.1 - ratPrimeExp r₂ q.1 + (if q.1 = p then (k : ℤ) else 0) = 0) ↔
      r₂.1 * r₁.2 = p ^ k * (r₁.1 * r₂.2) := by
  have hm₁ : r₁.1 ≠ 0 := (ratSet_pos_fst hr₁).ne'
  have hn₁ : r₁.2 ≠ 0 := (ratSet_pos_snd hr₁).ne'
  have hm₂ : r₂.1 ≠ 0 := (ratSet_pos_fst hr₂).ne'
  have hn₂ : r₂.2 ≠ 0 := (ratSet_pos_snd hr₂).ne'
  have hp_pr : Nat.Prime p := (mem_primesUpTo.mp hp).2
  have hpk : p ^ k ≠ 0 := pow_ne_zero k hp_pr.ne_zero
  have hfac_eq : ∀ q : ℕ,
      (r₂.1 * r₁.2).factorization q = (p ^ k * (r₁.1 * r₂.2)).factorization q ↔
      ratPrimeExp r₁ q - ratPrimeExp r₂ q + (if q = p then (k : ℤ) else 0) = 0 := fun q => by
    rw [Nat.factorization_mul hm₂ hn₁, Nat.factorization_mul hpk (mul_ne_zero hm₁ hn₂),
      Nat.factorization_mul hm₁ hn₂, hp_pr.factorization_pow]
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, ratPrimeExp]
    by_cases hqp : p = q
    · subst hqp; simp only [↓reduceIte]; omega
    · have hne : q ≠ p := Ne.symm hqp
      simp only [hqp, hne, ↓reduceIte, zero_add, add_zero]; omega
  constructor
  · intro h
    apply Nat.eq_of_factorization_eq (mul_ne_zero hm₂ hn₁) (mul_ne_zero hpk (mul_ne_zero hm₁ hn₂))
    intro q
    rw [hfac_eq q]
    by_cases hq : q ∈ primesUpTo M
    · exact h ⟨q, hq⟩
    · have hqp : q ≠ p := fun heq => hq (heq ▸ hp)
      have hz : ∀ n : ℕ, 1 ≤ n → n ≤ M → n.factorization q = 0 := fun n hn1 hnM => by
        by_cases hq_pr : Nat.Prime q
        · have hgt : M < q := by
            by_contra hle; push Not at hle
            exact hq (mem_primesUpTo.mpr ⟨hle, hq_pr⟩)
          exact Nat.factorization_eq_zero_of_lt (lt_of_le_of_lt hnM hgt)
        · exact Nat.factorization_eq_zero_of_not_prime n hq_pr
      have h1 := hz r₁.1 (ratSet_pos_fst hr₁) ((ratSet_le_fst hr₁).trans ((le_max_left _ _).trans hM))
      have h2 := hz r₁.2 (ratSet_pos_snd hr₁) ((ratSet_le_snd hr₁).trans ((le_max_right _ _).trans hM))
      have h3 := hz r₂.1 (ratSet_pos_fst hr₂) ((ratSet_le_fst hr₂).trans ((le_max_left _ _).trans hM))
      have h4 := hz r₂.2 (ratSet_pos_snd hr₂) ((ratSet_le_snd hr₂).trans ((le_max_right _ _).trans hM))
      simp [ratPrimeExp, h1, h2, h3, h4, hqp]
  · intro heq q
    rw [← hfac_eq q.1, heq]

/-- **Unique Factorization in `ℚ_{>0}` (equality form):** Distinct elements of `ratSet X₁ X₂`
have distinct signed prime-exponent vectors on `primesUpTo M` (`max X₁ X₂ ≤ M`). -/
lemma ratPrimeExp_eq_iff {M X₁ X₂ : ℕ} (hM : max X₁ X₂ ≤ M)
    {r₁ r₂ : ℕ × ℕ} (hr₁ : r₁ ∈ ratSet X₁ X₂) (hr₂ : r₂ ∈ ratSet X₁ X₂) :
    (∀ q : {q : ℕ // q ∈ primesUpTo M}, ratPrimeExp r₁ q.1 - ratPrimeExp r₂ q.1 = 0) ↔
      r₁ = r₂ := by
  have hm₁ : r₁.1 ≠ 0 := (ratSet_pos_fst hr₁).ne'
  have hn₁ : r₁.2 ≠ 0 := (ratSet_pos_snd hr₁).ne'
  have hm₂ : r₂.1 ≠ 0 := (ratSet_pos_fst hr₂).ne'
  have hn₂ : r₂.2 ≠ 0 := (ratSet_pos_snd hr₂).ne'
  constructor
  · intro h
    have hmul : r₁.1 * r₂.2 = r₂.1 * r₁.2 := by
      apply Nat.eq_of_factorization_eq (mul_ne_zero hm₁ hn₂) (mul_ne_zero hm₂ hn₁)
      intro q
      rw [Nat.factorization_mul hm₁ hn₂, Nat.factorization_mul hm₂ hn₁]
      simp only [Finsupp.coe_add, Pi.add_apply]
      by_cases hq : q ∈ primesUpTo M
      · have := h ⟨q, hq⟩; simp only [ratPrimeExp] at this; omega
      · have hz : ∀ n : ℕ, 1 ≤ n → n ≤ M → n.factorization q = 0 := fun n hn1 hnM => by
          by_cases hq_pr : Nat.Prime q
          · have hgt : M < q := by
              by_contra hle; push Not at hle
              exact hq (mem_primesUpTo.mpr ⟨hle, hq_pr⟩)
            exact Nat.factorization_eq_zero_of_lt (lt_of_le_of_lt hnM hgt)
          · exact Nat.factorization_eq_zero_of_not_prime n hq_pr
        rw [hz r₁.1 (ratSet_pos_fst hr₁) ((ratSet_le_fst hr₁).trans ((le_max_left _ _).trans hM)),
          hz r₂.2 (ratSet_pos_snd hr₂) ((ratSet_le_snd hr₂).trans ((le_max_right _ _).trans hM)),
          hz r₂.1 (ratSet_pos_fst hr₂) ((ratSet_le_fst hr₂).trans ((le_max_left _ _).trans hM)),
          hz r₁.2 (ratSet_pos_snd hr₁) ((ratSet_le_snd hr₁).trans ((le_max_right _ _).trans hM))]
    exact (coprime_cross_mul_eq_iff (ratSet_coprime hr₁) (ratSet_coprime hr₂)).mp hmul
  · rintro rfl q; ring

/-! ## 4. Steinhaus Second Moment & Prime-Power Shift Identities -/

private lemma steinhausRat_mul_conj (M : ℕ) (r₁ r₂ : ℕ × ℕ) (ω : SteinhausSpace M) :
    steinhausRat M r₁ ω * starRingEnd ℂ (steinhausRat M r₂ ω) =
      ∏ q : {q : ℕ // q ∈ primesUpTo M}, fourier (ratPrimeExp r₁ q.1 - ratPrimeExp r₂ q.1) (ω q) := by
  unfold steinhausRat
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]

private lemma norm_sq_steinhausRatPoly_eq (M X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) (ω : SteinhausSpace M) :
    ((‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ r₁ ∈ ratSet X₁ X₂, ∑ r₂ ∈ ratSet X₁ X₂,
        (c r₁ * starRingEnd ℂ (c r₂)) *
          ∏ q : {q : ℕ // q ∈ primesUpTo M}, fourier (ratPrimeExp r₁ q.1 - ratPrimeExp r₂ q.1) (ω q) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold steinhausRatPoly
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [map_mul, ← steinhausRat_mul_conj]
  ring

/-- **Steinhaus Second Moment (`companion` Thm. 3):**
For any `X₁, X₂ ≤ M` and arbitrary `c : ℕ × ℕ → ℂ`,
`E_r[|Ĥ|²] = ratDiag X₁ X₂ c`. -/
theorem steinhaus_second_moment {M X₁ X₂ : ℕ} (hM : max X₁ X₂ ≤ M) (c : ℕ × ℕ → ℂ) :
    ∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 ∂(steinhausMeasure M) =
      ratDiag X₁ X₂ c := by
  have hc : ((∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 ∂(steinhausMeasure M) : ℝ) : ℂ) =
      ((ratDiag X₁ X₂ c : ℝ) : ℂ) := by
    have hint_real : Integrable (fun ω : SteinhausSpace M => ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2)
        (steinhausMeasure M) :=
      ((continuous_steinhausRatPoly M X₁ X₂ c).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [show ((∫ ω : SteinhausSpace M, ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 ∂(steinhausMeasure M) : ℝ) : ℂ) =
        ∫ ω : SteinhausSpace M, ((‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 : ℝ) : ℂ) ∂(steinhausMeasure M) from
      (Complex.ofRealCLM.integral_comp_comm hint_real).symm]
    simp_rw [norm_sq_steinhausRatPoly_eq]
    rw [(integral_finset_sum_steinhaus M (ratSet X₁ X₂) _ fun r₁ _ =>
      (integral_finset_sum_steinhaus M (ratSet X₁ X₂) _ fun r₂ _ =>
        (integrable_prod_fourier M _).const_mul _).1).2]
    have hinner : ∀ r₁ ∈ ratSet X₁ X₂,
        ∫ ω : SteinhausSpace M,
          ∑ r₂ ∈ ratSet X₁ X₂, (c r₁ * starRingEnd ℂ (c r₂)) *
            ∏ q : {q : ℕ // q ∈ primesUpTo M}, fourier (ratPrimeExp r₁ q.1 - ratPrimeExp r₂ q.1) (ω q)
          ∂(steinhausMeasure M) = ((‖c r₁‖ ^ 2 : ℝ) : ℂ) := fun r₁ hr₁ => by
      rw [(integral_finset_sum_steinhaus M (ratSet X₁ X₂) _ fun r₂ _ =>
        (integrable_prod_fourier M _).const_mul _).2]
      have hterm : ∀ r₂ ∈ ratSet X₁ X₂,
          ∫ ω : SteinhausSpace M,
            (c r₁ * starRingEnd ℂ (c r₂)) *
              ∏ q : {q : ℕ // q ∈ primesUpTo M}, fourier (ratPrimeExp r₁ q.1 - ratPrimeExp r₂ q.1) (ω q)
            ∂(steinhausMeasure M) = if r₁ = r₂ then ((‖c r₁‖ ^ 2 : ℝ) : ℂ) else 0 := fun r₂ hr₂ => by
        rw [MeasureTheory.integral_const_mul, integral_steinhaus_prod_fourier]
        simp_rw [ratPrimeExp_eq_iff hM hr₁ hr₂]
        by_cases heq : r₁ = r₂
        · subst heq; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · simp [heq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]; simp [hr₁]
    rw [Finset.sum_congr rfl hinner, ratDiag, Complex.ofReal_sum]
  exact Complex.ofReal_injective hc

/-- **Steinhaus Prime-Power Shift Identity (`companion` Thm. 3 / Wave 2 `SeamAB`):**
For any `max X₁ X₂ ≤ M`, prime `p ≤ M`, and `k : ℕ`,
`E_r[|Ĥ|² · Re(X(p)^k)] = Re (∑_{r₁, r₂ ∈ ratSet X₁ X₂, r₂ = p^k r₁} c r₁ * conj(c r₂))`. -/
theorem steinhaus_prime_power_shift {M X₁ X₂ : ℕ} (hM : max X₁ X₂ ≤ M) (c : ℕ × ℕ → ℂ)
    {p : ℕ} (hp : p ∈ primesUpTo M) (k : ℕ) :
    ∫ ω : SteinhausSpace M,
        ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 * (fourier (k : ℤ) (ω ⟨p, hp⟩)).re
        ∂(steinhausMeasure M) =
      (∑ r₁ ∈ ratSet X₁ X₂, ∑ r₂ ∈ ratSet X₁ X₂,
        if r₂.1 * r₁.2 = p ^ k * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0).re := by
  -- Express `Re(fourier k (ω p)) = (1/2) * (fourier k (ω p) + fourier (-k) (ω p))`
  have hre_fourier : ∀ ω : SteinhausSpace M,
      ((fourier (k : ℤ) (ω ⟨p, hp⟩)).re : ℂ) =
        (1 / 2 : ℂ) * (fourier (k : ℤ) (ω ⟨p, hp⟩) + fourier (-(k : ℤ)) (ω ⟨p, hp⟩)) := fun ω => by
    rw [fourier_neg, Complex.add_conj]; push_cast; ring
  have hprod_mul : ∀ (e : {q : ℕ // q ∈ primesUpTo M} → ℤ) (s : ℤ) (ω : SteinhausSpace M),
      (∏ q, fourier (e q) (ω q)) * fourier s (ω ⟨p, hp⟩) =
        ∏ q, fourier (e q + if q.1 = p then s else 0) (ω q) := fun e s ω => by
    have hfactor : fourier s (ω ⟨p, hp⟩) =
        ∏ q : {q : ℕ // q ∈ primesUpTo M}, fourier (if q.1 = p then s else 0) (ω q) := by
      rw [Finset.prod_eq_single ⟨p, hp⟩]
      · simp
      · intro q _ hq
        have hne : q.1 ≠ p := fun h => hq (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfactor, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => (fourier_add).symm
  -- Compute the complexified integral
  set S : ℂ := ∑ r₁ ∈ ratSet X₁ X₂, ∑ r₂ ∈ ratSet X₁ X₂,
    if r₂.1 * r₁.2 = p ^ k * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0
  have hint_c : ((∫ ω : SteinhausSpace M,
        ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 * (fourier (k : ℤ) (ω ⟨p, hp⟩)).re
        ∂(steinhausMeasure M) : ℝ) : ℂ) = (1 / 2 : ℂ) * (S + starRingEnd ℂ S) := by
    have hcont_real : Continuous (fun ω : SteinhausSpace M =>
        ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 * (fourier (k : ℤ) (ω ⟨p, hp⟩)).re) :=
      ((continuous_steinhausRatPoly M X₁ X₂ c).norm.pow 2).mul
        (Complex.continuous_re.comp ((fourier (k : ℤ)).continuous.comp
          (continuous_apply (⟨p, hp⟩ : {q : ℕ // q ∈ primesUpTo M}))))
    have hint_real : Integrable (fun ω : SteinhausSpace M =>
        ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 * (fourier (k : ℤ) (ω ⟨p, hp⟩)).re)
        (steinhausMeasure M) :=
      hcont_real.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show ((∫ ω : SteinhausSpace M,
          ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 * (fourier (k : ℤ) (ω ⟨p, hp⟩)).re
          ∂(steinhausMeasure M) : ℝ) : ℂ) =
        ∫ ω : SteinhausSpace M,
          ((‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 * (fourier (k : ℤ) (ω ⟨p, hp⟩)).re : ℝ) : ℂ)
          ∂(steinhausMeasure M) from
      (Complex.ofRealCLM.integral_comp_comm hint_real).symm]
    let term : (ℕ × ℕ) → (ℕ × ℕ) → SteinhausSpace M → ℂ := fun r₁ r₂ ω =>
      (1 / 2 : ℂ) * (c r₁ * starRingEnd ℂ (c r₂)) *
        (∏ q, fourier (ratPrimeExp r₁ q.1 - ratPrimeExp r₂ q.1 + if q.1 = p then (k : ℤ) else 0) (ω q)) +
      (1 / 2 : ℂ) * (c r₁ * starRingEnd ℂ (c r₂)) *
        (∏ q, fourier (ratPrimeExp r₁ q.1 - ratPrimeExp r₂ q.1 + if q.1 = p then -(k : ℤ) else 0) (ω q))
    have hterm_int : ∀ r₁ r₂ : ℕ × ℕ, Integrable (term r₁ r₂) (steinhausMeasure M) := fun r₁ r₂ =>
      ((integrable_prod_fourier M _).const_mul _).add ((integrable_prod_fourier M _).const_mul _)
    have hpt : ∀ ω : SteinhausSpace M,
        ((‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 * (fourier (k : ℤ) (ω ⟨p, hp⟩)).re : ℝ) : ℂ) =
        ∑ r₁ ∈ ratSet X₁ X₂, ∑ r₂ ∈ ratSet X₁ X₂, term r₁ r₂ ω := by
      intro ω
      rw [Complex.ofReal_mul, norm_sq_steinhausRatPoly_eq, hre_fourier, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      dsimp only [term]
      rw [← hprod_mul _ (k : ℤ) ω, ← hprod_mul _ (-(k : ℤ)) ω]; ring
    simp_rw [hpt]
    rw [(integral_finset_sum_steinhaus M (ratSet X₁ X₂) (fun r₁ ω => ∑ r₂ ∈ ratSet X₁ X₂, term r₁ r₂ ω)
      fun r₁ _ => (integral_finset_sum_steinhaus M (ratSet X₁ X₂) (term r₁) fun r₂ _ => hterm_int r₁ r₂).1).2]
    have hsum_eval : ∀ r₁ ∈ ratSet X₁ X₂,
        ∫ ω : SteinhausSpace M, (∑ r₂ ∈ ratSet X₁ X₂, term r₁ r₂ ω) ∂(steinhausMeasure M) =
        ∑ r₂ ∈ ratSet X₁ X₂,
          ((1 / 2 : ℂ) * (if r₂.1 * r₁.2 = p ^ k * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0) +
           (1 / 2 : ℂ) * (if r₁.1 * r₂.2 = p ^ k * (r₂.1 * r₁.2) then c r₁ * starRingEnd ℂ (c r₂) else 0)) := by
      intro r₁ hr₁
      rw [(integral_finset_sum_steinhaus M (ratSet X₁ X₂) (term r₁) fun r₂ _ => hterm_int r₁ r₂).2]
      refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
      dsimp only [term]
      rw [MeasureTheory.integral_add ((integrable_prod_fourier M _).const_mul _)
            ((integrable_prod_fourier M _).const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          integral_steinhaus_prod_fourier, integral_steinhaus_prod_fourier]
      have hpos_iff := ratPrimeExp_shift_iff hM hr₁ hr₂ hp k
      have hneg_iff : (∀ q : {q : ℕ // q ∈ primesUpTo M},
            ratPrimeExp r₁ q.1 - ratPrimeExp r₂ q.1 + (if q.1 = p then -(k : ℤ) else 0) = 0) ↔
            r₁.1 * r₂.2 = p ^ k * (r₂.1 * r₁.2) := by
        rw [← ratPrimeExp_shift_iff hM hr₂ hr₁ hp k]
        refine forall_congr' fun q => ?_
        by_cases hqp : q.1 = p <;> simp only [hqp, ↓reduceIte] <;> omega
      simp_rw [hpos_iff, hneg_iff]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hsum_eval]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconjS : (∑ r₁ ∈ ratSet X₁ X₂, ∑ r₂ ∈ ratSet X₁ X₂,
          if r₁.1 * r₂.2 = p ^ k * (r₂.1 * r₁.2) then c r₁ * starRingEnd ℂ (c r₂) else 0) =
        starRingEnd ℂ S := by
      simp only [S, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      by_cases h : r₂.1 * r₁.2 = p ^ k * (r₁.1 * r₂.2)
      · simp [h, map_mul, mul_comm]
      · simp [h]
    rw [hconjS]; ring
  have hre := congrArg Complex.re hint_c
  rw [Complex.ofReal_re, Complex.add_conj] at hre
  simpa using hre

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Steinhaus second moment on `ratSet 3 2` equals `ratDiag 3 2 c = 2`
for `c (1, 1) = 1`, `c (3, 2) = I`. -/
example :
    ∫ ω : SteinhausSpace 3,
        ‖steinhausRatPoly 3 3 2 (fun r => if r = (1, 1) then 1 else if r = (3, 2) then Complex.I else 0) ω‖ ^ 2
        ∂(steinhausMeasure 3) =
      ratDiag 3 2 (fun r => if r = (1, 1) then 1 else if r = (3, 2) then Complex.I else 0) :=
  steinhaus_second_moment (M := 3) (X₁ := 3) (X₂ := 2) (by decide) _

end MicroWindow.RationalMVT
