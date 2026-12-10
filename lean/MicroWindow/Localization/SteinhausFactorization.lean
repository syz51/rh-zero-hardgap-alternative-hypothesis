/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Localization.BFHBumpDirichlet
import MicroWindow.RationalMVT.RatLG_Aux
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# companion Localization — Multi-Block Steinhaus Factorization & Homogeneity Shift Vanishing

100% pure-Mathlib independence, homogeneity, and prime-power shift bounds for Proposition 3.2
(`S01` Prop. 2.2) and Wave 2A-2 (`Prop. 3.3`) (`this-series`, Wave 2A-1):
1. `DependsOnPrimes` & `steinhaus_integral_mul_of_disjoint_support`: independence on
   `SteinhausSpace M` for ANY two functions supported on disjoint prime sets.
2. `steinhaus_multiblock_factorization` & `steinhaus_multiblock_tilt_factorization`: exact
   multi-block factorization `E_r[F · ∏_i g_i] = E_r[F] · ∏_i E_r[g_i]` (exported for Wave 2A-2).
3. `steinhausPrimeRealSum_depends_on`, `continuous_steinhausPrimeRealSum`,
   `steinhausDirichletPoly_norm_sq_depends_on`.
4. `homog_prime_shift_eq_zero`: for homogeneous `Q` of prime-factor length `q₀`,
   `E_r[‖Q̂‖² Re(e(ω_p))] = 0` for every prime `p`.
5. `prime_shift_k_ge_two_sum_bound`:
   `∑_{p ∈ primesUpTo M} ∑_{2 ≤ k ≤ log_p Y} log p / p^{k/2} ≤ 1280 log(2 M)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT

namespace MicroWindow.Localization

noncomputable section

/-! ## 1. Disjoint-Support Independence & Multi-Block Factorization -/

/-- A function `F : SteinhausSpace M → ℝ` depends only on coordinates in a prime set `A`. -/
def DependsOnPrimes (M : ℕ) (A : Finset ℕ) (F : SteinhausSpace M → ℝ) : Prop :=
  ∀ ω₁ ω₂ : SteinhausSpace M, (∀ q : {q : ℕ // q ∈ primesUpTo M}, q.1 ∈ A → ω₁ q = ω₂ q) →
    F ω₁ = F ω₂

/-- **Two-Set Independence on `SteinhausSpace M`:**
If `Disjoint A B` and `F, G : SteinhausSpace M → ℝ` depend only on coordinates in `A, B`
respectively, then `E_r[F * G] = E_r[F] * E_r[G]`. -/
theorem steinhaus_integral_mul_of_disjoint_support {M : ℕ} {A B : Finset ℕ}
    (hdisj : Disjoint A B) {F G : SteinhausSpace M → ℝ}
    (hFA : DependsOnPrimes M A F) (hGB : DependsOnPrimes M B G) :
    ∫ ω : SteinhausSpace M, F ω * G ω ∂(steinhausMeasure M) =
      (∫ ω : SteinhausSpace M, F ω ∂(steinhausMeasure M)) *
        (∫ ω : SteinhausSpace M, G ω ∂(steinhausMeasure M)) := by
  let P := {q : ℕ // q ∈ primesUpTo M}
  let μ := @AddCircle.haarAddCircle (1 : ℝ) _
  let pred : P → Prop := fun q => q.1 ∈ A
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P => AddCircle (1 : ℝ)) pred
  let μA := Measure.pi (fun _ : {q : P // pred q} => μ)
  let μAc := Measure.pi (fun _ : {q : P // ¬pred q} => μ)
  have he : MeasurePreserving e (steinhausMeasure M) (μA.prod μAc) := by
    unfold steinhausMeasure
    exact MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : P => μ) pred
  let F₁ : ({q : P // pred q} → AddCircle (1 : ℝ)) → ℝ := fun x => F (e.symm (x, fun _ => 0))
  let G₂ : ({q : P // ¬pred q} → AddCircle (1 : ℝ)) → ℝ := fun y => G (e.symm (fun _ => 0, y))
  have hF_split : ∀ p : ({q : P // pred q} → AddCircle (1 : ℝ)) × ({q : P // ¬pred q} → AddCircle (1 : ℝ)),
      F (e.symm p) = F₁ p.1 := fun p => by
    apply hFA
    intro q hqA
    have hpred : pred q := hqA
    simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hpred, ↓reduceDIte]
  have hG_split : ∀ p : ({q : P // pred q} → AddCircle (1 : ℝ)) × ({q : P // ¬pred q} → AddCircle (1 : ℝ)),
      G (e.symm p) = G₂ p.2 := fun p => by
    apply hGB
    intro q hqB
    have hnot : ¬pred q := Finset.disjoint_right.mp hdisj hqB
    simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hnot, ↓reduceDIte]
  have hFG : ∫ ω : SteinhausSpace M, F ω * G ω ∂(steinhausMeasure M) =
      (∫ x, F₁ x ∂μA) * (∫ y, G₂ y ∂μAc) := by
    have hcomp := he.symm.integral_comp' (g := fun ω => F ω * G ω)
    rw [← hcomp]
    have hfun : (fun p => F (e.symm p) * G (e.symm p)) = fun p => F₁ p.1 * G₂ p.2 := by
      ext p; rw [hF_split p, hG_split p]
    rw [hfun]
    exact MeasureTheory.integral_prod_mul F₁ G₂
  have hF_int : ∫ ω : SteinhausSpace M, F ω ∂(steinhausMeasure M) = ∫ x, F₁ x ∂μA := by
    have hcomp := he.symm.integral_comp' (g := F)
    rw [← hcomp]
    have hfun : (fun p => F (e.symm p)) = fun p => F₁ p.1 * (1 : ℝ) := by
      ext p; rw [hF_split p, mul_one]
    rw [hfun, MeasureTheory.integral_prod_mul F₁ (fun _ => (1 : ℝ))]
    simp [μAc]
  have hG_int : ∫ ω : SteinhausSpace M, G ω ∂(steinhausMeasure M) = ∫ y, G₂ y ∂μAc := by
    have hcomp := he.symm.integral_comp' (g := G)
    rw [← hcomp]
    have hfun : (fun p => G (e.symm p)) = fun p => (1 : ℝ) * G₂ p.2 := by
      ext p; rw [hG_split p, one_mul]
    rw [hfun, MeasureTheory.integral_prod_mul (fun _ => (1 : ℝ)) G₂]
    simp [μA]
  rw [hFG, hF_int, hG_int]

/-- **Multi-Block Factorization on `SteinhausSpace M`:**
For any pairwise disjoint prime blocks `S : Fin ℓ → Finset ℕ` and functions `g i` depending only
on coordinates in `S i`, `E_r[∏ i, g i] = ∏ i, E_r[g i]`. -/
theorem steinhaus_multiblock_factorization {M ℓ : ℕ}
    (S : Fin ℓ → Finset ℕ) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (g : Fin ℓ → SteinhausSpace M → ℝ) (hdep : ∀ i, DependsOnPrimes M (S i) (g i)) :
    ∫ ω : SteinhausSpace M, (∏ i : Fin ℓ, g i ω) ∂(steinhausMeasure M) =
      ∏ i : Fin ℓ, ∫ ω : SteinhausSpace M, g i ω ∂(steinhausMeasure M) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    have hdisj_tail : Pairwise fun i j : Fin k => Disjoint (S i.succ) (S j.succ) :=
      fun i j hij => hdisj (fun h => hij (Fin.succ_injective k h))
    have hdisj0 : Disjoint (S 0) (Finset.univ.biUnion (fun i : Fin k => S i.succ)) := by
      rw [Finset.disjoint_biUnion_right]
      intro i _
      exact hdisj (Fin.succ_ne_zero i).symm
    have hprod_dep : DependsOnPrimes M (Finset.univ.biUnion (fun i : Fin k => S i.succ))
        (fun ω => ∏ i : Fin k, g i.succ ω) := fun ω₁ ω₂ h =>
      Finset.prod_congr rfl fun i _ => hdep i.succ ω₁ ω₂ fun q hq =>
        h q (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩)
    simp_rw [Fin.prod_univ_succ]
    rw [steinhaus_integral_mul_of_disjoint_support hdisj0 (hdep 0) hprod_dep,
      ih (fun i => S i.succ) hdisj_tail (fun i => g i.succ) (fun i => hdep i.succ)]

/-- **Exported Multi-Block Tilted Factorization (`steinhaus_multiblock_tilt_factorization`,
used by Prop. 3.2 AND Wave 2A-2 `Prop. 3.3`):**
For `F` supported on prime set `S_Q` disjoint from pairwise-disjoint prime blocks
`S : Fin ℓ → Finset ℕ`, and block functions `g i` depending only on `S i`
(e.g. `g i ω = exp(μ_i F̂_i ω) * P_i(Ŷ_i ω - u_i)`):
`E_r[F * ∏_i g_i] = E_r[F] * ∏_i E_r[g_i]`. -/
theorem steinhaus_multiblock_tilt_factorization {M ℓ : ℕ}
    (S_Q : Finset ℕ) (S : Fin ℓ → Finset ℕ)
    (hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (F : SteinhausSpace M → ℝ) (hFdep : DependsOnPrimes M S_Q F)
    (g : Fin ℓ → SteinhausSpace M → ℝ) (hgdep : ∀ i, DependsOnPrimes M (S i) (g i)) :
    ∫ ω : SteinhausSpace M, F ω * (∏ i : Fin ℓ, g i ω) ∂(steinhausMeasure M) =
      (∫ ω : SteinhausSpace M, F ω ∂(steinhausMeasure M)) *
        ∏ i : Fin ℓ, ∫ ω : SteinhausSpace M, g i ω ∂(steinhausMeasure M) := by
  have hdisjU : Disjoint S_Q (Finset.univ.biUnion S) := by
    rw [Finset.disjoint_biUnion_right]; intro i _; exact hdisjQ i
  have hprod_dep : DependsOnPrimes M (Finset.univ.biUnion S) (fun ω => ∏ i : Fin ℓ, g i ω) :=
    fun ω₁ ω₂ h => Finset.prod_congr rfl fun i _ => hgdep i ω₁ ω₂ fun q hq =>
      h q (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hq⟩)
  rw [steinhaus_integral_mul_of_disjoint_support hdisjU hFdep hprod_dep,
    steinhaus_multiblock_factorization S hdisj g hgdep]

/-! ## 2. Support Dependence & Homogeneity Prime-Shift Vanishing -/

lemma steinhausPrimeRealSum_depends_on {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M) (v : ℕ → ℂ) :
    DependsOnPrimes M S (steinhausPrimeRealSum M S hS v) := fun ω₁ ω₂ h => by
  unfold steinhausPrimeRealSum steinhausPrimeBlockSum
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [h ⟨p.1, hS p.2⟩ p.2]

lemma continuous_steinhausPrimeRealSum {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M) (v : ℕ → ℂ) :
    Continuous (steinhausPrimeRealSum M S hS v) := by
  have heq : steinhausPrimeRealSum M S hS v =
      fun ω => ∑ p ∈ S.attach, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hS p.2⟩)).re := by
    ext ω; unfold steinhausPrimeRealSum steinhausPrimeBlockSum
    simp only [zero_mul, add_zero, Complex.re_sum]
  rw [heq]
  have hgen : ∀ s : Finset {p : ℕ // p ∈ S},
      Continuous (fun ω : SteinhausSpace M => ∑ p ∈ s, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hS p.2⟩)).re) :=
    fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a t _ ih =>
        simp_rw [Finset.sum_cons]
        exact (Complex.continuous_re.comp (continuous_const.mul
          ((fourier (1 : ℤ)).continuous.comp
            (continuous_apply (⟨a.1, hS a.2⟩ : {q : ℕ // q ∈ primesUpTo M}))))).add ih
  exact hgen S.attach

lemma steinhausDirichletPoly_norm_sq_depends_on {M X_Q : ℕ} (S_Q : Finset ℕ) (q : ℕ → ℂ)
    (hsupp : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q) :
    DependsOnPrimes M S_Q (fun ω => ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2) := fun ω₁ ω₂ h => by
  have hQ : steinhausDirichletPoly M X_Q q ω₁ = steinhausDirichletPoly M X_Q q ω₂ := by
    unfold steinhausDirichletPoly steinhausRatPoly steinhausRat dirichletToRatCoeff
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨⟨hr1a, hr1b⟩, ⟨hr2a, hr2b⟩, _⟩ := mem_ratSet.mp hr
    have hr2 : r.2 = 1 := by omega
    simp only [hr2, ↓reduceIte]
    by_cases hq0 : q r.1 = 0
    · simp [hq0]
    · congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      unfold ratPrimeExp
      rw [hr2, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, sub_zero]
      by_cases hfac : r.1.factorization p.1 = 0
      · simp [hfac]
      · have hp_mem : p.1 ∈ r.1.primeFactors := Nat.mem_primeFactors.mpr
          ⟨(mem_primesUpTo.mp p.2).2,
            (Nat.Prime.dvd_iff_one_le_factorization (mem_primesUpTo.mp p.2).2 (by omega)).mpr (by omega),
            by omega⟩
        rw [h p (hsupp r.1 (Finset.mem_Icc.mpr ⟨hr1a, hr1b⟩) hq0 p.1 hp_mem)]
  dsimp only; rw [hQ]

/-- **Homogeneity Prime-Shift Vanishing (`homog_prime_shift_eq_zero`):**
If `Q` is homogeneous of prime-factor length `q₀` (`∀ n ∈ Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀`),
then for `X_Q ≤ M` and ANY prime `p ∈ primesUpTo M`,
`E_r[‖Q̂‖² · Re(e(ω_p))] = 0`. -/
theorem homog_prime_shift_eq_zero {M X_Q q₀ : ℕ} (hXM : X_Q ≤ M) (q : ℕ → ℂ)
    (hhom : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
    {p : ℕ} (hp : p ∈ primesUpTo M) :
    ∫ ω : SteinhausSpace M,
        ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 * (fourier (1 : ℤ) (ω ⟨p, hp⟩)).re
        ∂(steinhausMeasure M) = 0 := by
  have h1M : max X_Q 1 ≤ M := by
    have hp_le := (mem_primesUpTo.mp hp).1
    have hp_pr := (mem_primesUpTo.mp hp).2
    have hM2 : 2 ≤ M := hp_pr.two_le.trans hp_le
    exact max_le hXM (by omega)
  unfold steinhausDirichletPoly
  have hsh := steinhaus_prime_power_shift h1M (dirichletToRatCoeff q) hp 1
  simp only [Nat.cast_one] at hsh
  rw [hsh]
  have hzero : ∑ r₁ ∈ ratSet X_Q 1, ∑ r₂ ∈ ratSet X_Q 1,
      (if r₂.1 * r₁.2 = p ^ 1 * (r₁.1 * r₂.2) then
        dirichletToRatCoeff q r₁ * starRingEnd ℂ (dirichletToRatCoeff q r₂) else 0) = 0 := by
    refine Finset.sum_eq_zero fun r₁ hr₁ => Finset.sum_eq_zero fun r₂ hr₂ => ?_
    obtain ⟨⟨h1a, h1b⟩, ⟨h1c, h1d⟩, _⟩ := mem_ratSet.mp hr₁
    obtain ⟨⟨h2a, h2b⟩, ⟨h2c, h2d⟩, _⟩ := mem_ratSet.mp hr₂
    have hr1_2 : r₁.2 = 1 := by omega
    have hr2_2 : r₂.2 = 1 := by omega
    split_ifs with heq
    · unfold dirichletToRatCoeff
      simp only [hr1_2, hr2_2, ↓reduceIte]
      by_cases hq1 : q r₁.1 = 0
      · simp [hq1]
      · by_cases hq2 : q r₂.1 = 0
        · simp [hq2]
        · exfalso
          have hmul : r₂.1 = p * r₁.1 := by simpa [hr1_2, hr2_2] using heq
          have hlen1 := hhom r₁.1 (Finset.mem_Icc.mpr ⟨h1a, h1b⟩) hq1
          have hlen2 := hhom r₂.1 (Finset.mem_Icc.mpr ⟨h2a, h2b⟩) hq2
          have hp_pr : p.Prime := (mem_primesUpTo.mp hp).2
          have hperm := Nat.perm_primeFactorsList_mul hp_pr.ne_zero (by omega : r₁.1 ≠ 0)
          have hlen_mul : (p * r₁.1).primeFactorsList.length = r₁.1.primeFactorsList.length + 1 := by
            rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp_pr]
            simp; omega
          rw [hmul] at hlen2
          omega
    · rfl
  rw [hzero, Complex.zero_re]

/-! ## 3. Prime-Power `k ≥ 2` Shift Sum Bound -/

/-- For `p ≥ 2` and any `K : ℕ`, `∑_{2 ≤ k ≤ K} (1 / p^{k/2}) ≤ 4 / p`. -/
lemma prime_pow_k_ge_two_geom_le {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2) ≤ 4 / (p : ℝ) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqp_ge : Real.sqrt 2 ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hpR
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  set r : ℝ := (Real.sqrt 2)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hsq2_pos
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    rw [inv_lt_one_iff₀]; right
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1r : (1 / 4 : ℝ) ≤ 1 - r := by
    have h43 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hinv : r ≤ 3 / 4 := by
      dsimp only [r]; rw [inv_le_comm₀ hsq2_pos (by norm_num)]; linarith
    linarith
  by_cases hK : K < 2
  · have : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity
  · push Not at hK
    have hterm : ∀ k ∈ Finset.Icc 2 K,
        (1 : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2) ≤ (1 / (p : ℝ)) * r ^ (k - 2) := fun k hk => by
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpow : (p : ℝ) ^ ((k : ℝ) / 2) = (p : ℝ) * (Real.sqrt (p : ℝ)) ^ (k - 2) := by
        have hk_split : (k : ℝ) / 2 = 1 + ((k - 2 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
          rw [Nat.cast_sub hk2]; push_cast; ring
        rw [hk_split, Real.rpow_add hp_pos, Real.rpow_one, mul_comm ((k - 2 : ℕ) : ℝ) (1 / 2),
          Real.rpow_mul hp_pos.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
      rw [hpow, one_div, mul_inv, one_div]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp_pos.le)
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hsqp_pos.le) (inv_anti₀ hsq2_pos hsqp_ge) _
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hgeom : ∑ k ∈ Finset.Icc 2 K, r ^ (k - 2) ≤ 4 := by
      have hshift : ∑ k ∈ Finset.Icc 2 K, r ^ (k - 2) = ∑ j ∈ Finset.range (K - 1), r ^ j := by
        refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
      rw [hshift, geom_sum_eq hr_lt1.ne]
      have hnum : 1 - r ^ (K - 1) ≤ 1 := by linarith [pow_nonneg hr_pos.le (K - 1)]
      have hrew : (r ^ (K - 1) - 1) / (r - 1) = (1 - r ^ (K - 1)) / (1 - r) := by
        have hne : 1 - r ≠ 0 := by linarith
        have hne2 : r - 1 ≠ 0 := by linarith
        field_simp [hne, hne2]; ring
      rw [hrew, div_le_iff₀ (by linarith : 0 < 1 - r)]
      linarith
    refine hsum1.trans ?_
    calc (1 / (p : ℝ)) * ∑ k ∈ Finset.Icc 2 K, r ^ (k - 2)
        ≤ (1 / (p : ℝ)) * 4 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 / (p : ℝ) := by ring

/-- **Prime-Power `k ≥ 2` Shift Sum Bound:**
For all `1 ≤ M` and any `Y : ℕ`:
`∑_{p ∈ primesUpTo M} ∑_{2 ≤ k ≤ log_p Y} log p / p^{k/2} ≤ 1280 * log(2 M)`. -/
theorem prime_shift_k_ge_two_sum_bound {M : ℕ} (hM : 1 ≤ M) (Y : ℕ) :
    ∑ p ∈ primesUpTo M, ∑ k ∈ Finset.Icc 2 (Nat.log p Y),
        Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2) ≤
      1280 * Real.log (2 * (M : ℝ)) := by
  have hinner : ∀ p ∈ primesUpTo M,
      ∑ k ∈ Finset.Icc 2 (Nat.log p Y), Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2) ≤
        4 * (Real.log (2 * (p : ℝ)) / (p : ℝ)) := fun p hp => by
    have hp_pr := (mem_primesUpTo.mp hp).2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    have hrew : ∑ k ∈ Finset.Icc 2 (Nat.log p Y), Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2) =
        Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p Y), (1 : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_left (prime_pow_k_ge_two_geom_le hp_pr.two_le (Nat.log p Y)) hlog_nn
    have hlog2 : Real.log (p : ℝ) ≤ Real.log (2 * (p : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hp_pr.pos) (by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_lt.le
        linarith)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    calc Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (Nat.log p Y), (1 : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2)
        ≤ Real.log (p : ℝ) * (4 / (p : ℝ)) := h1
      _ = 4 * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      _ ≤ 4 * (Real.log (2 * (p : ℝ)) / (p : ℝ)) := by gcongr
  have hsub : primesUpTo M ⊆ (Finset.Icc 2 M).filter IsPrimePow := by
    intro p hp
    obtain ⟨hpM, hp_pr⟩ := mem_primesUpTo.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hpM⟩, hp_pr.isPrimePow⟩
  calc ∑ p ∈ primesUpTo M, ∑ k ∈ Finset.Icc 2 (Nat.log p Y),
          Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2)
      ≤ ∑ p ∈ primesUpTo M, 4 * (Real.log (2 * (p : ℝ)) / (p : ℝ)) := Finset.sum_le_sum hinner
    _ = 4 * ∑ p ∈ primesUpTo M, Real.log (2 * (p : ℝ)) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * ∑ q ∈ (Finset.Icc 2 M).filter IsPrimePow, Real.log (2 * (q : ℝ)) / (q : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_) (by norm_num)
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    _ ≤ 4 * (320 * Real.log (2 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_primePow_log_div_le hM) (by norm_num)
    _ = 1280 * Real.log (2 * (M : ℝ)) := by ring

end

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness #1: Homogeneity prime-shift vanishing for `Q(t) = 2^{-it}` (`q₀ = 1`) at `p = 2`. -/
example :
    ∫ ω : SteinhausSpace 2,
        ‖steinhausDirichletPoly 2 2 (fun n => if n = 2 then 1 else 0) ω‖ ^ 2 *
          (fourier (1 : ℤ) (ω ⟨2, mem_primesUpTo.mpr ⟨le_rfl, Nat.prime_two⟩⟩)).re
        ∂(steinhausMeasure 2) = 0 :=
  homog_prime_shift_eq_zero (M := 2) (X_Q := 2) (q₀ := 1) le_rfl
    (fun n => if n = 2 then 1 else 0)
    (fun n _ hne => by
      have hn : n = 2 := by by_contra h; exact hne (by simp [h])
      subst hn; rw [Nat.primeFactorsList_prime Nat.prime_two]; rfl)
    (mem_primesUpTo.mpr ⟨le_rfl, Nat.prime_two⟩)

/-- Non-vacuity witness #2: Prime-power `k ≥ 2` shift sum bound at `M = 5, Y = 100`. -/
example :
    ∑ p ∈ primesUpTo 5, ∑ k ∈ Finset.Icc 2 (Nat.log p 100),
        Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2) ≤
      1280 * Real.log (2 * (5 : ℝ)) :=
  prime_shift_k_ge_two_sum_bound (M := 5) (by norm_num) 100

end MicroWindow.Localization
