/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.MultiBlockGridLocDisc
import MicroWindow.LargeLambda.LargeLambdaThm1Aux
import Mathlib.Tactic

/-!
# companion Large-Λ — Pillar A2 Helpers (`LargeLambdaCor2Aux`)

100% pure-Mathlib (`Bucket B = 0`) reusable helpers for Pillar A2 (`LargeLambdaCor2`) and Pillar B:
1. `qOne`: trivial weight `Q ≡ 1` (`X_Q = 1, S_Q = ∅, q₀ = 0`), with `E_cont`/`E_disc` reducing
   identically to `P_cont`/`P_disc`, and `E_r[‖Q̂‖²] = 1`.
2. `blkGridBox`: integer grid box `Finset.Icc (-N) N` covering any interval `|y| ≤ U_bd` with
   explicit cardinality and `|gridPoint Δ τ n| ≤ 2 * U_bd + 6`.
3. Large-`Λ` Pillar A2 core definitions & helpers: `cor2V`, `cor2W`, `cor2_primeBlockSum_eq`,
   `W_delta_le_cor2_primeBlockSum`, and `sum_unit_bins_gaussian_le` (feeding `LargeLambdaCor2Env`
   and `LargeLambdaCor2Bins`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT
open MicroWindow.Localization
open MicroWindow.SeamC

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 1. Reusable `Q ≡ 1` & Grid-Box Helpers -/

/-- Trivial Dirichlet polynomial weight `Q(t) ≡ 1` (`X_Q = 1`, `S_Q = ∅`, `q₀ = 0`). -/
def qOne : ℕ → ℂ := fun n => if n = 1 then 1 else 0

lemma qOne_supp : ∀ n ∈ Finset.Icc 1 1, qOne n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ) := by
  intro n hn _ p hp
  have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
  subst hn1; simp at hp

lemma qOne_homog : ∀ n ∈ Finset.Icc 1 1, qOne n ≠ 0 → n.primeFactorsList.length = 0 := by
  intro n hn _
  have hn1 : n = 1 := by have := Finset.mem_Icc.mp hn; omega
  subst hn1; simp

lemma qOne_eval_norm_sq (t : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 1, qOne n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 = 1 := by
  simp [qOne]

lemma qOne_steinhaus_second_moment (M : ℕ) :
    ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M 1 qOne ω‖ ^ 2 ∂(steinhausMeasure M) = 1 := by
  have h1 : ∀ ω : SteinhausSpace M, ‖steinhausDirichletPoly M 1 qOne ω‖ ^ 2 = 1 := fun ω => by
    unfold steinhausDirichletPoly steinhausRatPoly dirichletToRatCoeff
    have hrat : ratSet 1 1 = {(1, 1)} := by
      ext ⟨a, b⟩; simp only [mem_ratSet, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, _⟩; exact ⟨by omega, by omega⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩
    rw [hrat, Finset.sum_singleton, steinhausRat_one_one]
    simp [qOne]
  simp_rw [h1]; rw [MeasureTheory.integral_const, probReal_univ, one_smul]

lemma E_cont_ind_eq_P_cont {T : ℝ} (_hT : 0 < T) {E : Set ℝ} (hE : MeasurableSet E) :
    E_cont T (fun t => if t ∈ E then (1 : ℝ) else 0) = P_cont T E := by
  unfold E_cont P_cont
  have hrew : (fun t : ℝ => if t ∈ E then (1 : ℝ) else 0) = Set.indicator E (fun _ => (1 : ℝ)) := by
    ext t; simp [Set.indicator_apply]
  rw [hrew, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hinter : Set.Icc T (2 * T) ∩ E = {t ∈ Set.Icc T (2 * T) | t ∈ E} := rfl
  rw [hinter]

lemma E_disc_ind_eq_P_disc (T : ℝ) (E : Set ℝ) :
    E_disc T (fun t => if t ∈ E then (1 : ℝ) else 0) = P_disc T E := by
  unfold E_disc P_disc; congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  dsimp only; split_ifs <;> ring

/-- Integer grid box `Icc (-N) N` covering all grid points in `[-(U_bd + 1), U_bd + 1]`. -/
def blkGridBox (Δ U_bd : ℝ) : Finset ℤ :=
  let N : ℤ := (⌊(U_bd + 2) * Δ⌋₊ : ℤ) + 2
  Finset.Icc (-N) N

lemma blkGridBox_card_le {Δ U_bd : ℝ} (hΔ : 10 ≤ Δ) (hU : 0 ≤ U_bd) :
    ((blkGridBox Δ U_bd).card : ℝ) ≤ 2 * (U_bd + 2) * Δ + 5 := by
  unfold blkGridBox
  set N : ℤ := (⌊(U_bd + 2) * Δ⌋₊ : ℤ) + 2
  have hN_nn : 0 ≤ N := by dsimp only [N]; positivity
  have hcard : (Finset.Icc (-N) N).card = (2 * N + 1).toNat := by
    rw [Int.card_Icc]; congr 1; ring
  have hcardR : ((Finset.Icc (-N) N).card : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [hcard]; have : 0 ≤ 2 * N + 1 := by omega
    exact_mod_cast Int.toNat_of_nonneg this
  rw [hcardR]
  have hfl : (⌊(U_bd + 2) * Δ⌋₊ : ℝ) ≤ (U_bd + 2) * Δ := Nat.floor_le (by positivity)
  have hNR : (N : ℝ) = (⌊(U_bd + 2) * Δ⌋₊ : ℝ) + 2 := by dsimp only [N]; push_cast; rfl
  linarith only [hfl, hNR]

lemma blkGridBox_mem_of_gridCovered {Δ τ y U_bd : ℝ} (hΔ : 10 ≤ Δ) (hτ : τ ∈ Set.Ico (0 : ℝ) 1)
    (hy : |y| ≤ U_bd) (hcov : gridCovered Δ τ y) :
    ∃ n ∈ blkGridBox Δ U_bd, y - gridPoint Δ τ n ∈ Set.Icc 0 Δ⁻¹ := by
  obtain ⟨n, hn⟩ := hcov
  refine ⟨n, ?_, hn⟩
  unfold blkGridBox
  set N : ℤ := (⌊(U_bd + 2) * Δ⌋₊ : ℤ) + 2
  have hΔ0 : 0 < Δ := by linarith
  have hinv_le1 : Δ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hgp_abs : |gridPoint Δ τ n| ≤ U_bd + 1 := by
    have h1 := (abs_le.mp hy).1; have h2 := (abs_le.mp hy).2
    rw [abs_le]; constructor <;> linarith [hn.1, hn.2, hinv_le1]
  have hstep_ge : Δ⁻¹ ≤ Δ⁻¹ + 6 * Δ ^ (-4 : ℤ) := by
    have : 0 ≤ 6 * Δ ^ (-4 : ℤ) := by positivity
    linarith
  have hnt : |(n : ℝ) + τ| ≤ (U_bd + 1) * Δ := by
    unfold gridPoint gridStep at hgp_abs
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le (inv_pos.mpr hΔ0) hstep_ge)] at hgp_abs
    have h1 : |(n : ℝ) + τ| * Δ⁻¹ ≤ U_bd + 1 :=
      (mul_le_mul_of_nonneg_left hstep_ge (abs_nonneg _)).trans hgp_abs
    have h2 := mul_le_mul_of_nonneg_right h1 hΔ0.le
    rw [mul_assoc, inv_mul_cancel₀ hΔ0.ne', mul_one] at h2
    exact h2
  have hn_abs : |(n : ℝ)| ≤ (U_bd + 2) * Δ := by
    have htri := abs_add_le ((n : ℝ) + τ) (-τ)
    have hτ_le1 : |τ| ≤ 1 := by rw [abs_of_nonneg hτ.1]; exact hτ.2.le
    rw [show (n : ℝ) + τ + -τ = (n : ℝ) by ring, abs_neg] at htri
    nlinarith only [hΔ, hnt, htri, hτ_le1]
  have hU_nn : 0 ≤ U_bd := le_trans (abs_nonneg y) hy
  have hlt : |(n : ℝ)| < (N : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((U_bd + 2) * Δ)
    have hNR : (N : ℝ) = (⌊(U_bd + 2) * Δ⌋₊ : ℝ) + 2 := by dsimp only [N]; push_cast; rfl
    linarith only [hn_abs, hfl, hNR]
  rw [Finset.mem_Icc]
  have hle : |(n : ℝ)| ≤ (N : ℝ) := hlt.le
  rw [abs_le] at hle
  exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩

lemma blkGridBox_gridPoint_abs_le {Δ τ U_bd : ℝ} (hΔ : 10 ≤ Δ) (hτ : τ ∈ Set.Ico (0 : ℝ) 1)
    (hU : 0 ≤ U_bd) {n : ℤ} (hn : n ∈ blkGridBox Δ U_bd) :
    |gridPoint Δ τ n| ≤ 2 * U_bd + 6 := by
  unfold blkGridBox at hn
  set N : ℤ := (⌊(U_bd + 2) * Δ⌋₊ : ℤ) + 2
  have hΔ0 : 0 < Δ := by linarith
  have hn_le : |(n : ℝ)| ≤ (N : ℝ) := by
    rw [abs_le]; exact ⟨by exact_mod_cast (Finset.mem_Icc.mp hn).1, by exact_mod_cast (Finset.mem_Icc.mp hn).2⟩
  have hfl : (⌊(U_bd + 2) * Δ⌋₊ : ℝ) ≤ (U_bd + 2) * Δ := Nat.floor_le (by positivity)
  have hNR : (N : ℝ) = (⌊(U_bd + 2) * Δ⌋₊ : ℝ) + 2 := by dsimp only [N]; push_cast; rfl
  have hnt : |(n : ℝ) + τ| ≤ (U_bd + 2) * Δ + 3 := by
    have := abs_add_le (n : ℝ) τ
    have hτ1 : |τ| ≤ 1 := by rw [abs_of_nonneg hτ.1]; exact hτ.2.le
    linarith only [this, hn_le, hfl, hNR, hτ1]
  have hstep_le : Δ⁻¹ + 6 * Δ ^ (-4 : ℤ) ≤ 2 * Δ⁻¹ := by
    have h3 : (1000 : ℝ) ≤ Δ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hΔ 3; norm_num at this; linarith
    have h4 : Δ ^ (-4 : ℤ) ≤ (1 / 1000 : ℝ) * Δ⁻¹ := by
      rw [zpow_neg]; norm_cast
      rw [show Δ ^ 4 = Δ ^ 3 * Δ by ring, mul_inv, mul_comm (Δ ^ 3)⁻¹ Δ⁻¹]
      have hinv : (Δ ^ 3)⁻¹ ≤ (1 / 1000 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) h3
      nlinarith [inv_pos.mpr hΔ0]
    linarith [inv_pos.mpr hΔ0]
  unfold gridPoint gridStep
  have hgs_pos : 0 < Δ⁻¹ + 6 * Δ ^ (-4 : ℤ) := by positivity
  rw [abs_mul, abs_of_pos hgs_pos]
  calc |(n : ℝ) + τ| * (Δ⁻¹ + 6 * Δ ^ (-4 : ℤ))
      ≤ ((U_bd + 2) * Δ + 3) * (2 * Δ⁻¹) := mul_le_mul hnt hstep_le hgs_pos.le (by positivity)
    _ = 2 * U_bd + 4 + 6 * Δ⁻¹ := by field_simp [hΔ0.ne']; ring
    _ ≤ 2 * U_bd + 6 := by
        have : Δ⁻¹ ≤ 1 / 10 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hΔ
        linarith

/-! ## 2. Pillar A2 Prime-Block Decomposition & Deterministic Small-Prime Bound -/

/-- Prime block coefficients for Pillar A2 on `S₀ = primeIoc (10^8) (x_big T)`. -/
def cor2V (T δ : ℝ) (p : ℕ) : ℂ :=
  c_prime (x_big T) δ p * (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

def cor2W (T δ : ℝ) (p : ℕ) : ℂ :=
  if (p : ℝ) ≤ Real.sqrt (x_big T) then c_primeSq (x_big T) δ p * (((p : ℝ)⁻¹ : ℝ) : ℂ) else 0

lemma cpow_neg_half_add_it_eq {p : ℕ} (hp : 1 ≤ p) (t : ℝ) :
    (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (p : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  rw [show -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (-(t : ℂ) * Complex.I) by push_cast; ring,
    Complex.cpow_add _ _ hpC, ← Complex.ofReal_natCast p, ← Complex.ofReal_cpow (Nat.cast_nonneg p)]

lemma cpow_sq_neg_half_add_it_eq {p : ℕ} (hp : 1 ≤ p) (t : ℝ) :
    ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (((p : ℝ)⁻¹ : ℝ) : ℂ) * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp2C : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (by omega : p ≠ 0)
  rw [show -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (-(t : ℂ) * Complex.I) by push_cast; ring,
    Complex.cpow_add _ _ hp2C, ← Complex.ofReal_natCast (p ^ 2), ← Complex.ofReal_cpow (Nat.cast_nonneg (p ^ 2))]
  congr 1; congr 1; push_cast
  rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg p)]
  norm_num; exact Real.rpow_neg_one (p : ℝ)

lemma primeSet_eq_union_primeIoc' {y z : ℝ} (_hy : 0 ≤ y) (hyz : y ≤ z) :
    primeSet z = primeSet y ∪ primeIoc y z := by
  ext p; simp only [primeSet, primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  have hfl : ⌊y⌋₊ ≤ ⌊z⌋₊ := Nat.floor_mono hyz
  constructor
  · rintro ⟨⟨h2, hz⟩, hp⟩
    by_cases hpy : p ≤ ⌊y⌋₊
    · exact Or.inl ⟨⟨h2, hpy⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, hz⟩, hp⟩
  · rintro (⟨⟨h2, hpy⟩, hp⟩ | ⟨⟨hpy, hz⟩, hp⟩)
    · exact ⟨⟨h2, hpy.trans hfl⟩, hp⟩
    · exact ⟨⟨hp.two_le, hz⟩, hp⟩

lemma primeSet_disjoint_primeIoc' (y z : ℝ) : Disjoint (primeSet y) (primeIoc y z) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
  have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
  omega

lemma cor2_primeBlockSum_eq {T : ℝ} (hx1 : 1 ≤ x_big T) (δ t : ℝ) :
    primeBlockSum (primeIoc (10 ^ 8 : ℝ) (x_big T)) (cor2V T δ) (cor2W T δ) t =
      (∑ p ∈ primeIoc (10 ^ 8 : ℝ) (x_big T),
          c_prime (x_big T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
        ∑ p ∈ primeIoc (10 ^ 8 : ℝ) (Real.sqrt (x_big T)),
          c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re := by
  unfold primeBlockSum
  rw [Finset.sum_add_distrib]
  refine congrArg Complex.re (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun p hp => ?_
    unfold cor2V
    rw [cpow_neg_half_add_it_eq (primeIoc_prime _ _ p hp).one_le t, mul_assoc]
  · unfold cor2W
    have hsub : ∀ p ∈ primeIoc (10 ^ 8 : ℝ) (x_big T),
        (if (p : ℝ) ≤ Real.sqrt (x_big T) then c_primeSq (x_big T) δ p * (((p : ℝ)⁻¹ : ℝ) : ℂ) else 0) *
          ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
        if (p : ℝ) ≤ Real.sqrt (x_big T) then
          c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        else 0 := fun p hp => by
      split_ifs
      · rw [cpow_sq_neg_half_add_it_eq (primeIoc_prime _ _ p hp).one_le t, mul_assoc]
      · simp
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    have hset_eq : (primeIoc (10 ^ 8 : ℝ) (x_big T)).filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt (x_big T)) =
        primeIoc (10 ^ 8 : ℝ) (Real.sqrt (x_big T)) := by
      have hsq_le_x : Real.sqrt (x_big T) ≤ x_big T := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      ext p; unfold primeIoc; simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, hp⟩, hsq⟩; exact ⟨⟨h1, Nat.le_floor hsq⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        have hsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
          le_trans (by exact_mod_cast h2) (Nat.floor_le (Real.sqrt_nonneg _))
        exact ⟨⟨⟨h1, Nat.le_floor (hsq.trans hsq_le_x)⟩, hp⟩, hsq⟩
    rw [hset_eq]

/-- Pointwise comparison `W_delta δ t ≤ primeBlockSum S₀ (cor2V T δ) (cor2W T δ) t + C_big + 18 * 10^8`. -/
lemma W_delta_le_cor2_primeBlockSum {C_big T δ t : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2)
    (ht : t ∈ Set.Icc T (2 * T))
    (hW : W_delta δ t ≤ S_x (x_big T) δ t + C_big) :
    W_delta δ t ≤ primeBlockSum (primeIoc (10 ^ 8 : ℝ) (x_big T)) (cor2V T δ) (cor2W T δ) t +
      (C_big + 18 * (10 ^ 8 : ℝ)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hx2, _⟩ := large_lambda_tower_L3 hT
  obtain ⟨hδ_pos, _, _, _, hZ1, _, _⟩ := large_lambda_Z_and_err_le hT hδ_lb hδ_ub ht
  have h10_le : (10 ^ 8 : ℝ) ≤ Real.sqrt (x_big T) := by
    obtain ⟨_, _, _, _, hL2_huge, _, _, _, hlogx, _, _, _⟩ := large_lambda_tower_L3 hT
    have hlog1 : (40 : ℝ) ≤ Real.log (x_big T) := by
      have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
      have h2 : L_2 T ≤ (L_2 T) ^ 19 := by simpa using pow_le_pow_right₀ h1 (by norm_num : 1 ≤ 19)
      linarith only [hL2_huge, h2, hlogx]
    have hx_big : (10 ^ 16 : ℝ) ≤ x_big T := by
      have h40 : (10 ^ 16 : ℝ) ≤ Real.exp 40 := by
        have h1 : (10 ^ 16 : ℝ) ≤ (Real.exp 1) ^ 40 := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hpow := pow_le_pow_left₀ (by norm_num) he 40
          norm_num at hpow ⊢; linarith
        rwa [← Real.exp_nat_mul, mul_one] at h1
      have hxp : 0 < x_big T := by linarith
      calc (10 ^ 16 : ℝ) ≤ Real.exp 40 := h40
        _ ≤ Real.exp (Real.log (x_big T)) := Real.exp_le_exp.mpr hlog1
        _ = x_big T := Real.exp_log hxp
    rw [Real.le_sqrt (by positivity) (by linarith)]
    norm_num; linarith
  have h10_le_x : (10 ^ 8 : ℝ) ≤ x_big T :=
    h10_le.trans (by rw [Real.sqrt_le_left (by linarith)]; nlinarith)
  have hP_split : P_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (∑ p ∈ primeSet (10 ^ 8 : ℝ), c_prime (x_big T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
      (∑ p ∈ primeIoc (10 ^ 8 : ℝ) (x_big T), c_prime (x_big T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
    unfold P_x; rw [primeSet_eq_union_primeIoc' (by norm_num) h10_le_x,
      Finset.sum_union (primeSet_disjoint_primeIoc' _ _)]
  have hQ_split : Q_sq_x (x_big T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      (∑ p ∈ primeSet (10 ^ 8 : ℝ), c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
      (∑ p ∈ primeIoc (10 ^ 8 : ℝ) (Real.sqrt (x_big T)), c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
    unfold Q_sq_x; rw [primeSet_eq_union_primeIoc' (by norm_num) h10_le,
      Finset.sum_union (primeSet_disjoint_primeIoc' _ _)]
  have hsm_card : ((primeSet (10 ^ 8 : ℝ)).card : ℝ) ≤ 10 ^ 8 := by
    have hsub : primeSet (10 ^ 8 : ℝ) ⊆ Finset.Icc 1 (10 ^ 8) := by
      intro p hp
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      rw [show ⌊(10 ^ 8 : ℝ)⌋₊ = 10 ^ 8 by norm_num] at h1
      exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
    have hle : (primeSet (10 ^ 8 : ℝ)).card ≤ 10 ^ 8 :=
      (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    exact_mod_cast hle
  have hP_sm : ‖∑ p ∈ primeSet (10 ^ 8 : ℝ), c_prime (x_big T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      12 * (10 ^ 8 : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ primeSet (10 ^ 8 : ℝ), ‖c_prime (x_big T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ ∑ _p ∈ primeSet (10 ^ 8 : ℝ), (12 : ℝ) := Finset.sum_le_sum fun p hp => by
          have hp_pr := primeSet_prime _ p hp
          have hp_le : (p : ℝ) ≤ x_big T :=
            (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by norm_num))).trans h10_le_x
          have hcp : ‖(p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Complex.ofReal_natCast p, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp_pr.pos)]; simp
          rw [norm_mul, hcp]
          have h1 := norm_c_prime_le_twelve hp_pr hp_le hδ_pos hZ1
          have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (Nat.cast_nonneg p)]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hp_pr.one_le) (by norm_num))
          nlinarith [norm_nonneg (c_prime (x_big T) δ p), Real.rpow_nonneg (Nat.cast_nonneg p) (-(1 / 2 : ℝ))]
      _ = ((primeSet (10 ^ 8 : ℝ)).card : ℝ) * 12 := by simp
      _ ≤ 12 * (10 ^ 8 : ℝ) := by linarith only [hsm_card]
  have hQ_sm : ‖∑ p ∈ primeSet (10 ^ 8 : ℝ), c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      6 * (10 ^ 8 : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ primeSet (10 ^ 8 : ℝ), ‖c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ ∑ _p ∈ primeSet (10 ^ 8 : ℝ), (6 : ℝ) := Finset.sum_le_sum fun p hp => by
          have hp_pr := primeSet_prime _ p hp
          have hp_le : (p : ℝ) ≤ Real.sqrt (x_big T) :=
            (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (by norm_num))).trans h10_le
          have hcp : ‖((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ = ((p ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Complex.ofReal_natCast (p ^ 2), Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pow_pos hp_pr.pos))]; simp
          rw [norm_mul, hcp]
          have h1 := norm_c_primeSq_le_six hp_pr hp_le hx2 hδ_pos hZ1
          have h2 : ((p ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (Nat.cast_nonneg _)]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow 2 p hp_pr.one_le) (by norm_num))
          nlinarith [norm_nonneg (c_primeSq (x_big T) δ p), Real.rpow_nonneg (Nat.cast_nonneg (p ^ 2)) (-(1 / 2 : ℝ))]
      _ = ((primeSet (10 ^ 8 : ℝ)).card : ℝ) * 6 := by simp
      _ ≤ 6 * (10 ^ 8 : ℝ) := by linarith only [hsm_card]
  have hSx_eq : S_x (x_big T) δ t =
      primeBlockSum (primeIoc (10 ^ 8 : ℝ) (x_big T)) (cor2V T δ) (cor2W T δ) t +
      (∑ p ∈ primeSet (10 ^ 8 : ℝ), c_prime (x_big T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re +
      (∑ p ∈ primeSet (10 ^ 8 : ℝ), c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re := by
    unfold S_x; rw [hP_split, hQ_split, cor2_primeBlockSum_eq (by linarith)]
    simp only [Complex.add_re]; ring
  have hreP := (Complex.re_le_norm _).trans hP_sm
  have hreQ := (Complex.re_le_norm _).trans hQ_sm
  calc W_delta δ t ≤ S_x (x_big T) δ t + C_big := hW
    _ = primeBlockSum (primeIoc (10 ^ 8 : ℝ) (x_big T)) (cor2V T δ) (cor2W T δ) t +
        (∑ p ∈ primeSet (10 ^ 8 : ℝ), c_prime (x_big T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re +
        (∑ p ∈ primeSet (10 ^ 8 : ℝ), c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re +
        C_big := by rw [hSx_eq]
    _ ≤ primeBlockSum (primeIoc (10 ^ 8 : ℝ) (x_big T)) (cor2V T δ) (cor2W T δ) t +
        12 * (10 ^ 8 : ℝ) + 6 * (10 ^ 8 : ℝ) + C_big := by gcongr
    _ = primeBlockSum (primeIoc (10 ^ 8 : ℝ) (x_big T)) (cor2V T δ) (cor2W T δ) t +
        (C_big + 18 * (10 ^ 8 : ℝ)) := by ring

/-! ## 3. Geometric Sum of Unit Bins & Tail Probability (`10 L_δ < Y`) -/

/-- Geometric sum of unit Gaussian bins starting at `V - C_sm ≥ (3/4) V ≥ (3/4) κ₀ L_δ`. -/
lemma sum_unit_bins_gaussian_le {κ₀ L_δ V C_sm : ℝ} (hκ : 0 < κ₀) (hL : 0 < L_δ)
    (hV_lo : κ₀ * L_δ ≤ V) (hV_hi : V ≤ (1 / 2 : ℝ) * L_δ) (hC_sm : 0 ≤ C_sm)
    (hV_sub : (3 / 4 : ℝ) * V ≤ V - C_sm) (K : ℕ) :
    ∑ k ∈ Finset.range K, Real.exp (-((V - C_sm + (k : ℝ)) ^ 2) / L_δ) ≤
      (Real.exp C_sm / (1 - Real.exp (-(3 / 2 : ℝ) * κ₀))) * Real.exp (-V ^ 2 / L_δ) := by
  set r : ℝ := Real.exp (-(3 / 2 : ℝ) * κ₀)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1mr : 0 < 1 - r := by linarith
  have hbase : Real.exp (-(V - C_sm) ^ 2 / L_δ) ≤ Real.exp C_sm * Real.exp (-V ^ 2 / L_δ) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h1 : (2 * V * C_sm) / L_δ ≤ C_sm := by
      rw [div_le_iff₀ hL]; nlinarith only [hV_hi, hC_sm]
    have h2 : -(V - C_sm) ^ 2 / L_δ = -V ^ 2 / L_δ + (2 * V * C_sm) / L_δ - C_sm ^ 2 / L_δ := by
      field_simp [hL.ne']; ring
    have h3 : 0 ≤ C_sm ^ 2 / L_δ := by positivity
    linarith only [h1, h2, h3]
  have hterm : ∀ k : ℕ, Real.exp (-((V - C_sm + (k : ℝ)) ^ 2) / L_δ) ≤
      Real.exp (-(V - C_sm) ^ 2 / L_δ) * r ^ k := fun k => by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have h2 : -((V - C_sm + (k : ℝ)) ^ 2) / L_δ =
        -(V - C_sm) ^ 2 / L_δ - 2 * (V - C_sm) * (k : ℝ) / L_δ - (k : ℝ) ^ 2 / L_δ := by
      field_simp [hL.ne']; ring
    have hcross : (3 / 2 : ℝ) * κ₀ * (k : ℝ) ≤ 2 * (V - C_sm) * (k : ℝ) / L_δ := by
      rw [le_div_iff₀ hL]
      have hvc : (3 / 4 : ℝ) * κ₀ * L_δ ≤ V - C_sm := by nlinarith only [hV_lo, hV_sub]
      nlinarith only [hvc, Nat.cast_nonneg (α := ℝ) k]
    have hsq : 0 ≤ (k : ℝ) ^ 2 / L_δ := by positivity
    linarith only [h2, hcross, hsq]
  have hgeom : ∑ k ∈ Finset.range K, r ^ k ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr_lt1.ne]
    have hnum : 1 - r ^ K ≤ 1 := by linarith [pow_nonneg hr_pos.le K]
    rw [show (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) by
      have hne : r - 1 ≠ 0 := by linarith
      have hne2 : 1 - r ≠ 0 := by linarith
      field_simp [hne, hne2]; ring]
    rw [← one_div]; exact div_le_div_of_nonneg_right hnum h1mr.le
  calc ∑ k ∈ Finset.range K, Real.exp (-((V - C_sm + (k : ℝ)) ^ 2) / L_δ)
      ≤ ∑ k ∈ Finset.range K, Real.exp (-(V - C_sm) ^ 2 / L_δ) * r ^ k := Finset.sum_le_sum fun k _ => hterm k
    _ = Real.exp (-(V - C_sm) ^ 2 / L_δ) * ∑ k ∈ Finset.range K, r ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.exp C_sm * Real.exp (-V ^ 2 / L_δ)) * (1 - r)⁻¹ :=
        mul_le_mul hbase hgeom (Finset.sum_nonneg fun _ _ => pow_nonneg hr_pos.le _) (by positivity)
    _ = (Real.exp C_sm / (1 - r)) * Real.exp (-V ^ 2 / L_δ) := by ring

/-- Tail Markov ratio without Stirling: for `L_δ ≥ 10^6`, `V ≤ ½ L_δ`, `q = ⌊L_δ⌋₊`, `v ≤ 2 L_δ`:
`q! * v^q / (5 L_δ)^{2q} ≤ 100 * L_δ^{-1/2} * exp(-V² / L_δ)`. -/
lemma cor2_tail_markov_ratio_le {L_δ V v : ℝ} (hL : (10 ^ 6 : ℝ) ≤ L_δ)
    (hV_hi : V ≤ (1 / 2 : ℝ) * L_δ) (hV_nn : 0 ≤ V) (hv_nn : 0 ≤ v) (hv : v ≤ 2 * L_δ) :
    let q := ⌊L_δ⌋₊
    ((Nat.factorial q : ℝ) * v ^ q) / (5 * L_δ) ^ (2 * q) ≤
      100 * L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_δ) := by
  intro q
  have hL0 : 0 < L_δ := by linarith
  have hq_le : (q : ℝ) ≤ L_δ := Nat.floor_le hL0.le
  have hq_ge : L_δ - 1 ≤ (q : ℝ) := by linarith [Nat.lt_floor_add_one L_δ]
  have hfac : (Nat.factorial q : ℝ) ≤ L_δ ^ q := by
    have h1 : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le q)
  have hnum : (Nat.factorial q : ℝ) * v ^ q ≤ (2 * L_δ ^ 2) ^ q := by
    calc (Nat.factorial q : ℝ) * v ^ q
        ≤ L_δ ^ q * (2 * L_δ) ^ q := mul_le_mul hfac (pow_le_pow_left₀ hv_nn hv q) (pow_nonneg hv_nn q) (by positivity)
      _ = (2 * L_δ ^ 2) ^ q := by rw [← mul_pow]; congr 1; ring
  have hden : (5 * L_δ) ^ (2 * q) = (25 * L_δ ^ 2) ^ q := by
    rw [pow_mul]; congr 1; ring
  have hrat : ((Nat.factorial q : ℝ) * v ^ q) / (5 * L_δ) ^ (2 * q) ≤ (Real.exp (-2)) ^ q := by
    rw [hden]
    calc ((Nat.factorial q : ℝ) * v ^ q) / (25 * L_δ ^ 2) ^ q
        ≤ (2 * L_δ ^ 2) ^ q / (25 * L_δ ^ 2) ^ q := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (2 / 25 : ℝ) ^ q := by rw [← div_pow]; congr 1; field_simp [hL0.ne']
      _ ≤ (Real.exp (-2)) ^ q := by
          refine pow_le_pow_left₀ (by norm_num) ?_ q
          have he2 : (Real.exp 2) ≤ (25 / 2 : ℝ) := by
            have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos 1]
          rw [Real.exp_neg]
          have h1 := inv_anti₀ (Real.exp_pos 2) he2
          norm_num at h1; exact h1
  have hexp_q : (Real.exp (-2)) ^ q ≤ Real.exp 2 * Real.exp (-2 * L_δ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    linarith only [hq_ge]
  have hV_bd : -L_δ / 4 ≤ -V ^ 2 / L_δ := by
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hL0 (by norm_num : (0 : ℝ) < 4)]
    nlinarith only [hV_hi, hV_nn]
  have hL_rpow : L_δ ^ (1 / 2 : ℝ) ≤ Real.exp (L_δ) := by
    have h1 : L_δ ^ (1 / 2 : ℝ) ≤ L_δ := by
      have hL1 : 1 ≤ L_δ := by linarith
      simpa using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    linarith [Real.add_one_le_exp L_δ]
  have hexp2_le : Real.exp 2 ≤ 100 := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos 1]
  have hfinal : Real.exp (-2 * L_δ) ≤ L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_δ) := by
    rw [Real.rpow_neg hL0.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
    calc Real.exp (-2 * L_δ) * L_δ ^ (1 / 2 : ℝ)
        ≤ Real.exp (-2 * L_δ) * Real.exp L_δ := mul_le_mul_of_nonneg_left hL_rpow (Real.exp_pos _).le
      _ = Real.exp (-L_δ) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-L_δ / 4) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (-V ^ 2 / L_δ) := Real.exp_le_exp.mpr hV_bd
  calc ((Nat.factorial q : ℝ) * v ^ q) / (5 * L_δ) ^ (2 * q)
      ≤ Real.exp 2 * Real.exp (-2 * L_δ) := hrat.trans hexp_q
    _ ≤ 100 * (L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_δ)) :=
        mul_le_mul hexp2_le hfinal (Real.exp_pos _).le (by norm_num)
    _ = 100 * L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_δ) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `qOne_eval_norm_sq` at `t = 1` and `blkGridBox_card_le` at `Δ = 10, U_bd = 2`. -/
example :
    ‖∑ n ∈ Finset.Icc 1 1, qOne n * ((n : ℂ) ^ (-(1 : ℂ) * Complex.I))‖ ^ 2 = 1 ∧
    ((blkGridBox 10 2).card : ℝ) ≤ 2 * (2 + 2) * 10 + 5 :=
  ⟨qOne_eval_norm_sq 1, blkGridBox_card_le (by norm_num) (by norm_num)⟩

end MicroWindow.LargeLambda
