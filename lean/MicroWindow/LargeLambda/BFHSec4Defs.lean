/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.LargeLambdaCor2Aux
import Mathlib.Tactic

/-!
# companion Pillar B — Lock-Step BFH §4 Definitions & Scale/Variance Lemmas (`BFHSec4Defs`)

100% pure-Mathlib (`Bucket B = 0`) definitions matching primary BFH `(4.3)`–`(4.5)` verbatim
(shared lock-step interface with sibling track `this-series`):
- `r_bfh`, `beta_j`, `T_j`, `K_bfh`, `c_bfh`, `z_bfh`
- `P_sub`, `Q_sq_sub`, `S_sub`, `S_ell_x`, `S_ell_j`
- `L_ell`, `U_ell`, `L_ell'`, `U_ell'`, `A_ell`, `G_ell`, `G_ell_j`
Plus scale bounds, telescoping identities, and variance bounds (`bfh_variance_upper`,
`bfh_variance_block1_lower`, `bfh_increment_variance_upper`) on `c / L_T T ≤ δ`,
`δ * L_T T ≤ (L_2 T)^13`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.ShellLowerBound

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 1. Lock-Step BFH §4 Definitions `(4.3)`–`(4.5)` -/

/-- BFH geometric step ratio `r = 101 / 100`. -/
def r_bfh : ℝ := 101 / 100

/-- BFH scale exponent `β_j(T) = (101 / 100)^{j - 1} * β₀(T)` (`1 ≤ j`). -/
def beta_j (j : ℕ) (T : ℝ) : ℝ := (101 / 100 : ℝ) ^ (j - 1) * beta0 T

/-- BFH prime cutoff `T_j(T) = T^{β_j(T)}`. -/
def T_j (j : ℕ) (T : ℝ) : ℝ := T ^ (beta_j j T)

/-- BFH scale count `K(θ, T) = ⌊log(θ / β₀(T)) / log(101 / 100)⌋₊ + 1`. -/
def K_bfh (θ T : ℝ) : ℕ := ⌊Real.log (θ / beta0 T) / Real.log (101 / 100)⌋₊ + 1

/-- BFH fluctuation width `c_ℓ(T) = β_ℓ(T)^{-1/90}`. -/
def c_bfh (ℓ : ℕ) (T : ℝ) : ℝ := (beta_j ℓ T) ^ (-(1 / 90 : ℝ))

/-- BFH log-scale parameter `z_ℓ(T) = log(1 / β_ℓ(T))`. -/
def z_bfh (ℓ : ℕ) (T : ℝ) : ℝ := Real.log (1 / beta_j ℓ T)

/-- Prime sub-interval Dirichlet polynomial on `(y, z]` with `x`-smoothing. -/
def P_sub (y z x δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeIoc y z, c_prime x δ p * (p : ℂ) ^ (-s)

/-- Prime-square sub-interval Dirichlet polynomial on `(min y √x, min z √x]` with `x`-smoothing. -/
def Q_sq_sub (y z x δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeIoc (min y (Real.sqrt x)) (min z (Real.sqrt x)),
    c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)

/-- Real-part sub-interval sum `S_{y,z}^{(x)}(δ, t)`. -/
def S_sub (y z x δ t : ℝ) : ℝ :=
  (P_sub y z x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
    Q_sq_sub y z x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re

/-- Truncated sum `S_ℓ^{(x)}(T, δ, t) = S_{0, T_ℓ}^{(x)}(δ, t)`. -/
def S_ell_x (ℓ : ℕ) (x T δ t : ℝ) : ℝ :=
  S_sub 0 (T_j ℓ T) x δ t

/-- BFH `(4.1)` multi-scale sum `S_ℓ^{(j)}(T, δ, t) = S_ℓ^{(T_j)}(T, δ, t)`. -/
def S_ell_j (ℓ j : ℕ) (T δ t : ℝ) : ℝ :=
  S_ell_x ℓ (T_j j T) T δ t

/-- BFH `(4.3)` lower envelope `L_ℓ(V, T) = V - c_ℓ(T)`. -/
def L_ell (V : ℝ) (ℓ : ℕ) (T : ℝ) : ℝ := V - c_bfh ℓ T

/-- BFH `(4.3)` upper envelope `U_ℓ(V, T) = V + c_ℓ(T)`. -/
def U_ell (V : ℝ) (ℓ : ℕ) (T : ℝ) : ℝ := V + c_bfh ℓ T

/-- BFH `(4.3)` widened lower envelope `L_ℓ'(V, T) = V - 5 c_ℓ(T)`. -/
def L_ell' (V : ℝ) (ℓ : ℕ) (T : ℝ) : ℝ := V - 5 * c_bfh ℓ T

/-- BFH `(4.3)` widened upper envelope `U_ℓ'(V, T) = V + 4 c_ℓ(T)`. -/
def U_ell' (V : ℝ) (ℓ : ℕ) (T : ℝ) : ℝ := V + 4 * c_bfh ℓ T

/-- BFH `(4.3)` increment event `A_ℓ` (`2 ≤ ℓ`). -/
def A_ell (_V T δ θ : ℝ) (ℓ : ℕ) : Set ℝ :=
  {t | ∀ j ∈ Finset.Icc ℓ (K_bfh θ T),
    |S_ell_j ℓ j T δ t - S_ell_j (ℓ - 1) j T δ t| ≤ 2 * c_bfh ℓ T}

/-- BFH `(4.3)` good event `G_ℓ` (`G_0 = Set.univ`). -/
def G_ell (V T δ θ : ℝ) (ℓ : ℕ) : Set ℝ :=
  {t | ∀ m ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc m (K_bfh θ T),
    S_ell_j m j T δ t ∈ Set.Icc (L_ell V m T) (U_ell V m T)}

/-- BFH `(4.4)` localized event `G_ℓ^{(j)}(u)`. -/
def G_ell_j (V T δ : ℝ) (ℓ j : ℕ) (u : ℝ) : Set ℝ :=
  {t | (∀ i ∈ Finset.Icc 1 (ℓ - 1),
      S_ell_j i j T δ t ∈ Set.Icc (L_ell V i T) (U_ell V i T)) ∧
    S_ell_j ℓ j T δ t ∈ Set.Icc (u - 1) u}

lemma G_ell_zero (V T δ θ : ℝ) : G_ell V T δ θ 0 = Set.univ := by
  ext t; simp [G_ell]

/-! ## 2. Telescoping & Sub-Interval Identities -/

lemma primeIoc_zero_eq_primeSet {z : ℝ} (_hz : 0 ≤ z) : primeIoc 0 z = primeSet z := by
  ext p; simp only [primeIoc, primeSet, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Nat.floor_zero]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.two_le, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.pos, h2⟩, hp⟩⟩

lemma primeIoc_union_primeIoc {y₁ y₂ y₃ : ℝ} (_h1 : 0 ≤ y₁) (h12 : y₁ ≤ y₂) (h23 : y₂ ≤ y₃) :
    primeIoc y₁ y₃ = primeIoc y₁ y₂ ∪ primeIoc y₂ y₃ := by
  ext p; simp only [primeIoc, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
  have hf12 : ⌊y₁⌋₊ ≤ ⌊y₂⌋₊ := Nat.floor_mono h12
  have hf23 : ⌊y₂⌋₊ ≤ ⌊y₃⌋₊ := Nat.floor_mono h23
  constructor
  · rintro ⟨⟨ha, hb⟩, hp⟩
    by_cases h : p ≤ ⌊y₂⌋₊
    · exact Or.inl ⟨⟨ha, h⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, hb⟩, hp⟩
  · rintro (⟨⟨ha, hb⟩, hp⟩ | ⟨⟨ha, hb⟩, hp⟩)
    · exact ⟨⟨ha, hb.trans hf23⟩, hp⟩
    · exact ⟨⟨lt_of_le_of_lt hf12 ha, hb⟩, hp⟩

lemma primeIoc_disjoint_primeIoc (y₁ y₂ y₃ : ℝ) : Disjoint (primeIoc y₁ y₂) (primeIoc y₂ y₃) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  have a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
  have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
  omega

lemma S_sub_add {y₁ y₂ y₃ x δ t : ℝ} (h1 : 0 ≤ y₁) (h12 : y₁ ≤ y₂) (h23 : y₂ ≤ y₃) :
    S_sub y₁ y₂ x δ t + S_sub y₂ y₃ x δ t = S_sub y₁ y₃ x δ t := by
  unfold S_sub P_sub Q_sq_sub
  rw [← Complex.add_re]
  congr 1
  have hP : ∑ p ∈ primeIoc y₁ y₃, c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (∑ p ∈ primeIoc y₁ y₂, c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
      (∑ p ∈ primeIoc y₂ y₃, c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
    rw [primeIoc_union_primeIoc h1 h12 h23, Finset.sum_union (primeIoc_disjoint_primeIoc _ _ _)]
  have hQ : ∑ p ∈ primeIoc (min y₁ (Real.sqrt x)) (min y₃ (Real.sqrt x)),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (∑ p ∈ primeIoc (min y₁ (Real.sqrt x)) (min y₂ (Real.sqrt x)),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
      (∑ p ∈ primeIoc (min y₂ (Real.sqrt x)) (min y₃ (Real.sqrt x)),
        c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
    rw [primeIoc_union_primeIoc (le_min h1 (Real.sqrt_nonneg x)) (min_le_min_right _ h12) (min_le_min_right _ h23),
      Finset.sum_union (primeIoc_disjoint_primeIoc _ _ _)]
  rw [hP, hQ]; ring

lemma S_ell_j_self_eq_S_x {j : ℕ} {T δ t : ℝ} (_hT : 1 ≤ T) (hTj : 1 ≤ T_j j T) :
    S_ell_j j j T δ t = S_x (T_j j T) δ t := by
  unfold S_ell_j S_ell_x S_sub P_sub Q_sq_sub S_x P_x Q_sq_x
  have hsq : Real.sqrt (T_j j T) ≤ T_j j T := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rw [primeIoc_zero_eq_primeSet (by linarith), min_eq_left (Real.sqrt_nonneg _),
    min_eq_right hsq, primeIoc_zero_eq_primeSet (Real.sqrt_nonneg _)]

/-! ## 3. Scale Properties of `beta_j`, `T_j`, `K_bfh`, `c_bfh`, `z_bfh` -/

lemma beta0_pos_and_le {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    0 < beta0 T ∧ beta0 T ≤ (10 ^ 26 : ℝ) ^ (-30 : ℤ) := by
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  unfold beta0
  refine ⟨Real.rpow_pos_of_pos hL2_pos _, ?_⟩
  rw [Real.rpow_neg hL2_pos.le, zpow_neg]
  have h30 : (L_2 T) ^ (30 : ℝ) = (L_2 T) ^ (30 : ℕ) := by norm_cast
  have h10 : ((10 ^ 26 : ℝ) ^ (30 : ℤ)) = (10 ^ 26 : ℝ) ^ (30 : ℕ) := zpow_natCast _ 30
  rw [h30, h10]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hL2_huge 30)

lemma beta_j_pos {j : ℕ} {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    0 < beta_j j T := by
  unfold beta_j; have := (beta0_pos_and_le hT).1; positivity

lemma beta_j_mono {i j : ℕ} (hij : i ≤ j) {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    beta_j i T ≤ beta_j j T := by
  unfold beta_j
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (beta0_pos_and_le hT).1.le

lemma T_j_mono {i j : ℕ} (hij : i ≤ j) {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    T_j i T ≤ T_j j T := by
  have hT1 : 1 ≤ T := by
    have := Real.add_one_le_exp (Real.exp (Real.exp 200)); have := Real.exp_pos (Real.exp 200); linarith
  exact Real.rpow_le_rpow_of_exponent_le hT1 (beta_j_mono hij hT)

lemma beta_j_succ {j : ℕ} (hj : 1 ≤ j) (T : ℝ) :
    beta_j (j + 1) T = (101 / 100 : ℝ) * beta_j j T := by
  unfold beta_j
  have heq : j + 1 - 1 = (j - 1) + 1 := by omega
  rw [heq, pow_succ']; ring

lemma beta_j_K_bounds {θ T : ℝ} (hθ : 0 < θ) (hθ_gt : beta0 T ≤ θ)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    θ / (101 / 100 : ℝ) < beta_j (K_bfh θ T) T ∧ beta_j (K_bfh θ T) T ≤ θ := by
  have hb0 := (beta0_pos_and_le hT).1
  have hlogr : 0 < Real.log (101 / 100 : ℝ) := Real.log_pos (by norm_num)
  have hdiv_nn : 0 ≤ Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ) :=
    div_nonneg (Real.log_nonneg ((one_le_div hb0).mpr hθ_gt)) hlogr.le
  set m := ⌊Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ)⌋₊
  have hm_le : (m : ℝ) * Real.log (101 / 100 : ℝ) ≤ Real.log (θ / beta0 T) :=
    (le_div_iff₀ hlogr).mp (Nat.floor_le hdiv_nn)
  have hm_gt : Real.log (θ / beta0 T) < ((m : ℝ) + 1) * Real.log (101 / 100 : ℝ) :=
    (div_lt_iff₀ hlogr).mp (Nat.lt_floor_add_one _)
  have hK_eq : beta_j (K_bfh θ T) T = (101 / 100 : ℝ) ^ m * beta0 T := by
    unfold beta_j K_bfh; simp [m]
  rw [hK_eq]
  have hpow_eq : (101 / 100 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (101 / 100 : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
  constructor
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 101 / 100)]
    have hexp : θ / beta0 T < (101 / 100 : ℝ) ^ (m + 1) := by
      have h1 : (101 / 100 : ℝ) ^ (m + 1) = Real.exp (((m : ℝ) + 1) * Real.log (101 / 100 : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
      rw [h1, ← Real.exp_log (div_pos hθ hb0)]
      exact Real.exp_lt_exp.mpr hm_gt
    have hmul := (div_lt_iff₀ hb0).mp hexp
    rw [pow_succ] at hmul; linarith only [hmul]
  · have hexp : (101 / 100 : ℝ) ^ m ≤ θ / beta0 T := by
      rw [hpow_eq, ← Real.exp_log (div_pos hθ hb0)]
      exact Real.exp_le_exp.mpr hm_le
    exact (le_div_iff₀ hb0).mp hexp

lemma beta_j_le_theta {θ T : ℝ} (hθ : 0 < θ) (hθ_gt : beta0 T ≤ θ)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) {j : ℕ} (hj : j ≤ K_bfh θ T) :
    beta_j j T ≤ θ :=
  (beta_j_mono hj hT).trans (beta_j_K_bounds hθ hθ_gt hT).2

lemma K_bfh_le_4000_L3 {θ T : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    (K_bfh θ T : ℝ) ≤ 4000 * L_3 T := by
  obtain ⟨_, _, hL2_pos, hL3_200, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  have hb0 := (beta0_pos_and_le hT).1
  have hlogr : (1 / 101 : ℝ) ≤ Real.log (101 / 100 : ℝ) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 101 / 100)
    norm_num at h1; exact h1
  have hlog_num : Real.log (θ / beta0 T) ≤ 30 * L_3 T := by
    rw [Real.log_div hθ.ne' hb0.ne']
    have hlogθ : Real.log θ ≤ 0 := Real.log_nonpos hθ.le hθ1
    have hlogb : Real.log (beta0 T) = -30 * L_3 T := by
      unfold beta0 L_3; rw [Real.log_rpow hL2_pos]; unfold L_2; ring
    linarith only [hlogθ, hlogb]
  unfold K_bfh; push_cast
  by_cases hnn : 0 ≤ Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ)
  · have hfl := Nat.floor_le hnn
    have hdiv : Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ) ≤ 3030 * L_3 T := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [hlog_num, hlogr, hL3_200]
    linarith only [hfl, hdiv, hL3_200]
  · push Not at hnn
    rw [Nat.floor_of_nonpos hnn.le]; push_cast; linarith only [hL3_200]

lemma T_j_ge_exp6 {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) {j : ℕ} (hj : 1 ≤ j) :
    Real.exp 6 ≤ T_j j T ∧ (10 ^ 8 : ℝ) ≤ Real.sqrt (T_j j T) ∧ L_2 T ≤ Real.log (T_j j T) := by
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, hL2_31, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  have hbj_ge : beta0 T ≤ beta_j j T := by
    have h1 : beta_j 1 T = beta0 T := by unfold beta_j; simp
    linarith [h1, beta_j_mono hj hT]
  have hlog_ge : L_2 T ≤ Real.log (T_j j T) := by
    unfold T_j; rw [Real.log_rpow hT_pos]
    have h1 : beta0 T * L_T T ≥ L_2 T := by
      unfold beta0
      rw [Real.rpow_neg hL2_pos.le, ← div_eq_inv_mul, ge_iff_le, le_div_iff₀ (Real.rpow_pos_of_pos hL2_pos _)]
      have hpow : (L_2 T) ^ (30 : ℝ) = (L_2 T) ^ (30 : ℕ) := Real.rpow_natCast _ 30
      rw [hpow, show L_2 T * (L_2 T) ^ 30 = (L_2 T) ^ 31 by ring]
      exact hL2_31
    have h2 : beta0 T * L_T T ≤ beta_j j T * Real.log T :=
      mul_le_mul_of_nonneg_right hbj_ge hLT_pos.le
    linarith only [h1, h2]
  have hTj_pos : 0 < T_j j T := Real.rpow_pos_of_pos hT_pos _
  have hexp6 : Real.exp 6 ≤ T_j j T := by
    rw [← Real.exp_log hTj_pos]; exact Real.exp_le_exp.mpr (by linarith only [hlog_ge, hL2_huge])
  have h108 : (10 ^ 8 : ℝ) ≤ Real.sqrt (T_j j T) := by
    have h40 : (10 ^ 16 : ℝ) ≤ Real.exp 40 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow := pow_le_pow_left₀ (by norm_num) he 40
      have : (Real.exp 1) ^ 40 = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
      norm_num at hpow ⊢; linarith
    have hT16 : (10 ^ 16 : ℝ) ≤ T_j j T := by
      rw [← Real.exp_log hTj_pos]; exact h40.trans (Real.exp_le_exp.mpr (by linarith only [hlog_ge, hL2_huge]))
    rw [Real.le_sqrt (by positivity) hTj_pos.le]; norm_num; linarith only [hT16]
  exact ⟨hexp6, h108, hlog_ge⟩

lemma T_j_le_T_of_beta_le_one {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    {j : ℕ} (hb : beta_j j T ≤ 1) : T_j j T ≤ T := by
  have hT1 : 1 ≤ T := by
    have := Real.add_one_le_exp (Real.exp (Real.exp 200)); have := Real.exp_pos (Real.exp 200); linarith
  calc T_j j T = T ^ (beta_j j T) := rfl
    _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hb
    _ = T := Real.rpow_one T

lemma c_bfh_pos_and_anti {i j : ℕ} (hij : i ≤ j) {T : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    0 < c_bfh j T ∧ c_bfh j T ≤ c_bfh i T := by
  have hbi := beta_j_pos (j := i) hT
  have hbj := beta_j_pos (j := j) hT
  unfold c_bfh
  refine ⟨Real.rpow_pos_of_pos hbj _, ?_⟩
  rw [Real.rpow_neg hbj.le, Real.rpow_neg hbi.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hbi _) (Real.rpow_le_rpow hbi.le (beta_j_mono hij hT) (by norm_num))

lemma c_bfh_one_eq {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    c_bfh 1 T = (L_2 T) ^ (1 / 3 : ℝ) := by
  obtain ⟨_, _, hL2_pos, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  unfold c_bfh beta_j beta0
  simp only [Nat.sub_self, pow_zero, one_mul]
  rw [← Real.rpow_mul hL2_pos.le]; norm_num

lemma z_bfh_bounds {θ T : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K_bfh θ T) :
    0 < z_bfh ℓ T ∧ z_bfh ℓ T = 90 * Real.log (c_bfh ℓ T) ∧ z_bfh ℓ T ≤ 30 * L_3 T ∧
    z_bfh ℓ T ≤ 90 * c_bfh ℓ T := by
  obtain ⟨_, _, hL2_pos, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  have hb_pos := beta_j_pos (j := ℓ) hT
  have hb_le := beta_j_le_theta hθ hθ_gt hT hℓK
  have hb_ge : beta0 T ≤ beta_j ℓ T := by
    have h1 : beta_j 1 T = beta0 T := by unfold beta_j; simp
    linarith [h1, beta_j_mono hℓ1 hT]
  have h1div_gt : 1 < 1 / beta_j ℓ T := (one_lt_div hb_pos).mpr (by linarith)
  have hz_pos : 0 < z_bfh ℓ T := Real.log_pos h1div_gt
  have hz_eq : z_bfh ℓ T = 90 * Real.log (c_bfh ℓ T) := by
    unfold z_bfh c_bfh
    rw [one_div, Real.log_inv, Real.log_rpow hb_pos]; ring
  have hz_le_L3 : z_bfh ℓ T ≤ 30 * L_3 T := by
    unfold z_bfh L_3
    have hinv : 1 / beta_j ℓ T ≤ 1 / beta0 T := one_div_le_one_div_of_le (beta0_pos_and_le hT).1 hb_ge
    have hlog := Real.log_le_log (by positivity) hinv
    have hlogb : Real.log (1 / beta0 T) = 30 * Real.log (L_2 T) := by
      unfold beta0; rw [one_div, Real.log_inv, Real.log_rpow hL2_pos]; ring
    change Real.log (1 / beta_j ℓ T) ≤ 30 * Real.log (L_2 T)
    linarith only [hlog, hlogb]
  have hz_le_c : z_bfh ℓ T ≤ 90 * c_bfh ℓ T := by
    rw [hz_eq]
    have hc_pos := (c_bfh_pos_and_anti (i := ℓ) le_rfl hT).1
    linarith [Real.log_le_sub_one_of_pos hc_pos]
  exact ⟨hz_pos, hz_eq, hz_le_L3, hz_le_c⟩

/-! ## 4. Micro-to-Intermediate Variance Bounds (`c / L_T ≤ δ`, `δ * L_T ≤ L_2^13`) -/

lemma bfh_L_delta_bounds {c T δ : ℝ} (hc : 0 < c)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) :
    L_2 T - 13 * L_3 T ≤ L_delta δ ∧ L_delta δ ≤ L_2 T + |Real.log (1 / c)| ∧ 0 < δ := by
  obtain ⟨_, hLT_pos, hL2_pos, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have h1 : L_2 T - 13 * L_3 T ≤ L_delta δ := by
    unfold L_delta L_2 L_3
    have hinv : L_T T / (L_2 T) ^ 13 ≤ 1 / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ_pos]; linarith only [hδ_hi]
    have hlog := Real.log_le_log (by positivity) hinv
    rw [Real.log_div hLT_pos.ne' (by positivity), Real.log_pow] at hlog
    unfold L_T L_2 at hlog; push_cast at hlog; linarith only [hlog]
  have h2 : L_delta δ ≤ L_2 T + |Real.log (1 / c)| := by
    unfold L_delta L_2
    have hinv : 1 / δ ≤ (1 / c) * L_T T := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ hδ_pos hc]
      have hmul := mul_le_mul_of_nonneg_right hδ_lo hLT_pos.le
      rw [div_mul_cancel₀ _ hLT_pos.ne'] at hmul; linarith only [hmul]
    have hlog := Real.log_le_log (by positivity) hinv
    rw [Real.log_mul (by positivity) hLT_pos.ne'] at hlog
    unfold L_T at hlog; linarith [le_abs_self (Real.log (1 / c))]
  exact ⟨h1, h2, hδ_pos⟩

lemma bfh_Z_lam_le {c θ T δ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ_gt : beta0 T ≤ θ) (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K_bfh θ T) :
    Z_lam (δ * Real.log (T_j j T)) ≤ 2 + |Real.log (1 / c)| + z_bfh j T := by
  obtain ⟨hT_pos, hLT_pos, _, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hbj_pos := beta_j_pos (j := j) hT
  have hlogT : Real.log (T_j j T) = beta_j j T * L_T T := by
    unfold T_j L_T; rw [Real.log_rpow hT_pos]
  have hlam_ge : c * beta_j j T ≤ δ * Real.log (T_j j T) := by
    rw [hlogT]
    have hmul := mul_le_mul_of_nonneg_right hδ_lo hLT_pos.le
    rw [div_mul_cancel₀ _ hLT_pos.ne'] at hmul
    nlinarith only [hmul, hbj_pos]
  have hlam_pos : 0 < δ * Real.log (T_j j T) := lt_of_lt_of_le (by positivity) hlam_ge
  have h1 := Z_lam_le_log_one_add_inv hlam_pos
  by_cases hcb : 1 ≤ (1 / c) * (1 / beta_j j T)
  · have hle : 1 + 1 / (δ * Real.log (T_j j T)) ≤ 2 * ((1 / c) * (1 / beta_j j T)) := by
      have h1' : 1 / (δ * Real.log (T_j j T)) ≤ (1 / c) * (1 / beta_j j T) := by
        rw [one_div_mul_one_div]; exact one_div_le_one_div_of_le (by positivity) hlam_ge
      linarith only [h1', hcb]
    have hlog := (Real.log_le_log (by positivity) hle).trans_eq (by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity)])
    have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    unfold z_bfh; linarith only [h1, hlog, hlog2, le_abs_self (Real.log (1 / c))]
  · push Not at hcb
    have hle2 : 1 + 1 / (δ * Real.log (T_j j T)) ≤ 2 := by
      have h1' : 1 / (δ * Real.log (T_j j T)) ≤ (1 / c) * (1 / beta_j j T) := by
        rw [one_div_mul_one_div]; exact one_div_le_one_div_of_le (by positivity) hlam_ge
      linarith only [h1', hcb]
    have hlog : Real.log (1 + 1 / (δ * Real.log (T_j j T))) ≤ 2 :=
      (Real.log_le_log (by positivity) hle2).trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
    have hz_pos := (z_bfh_bounds hθ hθ1 hθ_gt hT hj1 hjK).1
    linarith only [h1, hlog, abs_nonneg (Real.log (1 / c)), hz_pos]

/-- Upper variance bound on `p ≤ T_ℓ` with `T_j`-smoothing (`1 ≤ ℓ ≤ j ≤ K`). -/
lemma bfh_variance_upper {c θ T δ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ_gt : beta0 T ≤ θ) (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2)
    {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T) :
    ∑ p ∈ primeSet (T_j ℓ T), ‖c_prime (T_j j T) δ p‖ ^ 2 / (p : ℝ) ≤
      L_delta δ + (90 + 80 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + 320) * (1 + (z_bfh ℓ T) ^ 2) := by
  obtain ⟨_, hLT_pos, _, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lo
  have hTℓ := (T_j_ge_exp6 hT hℓ1).1
  have hTℓj : T_j ℓ T ≤ T_j j T := T_j_mono hℓj hT
  have hv := bfh_lemma23_general_variance hTℓ hTℓj hδ_pos hδ_ub
  have hmin : Real.log (min (Real.log (T_j ℓ T)) (1 / δ)) ≤ L_delta δ := by
    unfold L_delta
    have hlogℓ : 0 < Real.log (T_j ℓ T) := by
      have := (T_j_ge_exp6 hT hℓ1).2.2
      obtain ⟨_, _, hL2_pos, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
      linarith
    exact Real.log_le_log (lt_min hlogℓ (by positivity)) (min_le_right _ _)
  have hZ := bfh_Z_lam_le hc hθ hθ1 hθ_gt hT hδ_lo (hℓ1.trans hℓj) hjK
  have hzj_le : z_bfh j T ≤ z_bfh ℓ T := by
    unfold z_bfh
    exact Real.log_le_log (by have := beta_j_pos (j := j) hT; positivity)
      (one_div_le_one_div_of_le (beta_j_pos (j := ℓ) hT) (beta_j_mono hℓj hT))
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) := by
    have hlogj : 0 < Real.log (T_j j T) := by
      have := (T_j_ge_exp6 hT (hℓ1.trans hℓj)).2.2
      obtain ⟨_, _, hL2_pos, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
      linarith
    exact Z_lam_nonneg (mul_pos hδ_pos hlogj)
  have hK_le : 10 + 2 * Z_lam (δ * Real.log (T_j j T)) ≤ (14 + 2 * |Real.log (1 / c)|) + 2 * z_bfh ℓ T := by
    linarith only [hZ, hzj_le]
  have hK_sq : (10 + 2 * Z_lam (δ * Real.log (T_j j T))) ^ 2 ≤
      2 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + 8 * (z_bfh ℓ T) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by linarith only [hZ_nn]) hK_le 2
    nlinarith only [h1, sq_nonneg ((14 + 2 * |Real.log (1 / c)|) - 2 * z_bfh ℓ T)]
  have hA_nn : 0 ≤ (14 + 2 * |Real.log (1 / c)|) ^ 2 := sq_nonneg _
  have hz_sq_nn : 0 ≤ (z_bfh ℓ T) ^ 2 := sq_nonneg _
  nlinarith only [hv, hmin, hK_sq, hA_nn, hz_sq_nn]

/-- Increment variance bound on `(T_{ℓ-1}, T_ℓ]` (`2 ≤ ℓ ≤ j ≤ K`). -/
lemma bfh_increment_variance_upper {c θ T δ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ_gt : beta0 T ≤ θ) (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (_hδ_ub : δ ≤ 1 / 2)
    {ℓ j : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T) :
    ∑ p ∈ primeIoc (T_j (ℓ - 1) T) (T_j ℓ T), ‖c_prime (T_j j T) δ p‖ ^ 2 / (p : ℝ) ≤
      (100 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 400) * (1 + (z_bfh ℓ T) ^ 2) := by
  obtain ⟨hT_pos, hLT_pos, _, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓm1 : 1 ≤ ℓ - 1 := by omega
  have hTℓm1_ge4 : 4 ≤ T_j (ℓ - 1) T := by
    have h1 := (T_j_ge_exp6 hT hℓm1).1
    have h2 : (4 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
    linarith only [h1, h2]
  have hTℓ_ge4 : 4 ≤ T_j ℓ T := hTℓm1_ge4.trans (T_j_mono (by omega) hT)
  have hm1 := (abs_le.mp (mertens_second_approx hTℓm1_ge4)).1
  have hm2 := (abs_le.mp (mertens_second_approx hTℓ_ge4)).2
  have hpart : (Finset.Icc 1 ⌊T_j ℓ T⌋₊).filter Nat.Prime =
      (Finset.Icc 1 ⌊T_j (ℓ - 1) T⌋₊).filter Nat.Prime ∪ primeIoc (T_j (ℓ - 1) T) (T_j ℓ T) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, primeIoc, Finset.mem_Ioc]
    have hfl : ⌊T_j (ℓ - 1) T⌋₊ ≤ ⌊T_j ℓ T⌋₊ := Nat.floor_mono (T_j_mono (by omega) hT)
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h : p ≤ ⌊T_j (ℓ - 1) T⌋₊
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hfl⟩, hp⟩
      · exact ⟨⟨hp.one_le, h2⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 ⌊T_j (ℓ - 1) T⌋₊).filter Nat.Prime) (primeIoc (T_j (ℓ - 1) T) (T_j ℓ T)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hsum_inv : ∑ p ∈ primeIoc (T_j (ℓ - 1) T) (T_j ℓ T), (1 : ℝ) / (p : ℝ) ≤ 45 := by
    have hsum_eq : ∑ p ∈ (Finset.Icc 1 ⌊T_j ℓ T⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ (Finset.Icc 1 ⌊T_j (ℓ - 1) T⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ primeIoc (T_j (ℓ - 1) T) (T_j ℓ T), (1 : ℝ) / (p : ℝ)) := by
      rw [hpart, Finset.sum_union hdisj]
    have hlog_diff : Real.log (Real.log (T_j ℓ T)) - Real.log (Real.log (T_j (ℓ - 1) T)) ≤ 1 := by
      have hlog1 : Real.log (T_j ℓ T) = (101 / 100 : ℝ) * Real.log (T_j (ℓ - 1) T) := by
        unfold T_j; rw [Real.log_rpow hT_pos, Real.log_rpow hT_pos]
        have hb := beta_j_succ hℓm1 T
        rw [show ℓ - 1 + 1 = ℓ by omega] at hb; rw [hb]; ring
      have hpos_m1 : 0 < Real.log (T_j (ℓ - 1) T) := Real.log_pos (by linarith)
      rw [hlog1, Real.log_mul (by norm_num) hpos_m1.ne']
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
    linarith only [hm1, hm2, hsum_eq, hlog_diff]
  have hZ := bfh_Z_lam_le hc hθ hθ1 hθ_gt hT hδ_lo (hℓ1.trans hℓj) hjK
  have hzj_le : z_bfh j T ≤ z_bfh ℓ T := by
    unfold z_bfh
    exact Real.log_le_log (by have := beta_j_pos (j := j) hT; positivity)
      (one_div_le_one_div_of_le (beta_j_pos (j := ℓ) hT) (beta_j_mono hℓj hT))
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) :=
    Z_lam_nonneg (mul_pos hδ_pos (Real.log_pos (by linarith [hTℓ_ge4, T_j_mono hℓj hT])))
  have hc_bd : ∀ p ∈ primeIoc (T_j (ℓ - 1) T) (T_j ℓ T),
      ‖c_prime (T_j j T) δ p‖ ≤ 12 + 2 * Z_lam (δ * Real.log (T_j j T)) := fun p hp => by
    have hp_pr := primeIoc_prime _ _ p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
    have hp_le : (p : ℝ) ≤ T_j j T :=
      (le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (by linarith))).trans (T_j_mono hℓj hT)
    have hLx : 0 < Real.log (T_j j T) := Real.log_pos (by linarith [hTℓ_ge4, T_j_mono hℓj hT])
    have hu1 : Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 := (div_le_one hLx).mpr (Real.log_le_log hp_pos hp_le)
    have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log (T_j j T) := div_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_le)) hLx.le
    have hb := (abs_b_delta_prime_add_one_le hp_pr hp_le hδ_pos).2
    have hprod : (Real.log (p : ℝ) / Real.log (T_j j T)) * (1 - Real.log (p : ℝ) / Real.log (T_j j T)) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (Real.log (p : ℝ) / Real.log (T_j j T) - 1 / 2)]
    have hb_le : |b_delta p (T_j j T) δ| ≤ 12 + 2 * Z_lam (δ * Real.log (T_j j T)) := by
      nlinarith only [hb, hu1, hprod, hZ_nn]
    unfold c_prime
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
    have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp_pr.one_le) (by linarith)
    exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans hb_le
  set K := 12 + 2 * Z_lam (δ * Real.log (T_j j T))
  have hK_nn : 0 ≤ K := by dsimp only [K]; linarith only [hZ_nn]
  have hK_sq : K ^ 2 ≤ 2 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 8 * (z_bfh ℓ T) ^ 2 := by
    have hK_le : K ≤ (16 + 2 * |Real.log (1 / c)|) + 2 * z_bfh ℓ T := by dsimp only [K]; linarith only [hZ, hzj_le]
    have h1 := pow_le_pow_left₀ hK_nn hK_le 2
    nlinarith only [h1, sq_nonneg ((16 + 2 * |Real.log (1 / c)|) - 2 * z_bfh ℓ T)]
  calc ∑ p ∈ primeIoc (T_j (ℓ - 1) T) (T_j ℓ T), ‖c_prime (T_j j T) δ p‖ ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ primeIoc (T_j (ℓ - 1) T) (T_j ℓ T), K ^ 2 * ((1 : ℝ) / (p : ℝ)) :=
        Finset.sum_le_sum fun p hp => by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc_bd p hp) 2) (Nat.cast_nonneg p)
    _ = K ^ 2 * ∑ p ∈ primeIoc (T_j (ℓ - 1) T) (T_j ℓ T), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ K ^ 2 * 45 := mul_le_mul_of_nonneg_left hsum_inv (sq_nonneg _)
    _ ≤ (100 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 400) * (1 + (z_bfh ℓ T) ^ 2) := by
        have hA := sq_nonneg (16 + 2 * |Real.log (1 / c)|); have hz2 := sq_nonneg (z_bfh ℓ T)
        have h45 : K ^ 2 * 45 ≤ 90 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 360 * (z_bfh ℓ T) ^ 2 := by
          linarith only [hK_sq]
        nlinarith only [h45, hA, hz2]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `G_ell_zero` and `r_bfh = 101 / 100`. -/
example : r_bfh = 101 / 100 ∧ G_ell 1 2 3 4 0 = Set.univ :=
  ⟨rfl, G_ell_zero 1 2 3 4⟩

end MicroWindow.LargeLambda

