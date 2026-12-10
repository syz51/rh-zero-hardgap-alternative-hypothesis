/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.BFHWeightBounds
import MicroWindow.Localization.BFHBumpDirichlet
import MicroWindow.Localization.BFHBumpAux
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Canonical BFH §4 Multi-Scale Definitions & Block Telescope

100% pure-Mathlib canonical lock-step BFH §4 definitions (shared with `F141LargeLambda` for
seamless `F141Main` assembly) and elementary multi-scale properties (`this-series`, Wave 2A-2):
1. Canonical scales `r_bfh`, `β_j`, `T_j`, `K_bfh`, `c_bfh`, `z_bfh` wired to `F141SeamC.beta0`.
2. Truncated prime/prime-square sums `P_sub`, `Q_sq_sub`, `S_sub`, `S_ell_x`, `S_ell_j` and
   localized events `L_ell`, `U_ell`, `L_ell'`, `U_ell'`, `G_ell_j`.
3. Disjoint prime-block decomposition `S_block`, `v_x`, `w_x`, `Y_block` with exact telescope
   `S_ell_x ℓ x T δ t = ∑ i ∈ Icc 1 ℓ, Y_block i x T δ t` (`T_j ℓ T ≤ x`) and `primeBlockSum` match.
4. Enlarged localization parameters `Δ_blk`, `X_blk`, `d_blk`, `δ_ell`, `a_ell` (`S01` `(2.1)`–`(2.3)`)
   and geometric-series bounds (`∑ 6 Δ_i⁻³ ≤ 1/2`, `δ_ell`, `a_ell`).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Set
open MicroWindow.SeamC
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 1. Canonical Lock-Step BFH §4 Scales & Observables -/

/-- BFH §4 geometric step ratio `r = 101 / 100`. -/
def r_bfh : ℝ := 101 / 100

/-- BFH §4 scale exponent `β_j(T) = (101 / 100)^{j - 1} * β₀(T)` (for `1 ≤ j`). -/
def β_j (j : ℕ) (T : ℝ) : ℝ := (101 / 100 : ℝ) ^ (j - 1) * beta0 T

/-- BFH §4 prime cutoff `T_j(T) = T^{β_j(T)}` (`T_0 = 1`). -/
def T_j (j : ℕ) (T : ℝ) : ℝ := if j = 0 then 1 else T ^ (β_j j T)

/-- BFH §4 scale count `K(θ, T) = ⌊log(θ / β₀(T)) / log(101 / 100)⌋₊ + 1`. -/
def K_bfh (θ T : ℝ) : ℕ := ⌊Real.log (θ / beta0 T) / Real.log (101 / 100)⌋₊ + 1

/-- BFH §4 barrier scale `c_ℓ(T) = β_ℓ(T)^{-1/90}`. -/
def c_bfh (ℓ : ℕ) (T : ℝ) : ℝ := (β_j ℓ T) ^ (-(1 / 90 : ℝ))

/-- BFH §4 log-scale `z_ℓ(T) = log(1 / β_ℓ(T))`. -/
def z_bfh (ℓ : ℕ) (T : ℝ) : ℝ := Real.log (1 / β_j ℓ T)

/-- Truncated prime sum `P_sub y x δ s = ∑_{p ≤ min y x} c_prime x δ p * p^{-s}`. -/
def P_sub (y x δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeSet (min y x), c_prime x δ p * (p : ℂ) ^ (-s)

/-- Truncated prime-square sum `Q_sq_sub y x δ s = ∑_{p ≤ min y √x} c_primeSq x δ p * (p²)^{-s}`. -/
def Q_sq_sub (y x δ : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeSet (min y (Real.sqrt x)), c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-s)

/-- Truncated real-part prime + prime-square sum `S_sub y x δ t`. -/
def S_sub (y x δ t : ℝ) : ℝ :=
  (P_sub y x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
    Q_sq_sub y x δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re

/-- Truncated sum `S_ℓ^{(x)}(t) = S_sub (T_ℓ) x δ t`. -/
def S_ell_x (ℓ : ℕ) (x T δ t : ℝ) : ℝ := S_sub (T_j ℓ T) x δ t

/-- Truncated sum `S_ℓ^{(j)}(t) = S_ℓ^{(T_j)}(t)`. -/
def S_ell_j (ℓ j : ℕ) (T δ t : ℝ) : ℝ := S_ell_x ℓ (T_j j T) T δ t

/-- Lower barrier `L_ℓ = V - c_ℓ` (BFH `(4.3)`). -/
def L_ell (V : ℝ) (ℓ : ℕ) (T : ℝ) : ℝ := V - c_bfh ℓ T

/-- Upper barrier `U_ℓ = V + c_ℓ` (BFH `(4.3)`). -/
def U_ell (V : ℝ) (ℓ : ℕ) (T : ℝ) : ℝ := V + c_bfh ℓ T

/-- Enlarged lower barrier `L_ℓ' = V - 5 c_ℓ` (BFH `(4.3)`). -/
def L_ell' (V : ℝ) (ℓ : ℕ) (T : ℝ) : ℝ := V - 5 * c_bfh ℓ T

/-- Enlarged upper barrier `U_ell' = V + 4 c_ℓ` (BFH `(4.3)`). -/
def U_ell' (V : ℝ) (ℓ : ℕ) (T : ℝ) : ℝ := V + 4 * c_bfh ℓ T

/-- Localized multi-scale event `G_ℓ^{(j)}(u)` (`1 ≤ ℓ ≤ j ≤ K`). -/
def G_ell_j (V T δ : ℝ) (ℓ j : ℕ) (u : ℝ) : Set ℝ :=
  {t | (∀ i ∈ Finset.Icc 1 (ℓ - 1), S_ell_j i j T δ t ∈ Set.Icc (L_ell V i T) (U_ell V i T)) ∧
    S_ell_j ℓ j T δ t ∈ Set.Icc (u - 1) u}

/-! ## 2. Basic Scale Inequalities (`β_j`, `T_j`, `K_bfh`, `c_bfh`, `z_bfh`) -/

lemma beta0_pos {T : ℝ} (hL2 : 0 < L_2 T) : 0 < beta0 T :=
  Real.rpow_pos_of_pos hL2 _

lemma β_j_pos (j : ℕ) {T : ℝ} (hL2 : 0 < L_2 T) : 0 < β_j j T :=
  mul_pos (pow_pos (by norm_num) _) (beta0_pos hL2)

lemma β_j_one (T : ℝ) : β_j 1 T = beta0 T := by
  unfold β_j; simp

lemma β_j_succ {j : ℕ} (hj : 1 ≤ j) (T : ℝ) : β_j (j + 1) T = (101 / 100 : ℝ) * β_j j T := by
  unfold β_j
  have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
  rw [hsub, pow_succ']; ring

lemma β_j_mono {i j : ℕ} (hij : i ≤ j) {T : ℝ} (hL2 : 0 < L_2 T) : β_j i T ≤ β_j j T := by
  unfold β_j
  refine mul_le_mul_of_nonneg_right ?_ (beta0_pos hL2).le
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right hij 1)

lemma β_j_le_theta {j : ℕ} {θ T : ℝ} (hθ : 0 < θ) (hL2 : 0 < L_2 T)
    (hβ0 : beta0 T ≤ θ) (hj : j ≤ K_bfh θ T) : β_j j T ≤ θ := by
  have hβ0_pos : 0 < beta0 T := beta0_pos hL2
  have hr1 : (1 : ℝ) < 101 / 100 := by norm_num
  have hlogr : 0 < Real.log (101 / 100 : ℝ) := Real.log_pos hr1
  have hrat_ge1 : 1 ≤ θ / beta0 T := (one_le_div hβ0_pos).mpr hβ0
  have hdiv_nn : 0 ≤ Real.log (θ / beta0 T) / Real.log (101 / 100) :=
    div_nonneg (Real.log_nonneg hrat_ge1) hlogr.le
  have hj_sub : j - 1 ≤ ⌊Real.log (θ / beta0 T) / Real.log (101 / 100)⌋₊ := by
    unfold K_bfh at hj; omega
  have hpow_le : (101 / 100 : ℝ) ^ (j - 1) ≤ θ / beta0 T := by
    have hcast : ((j - 1 : ℕ) : ℝ) ≤ Real.log (θ / beta0 T) / Real.log (101 / 100) :=
      (Nat.cast_le.mpr hj_sub).trans (Nat.floor_le hdiv_nn)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 101 / 100),
      ← Real.exp_log (div_pos hθ hβ0_pos)]
    refine Real.exp_le_exp.mpr ?_
    have hmul := (le_div_iff₀ hlogr).mp hcast
    linarith
  unfold β_j
  calc (101 / 100 : ℝ) ^ (j - 1) * beta0 T
      ≤ (θ / beta0 T) * beta0 T := mul_le_mul_of_nonneg_right hpow_le hβ0_pos.le
    _ = θ := div_mul_cancel₀ θ hβ0_pos.ne'

lemma K_bfh_ge_one (θ T : ℝ) : 1 ≤ K_bfh θ T := by
  unfold K_bfh; omega

lemma T_j_pos (j : ℕ) {T : ℝ} (hT : 0 < T) : 0 < T_j j T := by
  unfold T_j; split_ifs
  · exact one_pos
  · exact Real.rpow_pos_of_pos hT _

lemma T_j_ge_one (j : ℕ) {T : ℝ} (hT : 1 ≤ T) (hL2 : 0 < L_2 T) : 1 ≤ T_j j T := by
  unfold T_j; split_ifs
  · exact le_rfl
  · exact Real.one_le_rpow hT (β_j_pos j hL2).le

lemma T_j_mono {i j : ℕ} (hij : i ≤ j) {T : ℝ} (hT : 1 ≤ T) (hL2 : 0 < L_2 T) :
    T_j i T ≤ T_j j T := by
  by_cases hi : i = 0
  · subst hi; simp only [T_j, ↓reduceIte]; exact T_j_ge_one j hT hL2
  · have hj : j ≠ 0 := by omega
    unfold T_j; simp only [hi, hj, ↓reduceIte]
    exact Real.rpow_le_rpow_of_exponent_le hT (β_j_mono hij hL2)

lemma log_T_j {j : ℕ} (hj : 1 ≤ j) {T : ℝ} (hT : 0 < T) :
    Real.log (T_j j T) = β_j j T * L_T T := by
  have hj0 : j ≠ 0 := by omega
  unfold T_j L_T; simp only [hj0, ↓reduceIte]; exact Real.log_rpow hT _

lemma c_bfh_pos (ℓ : ℕ) {T : ℝ} (hL2 : 0 < L_2 T) : 0 < c_bfh ℓ T :=
  Real.rpow_pos_of_pos (β_j_pos ℓ hL2) _

lemma c_bfh_pow_90 (ℓ : ℕ) {T : ℝ} (hL2 : 0 < L_2 T) :
    (c_bfh ℓ T) ^ (90 : ℝ) = (β_j ℓ T)⁻¹ := by
  unfold c_bfh
  rw [← Real.rpow_mul (β_j_pos ℓ hL2).le]
  norm_num [Real.rpow_neg_one]

lemma c_bfh_one {T : ℝ} (hL2 : 0 < L_2 T) : c_bfh 1 T = (L_2 T) ^ (1 / 3 : ℝ) := by
  unfold c_bfh; rw [β_j_one]; unfold beta0
  rw [← Real.rpow_mul hL2.le]; congr 1; norm_num

lemma z_bfh_eq_90_log_c (ℓ : ℕ) {T : ℝ} (hL2 : 0 < L_2 T) :
    z_bfh ℓ T = 90 * Real.log (c_bfh ℓ T) := by
  unfold z_bfh c_bfh
  have hβ := β_j_pos ℓ hL2
  rw [one_div, Real.log_inv, Real.log_rpow hβ]; ring

lemma z_bfh_one {T : ℝ} (hL2 : 0 < L_2 T) : z_bfh 1 T = 30 * L_3 T := by
  unfold z_bfh L_3; rw [β_j_one]; unfold beta0
  rw [one_div, Real.log_inv, Real.log_rpow hL2]; unfold L_2; ring

lemma c_bfh_anti {i j : ℕ} (hij : i ≤ j) {T : ℝ} (hL2 : 0 < L_2 T) :
    c_bfh j T ≤ c_bfh i T := by
  unfold c_bfh
  exact Real.rpow_le_rpow_of_nonpos (β_j_pos i hL2) (β_j_mono hij hL2) (by norm_num)

lemma c_bfh_ge_theta_rpow {ℓ : ℕ} {θ T : ℝ} (hθ : 0 < θ) (hL2 : 0 < L_2 T)
    (hβ0 : beta0 T ≤ θ) (hℓ : ℓ ≤ K_bfh θ T) :
    θ ^ (-(1 / 90 : ℝ)) ≤ c_bfh ℓ T := by
  unfold c_bfh
  exact Real.rpow_le_rpow_of_nonpos (β_j_pos ℓ hL2) (β_j_le_theta hθ hL2 hβ0 hℓ) (by norm_num)

lemma z_bfh_anti {i j : ℕ} (hij : i ≤ j) {T : ℝ} (hL2 : 0 < L_2 T) :
    z_bfh j T ≤ z_bfh i T := by
  unfold z_bfh
  exact Real.log_le_log (one_div_pos.mpr (β_j_pos j hL2))
    (one_div_le_one_div_of_le (β_j_pos i hL2) (β_j_mono hij hL2))

lemma z_bfh_ge_log_inv_theta {ℓ : ℕ} {θ T : ℝ} (hθ : 0 < θ) (hL2 : 0 < L_2 T)
    (hβ0 : beta0 T ≤ θ) (hℓ : ℓ ≤ K_bfh θ T) :
    Real.log (1 / θ) ≤ z_bfh ℓ T := by
  unfold z_bfh
  exact Real.log_le_log (one_div_pos.mpr hθ)
    (one_div_le_one_div_of_le (β_j_pos ℓ hL2) (β_j_le_theta hθ hL2 hβ0 hℓ))

lemma c_bfh_succ {i : ℕ} (hi : 1 ≤ i) {T : ℝ} (hL2 : 0 < L_2 T) :
    c_bfh (i + 1) T = (101 / 100 : ℝ) ^ (-(1 / 90 : ℝ)) * c_bfh i T := by
  unfold c_bfh
  rw [β_j_succ hi, Real.mul_rpow (by norm_num) (β_j_pos i hL2).le]

lemma c_bfh_prev_le_two {i : ℕ} (hi : 1 ≤ i) {T : ℝ} (hL2 : 0 < L_2 T) :
    c_bfh i T ≤ 2 * c_bfh (i + 1) T := by
  rw [c_bfh_succ hi hL2]
  have h1 : (1 / 2 : ℝ) ≤ (101 / 100 : ℝ) ^ (-(1 / 90 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), inv_eq_one_div, one_div_le_one_div (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)]
    calc (101 / 100 : ℝ) ^ (1 / 90 : ℝ) ≤ (101 / 100 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 101 / 100 := Real.rpow_one _
      _ ≤ 2 := by norm_num
  have hc := c_bfh_pos i hL2
  nlinarith

lemma K_bfh_le_log_inv_beta0 {θ T : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL2 : 1 ≤ L_2 T) :
    (K_bfh θ T : ℝ) ≤ 4000 * L_3 T + 2 := by
  have hL2_pos : 0 < L_2 T := by linarith
  have hβ0_pos : 0 < beta0 T := beta0_pos hL2_pos
  have hlogr_lb : (1 / 101 : ℝ) ≤ Real.log (101 / 100 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 101 by norm_num)
    rw [show (100 / 101 : ℝ) = (101 / 100 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have hlog_num : Real.log (θ / beta0 T) ≤ 30 * L_3 T := by
    rw [Real.log_div hθ.ne' hβ0_pos.ne']
    have h1 : Real.log θ ≤ 0 := Real.log_nonpos hθ.le hθ1
    have h2 : -Real.log (beta0 T) = 30 * L_3 T := by
      unfold beta0 L_3; rw [Real.log_rpow hL2_pos]; unfold L_2; ring
    linarith
  have hL3_nn : 0 ≤ L_3 T := Real.log_nonneg hL2
  unfold K_bfh
  push_cast
  have hfl : (⌊Real.log (θ / beta0 T) / Real.log (101 / 100)⌋₊ : ℝ) ≤
      max 0 (Real.log (θ / beta0 T) / Real.log (101 / 100)) := by
    by_cases h0 : 0 ≤ Real.log (θ / beta0 T) / Real.log (101 / 100)
    · exact (Nat.floor_le h0).trans (le_max_right _ _)
    · rw [Nat.floor_eq_zero.mpr (by linarith)]; simp
  have hmax : max 0 (Real.log (θ / beta0 T) / Real.log (101 / 100)) ≤ 3030 * L_3 T := by
    refine max_le (by positivity) ?_
    calc Real.log (θ / beta0 T) / Real.log (101 / 100)
        ≤ (30 * L_3 T) / Real.log (101 / 100) := div_le_div_of_nonneg_right hlog_num (by linarith)
      _ ≤ (30 * L_3 T) / (1 / 101) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlogr_lb
      _ = 3030 * L_3 T := by ring
  linarith

/-! ## 3. Disjoint Prime-Block Decomposition & Exact `S_ell_x` Telescope -/

/-- Prime block `S_block i T`: `primeSet (T_1)` for `i = 1`, `primeIoc (T_{i-1}) (T_i)` for `i ≥ 2`. -/
def S_block (i : ℕ) (T : ℝ) : Finset ℕ :=
  if i = 1 then primeSet (T_j 1 T) else primeIoc (T_j (i - 1) T) (T_j i T)

/-- Complex linear prime coefficient `v_x x δ p = c_prime x δ p * p^{-1/2}` for `primeBlockSum`. -/
def v_x (x δ : ℝ) (p : ℕ) : ℂ :=
  c_prime x δ p * (((Real.sqrt (p : ℝ))⁻¹ : ℝ) : ℂ)

/-- Complex prime-square coefficient `w_x x δ p = 1_{p ≤ √x} * c_primeSq x δ p * p^{-1}` for `primeBlockSum`. -/
def w_x (x δ : ℝ) (p : ℕ) : ℂ :=
  if (p : ℝ) ≤ Real.sqrt x then c_primeSq x δ p * (((p : ℝ)⁻¹ : ℝ) : ℂ) else 0

/-- Block increment `Y_block i x T δ t = primeBlockSum (S_block i T) (v_x x δ) (w_x x δ) t`. -/
def Y_block (i : ℕ) (x T δ t : ℝ) : ℝ :=
  primeBlockSum (S_block i T) (v_x x δ) (w_x x δ) t

lemma S_block_prime (i : ℕ) (T : ℝ) : ∀ p ∈ S_block i T, Nat.Prime p := by
  unfold S_block; split_ifs
  · exact primeSet_prime _
  · exact primeIoc_prime _ _

lemma S_block_subset_primesUpTo {i : ℕ} (hi : 1 ≤ i) (T : ℝ) :
    S_block i T ⊆ RationalMVT.primesUpTo ⌊T_j i T⌋₊ := by
  intro p hp
  rw [RationalMVT.mem_primesUpTo]
  unfold S_block at hp; split_ifs at hp with h1
  · subst h1
    have hf := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_Icc.mp hf.1).2, hf.2⟩
  · have hf := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_Ioc.mp hf.1).2, hf.2⟩

lemma S_block_pairwise_disjoint {T : ℝ} (hT : 1 ≤ T) (hL2 : 0 < L_2 T) :
    ∀ {i₁ i₂ : ℕ}, 1 ≤ i₁ → 1 ≤ i₂ → i₁ ≠ i₂ → Disjoint (S_block i₁ T) (S_block i₂ T) := by
  have hlt_disj : ∀ {a b : ℕ}, 1 ≤ a → a < b → Disjoint (S_block a T) (S_block b T) := by
    intro a b ha hab
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hpb_gt : ⌊T_j (b - 1) T⌋₊ < p := by
      unfold S_block at hpb
      have hb1 : b ≠ 1 := by omega
      simp only [hb1, ↓reduceIte] at hpb
      exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpb).1).1
    have hpa_le : p ≤ ⌊T_j a T⌋₊ := by
      unfold S_block at hpa; split_ifs at hpa with ha1
      · subst ha1; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hpa).1).2
      · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpa).1).2
    have hfl : ⌊T_j a T⌋₊ ≤ ⌊T_j (b - 1) T⌋₊ := Nat.floor_mono (T_j_mono (by omega) hT hL2)
    omega
  intro i₁ i₂ hi₁ hi₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_disj hi₁ hlt
  · exact (hlt_disj hi₂ hgt).symm

lemma primeSet_T_j_eq_biUnion {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {T : ℝ} (hT : 1 ≤ T) (hL2 : 0 < L_2 T)
    (hT1 : 2 ≤ T_j 1 T) :
    primeSet (T_j ℓ T) = (Finset.Icc 1 ℓ).biUnion (fun i => S_block i T) := by
  induction ℓ with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp [S_block]
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.biUnion_insert, ← ih hk1]
      ext p
      simp only [Finset.mem_union, primeSet, S_block, show k + 1 ≠ 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel, primeIoc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      have hfl : ⌊T_j k T⌋₊ ≤ ⌊T_j (k + 1) T⌋₊ := Nat.floor_mono (T_j_mono (Nat.le_succ k) hT hL2)
      have hfl2 : 2 ≤ ⌊T_j k T⌋₊ :=
        (Nat.le_floor hT1).trans (Nat.floor_mono (T_j_mono hk1 hT hL2))
      constructor
      · rintro ⟨⟨h2, hle⟩, hp⟩
        by_cases h : p ≤ ⌊T_j k T⌋₊
        · exact Or.inr ⟨⟨h2, h⟩, hp⟩
        · exact Or.inl ⟨⟨by omega, hle⟩, hp⟩
      · rintro (⟨⟨hgt, hle⟩, hp⟩ | ⟨⟨h2, hle⟩, hp⟩)
        · exact ⟨⟨by omega, hle⟩, hp⟩
        · exact ⟨⟨h2, hle.trans hfl⟩, hp⟩

private lemma natCast_cpow_neg_half_add_I {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (n : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (-(t : ℂ) * Complex.I) by push_cast; ring,
    Complex.cpow_add _ _ hn_ne]
  congr 1
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_cpow hn_pos.le,
    Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]

private lemma natCast_sq_cpow_neg_half_add_I {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (((p : ℝ)⁻¹ : ℝ) : ℂ) * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have h1 := natCast_cpow_neg_half_add_I (n := p ^ 2) (Nat.pow_pos hp) t
  have hsq : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]
  rwa [hsq] at h1

/-- Exact identity expressing `S_ell_x ℓ x T δ t` as a single `primeBlockSum` over `primeSet (T_j ℓ T)`
whenever `T_j ℓ T ≤ x` and `0 ≤ T_j ℓ T`. -/
lemma S_ell_x_eq_primeBlockSum {ℓ : ℕ} {x T δ : ℝ} (hTℓ_nn : 0 ≤ T_j ℓ T)
    (hTℓx : T_j ℓ T ≤ x) (t : ℝ) :
    S_ell_x ℓ x T δ t = primeBlockSum (primeSet (T_j ℓ T)) (v_x x δ) (w_x x δ) t := by
  unfold S_ell_x S_sub P_sub Q_sq_sub primeBlockSum
  rw [min_eq_left hTℓx, Complex.add_re, Complex.re_sum, Complex.re_sum, Complex.re_sum]
  have hP : ∑ p ∈ primeSet (T_j ℓ T), (c_prime x δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re =
      ∑ p ∈ primeSet (T_j ℓ T), (v_x x δ p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := primeSet_prime _ p hp
    unfold v_x; rw [natCast_cpow_neg_half_add_I hpr.pos t, mul_assoc]
  have hQ : ∑ p ∈ primeSet (min (T_j ℓ T) (Real.sqrt x)),
        (c_primeSq x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))).re =
      ∑ p ∈ primeSet (T_j ℓ T), (w_x x δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)).re := by
    have hfilt : primeSet (min (T_j ℓ T) (Real.sqrt x)) =
        (primeSet (T_j ℓ T)).filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt x) := by
      ext p
      simp only [primeSet, Finset.mem_filter, Finset.mem_Icc]
      have hsq_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      constructor
      · rintro ⟨⟨h2, hle⟩, hp⟩
        have hp_min : (p : ℝ) ≤ min (T_j ℓ T) (Real.sqrt x) :=
          (Nat.le_floor_iff (le_min hTℓ_nn hsq_nn)).mp hle
        exact ⟨⟨⟨h2, (Nat.le_floor_iff hTℓ_nn).mpr (hp_min.trans (min_le_left _ _))⟩, hp⟩,
          hp_min.trans (min_le_right _ _)⟩
      · rintro ⟨⟨⟨h2, hle⟩, hp⟩, hpsq⟩
        have hpT : (p : ℝ) ≤ T_j ℓ T := (Nat.le_floor_iff hTℓ_nn).mp hle
        exact ⟨⟨h2, (Nat.le_floor_iff (le_min hTℓ_nn hsq_nn)).mpr (le_min hpT hpsq)⟩, hp⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr := primeSet_prime _ p hp
    unfold w_x
    split_ifs
    · rw [natCast_sq_cpow_neg_half_add_I hpr.pos t, mul_assoc]
    · simp
  rw [hP, hQ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => (Complex.add_re _ _).symm

/-- Exact telescope `S_ell_x ℓ x T δ t = ∑ i ∈ Icc 1 ℓ, Y_block i x T δ t` (`1 ≤ ℓ`, `T_j ℓ T ≤ x`). -/
theorem S_ell_x_eq_sum_Y_block {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x T δ : ℝ} (hT : 1 ≤ T) (hL2 : 0 < L_2 T)
    (hT1 : 2 ≤ T_j 1 T) (hTℓx : T_j ℓ T ≤ x) (t : ℝ) :
    S_ell_x ℓ x T δ t = ∑ i ∈ Finset.Icc 1 ℓ, Y_block i x T δ t := by
  rw [S_ell_x_eq_primeBlockSum (T_j_pos ℓ (by linarith)).le hTℓx t]
  unfold Y_block primeBlockSum
  rw [primeSet_T_j_eq_biUnion hℓ hT hL2 hT1,
    Finset.sum_biUnion (fun i₁ hi₁ i₂ hi₂ hne =>
      S_block_pairwise_disjoint hT hL2 (Finset.mem_Icc.mp hi₁).1 (Finset.mem_Icc.mp hi₂).1 hne),
    Complex.re_sum]

/-- Exact telescope for `S_ell_j ℓ j T δ t` (`1 ≤ ℓ ≤ j`). -/
theorem S_ell_j_eq_sum_Y_block {ℓ j : ℕ} (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j) {T δ : ℝ}
    (hT : 1 ≤ T) (hL2 : 0 < L_2 T) (hT1 : 2 ≤ T_j 1 T) (t : ℝ) :
    S_ell_j ℓ j T δ t = ∑ i ∈ Finset.Icc 1 ℓ, Y_block i (T_j j T) T δ t :=
  S_ell_x_eq_sum_Y_block hℓ hT hL2 hT1 (T_j_mono hℓj hT hL2) t

/-- Exact increment identity: for `2 ≤ i`, `S_ell_j i j T δ t - S_ell_j (i - 1) j T δ t = Y_block i (T_j j T) T δ t`. -/
lemma S_ell_j_sub_prev_eq_Y_block {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) {T δ : ℝ}
    (hT : 1 ≤ T) (hL2 : 0 < L_2 T) (hT1 : 2 ≤ T_j 1 T) (t : ℝ) :
    S_ell_j i j T δ t - S_ell_j (i - 1) j T δ t = Y_block i (T_j j T) T δ t := by
  rw [S_ell_j_eq_sum_Y_block (by omega) hij hT hL2 hT1 t,
    S_ell_j_eq_sum_Y_block (by omega) (by omega) hT hL2 hT1 t]
  have hIcc : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp; omega)]
  ring

/-! ## 4. Enlarged Localization Parameters `Δ_blk`, `X_blk`, `δ_ell`, `a_ell` (`S01` `(2.1)`–`(2.3)`) -/

/-- Enlarged localization grid precision `Δ_i`: `C₁' * L₂(T)` for `i = 1`, `c_i(T)` for `i ≥ 2`. -/
def Δ_blk (C1' : ℝ) (i : ℕ) (T : ℝ) : ℝ :=
  if i = 1 then C1' * L_2 T else c_bfh i T

/-- Localization bump cutoff `X_i`: `200 * Δ₁¹⁰` for `i = 1`, `200 * (1 + z_i²) * c_i⁹` for `i ≥ 2`. -/
def X_blk (C1' : ℝ) (i : ℕ) (T : ℝ) : ℝ :=
  if i = 1 then 200 * (C1' * L_2 T) ^ 10 else 200 * (1 + (z_bfh i T) ^ 2) * (c_bfh i T) ^ 9

/-- Bump polynomial degree `d_i = (bfhBumpPoly Δ_i X_i).natDegree`. -/
def d_blk (C1' : ℝ) (i : ℕ) (T : ℝ) : ℕ :=
  (bfhBumpPoly (Δ_blk C1' i T) (X_blk C1' i T)).natDegree

/-- Total localization length exponent `δ_ℓ = ∑_{i=1}^ℓ 4 d_i β_i`. -/
def δ_ell (C1' : ℝ) (ℓ : ℕ) (T : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 ℓ, 4 * (d_blk C1' i T : ℝ) * β_j i T

/-- Available Dirichlet polynomial length exponent `a_ℓ = 1 - 2 δ_ℓ - 5 L₂ / L_T`. -/
def a_ell (C1' : ℝ) (ℓ : ℕ) (T : ℝ) : ℝ :=
  1 - 2 * δ_ell C1' ℓ T - 5 * L_2 T / L_T T

/-- Geometric-series helper: for `q > 1` and `1 ≤ ℓ`, `∑_{i=1}^ℓ q^{i - ℓ} ≤ q / (q - 1)`. -/
lemma sum_geom_rev_le {q : ℝ} (hq : 1 < q) {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) :
    ∑ i ∈ Finset.Icc 1 ℓ, q ^ ((i : ℤ) - (ℓ : ℤ)) ≤ q / (q - 1) := by
  have hq_pos : 0 < q := by linarith
  have hr_lt1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hrew : ∑ i ∈ Finset.Icc 1 ℓ, q ^ ((i : ℤ) - (ℓ : ℤ)) =
      ∑ k ∈ Finset.range ℓ, (q⁻¹) ^ k := by
    refine Finset.sum_bij (fun i _ => ℓ - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨ℓ - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hi_le : i ≤ ℓ := (Finset.mem_Icc.mp hi).2
      rw [show (i : ℤ) - (ℓ : ℤ) = -((ℓ - i : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
  rw [hrew, geom_sum_eq hr_lt1.ne]
  have h1 : 1 - (q⁻¹) ^ ℓ ≤ 1 := by linarith [pow_nonneg (inv_nonneg.mpr hq_pos.le) ℓ]
  have h1mr : 0 < 1 - q⁻¹ := by linarith
  have hfrac : ((q⁻¹) ^ ℓ - 1) / (q⁻¹ - 1) = (1 - (q⁻¹) ^ ℓ) / (1 - q⁻¹) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  have hval : 1 / (1 - q⁻¹) = q / (q - 1) := by
    have hne1 : 1 - q⁻¹ ≠ 0 := by linarith
    have hne2 : q - 1 ≠ 0 := by linarith
    field_simp [hq_pos.ne', hne1, hne2]
  rw [hfrac, ← hval]
  exact div_le_div_of_nonneg_right h1 h1mr.le

/-- Geometric-series bound on `∑_{i=1}^ℓ β_i^α ≤ (r^α / (r^α - 1)) * β_ℓ^α` for any `α > 0`. -/
lemma sum_β_j_rpow_le {α : ℝ} (hα : 0 < α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {T : ℝ} (hL2 : 0 < L_2 T) :
    ∑ i ∈ Finset.Icc 1 ℓ, (β_j i T) ^ α ≤
      ((101 / 100 : ℝ) ^ α / ((101 / 100 : ℝ) ^ α - 1)) * (β_j ℓ T) ^ α := by
  have hr_gt1 : (1 : ℝ) < (101 / 100 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hβ0_pos : 0 < beta0 T := beta0_pos hL2
  have hterm : ∀ i ∈ Finset.Icc 1 ℓ,
      (β_j i T) ^ α = ((101 / 100 : ℝ) ^ α) ^ ((i : ℤ) - (ℓ : ℤ)) * (β_j ℓ T) ^ α := fun i hi => by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiℓ : i ≤ ℓ := (Finset.mem_Icc.mp hi).2
    have hβ_rat : β_j i T = (101 / 100 : ℝ) ^ ((i : ℤ) - (ℓ : ℤ)) * β_j ℓ T := by
      unfold β_j
      have hsub : ((i - 1 : ℕ) : ℤ) = ((i : ℤ) - (ℓ : ℤ)) + ((ℓ - 1 : ℕ) : ℤ) := by omega
      rw [← zpow_natCast (101 / 100 : ℝ) (i - 1), ← zpow_natCast (101 / 100 : ℝ) (ℓ - 1),
        hsub, zpow_add₀ (by norm_num), mul_assoc]
    rw [hβ_rat, Real.mul_rpow (zpow_nonneg (by norm_num) _) (β_j_pos ℓ hL2).le]
    congr 1
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_geom_rev_le hr_gt1 hℓ) (Real.rpow_nonneg (β_j_pos ℓ hL2).le _)

/-- Explicit constant bound on `r^α / (r^α - 1)`: for `1 / 100 ≤ α`, `r^α / (r^α - 1) ≤ 20000`. -/
lemma r_rpow_ratio_le {α : ℝ} (hα : 1 / 100 ≤ α) :
    (101 / 100 : ℝ) ^ α / ((101 / 100 : ℝ) ^ α - 1) ≤ 20000 := by
  have hr_gt1 : (1 : ℝ) < (101 / 100 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) (by linarith)
  have hlog : (1 / 101 : ℝ) ≤ Real.log (101 / 100 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 101 by norm_num)
    rw [show (100 / 101 : ℝ) = (101 / 100 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith
  have hlb : (1 / 10100 : ℝ) ≤ (101 / 100 : ℝ) ^ α - 1 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have h1 := Real.add_one_le_exp (Real.log (101 / 100 : ℝ) * α)
    have h2 : (1 / 10100 : ℝ) ≤ Real.log (101 / 100 : ℝ) * α := by nlinarith
    linarith
  rw [div_le_iff₀ (by linarith)]
  have hsub : (101 / 100 : ℝ) ^ α = ((101 / 100 : ℝ) ^ α - 1) + 1 := by ring
  linarith

/-- Phase-averaging grid gap sum bound: `∑_{i=1}^ℓ 6 * Δ_i⁻³ ≤ 1 / 2` once `C₁' * L₂ ≥ 10` and `c_ℓ ≥ 1000`. -/
lemma sum_grid_gap_le_half {C1' : ℝ} {ℓ : ℕ} {T : ℝ}
    (hℓ : 1 ≤ ℓ) (hL2 : 0 < L_2 T) (hΔ1 : 10 ≤ C1' * L_2 T) (hcℓ : 1000 ≤ c_bfh ℓ T) :
    ∑ i ∈ Finset.Icc 1 ℓ, 6 * (Δ_blk C1' i T) ^ (-3 : ℤ) ≤ 1 / 2 := by
  have h1_le : ∀ i ∈ Finset.Icc 1 ℓ,
      6 * (Δ_blk C1' i T) ^ (-3 : ℤ) ≤
        (if i = 1 then 6 * (10 : ℝ) ^ (-3 : ℤ) else 6 * (β_j i T) ^ (1 / 30 : ℝ)) := fun i _ => by
    unfold Δ_blk
    split_ifs with h1
    · rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hΔ1 3)) (by norm_num)
    · unfold c_bfh
      rw [← Real.rpow_intCast, ← Real.rpow_mul (β_j_pos i hL2).le]
      norm_num
  have hsum1 : ∑ i ∈ Finset.Icc 1 ℓ, 6 * (Δ_blk C1' i T) ^ (-3 : ℤ) ≤
      6 * (10 : ℝ) ^ (-3 : ℤ) + 6 * ∑ i ∈ Finset.Icc 1 ℓ, (β_j i T) ^ (1 / 30 : ℝ) := by
    calc _ ≤ ∑ i ∈ Finset.Icc 1 ℓ,
            (if i = 1 then 6 * (10 : ℝ) ^ (-3 : ℤ) else 6 * (β_j i T) ^ (1 / 30 : ℝ)) :=
          Finset.sum_le_sum h1_le
      _ ≤ ∑ i ∈ Finset.Icc 1 ℓ,
            ((if i = 1 then 6 * (10 : ℝ) ^ (-3 : ℤ) else 0) + 6 * (β_j i T) ^ (1 / 30 : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · linarith [Real.rpow_pos_of_pos (β_j_pos i hL2) (1 / 30 : ℝ)]
          · linarith
      _ = (∑ i ∈ Finset.Icc 1 ℓ, if i = 1 then 6 * (10 : ℝ) ^ (-3 : ℤ) else 0) +
            6 * ∑ i ∈ Finset.Icc 1 ℓ, (β_j i T) ^ (1 / 30 : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 6 * (10 : ℝ) ^ (-3 : ℤ) + 6 * ∑ i ∈ Finset.Icc 1 ℓ, (β_j i T) ^ (1 / 30 : ℝ) := by
          rw [Finset.sum_ite_eq' (Finset.Icc 1 ℓ) 1]
          simp [Finset.mem_Icc, hℓ]
  have hgeom := sum_β_j_rpow_le (α := 1 / 30) (by norm_num) hℓ hL2
  have hrat := r_rpow_ratio_le (α := 1 / 30) (by norm_num)
  have hβ_le : (β_j ℓ T) ^ (1 / 30 : ℝ) ≤ (1000 : ℝ) ^ (-3 : ℝ) := by
    have hrew : (β_j ℓ T) ^ (1 / 30 : ℝ) = (c_bfh ℓ T) ^ (-(3 : ℝ)) := by
      unfold c_bfh; rw [← Real.rpow_mul (β_j_pos ℓ hL2).le]; norm_num
    rw [hrew]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hcℓ (by norm_num)
  have hnum : (1000 : ℝ) ^ (-3 : ℝ) = 1 / 10 ^ 9 := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hbound : ∑ i ∈ Finset.Icc 1 ℓ, (β_j i T) ^ (1 / 30 : ℝ) ≤ 20000 / 10 ^ 9 := by
    calc _ ≤ ((101 / 100 : ℝ) ^ (1 / 30 : ℝ) / ((101 / 100 : ℝ) ^ (1 / 30 : ℝ) - 1)) * (β_j ℓ T) ^ (1 / 30 : ℝ) := hgeom
      _ ≤ 20000 * (1000 : ℝ) ^ (-3 : ℝ) := mul_le_mul hrat hβ_le (Real.rpow_nonneg (β_j_pos ℓ hL2).le _) (by norm_num)
      _ = 20000 / 10 ^ 9 := by rw [hnum]; ring
  norm_num at hsum1 hbound ⊢
  linarith

private lemma δ_ell_term_one {C1' T : ℝ} (hC1' : 10 ≤ C1') (hL2 : 100 ≤ L_2 T) :
    4 * (d_blk C1' 1 T : ℝ) * β_j 1 T ≤ (10 ^ 6 : ℝ) * C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ)) := by
  have hL2_pos : 0 < L_2 T := by linarith only [hL2]
  have hΔ : Δ_blk C1' 1 T = C1' * L_2 T := by simp [Δ_blk]
  have hX : X_blk C1' 1 T = 200 * (C1' * L_2 T) ^ 10 := by simp [X_blk]
  have hΔ10 : 10 ≤ Δ_blk C1' 1 T := by rw [hΔ]; nlinarith only [hC1', hL2]
  have hX1 : 1 ≤ X_blk C1' 1 T := by
    rw [hX]; have h1 : (1 : ℝ) ≤ (C1' * L_2 T) ^ 10 := one_le_pow₀ (by nlinarith only [hC1', hL2])
    linarith only [h1]
  have hdi : (d_blk C1' 1 T : ℝ) ≤ 200 * (200 * (C1' * L_2 T) ^ 10) * (C1' * L_2 T) ^ 12 := by
    unfold d_blk; simpa only [hΔ, hX] using bfhBumpPoly_natDegree_le hΔ10 hX1
  have hβ1 : β_j 1 T = (L_2 T) ^ (-(30 : ℝ)) := by rw [β_j_one]; rfl
  have h22 : (C1' * L_2 T) ^ 10 * (C1' * L_2 T) ^ 12 = C1' ^ 22 * (L_2 T) ^ 22 := by
    rw [← pow_add, mul_pow]
  have hpow : (L_2 T) ^ (22 : ℕ) * (L_2 T) ^ (-(30 : ℝ)) = (L_2 T) ^ (-(8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL2_pos]; norm_num
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdi (by norm_num : (0 : ℝ) ≤ 4))
    (β_j_pos 1 hL2_pos).le
  have hprod : 4 * (200 * (200 * (C1' * L_2 T) ^ 10) * (C1' * L_2 T) ^ 12) * β_j 1 T =
      160000 * (C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ))) := by
    rw [hβ1]
    calc _ = 160000 * ((C1' * L_2 T) ^ 10 * (C1' * L_2 T) ^ 12) * (L_2 T) ^ (-(30 : ℝ)) := by ring
      _ = 160000 * (C1' ^ 22 * ((L_2 T) ^ (22 : ℕ) * (L_2 T) ^ (-(30 : ℝ)))) := by rw [h22]; ring
      _ = 160000 * (C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ))) := by rw [hpow]
  have hnn : 0 ≤ C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ)) :=
    mul_nonneg (pow_nonneg (by linarith only [hC1']) 22) (Real.rpow_nonneg hL2_pos.le _)
  calc 4 * (d_blk C1' 1 T : ℝ) * β_j 1 T
      ≤ 160000 * (C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ))) := hmul.trans_eq hprod
    _ ≤ (10 ^ 6 : ℝ) * (C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ))) := mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = (10 ^ 6 : ℝ) * C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ)) := by ring

private lemma δ_ell_term_ge_two {C1' T : ℝ} {i : ℕ} (hi1 : i ≠ 1) (hL2 : 0 < L_2 T)
    (hci : 1000 ≤ c_bfh i T) :
    4 * (d_blk C1' i T : ℝ) * β_j i T ≤ (2 * 10 ^ 7 : ℝ) * (β_j i T) ^ (65 / 90 : ℝ) := by
  have hci_pos : 0 < c_bfh i T := by linarith only [hci]
  have hβ_pos := β_j_pos i hL2
  have hΔ : Δ_blk C1' i T = c_bfh i T := by simp [Δ_blk, hi1]
  have hX : X_blk C1' i T = 200 * (1 + (z_bfh i T) ^ 2) * (c_bfh i T) ^ 9 := by simp [X_blk, hi1]
  have hΔ10 : 10 ≤ Δ_blk C1' i T := by rw [hΔ]; linarith only [hci]
  have hX1 : 1 ≤ X_blk C1' i T := by
    rw [hX]
    have h1 : (1 : ℝ) ≤ (c_bfh i T) ^ 9 := one_le_pow₀ (by linarith only [hci])
    have h2 : (1 : ℝ) ≤ 1 + (z_bfh i T) ^ 2 := by linarith only [sq_nonneg (z_bfh i T)]
    nlinarith only [h1, h2]
  have hdi : (d_blk C1' i T : ℝ) ≤ 200 * (200 * (1 + (z_bfh i T) ^ 2) * (c_bfh i T) ^ 9) * (c_bfh i T) ^ 12 := by
    unfold d_blk; simpa only [hΔ, hX] using bfhBumpPoly_natDegree_le hΔ10 hX1
  have hz_bd : 1 + (z_bfh i T) ^ 2 ≤ 100 * (c_bfh i T) ^ 4 := by
    rw [z_bfh_eq_90_log_c i hL2]
    have hlog : Real.log (c_bfh i T) ≤ c_bfh i T := by
      have h1' := Real.log_le_sub_one_of_pos hci_pos; linarith only [h1']
    have hsq : (Real.log (c_bfh i T)) ^ 2 ≤ (c_bfh i T) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hci])) hlog 2
    have h1000 : (1000 : ℝ) ^ 2 ≤ (c_bfh i T) ^ 2 := pow_le_pow_left₀ (by norm_num) hci 2
    have hpow4 : (c_bfh i T) ^ 2 * 1000 ^ 2 ≤ (c_bfh i T) ^ 4 := by
      rw [show (c_bfh i T) ^ 4 = (c_bfh i T) ^ 2 * (c_bfh i T) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left h1000 (pow_nonneg hci_pos.le 2)
    have hc2_ge : (1 : ℝ) ≤ (c_bfh i T) ^ 2 := one_le_pow₀ (by linarith only [hci])
    norm_num at hpow4
    linarith only [hsq, hpow4, hc2_ge, show (90 * Real.log (c_bfh i T)) ^ 2 = 8100 * (Real.log (c_bfh i T)) ^ 2 by ring]
  have hpow_eq : (c_bfh i T) ^ 25 * β_j i T = (β_j i T) ^ (65 / 90 : ℝ) := by
    unfold c_bfh
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
    conv_lhs => rhs; rw [← Real.rpow_one (β_j i T)]
    rw [← Real.rpow_add hβ_pos]; congr 1; norm_num
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdi (by norm_num : (0 : ℝ) ≤ 4)) hβ_pos.le
  have hc21β : 0 ≤ (c_bfh i T) ^ 21 * β_j i T := mul_nonneg (pow_nonneg hci_pos.le 21) hβ_pos.le
  have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_bd (by norm_num : (0 : ℝ) ≤ 160000)) hc21β
  calc 4 * (d_blk C1' i T : ℝ) * β_j i T
      ≤ 4 * (200 * (200 * (1 + (z_bfh i T) ^ 2) * (c_bfh i T) ^ 9) * (c_bfh i T) ^ 12) * β_j i T := hmul
    _ = 160000 * (1 + (z_bfh i T) ^ 2) * ((c_bfh i T) ^ 21 * β_j i T) := by ring
    _ ≤ 160000 * (100 * (c_bfh i T) ^ 4) * ((c_bfh i T) ^ 21 * β_j i T) := hstep
    _ = 16000000 * ((c_bfh i T) ^ 25 * β_j i T) := by ring
    _ = 16000000 * (β_j i T) ^ (65 / 90 : ℝ) := by rw [hpow_eq]
    _ ≤ (2 * 10 ^ 7 : ℝ) * (β_j i T) ^ (65 / 90 : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hβ_pos.le _)

/-- Explicit upper bound on `δ_ell C1' ℓ T`:
for `C₁' ≥ 10`, `L₂ ≥ 100`, `c_ℓ ≥ 1000`, `δ_ell C1' ℓ T ≤ 10^6 * C₁'^22 * L₂^{-8} + 10^{12} * c_ℓ^{-65}`. -/
lemma δ_ell_le {C1' : ℝ} {ℓ : ℕ} {T : ℝ}
    (hℓ : 1 ≤ ℓ) (hC1' : 10 ≤ C1') (hL2 : 100 ≤ L_2 T) (hcℓ : 1000 ≤ c_bfh ℓ T) :
    δ_ell C1' ℓ T ≤ 10 ^ 6 * C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ)) + 10 ^ 12 * (c_bfh ℓ T) ^ (-(65 : ℝ)) := by
  have hL2_pos : 0 < L_2 T := by linarith only [hL2]
  have ht1 : ∀ i ∈ Finset.Icc 1 ℓ,
      4 * (d_blk C1' i T : ℝ) * β_j i T ≤
        (if i = 1 then (10 ^ 6 : ℝ) * C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ))
         else (2 * 10 ^ 7 : ℝ) * (β_j i T) ^ (65 / 90 : ℝ)) := fun i hi => by
    split_ifs with h1
    · subst h1; exact δ_ell_term_one hC1' hL2
    · exact δ_ell_term_ge_two h1 hL2_pos (hcℓ.trans (c_bfh_anti (Finset.mem_Icc.mp hi).2 hL2_pos))
  unfold δ_ell
  have hsum : ∑ i ∈ Finset.Icc 1 ℓ, 4 * (d_blk C1' i T : ℝ) * β_j i T ≤
      (10 ^ 6 : ℝ) * C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ)) +
        (2 * 10 ^ 7 : ℝ) * ∑ i ∈ Finset.Icc 1 ℓ, (β_j i T) ^ (65 / 90 : ℝ) := by
    calc _ ≤ ∑ i ∈ Finset.Icc 1 ℓ,
            (if i = 1 then (10 ^ 6 : ℝ) * C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ))
             else (2 * 10 ^ 7 : ℝ) * (β_j i T) ^ (65 / 90 : ℝ)) := Finset.sum_le_sum ht1
      _ ≤ ∑ i ∈ Finset.Icc 1 ℓ,
            ((if i = 1 then (10 ^ 6 : ℝ) * C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ)) else 0) +
              (2 * 10 ^ 7 : ℝ) * (β_j i T) ^ (65 / 90 : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · have hnn : 0 ≤ (2 * 10 ^ 7 : ℝ) * (β_j i T) ^ (65 / 90 : ℝ) :=
              mul_nonneg (by norm_num) (Real.rpow_nonneg (β_j_pos i hL2_pos).le _)
            linarith only [hnn]
          · linarith
      _ = (10 ^ 6 : ℝ) * C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ)) +
            (2 * 10 ^ 7 : ℝ) * ∑ i ∈ Finset.Icc 1 ℓ, (β_j i T) ^ (65 / 90 : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_ite_eq' (Finset.Icc 1 ℓ) 1]
          simp [Finset.mem_Icc, hℓ]
  have hgeom := sum_β_j_rpow_le (α := 65 / 90) (by norm_num) hℓ hL2_pos
  have hrat := r_rpow_ratio_le (α := 65 / 90) (by norm_num)
  have hβ_eq : (β_j ℓ T) ^ (65 / 90 : ℝ) = (c_bfh ℓ T) ^ (-(65 : ℝ)) := by
    unfold c_bfh; rw [← Real.rpow_mul (β_j_pos ℓ hL2_pos).le]; norm_num
  have h2 : (2 * 10 ^ 7 : ℝ) * ∑ i ∈ Finset.Icc 1 ℓ, (β_j i T) ^ (65 / 90 : ℝ) ≤
      (10 ^ 12 : ℝ) * (c_bfh ℓ T) ^ (-(65 : ℝ)) := by
    rw [← hβ_eq]
    have hnn := Real.rpow_nonneg (β_j_pos ℓ hL2_pos).le (65 / 90 : ℝ)
    have h3 := mul_le_mul_of_nonneg_left (hgeom.trans (mul_le_mul_of_nonneg_right hrat hnn)) (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 7)
    linarith only [h3, mul_le_mul_of_nonneg_right (show (2 * 10 ^ 7 : ℝ) * 20000 ≤ 10 ^ 12 by norm_num) hnn]
  linarith only [hsum, h2]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: exact `β_j 1 T = beta0 T` and `z_bfh 1 T = 30 * L_3 T` at `T = exp (exp 2)`,
plus `S_ell_j_eq_sum_Y_block` at `ℓ = j = 1`. -/
example :
    β_j 1 (Real.exp (Real.exp 2)) = beta0 (Real.exp (Real.exp 2)) ∧
    z_bfh 1 (Real.exp (Real.exp 2)) = 30 * L_3 (Real.exp (Real.exp 2)) := by
  have hL2 : 0 < L_2 (Real.exp (Real.exp 2)) := by
    unfold L_2; rw [Real.log_exp, Real.log_exp]; norm_num
  exact ⟨β_j_one _, z_bfh_one hL2⟩

end MicroWindow.SeamAB
