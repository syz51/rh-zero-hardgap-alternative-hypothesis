/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.Prop32MarkovCorollaries
import MicroWindow.SeamAB.SeamAParams
import MicroWindow.SeamC.BFHLemma21Uniform
import MicroWindow.SeamC.BFHLemma71Helpers
import MicroWindow.Core
import Mathlib.Tactic

/-!
# companion Seam (b) — Elementary Stirling, Main Gap `(3.2)` & Pointwise Block Split (`SeamBSplit`)

100% pure-Mathlib foundational lemmas for **Proposition 3.4 / Seam (b)** (`S01` Prop. 3.1,
upgraded BFH Lemmas 6.3–6.4, `this-series`, Wave 2A-2):
1. `factorial_le_exp_mul_self_pow`: exact elementary Stirling `q! ≤ e * q * (q / e)^q` (`q ≥ 1`).
2. `sum_inv_prime_sq_Ioc_le`: tail reciprocal-square sum `∑_{p ∈ (y, z]} 1/p² ≤ 2/y`.
3. `seam_b_main_gap_ineq`: `S01` `(3.2)` uniform gap `(W/J + 6) Z_lam(δ log x) + C_U ≤ W - 2 w₀`
   for ALL `Λ = δ * L_T T ≥ c`.
4. `seam_b_pointwise_split`: pointwise containment of `[T, 2T] ∩ {V < W_δ} ∩ G_ℓ^{(j)}(u)` into
   Seam (a) `{S_ℓ^{(x)} - S_ℓ^{(j)} > w₀}`, `Q_sq`, `Q_0`, and `⋃_{1 ≤ r < J} Q_r`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open MicroWindow.Core
open MicroWindow.RationalMVT
open MicroWindow.SeamC
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 1. Elementary Stirling Upper Bound & Tail Reciprocal-Square Sum -/

/-- Exact elementary Stirling upper bound: for all `q ≥ 1`,
`(q! : ℝ) ≤ Real.exp 1 * q * (q / Real.exp 1) ^ q`. -/
lemma factorial_le_exp_mul_self_pow {q : ℕ} (hq : 1 ≤ q) :
    (Nat.factorial q : ℝ) ≤ Real.exp 1 * (q : ℝ) * ((q : ℝ) / Real.exp 1) ^ q := by
  induction q with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      have hih := ih hk1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hstep_exp : Real.exp 1 ≤ (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) := by
        rw [← Real.exp_log (pow_pos (div_pos hk1_pos hk_pos) (k + 1))]
        refine Real.exp_le_exp.mpr ?_
        rw [Real.log_pow, Real.log_div hk1_pos.ne' hk_pos.ne']
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
        have h1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          have heq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hk1_pos.ne']; ring
          linarith only [hlog, heq]
        have hm := mul_le_mul_of_nonneg_left h1 hk1_pos.le
        have hcancel : ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) = 1 := by field_simp [hk1_pos.ne']
        linarith only [hm, hcancel]
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hmul := mul_le_mul_of_nonneg_left hih hk1_pos.le
      refine hmul.trans ?_
      have hrew : Real.exp 1 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) =
          (((k + 1 : ℕ) : ℝ) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k)) *
            ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k + 1) / Real.exp 1) := by
        rw [div_pow, div_pow, div_pow, pow_succ, pow_succ, pow_succ]
        field_simp [hk_pos.ne', hk1_pos.ne', he_pos.ne']
      rw [hrew]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div he_pos).mpr hstep_exp)

/-- Tail reciprocal-square bound on primes in `(y, z]`: `∑ 1 / p² ≤ 2 / y` for `2 ≤ y ≤ z`. -/
lemma sum_inv_prime_sq_Ioc_le {y z : ℝ} (hy : 2 ≤ y) (_hyz : y ≤ z) :
    ∑ p ∈ primeIoc y z, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / y := by
  have hy_pos : 0 < y := by linarith only [hy]
  have hfl_ge2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; exact hy)
  have hfl_pos : (0 : ℝ) < (⌊y⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊y⌋₊)
  have hsub : primeIoc y z ⊆ Finset.Ioc ⌊y⌋₊ ⌊z⌋₊ := fun p hp => (Finset.mem_filter.mp hp).1
  have h1 : ∑ p ∈ primeIoc y z, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊z⌋₊, (1 : ℝ) / (n : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 := sum_inv_sq_Ioc_le ⌊y⌋₊ ⌊z⌋₊ (by omega)
  have hfl_half : y / 2 ≤ (⌊y⌋₊ : ℝ) := by
    have hlt := Nat.sub_one_lt_floor y
    linarith only [hlt, hy]
  have hdiv : 1 / (⌊y⌋₊ : ℝ) ≤ 2 / y := by
    rw [div_le_div_iff₀ hfl_pos hy_pos]; linarith only [hfl_half]
  exact (h1.trans h2).trans hdiv

/-! ## 2. Seam (b) Main Gap `(3.2)` & Pointwise Block Decomposition -/

/-- Exact `Z_lam` bound on `u₀ = δ log x` giving `(W / J + 6) Z_lam u₀ + C_U ≤ W - 2 w₀`
uniformly for ALL `Λ = δ * L_T T ≥ c` (`S01` `(3.2)`). -/
lemma seam_b_main_gap_ineq {c T δ W C_U : ℝ} {J : ℕ}
    (hc : 0 < c) (hCU : 0 < C_U) (hT : 12 ≤ T) (hδ_lb : c / L_T T ≤ δ)
    (hW_ge : max (Real.exp (Real.exp (105 + |Real.log c|))) (1000 * (C_U + 10) ^ 2) ≤ W)
    (hJ_eq : J = ⌊Real.log W⌋₊) :
    let x := T ^ ((J : ℝ) / W)
    let M_val := min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T))
    let w₀ := W * M_val / (4 * (J : ℝ))
    100 ≤ J ∧ 100 ≤ M_val ∧ Z_lam (δ * Real.log x) ≤ 2 * (J : ℝ) ∧
    (W / (J : ℝ) + 6) * Z_lam (δ * Real.log x) + C_U ≤ W - 2 * w₀ := by
  intro x M_val w₀
  have hT_pos : 0 < T := by linarith only [hT]
  have hLT_pos : 0 < L_T T := Real.log_pos (by linarith only [hT])
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hW_exp : Real.exp (Real.exp (105 + |Real.log c|)) ≤ W := (le_max_left _ _).trans hW_ge
  have hW_CU : 1000 * (C_U + 10) ^ 2 ≤ W := (le_max_right _ _).trans hW_ge
  have hW_pos : 0 < W := lt_of_lt_of_le (Real.exp_pos _) hW_exp
  have hlogW_ge : Real.exp (105 + |Real.log c|) ≤ Real.log W := by
    rw [← Real.log_exp (Real.exp (105 + |Real.log c|))]; exact Real.log_le_log (Real.exp_pos _) hW_exp
  have he105_ge : (1000 : ℝ) ≤ Real.exp (105 + |Real.log c|) := by
    have h1 : Real.exp 10 ≤ Real.exp (105 + |Real.log c|) := Real.exp_le_exp.mpr (by linarith only [abs_nonneg (Real.log c)])
    have h2 : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    have h3 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
    linarith only [h1, h2, h3]
  have hJ_ge100 : 100 ≤ J := by rw [hJ_eq]; refine Nat.le_floor ?_; push_cast; linarith only [hlogW_ge, he105_ge]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hJ_le_logW : (J : ℝ) ≤ Real.log W := by rw [hJ_eq]; exact Nat.floor_le (by linarith only [hlogW_ge, he105_ge])
  have hlogW_lt_J1 : Real.log W < (J : ℝ) + 1 := by rw [hJ_eq]; exact Nat.lt_floor_add_one _
  have hJ_ge_half : (1 / 2 : ℝ) * Real.exp (105 + |Real.log c|) ≤ (J : ℝ) := by linarith only [hlogW_lt_J1, hlogW_ge, he105_ge]
  have hM_ge100 : 100 ≤ M_val := by
    refine le_min (by exact_mod_cast hJ_ge100) ?_
    have hlogJ : 104 + |Real.log c| ≤ Real.log (J : ℝ) := by
      have h1 : Real.exp (104 + |Real.log c|) ≤ (J : ℝ) := by
        have h2 : Real.exp (104 + |Real.log c|) * Real.exp 1 = Real.exp (105 + |Real.log c|) := by rw [← Real.exp_add]; congr 1; ring
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (104 + |Real.log c|)).le
        linarith only [h2, h4, hJ_ge_half]
      rw [← Real.log_exp (104 + |Real.log c|)]; exact Real.log_le_log (Real.exp_pos _) h1
    have hlogΛ : Real.log c ≤ Real.log (δ * L_T T) :=
      Real.log_le_log hc (by rw [← div_le_iff₀ hLT_pos]; exact hδ_lb)
    linarith only [hlogJ, hlogΛ, neg_abs_le (Real.log c)]
  have hu₀_eq : δ * Real.log x = (δ * L_T T) * (J : ℝ) / W := by
    dsimp only [x]; rw [Real.log_rpow hT_pos]; unfold L_T; ring
  have hu₀_pos : 0 < δ * Real.log x := by rw [hu₀_eq]; positivity
  have hZ_log := Z_lam_le_log_one_add_inv hu₀_pos
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg hu₀_pos
  have hM_le_J : M_val ≤ (J : ℝ) := min_le_left _ _
  have hw₀_le : w₀ ≤ W / 4 := by
    dsimp only [w₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left hM_le_J hW_pos.le; linarith only [this]
  have hJ_sq_le_W : (J : ℝ) ^ 2 ≤ W / 1000 := by
    have hlog_rpow := log_le_ten_rpow_tenth hW_pos
    have hJ_rpow : (J : ℝ) ≤ 10 * W ^ ((1 : ℝ) / 10) := hJ_le_logW.trans hlog_rpow
    have hsq := pow_le_pow_left₀ hJ_pos.le hJ_rpow 2
    rw [mul_pow, ← Real.rpow_natCast (W ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hW_pos.le] at hsq
    norm_num at hsq
    have hW_ge_1e10 : (10 ^ 10 : ℝ) ≤ W := by
      have h1 : (10 ^ 10 : ℝ) ≤ Real.exp 1000 := by
        have h2 : (10 ^ 10 : ℝ) ≤ (2 : ℝ) ^ 40 := by norm_num
        have h3 : (2 : ℝ) ^ 40 ≤ Real.exp 40 := by
          rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 40
        exact h2.trans (h3.trans (Real.exp_le_exp.mpr (by norm_num)))
      exact h1.trans ((Real.exp_le_exp.mpr he105_ge).trans hW_exp)
    have hW45 : (10 ^ 5 : ℝ) ≤ W ^ ((4 : ℝ) / 5) := by
      have h1 : ((10 ^ 5 : ℝ) ^ 5) ≤ (W ^ ((4 : ℝ) / 5)) ^ 5 := by
        rw [← Real.rpow_natCast (W ^ ((4 : ℝ) / 5)) 5, ← Real.rpow_mul hW_pos.le]; norm_num
        have h10 : (10 ^ 10 : ℝ) ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ (by norm_num) hW_ge_1e10 4
        have hnum : (10 ^ 5 : ℝ) ^ 5 ≤ (10 ^ 10 : ℝ) ^ 4 := by norm_num
        linarith only [h10, hnum]
      by_contra hlt; push Not at hlt
      linarith only [h1, pow_lt_pow_left₀ hlt (Real.rpow_nonneg hW_pos.le _) (by decide : 5 ≠ 0)]
    have hmul := mul_le_mul_of_nonneg_left hW45 (Real.rpow_nonneg hW_pos.le ((1 : ℝ) / 5))
    rw [← Real.rpow_add hW_pos, show (1 : ℝ) / 5 + 4 / 5 = 1 by norm_num, Real.rpow_one] at hmul
    linarith only [hsq, hmul]
  have hCU_le_W : C_U ≤ W / 1000 := by
    have h1 : C_U ≤ (C_U + 10) ^ 2 := by nlinarith only [hCU]
    linarith only [h1, hW_CU]
  by_cases hu1 : δ * Real.log x ≤ 1
  · have hZ_le_sub : Z_lam (δ * Real.log x) ≤ (J : ℝ) + 2 - M_val := by
      have h1 : 1 + 1 / (δ * Real.log x) ≤ 2 / (δ * Real.log x) := by
        rw [le_div_iff₀ hu₀_pos, add_mul, one_mul, div_mul_cancel₀ _ hu₀_pos.ne']; linarith only [hu1]
      have hlog1 : Real.log (1 + 1 / (δ * Real.log x)) ≤ Real.log (2 / (δ * Real.log x)) :=
        Real.log_le_log (by positivity) h1
      have hlog2 : Real.log (2 / (δ * Real.log x)) = Real.log 2 + Real.log W - (Real.log (J : ℝ) + Real.log (δ * L_T T)) := by
        rw [hu₀_eq, show 2 / ((δ * L_T T) * (J : ℝ) / W) = (2 * W) / ((δ * L_T T) * (J : ℝ)) by field_simp [hW_pos.ne'],
          Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hW_pos.ne',
          Real.log_mul (by positivity) hJ_pos.ne']; ring
      have hM_le_r : M_val ≤ Real.log (J : ℝ) + Real.log (δ * L_T T) := min_le_right _ _
      have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith only [hZ_log, hlog1, hlog2, hlogW_lt_J1, hM_le_r, hl2]
    have hZ_2J : Z_lam (δ * Real.log x) ≤ 2 * (J : ℝ) := by linarith only [hZ_le_sub, hM_ge100, hJ_pos]
    refine ⟨hJ_ge100, hM_ge100, hZ_2J, ?_⟩
    have ht1 : (W / (J : ℝ)) * Z_lam (δ * Real.log x) ≤ W + 2 * W / (J : ℝ) - 4 * w₀ := by
      have hm := mul_le_mul_of_nonneg_left hZ_le_sub (div_nonneg hW_pos.le hJ_pos.le)
      have heq : (W / (J : ℝ)) * ((J : ℝ) + 2 - M_val) = W + 2 * W / (J : ℝ) - 4 * w₀ := by
        dsimp only [w₀]; field_simp [hJ_pos.ne']
      linarith only [hm, heq]
    have h2WJ : 2 * W / (J : ℝ) ≤ w₀ := by
      dsimp only [w₀]; rw [div_le_div_iff₀ hJ_pos (by positivity)]
      have hm := mul_le_mul_of_nonneg_left (by linarith only [hM_ge100] : (8 : ℝ) ≤ M_val) hW_pos.le
      have hm2 := mul_le_mul_of_nonneg_right hm hJ_pos.le
      linarith only [hm2, show 2 * W * (4 * (J : ℝ)) = 8 * W * (J : ℝ) by ring]
    have ht2 : 6 * Z_lam (δ * Real.log x) + C_U ≤ w₀ := by
      have hw₀_lb : W / (J : ℝ) ≤ w₀ := by
        dsimp only [w₀]; rw [div_le_div_iff₀ hJ_pos (by positivity)]
        have hm := mul_le_mul_of_nonneg_left (by linarith only [hM_ge100] : (4 : ℝ) ≤ M_val) hW_pos.le
        have hm2 := mul_le_mul_of_nonneg_right hm hJ_pos.le
        linarith only [hm2]
      have h6J : 12 * (J : ℝ) + C_U ≤ W / (J : ℝ) := by
        rw [le_div_iff₀ hJ_pos]
        have hCUJ : C_U * (J : ℝ) ≤ W / 1000 := by
          have hsq : (C_U * (J : ℝ)) ^ 2 ≤ (W / 1000) ^ 2 := by
            rw [mul_pow]
            have hCU2 : C_U ^ 2 ≤ W / 1000 := by nlinarith only [hCU, hW_CU]
            exact (mul_le_mul hCU2 hJ_sq_le_W (sq_nonneg (J : ℝ)) (div_nonneg hW_pos.le (by norm_num))).trans_eq (sq _).symm
          nlinarith only [hsq, hCU, hJ_pos, hW_pos]
        linarith only [hJ_sq_le_W, hCUJ, hW_pos, show (12 * (J : ℝ) + C_U) * (J : ℝ) = 12 * (J : ℝ) ^ 2 + C_U * (J : ℝ) by ring]
      linarith only [h6J, hw₀_lb, hZ_2J]
    linarith only [ht1, h2WJ, ht2, show (W / (J : ℝ) + 6) * Z_lam (δ * Real.log x) =
      (W / (J : ℝ)) * Z_lam (δ * Real.log x) + 6 * Z_lam (δ * Real.log x) by ring]
  · push Not at hu1
    have hZ_le1 : Z_lam (δ * Real.log x) ≤ 1 := by
      have h1 : 1 + 1 / (δ * Real.log x) ≤ 2 := by
        have : 1 / (δ * Real.log x) ≤ 1 := (div_le_one hu₀_pos).mpr hu1.le; linarith only [this]
      exact hZ_log.trans ((Real.log_le_log (by positivity) h1).trans (by linarith [Real.log_two_lt_d9]))
    have hZ_2J : Z_lam (δ * Real.log x) ≤ 2 * (J : ℝ) := by
      linarith only [hZ_le1, show (100 : ℝ) ≤ (J : ℝ) by exact_mod_cast hJ_ge100]
    refine ⟨hJ_ge100, hM_ge100, hZ_2J, ?_⟩
    have h1 : (W / (J : ℝ) + 6) * Z_lam (δ * Real.log x) ≤ W / (J : ℝ) + 6 :=
      mul_le_of_le_one_right (by positivity) hZ_le1
    have hWJ : W / (J : ℝ) ≤ W / 100 :=
      div_le_div_of_nonneg_left hW_pos.le (by norm_num) (by exact_mod_cast hJ_ge100)
    have h6_le : 6 ≤ W / 1000 := by nlinarith only [hCU, hW_CU]
    linarith only [h1, hWJ, h6_le, hCU_le_W, hw₀_le]

private lemma natCast_cpow_split_half {p : ℕ} (hp : 0 < p) (t : ℝ) :
    (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [show -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = (-(1 / 2 : ℝ) : ℂ) + -(t : ℂ) * Complex.I by ring,
    Complex.cpow_add _ _ hp_ne, Complex.ofReal_natCast]

private lemma natCast_sq_cpow_split_one {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (((p : ℝ) : ℂ) ^ (-1 : ℂ)) * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp2_ne : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 hp.ne')
  rw [show -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = (-(1 / 2 : ℝ) : ℂ) + -(t : ℂ) * Complex.I by ring,
    Complex.cpow_add _ _ hp2_ne]
  congr 1
  have h1 : (((p : ℝ) ^ 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) = (p : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le]; norm_num
  have h2 : ((p ^ 2 : ℕ) : ℂ) = (((p : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, show (-(1 / 2 : ℝ) : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (sq_nonneg (p : ℝ)), h1,
    show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hp_pos.le]

/-- **Pointwise Block Decomposition (`S01` §3):**
Under RH, on `[T, 2T] ∩ {V < W_δ} ∩ G_ℓ^{(j)}(u)`, at least one of the 4 events occurs:
Seam (a) `{S_ℓ^{(x)} - S_ℓ^{(j)} > w₀}`, `Q_sq`, `Q_0`, or `Q_r` (`1 ≤ r < J`). -/
theorem seam_b_pointwise_split {T δ V u W C_U : ℝ} {ℓ j J : ℕ}
    (hRH : RiemannHypothesis) (hT_ge12 : 12 ≤ T) (hδ_pos : 0 < δ) (hδ_lb : 1 / T ≤ δ) (hδ_ub : δ ≤ 3 / 2)
    (hW_eq : W = V - u) (hW_pos : 0 < W) (hJ_ge2 : 2 ≤ J)
    (hTℓ_y1 : T_j ℓ T ≤ T ^ (1 / W)) (hTℓ_sqrtx : T_j ℓ T ≤ Real.sqrt (T ^ ((J : ℝ) / W)))
    (hx_ge2 : 2 ≤ T ^ ((J : ℝ) / W)) (hx_le_T : T ^ ((J : ℝ) / W) ≤ T)
    (hT1_ge2 : 2 ≤ T_j 1 T) (hℓ1 : 1 ≤ ℓ) (hL2_pos : 0 < L_2 T)
    (hM_pos : 0 < min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T)))
    (hgap : (W / (J : ℝ) + 6) * Z_lam (δ * Real.log (T ^ ((J : ℝ) / W))) + C_U ≤
      W - 2 * (W * min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T)) / (4 * (J : ℝ))))
    (hWU : ∀ {t x' δ' : ℝ}, RiemannHypothesis → 12 ≤ t → 2 ≤ x' → x' ≤ t → 1 / t ≤ δ' → δ' ≤ 3 / 2 →
      W_delta δ' t ≤ (P_x x' δ' (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
        Q_sq_x x' δ' (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re +
        (Real.log (t / (2 * Real.pi)) / Real.log x' + 6) * Z_lam (δ' * Real.log x') + C_U) :
    let x := T ^ ((J : ℝ) / W)
    let w₀ := W * min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T)) / (4 * (J : ℝ))
    Set.Icc T (2 * T) ∩ ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ⊆
      (G_ell_j V T δ ℓ j u ∩ {t | w₀ < S_ell_x ℓ x T δ t - S_ell_j ℓ j T δ t}) ∪
      (G_ell_j V T δ ℓ j u ∩ {t | w₀ / 8 < ‖∑ p ∈ primeIoc (T_j ℓ T) (Real.sqrt x),
        (c_primeSq x δ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))) * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖}) ∪
      (G_ell_j V T δ ℓ j u ∩ {t | w₀ / 8 < ‖∑ p ∈ primeIoc (T_j ℓ T) (T ^ (1 / W)),
        (c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}) ∪
      (⋃ r ∈ Finset.Ico 1 J, (G_ell_j V T δ ℓ j u ∩ {t | w₀ / (4 * ((J - r : ℕ) : ℝ) ^ 2) <
        ‖∑ p ∈ primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W)),
          (c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖})) := by
  intro x w₀ t ⟨htI, htW, htG⟩
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
    not_or, not_exists, not_and, not_lt] at hnot
  obtain ⟨⟨⟨hA, hQsq⟩, hQ0⟩, hQr⟩ := hnot
  have hA' := hA htG
  have hQsq' := hQsq htG
  have hQ0' := hQ0 htG
  have hQr' : ∀ r ∈ Finset.Ico 1 J,
      ‖∑ p ∈ primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W)),
        (c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤
      w₀ / (4 * ((J - r : ℕ) : ℝ) ^ 2) := fun r hr => hQr r hr htG
  have hT_pos : 0 < T := by linarith only [hT_ge12]
  have ht12 : 12 ≤ t := hT_ge12.trans htI.1
  have hxt : x ≤ t := hx_le_T.trans htI.1
  have hδt : 1 / t ≤ δ := (one_div_le_one_div_of_le hT_pos htI.1).trans hδ_lb
  have hW_bd := hWU hRH ht12 hx_ge2 hxt hδt hδ_ub
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx_ge2])
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hw₀_pos : 0 < w₀ := div_pos (mul_pos hW_pos hM_pos) (by positivity)
  have hlog_t_le : Real.log (t / (2 * Real.pi)) / Real.log x ≤ W / (J : ℝ) := by
    have h1 : t / (2 * Real.pi) ≤ T := by
      rw [div_le_iff₀ (by positivity)]
      have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith only [htI.2, hpi, hT_pos]
    have h2 : Real.log (t / (2 * Real.pi)) ≤ L_T T := Real.log_le_log (by positivity) h1
    have hlogx_eq : Real.log x = ((J : ℝ) / W) * L_T T := Real.log_rpow hT_pos _
    have hLT_pos : 0 < L_T T := Real.log_pos (by linarith only [hT_ge12])
    calc Real.log (t / (2 * Real.pi)) / Real.log x ≤ L_T T / (((J : ℝ) / W) * L_T T) := by
          rw [← hlogx_eq]; exact div_le_div_of_nonneg_right h2 hlogx_pos.le
      _ = W / (J : ℝ) := by field_simp [hJ_pos.ne', hW_pos.ne', hLT_pos.ne']
  have hmain_bd : (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) + C_U ≤ W - 2 * w₀ := by
    have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)
    have h1 := mul_le_mul_of_nonneg_right (by linarith only [hlog_t_le] : Real.log (t / (2 * Real.pi)) / Real.log x + 6 ≤ W / (J : ℝ) + 6) hZ_nn
    linarith only [h1, hgap]
  have hTℓ_ge2 : 2 ≤ T_j ℓ T := hT1_ge2.trans (T_j_mono hℓ1 (by linarith only [hT_ge12]) hL2_pos)
  have hTℓ_le_x : T_j ℓ T ≤ x := hTℓ_y1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge12])
    (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ J)) hW_pos.le))
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hP_split : P_x x δ s - P_sub (T_j ℓ T) x δ s =
      (∑ p ∈ primeIoc (T_j ℓ T) (T ^ (1 / W)), (c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)) +
      ∑ r ∈ Finset.Ico 1 J, ∑ p ∈ primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W)),
        (c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    unfold P_x P_sub
    rw [min_eq_left hTℓ_le_x]
    have hrew : ∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
        ∑ p ∈ S, c_prime x δ p * (p : ℂ) ^ (-s) =
        ∑ p ∈ S, (c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I) := fun S hS =>
      Finset.sum_congr rfl fun p hp => by
        dsimp only [s]; rw [natCast_cpow_split_half (hS p hp).pos t, mul_assoc]
    have hdiff : ∑ p ∈ primeSet x, c_prime x δ p * (p : ℂ) ^ (-s) -
        ∑ p ∈ primeSet (T_j ℓ T), c_prime x δ p * (p : ℂ) ^ (-s) =
        ∑ p ∈ primeIoc (T_j ℓ T) x, c_prime x δ p * (p : ℂ) ^ (-s) := by
      have hsub : primeSet (T_j ℓ T) ⊆ primeSet x := primeSet_mono hTℓ_le_x
      have hsdiff : primeSet x \ primeSet (T_j ℓ T) = primeIoc (T_j ℓ T) x := by
        ext p; simp only [primeSet, primeIoc, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨⟨_, hpx⟩, hpr⟩, hnot⟩
          refine ⟨⟨?_, hpx⟩, hpr⟩
          by_contra hle; push Not at hle; exact hnot ⟨⟨hpr.two_le, hle⟩, hpr⟩
        · rintro ⟨⟨hgt, hpx⟩, hpr⟩; exact ⟨⟨⟨hpr.two_le, hpx⟩, hpr⟩, fun h => by omega⟩
      rw [← Finset.sum_sdiff hsub, hsdiff]; ring
    rw [hdiff]
    have hpart : primeIoc (T_j ℓ T) x =
        primeIoc (T_j ℓ T) (T ^ (1 / W)) ∪
          (Finset.Ico 1 J).biUnion (fun r => primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W))) := by
      ext p; simp only [primeIoc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Ioc]
      have hfl_mono : ∀ {a b : ℝ}, a ≤ b → ⌊a⌋₊ ≤ ⌊b⌋₊ := fun h => Nat.floor_mono h
      constructor
      · rintro ⟨⟨hgt, hle⟩, hpr⟩
        by_cases h1 : p ≤ ⌊T ^ (1 / W)⌋₊
        · exact Or.inl ⟨⟨hgt, h1⟩, hpr⟩
        · right; push Not at h1
          have hex : ∃ r : ℕ, 1 ≤ r ∧ r < J ∧ p ≤ ⌊T ^ (((r + 1 : ℕ) : ℝ) / W)⌋₊ := by
            refine ⟨J - 1, by omega, by omega, ?_⟩
            rwa [show J - 1 + 1 = J by omega]
          let r := Nat.find hex
          have hr := Nat.find_spec hex
          refine ⟨r, ⟨hr.1, hr.2.1⟩, ⟨?_, hr.2.2⟩, hpr⟩
          by_cases hr1 : r = 1
          · rw [hr1]; simpa using h1
          · have hlt := Nat.find_min hex (show r - 1 < r by omega)
            push Not at hlt
            have hgt' := hlt (by omega) (by omega)
            rwa [show r - 1 + 1 = r by omega] at hgt'
      · rintro (⟨⟨hgt, hle⟩, hpr⟩ | ⟨r, ⟨hr1, hrJ⟩, ⟨hgt, hle⟩, hpr⟩)
        · refine ⟨⟨hgt, hle.trans (hfl_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge12])
            (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ J)) hW_pos.le)))⟩, hpr⟩
        · have hy1 : ⌊T_j ℓ T⌋₊ ≤ ⌊T ^ ((r : ℝ) / W)⌋₊ := hfl_mono (hTℓ_y1.trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge12])
              (div_le_div_of_nonneg_right (by exact_mod_cast hr1) hW_pos.le)))
          have hx1 : ⌊T ^ (((r + 1 : ℕ) : ℝ) / W)⌋₊ ≤ ⌊x⌋₊ := hfl_mono
            (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge12])
              (div_le_div_of_nonneg_right (by exact_mod_cast hrJ) hW_pos.le))
          exact ⟨⟨lt_of_le_of_lt hy1 hgt, hle.trans hx1⟩, hpr⟩
    have hdisj_r : Set.PairwiseDisjoint (↑(Finset.Ico 1 J) : Set ℕ)
        (fun r => primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W))) := by
      intro r₁ hr₁ r₂ hr₂ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1)
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ⌊T ^ (((r₁ + 1 : ℕ) : ℝ) / W)⌋₊ ≤ ⌊T ^ ((r₂ : ℝ) / W)⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge12])
            (div_le_div_of_nonneg_right (by exact_mod_cast hlt) hW_pos.le))
        omega
      · have hle : ⌊T ^ (((r₂ + 1 : ℕ) : ℝ) / W)⌋₊ ≤ ⌊T ^ ((r₁ : ℝ) / W)⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge12])
            (div_le_div_of_nonneg_right (by exact_mod_cast hgt) hW_pos.le))
        omega
    have hdisj_0 : Disjoint (primeIoc (T_j ℓ T) (T ^ (1 / W)))
        ((Finset.Ico 1 J).biUnion (fun r => primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W)))) := by
      rw [Finset.disjoint_left]; intro p hp0 hpR
      obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hpR
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp0).1).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpr).1).1
      have hle : ⌊T ^ (1 / W)⌋₊ ≤ ⌊T ^ ((r : ℝ) / W)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT_ge12])
          (div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hr).1) hW_pos.le))
      omega
    rw [hpart, Finset.sum_union hdisj_0, Finset.sum_biUnion hdisj_r]
    exact congrArg₂ (· + ·) (hrew _ (fun p hp => primeIoc_prime _ _ p hp))
      (Finset.sum_congr rfl fun r _ => hrew _ (fun p hp => primeIoc_prime _ _ p hp))
  have hQsq_split : Q_sq_x x δ s - Q_sq_sub (T_j ℓ T) x δ s =
      ∑ p ∈ primeIoc (T_j ℓ T) (Real.sqrt x),
        (c_primeSq x δ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))) * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    unfold Q_sq_x Q_sq_sub
    rw [min_eq_left hTℓ_sqrtx]
    have hsub : primeSet (T_j ℓ T) ⊆ primeSet (Real.sqrt x) := primeSet_mono hTℓ_sqrtx
    have hsdiff : primeSet (Real.sqrt x) \ primeSet (T_j ℓ T) = primeIoc (T_j ℓ T) (Real.sqrt x) := by
      ext p; simp only [primeSet, primeIoc, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, hpx⟩, hpr⟩, hnot⟩
        refine ⟨⟨?_, hpx⟩, hpr⟩
        by_contra hle; push Not at hle; exact hnot ⟨⟨hpr.two_le, hle⟩, hpr⟩
      · rintro ⟨⟨hgt, hpx⟩, hpr⟩; exact ⟨⟨⟨hpr.two_le, hpx⟩, hpr⟩, fun h => by omega⟩
    rw [← Finset.sum_sdiff hsub, hsdiff, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp only [s]; rw [natCast_sq_cpow_split_one (primeIoc_prime _ _ p hp).pos t, mul_assoc]
  have hre_diff : (P_x x δ s + Q_sq_x x δ s).re - S_ell_x ℓ x T δ t ≤ (3 / 4 : ℝ) * w₀ := by
    have heq : (P_x x δ s + Q_sq_x x δ s).re - S_ell_x ℓ x T δ t =
        ((P_x x δ s - P_sub (T_j ℓ T) x δ s) + (Q_sq_x x δ s - Q_sq_sub (T_j ℓ T) x δ s)).re := by
      unfold S_ell_x S_sub; simp only [Complex.add_re, Complex.sub_re]; ring
    rw [heq, hP_split, hQsq_split, Complex.add_re, Complex.add_re]
    have h1 := (Complex.re_le_norm _).trans hQ0'
    have h2 := (Complex.re_le_norm _).trans hQsq'
    have h3 : (∑ r ∈ Finset.Ico 1 J, ∑ p ∈ primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W)),
          (c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)).re ≤
        (1 / 2 : ℝ) * w₀ := by
      rw [Complex.re_sum]
      calc _ ≤ ∑ r ∈ Finset.Ico 1 J, w₀ / (4 * ((J - r : ℕ) : ℝ) ^ 2) :=
            Finset.sum_le_sum fun r hr => (Complex.re_le_norm _).trans (hQr' r hr)
        _ = (w₀ / 4) * ∑ r ∈ Finset.Ico 1 J, (1 : ℝ) / ((J - r : ℕ) : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
        _ ≤ (w₀ / 4) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Ico_le_two J) (by positivity)
        _ = (1 / 2 : ℝ) * w₀ := by ring
    linarith only [h1, h2, h3]
  have htW' : V < W_delta δ t := htW
  change W_delta δ t ≤ (P_x x δ s + Q_sq_x x δ s).re +
    (Real.log (t / (2 * Real.pi)) / Real.log x + 6) * Z_lam (δ * Real.log x) + C_U at hW_bd
  have hSu : S_ell_j ℓ j T δ t ≤ u := htG.2.2
  linarith only [htW', hW_bd, hmain_bd, hre_diff, hA', hSu, hW_eq, hw₀_pos]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `factorial_le_exp_mul_self_pow` at `q = 1`. -/
example : (Nat.factorial 1 : ℝ) ≤ Real.exp 1 * (1 : ℝ) * ((1 : ℝ) / Real.exp 1) ^ 1 :=
  factorial_le_exp_mul_self_pow le_rfl

end MicroWindow.SeamAB
