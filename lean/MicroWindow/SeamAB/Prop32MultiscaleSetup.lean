/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.Prop32SigmaCollapse
import MicroWindow.SeamAB.PrimeBlockCubicMGF
import MicroWindow.SeamC.SeamCCaseBSetup
import MicroWindow.SeamC.BFHVarianceAndMoments
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Shared Multi-Scale Thresholds, `μ_s = 0` MGF & Homogeneous Power Bridge

100% pure-Mathlib shared setup consumed by **Proposition 3.2** (`Prop32OnGellj`),
**Proposition 3.3 / Seam (a)** (`SeamAProp33`), and **Proposition 3.4 / Seam (b)** (`SeamBProp34`)
(`this-series`, Wave 2A-2):
1. `exists_T0_multiscale`: unified `(θ₀, T₀)` threshold constructor delivering all iterated-log
   tower inequalities (`tower_bounds_of_L3`), `c_bfh ℓ T`, `K_bfh θ T`, `a_ell`, `δ_ell`, and
   MVT error budgets uniformly for ALL `0 < θ ≤ θ₀` and `T ≥ T₀`.
2. `steinhaus_Z_all_mu0_le`: `exp(-λ u) E_r[exp(λ ∑ Ŷ_i)] ≤ exp(300 |λ|³) exp(-u² / (2 σ²))`
   with ZERO `z_ℓ` loss (via `steinhaus_cubic_mgf_primeBlock` + `sum_primeBlock_cube_le`).
3. `homog_prime_pow_dirichlet_repr` & `homog_primeSq_pow_dirichlet_repr`: exact homogeneous
   `P`-smooth `dirichletPoly` representations and `q! (∑ ‖γ_p‖²)^q` diagonal bounds for powers
   of prime sums and prime-square sums.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open HardGapBarrier1.HarperComb
open MicroWindow.RationalMVT
open MicroWindow.SeamC
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 1. Unified Multi-Scale Threshold Constructor -/

private lemma K_bfh_le_1e5_L3 {θ T : ℝ} (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1)
    (hL2 : (10 ^ 26 : ℝ) ≤ L_2 T) (hL3_200 : 200 ≤ L_3 T) :
    ((K_bfh θ T : ℕ) : ℝ) ≤ 10 ^ 5 * L_3 T := by
  have hL2_pos : 0 < L_2 T := by linarith only [hL2]
  have hβ0_pos : 0 < beta0 T := beta0_pos hL2_pos
  have hlogr : (1 / 200 : ℝ) ≤ Real.log (101 / 100 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 101 by norm_num)
    have hneg : Real.log (100 / 101 : ℝ) = -Real.log (101 / 100 : ℝ) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
    linarith only [h1, hneg]
  have hlog_num : Real.log (θ / beta0 T) ≤ 30 * L_3 T := by
    rw [Real.log_div hθ_pos.ne' hβ0_pos.ne']
    have h1 : Real.log θ ≤ 0 := Real.log_nonpos hθ_pos.le hθ_le1
    have h2 : Real.log (beta0 T) = -30 * L_3 T := by
      unfold beta0 L_3; rw [Real.log_rpow hL2_pos]; unfold L_2; ring
    linarith only [h1, h2]
  have hdiv_le : Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ) ≤ 6000 * L_3 T := by
    by_cases hnn : 0 ≤ Real.log (θ / beta0 T)
    · calc Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ)
          ≤ (30 * L_3 T) / (1 / 200 : ℝ) :=
            div_le_div₀ (by linarith only [hL3_200]) hlog_num (by norm_num) hlogr
        _ = 6000 * L_3 T := by ring
    · have hneg : Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith only [hnn]) (by linarith only [hlogr])
      linarith only [hneg, hL3_200]
  unfold K_bfh; push_cast
  have hfl : (⌊Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ)⌋₊ : ℝ) ≤
      max 0 (Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ)) := by
    by_cases h0 : 0 ≤ Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ)
    · rw [max_eq_right h0]; exact Nat.floor_le h0
    · push Not at h0; rw [Nat.floor_eq_zero.mpr (by linarith only [h0])]; simp [max_eq_left h0.le]
  have hmax_le : max 0 (Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ)) ≤ 6000 * L_3 T :=
    max_le (by linarith only [hL3_200]) hdiv_le
  linarith only [hfl, hmax_le, hL3_200]

/-- For ANY `0 < θ ≤ θ₀` with `beta0 T ≤ θ₀` and `1 ≤ ℓ ≤ K_bfh θ T`, `β_j ℓ T ≤ θ₀`!
(When `θ < beta0 T`, `K_bfh θ T = 1` so `ℓ = 1` and `β_j 1 T = beta0 T ≤ θ₀`.) -/
lemma β_j_le_theta0_of_le_K {θ θ₀ T : ℝ} {ℓ : ℕ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ θ₀)
    (hL2 : 0 < L_2 T) (hβ0 : beta0 T ≤ θ₀) (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K_bfh θ T) :
    β_j ℓ T ≤ θ₀ := by
  by_cases hcmp : beta0 T ≤ θ
  · exact (β_j_le_theta hθ_pos hL2 hcmp hℓK).trans hθ_le
  · push Not at hcmp
    have hlog_neg : Real.log (θ / beta0 T) < 0 :=
      Real.log_neg (div_pos hθ_pos (beta0_pos hL2)) ((div_lt_one (beta0_pos hL2)).mpr hcmp)
    have hlogr : 0 < Real.log (101 / 100 : ℝ) := Real.log_pos (by norm_num)
    have hfl0 : ⌊Real.log (θ / beta0 T) / Real.log (101 / 100 : ℝ)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (lt_of_lt_of_le (div_neg_of_neg_of_pos hlog_neg hlogr) zero_le_one)
    have hK1 : K_bfh θ T = 1 := by unfold K_bfh; rw [hfl0]
    have hℓ_eq : ℓ = 1 := by omega
    rw [hℓ_eq, β_j_one]; exact hβ0

private lemma multiscale_L2_consequences {c B C0 C_LG T : ℝ}
    (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hCLG : 0 < C_LG)
    (hT : 1 < T) (hL2_26 : (10 ^ 26 : ℝ) ≤ L_2 T) (hL3_200 : 200 ≤ L_3 T)
    (hL3_6 : (L_3 T) ^ 6 ≤ L_2 T) (hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hL2_C1' : (100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10 ≤ L_2 T)
    (hL2_cube : (10 ^ 10 * (1 + |Real.log (1 / c)|) ^ 2) ^ 3 ≤ L_2 T)
    (hL2_CLG : 10 ^ 4 * C_LG ≤ L_2 T) :
    (100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T) ∧
    ((100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / c)|) ≤ L_2 T) ∧
    (15000 * (1 + |Real.log (1 / c)|) ^ 2 * (30 * L_3 T) ^ 2 ≤ L_2 T) ∧
    (C_LG * ((Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (L_T T) ^ 6) ≤ 1) := by
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_26]
  have hL3_pos : 0 < L_3 T := by linarith only [hL3_200]
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hlogc_nn : 0 ≤ |Real.log (1 / c)| := abs_nonneg _
  have h1logc : (1 : ℝ) ≤ 1 + |Real.log (1 / c)| := by linarith only [hlogc_nn]
  have hL3_le_L2 : L_3 T ≤ L_2 T / 1000 := by
    have h200_5 : (1000 : ℝ) ≤ (L_3 T) ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num) hL3_200 5; norm_num at this; linarith only [this]
    have hmul : 1000 * L_3 T ≤ (L_3 T) ^ 6 := by
      rw [show (L_3 T) ^ 6 = (L_3 T) ^ 5 * L_3 T by ring]
      exact mul_le_mul_of_nonneg_right h200_5 hL3_pos.le
    linarith only [hmul, hL3_6]
  have hL2_3 : 10 ^ 10 * (1 + |Real.log (1 / c)|) ^ 2 * (L_3 T) ^ 2 ≤ L_2 T := by
    have hpow3 : (10 ^ 10 * (1 + |Real.log (1 / c)|) ^ 2 * (L_3 T) ^ 2) ^ 3 ≤ (L_2 T) ^ 3 := by
      rw [mul_pow, ← pow_mul]
      have h1 := mul_le_mul hL2_cube hL3_6 (pow_nonneg hL3_pos.le 6) (by positivity)
      have h2 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 3 := by
        rw [show (L_2 T) ^ 3 = (L_2 T) ^ 2 * L_2 T by ring]
        exact le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hL2_26])
      linarith only [h1, h2, show L_2 T * L_2 T = (L_2 T) ^ 2 by ring]
    by_contra hlt; push Not at hlt
    linarith only [hpow3, pow_lt_pow_left₀ hlt hL2_pos.le (by omega : 3 ≠ 0)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlog_le : Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ 1000 * (1 + |Real.log (1 / c)|) * L_3 T :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hsq1 : 1 + |Real.log (1 / c)| ≤ (1 + |Real.log (1 / c)|) ^ 2 := le_self_pow₀ h1logc (by omega)
    have hsq2 : L_3 T ≤ (L_3 T) ^ 2 := le_self_pow₀ (by linarith only [hL3_200]) (by omega)
    have hprod : 1000 * (1 + |Real.log (1 / c)|) * L_3 T ≤ (1 / 4 : ℝ) * L_2 T := by
      have hm := mul_le_mul hsq1 hsq2 hL3_pos.le (by positivity)
      nlinarith only [hm, hL2_3]
    linarith only [hlog_le, hprod, hL3_le_L2, hL2_26]
  · have hC1_ge : (1 : ℝ) ≤ 100 * (B + C0 + 10) := by linarith only [hB, hC0]
    have hp := pow_le_pow_right₀ hC1_ge (by omega : 12 ≤ 22)
    have h1 := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 1 + |Real.log (1 / c)|)
    exact h1.trans ((le_mul_of_one_le_right (by positivity) (by norm_num : (1 : ℝ) ≤ 10 ^ 10)).trans hL2_C1')
  · have h900 : 15000 * (1 + |Real.log (1 / c)|) ^ 2 * (30 * L_3 T) ^ 2 =
        13500000 * ((1 + |Real.log (1 / c)|) ^ 2 * (L_3 T) ^ 2) := by ring
    nlinarith only [h900, hL2_3, sq_nonneg (1 + |Real.log (1 / c)|), sq_nonneg (L_3 T)]
  · have hLT_ge10 : 10 ≤ L_T T := by
      have h1 : (10 : ℝ) ≤ (L_2 T) ^ 31 :=
        (by linarith only [hL2_26] : (10 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_26]) (by omega))
      linarith only [h1, hL2_31]
    have hlog_2T3 : Real.log (2 * T ^ 3) ≤ 4 * L_T T := by
      rw [Real.log_mul (by norm_num) (pow_pos (by linarith only [hT]) 3).ne', Real.log_pow]
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      push_cast; unfold L_T at hLT_ge10 ⊢; linarith only [h2, hLT_ge10]
    have hrpow_le : (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) ≤ (4 * L_T T) ^ 3 := by
      have h1 : (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) ≤ (4 * L_T T) ^ ((5 : ℝ) / 2) :=
        Real.rpow_le_rpow (Real.log_nonneg (by have h1 : 1 ≤ T ^ 3 := one_le_pow₀ hT.le; linarith only [h1]))
          hlog_2T3 (by norm_num)
      have h2 : (4 * L_T T) ^ ((5 : ℝ) / 2) ≤ (4 * L_T T) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hLT_ge10]) (by norm_num)
      exact h1.trans (h2.trans_eq (Real.rpow_natCast _ 3))
    have hdiv : (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (L_T T) ^ 6 ≤ 64 / (L_T T) ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos hLT_pos 6) (pow_pos hLT_pos 3)]
      have h1 := mul_le_mul_of_nonneg_right hrpow_le (pow_nonneg hLT_pos.le 3)
      linarith only [h1, show (4 * L_T T) ^ 3 * (L_T T) ^ 3 = 64 * (L_T T) ^ 6 by ring]
    have hCLG_LT : 64 * C_LG ≤ (L_T T) ^ 3 := by
      have h1 : L_2 T ≤ L_T T := (le_self_pow₀ (by linarith only [hL2_26]) (by omega : 31 ≠ 0)).trans hL2_31
      have h2 : L_T T ≤ (L_T T) ^ 3 := le_self_pow₀ (by linarith only [hLT_ge10]) (by omega)
      linarith only [hL2_CLG, h1, h2, hCLG]
    calc C_LG * ((Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (L_T T) ^ 6)
        ≤ C_LG * (64 / (L_T T) ^ 3) := mul_le_mul_of_nonneg_left hdiv hCLG.le
      _ = (64 * C_LG) / (L_T T) ^ 3 := by ring
      _ ≤ 1 := (div_le_one (pow_pos hLT_pos 3)).mpr hCLG_LT

private lemma delta_a_ell_bounds {c B C0 T : ℝ} {ℓ : ℕ} (hB : 1 ≤ B) (hC0 : 1 ≤ C0)
    (hℓ1 : 1 ≤ ℓ) (hL2_100 : (100 : ℝ) ≤ L_2 T) (hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hL2_C1' : (100 * (B + C0 + 10)) ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10 ≤ L_2 T)
    (hc_ge : (10 ^ 7 : ℝ) ≤ c_bfh ℓ T) :
    δ_ell (100 * (B + C0 + 10)) ℓ T ≤ 1 / 8 ∧ 1 / 2 ≤ a_ell (100 * (B + C0 + 10)) ℓ T := by
  set C1' : ℝ := 100 * (B + C0 + 10)
  have hC1'_pos : 0 < C1' := by dsimp only [C1']; linarith only [hB, hC0]
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (pow_pos hL2_pos 31) hL2_31
  have hc_1000 : (1000 : ℝ) ≤ c_bfh ℓ T := le_trans (by norm_num) hc_ge
  have hδ : δ_ell C1' ℓ T ≤ 1 / 8 := by
    have h1 := δ_ell_le (C1' := C1') hℓ1 (by dsimp only [C1']; linarith only [hB, hC0]) hL2_100 hc_1000
    have ht1 : 10 ^ 6 * C1' ^ 22 * (L_2 T) ^ (-(8 : ℝ)) ≤ 1 / 16 := by
      rw [show -(8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast,
        ← div_eq_mul_inv, div_le_iff₀ (pow_pos hL2_pos 8)]
      have hC1_le : 10 ^ 6 * C1' ^ 22 ≤ L_2 T := by
        have h2' : C1' ^ 22 ≤ C1' ^ 22 * (1 + |Real.log (1 / c)|) :=
          le_mul_of_one_le_right (pow_nonneg hC1'_pos.le 22) (by linarith only [abs_nonneg (Real.log (1 / c))])
        rw [mul_comm (10 ^ 6 : ℝ)]
        exact (mul_le_mul h2' (by norm_num : (10 ^ 6 : ℝ) ≤ 10 ^ 10) (by norm_num)
          (mul_nonneg (pow_nonneg hC1'_pos.le 22) (by linarith only [abs_nonneg (Real.log (1 / c))]))).trans hL2_C1'
      have h7 : L_2 T ≤ (L_2 T) ^ 7 := le_self_pow₀ (by linarith only [hL2_100]) (Nat.succ_ne_zero 6)
      have hL8 : 16 * L_2 T ≤ (L_2 T) ^ 8 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (by linarith only [hL2_100, h7]) hL2_pos.le
      linarith only [hC1_le, hL8]
    have ht2 : 10 ^ 12 * (c_bfh ℓ T) ^ (-(65 : ℝ)) ≤ 1 / 16 := by
      rw [show -(65 : ℝ) = -((65 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith only [hc_1000]),
        Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (by linarith only [hc_1000]) 65)]
      have hsq : (10 ^ 7 : ℝ) ^ 2 ≤ (c_bfh ℓ T) ^ 2 := pow_le_pow_left₀ (by norm_num) hc_ge 2
      have h65 : (c_bfh ℓ T) ^ 2 ≤ (c_bfh ℓ T) ^ 65 := pow_le_pow_right₀ (by linarith only [hc_1000]) (by norm_num)
      linarith only [hsq, h65, show (16 * (10 ^ 12 : ℝ)) ≤ (10 ^ 7 : ℝ) ^ 2 by norm_num]
    linarith only [h1, ht1, ht2]
  refine ⟨hδ, ?_⟩
  unfold a_ell
  have h5 : 5 * L_2 T / L_T T ≤ 1 / 4 := by
    rw [div_le_iff₀ hLT_pos]
    have h30 : L_2 T ≤ (L_2 T) ^ 30 := le_self_pow₀ (by linarith only [hL2_100]) (Nat.succ_ne_zero 29)
    have hmul := mul_le_mul_of_nonneg_right (by linarith only [hL2_100, h30] : (20 : ℝ) ≤ (L_2 T) ^ 30) hL2_pos.le
    rw [← pow_succ] at hmul; change 20 * L_2 T ≤ (L_2 T) ^ 31 at hmul; linarith only [hmul, hL2_31]
  linarith only [hδ, h5]

/-- **Unified Multi-Scale Threshold Constructor (Shared by Prop. 3.2, Prop. 3.3, & Prop. 3.4):** -/
theorem exists_T0_multiscale {c B C0 C_LG T_min : ℝ}
    (_hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hCLG : 0 < C_LG) (hTmin : 10 ≤ T_min) :
    ∃ θ₀ T₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      max T_min (Real.exp (Real.exp (Real.exp (Real.exp 3)))) ≤ T₀ ∧
      ∀ {θ T : ℝ} {ℓ : ℕ}, 0 < θ → θ ≤ θ₀ → T₀ ≤ T → 1 ≤ ℓ → ℓ ≤ K_bfh θ T →
        1 < T ∧ 200 ≤ L_3 T ∧ 3 ≤ L_4 T ∧
        (10 ^ 26 : ℝ) ≤ L_2 T ∧ (L_3 T) ^ 6 ≤ L_2 T ∧ (L_2 T) ^ 31 ≤ L_T T ∧
        Real.exp 6 ≤ T_j 1 T ∧
        100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T ∧
        β_j ℓ T ≤ θ₀ ∧ ((ℓ - 1 : ℕ) : ℝ) ≤ 10 ^ 5 * L_3 T ∧
        (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / c)|) ≤ L_2 T ∧
        10 ^ 7 * (1 + |Real.log (1 / c)| + 16 * (B + C0 + 10)) ^ 2 ≤ c_bfh ℓ T ∧
        15000 * (1 + |Real.log (1 / c)|) ^ 2 * (30 * L_3 T) ^ 2 ≤ L_2 T ∧
        C_LG * ((Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (L_T T) ^ 6) ≤ 1 ∧
        δ_ell (100 * (B + C0 + 10)) ℓ T ≤ 1 / 8 ∧
        1 / 2 ≤ a_ell (100 * (B + C0 + 10)) ℓ T := by
  set C1' : ℝ := 100 * (B + C0 + 10)
  have hC1'_pos : 0 < C1' := by dsimp only [C1']; linarith only [hB, hC0]
  have hC1'_ge1 : 1 ≤ C1' := by dsimp only [C1']; linarith only [hB, hC0]
  set K_c : ℝ := 10 ^ 7 * (1 + |Real.log (1 / c)| + 16 * (B + C0 + 10)) ^ 2
  have hKc_ge : (10 ^ 7 : ℝ) ≤ K_c := by
    have h1 : (1 : ℝ) ≤ (1 + |Real.log (1 / c)| + 16 * (B + C0 + 10)) ^ 2 :=
      one_le_pow₀ (by linarith only [hB, hC0, abs_nonneg (Real.log (1 / c))])
    dsimp only [K_c]; nlinarith only [h1]
  set θ₀ : ℝ := min (1 / 100 : ℝ) (K_c ^ (-(90 : ℝ)))
  have hθ₀_pos : 0 < θ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith only [hKc_ge]) _)
  have hθ₀_le : θ₀ ≤ 1 / 100 := min_le_left _ _
  set L2_req : ℝ := max (Real.exp 200)
    (max (C1' ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10)
      (max ((10 ^ 10 * (1 + |Real.log (1 / c)|) ^ 2) ^ 3)
        (max (θ₀⁻¹) (10 ^ 4 * C_LG))))
  have hL2_req_pos : 0 < L2_req := lt_of_lt_of_le (Real.exp_pos 200) (le_max_left _ _)
  set L3_req : ℝ := max 200 (Real.log L2_req + 10)
  set T₀ : ℝ := max T_min (Real.exp (Real.exp (Real.exp L3_req)))
  have hT₀_ge : max T_min (Real.exp (Real.exp (Real.exp (Real.exp 3)))) ≤ T₀ := by
    refine max_le_max_left T_min (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ?_)))
    have he3 : Real.exp 3 ≤ 200 := by
      have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 3
      linarith only [h1, h2]
    exact he3.trans (le_max_left 200 _)
  refine ⟨θ₀, T₀, hθ₀_pos, hθ₀_le, hT₀_ge, fun {θ T ℓ} hθ_pos hθ_le hT_ge hℓ1 hℓK => ?_⟩
  have hTe3 : Real.exp (Real.exp (Real.exp L3_req)) ≤ T := (le_max_right _ _).trans hT_ge
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe3
  have hLT_ge : Real.exp (Real.exp L3_req) ≤ L_T T := by
    unfold L_T; rw [← Real.log_exp (Real.exp (Real.exp L3_req))]; exact Real.log_le_log (Real.exp_pos _) hTe3
  have hLT_pos : 0 < L_T T := lt_of_lt_of_le (Real.exp_pos _) hLT_ge
  have hL2_ge_exp : Real.exp L3_req ≤ L_2 T := by
    unfold L_2 L_T at *; rw [← Real.log_exp (Real.exp L3_req)]; exact Real.log_le_log (Real.exp_pos _) hLT_ge
  have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos _) hL2_ge_exp
  have hL3_ge : L3_req ≤ L_3 T := by
    unfold L_3 L_2 at *; rw [← Real.log_exp L3_req]; exact Real.log_le_log (Real.exp_pos _) hL2_ge_exp
  have hL3_200 : 200 ≤ L_3 T := (le_max_left _ _).trans hL3_ge
  have hL4_3 : 3 ≤ L_4 T := by
    unfold L_4 L_3 at *
    have he : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 3
    rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) (by linarith only [he, h2, hL3_200])
  have hL2_req_le : L2_req ≤ L_2 T := by
    calc L2_req = Real.exp (Real.log L2_req) := (Real.exp_log hL2_req_pos).symm
      _ ≤ Real.exp L3_req := Real.exp_le_exp.mpr (by linarith only [le_max_right 200 (Real.log L2_req + 10)])
      _ ≤ L_2 T := hL2_ge_exp
  have hT_gt1 : 1 < T := lt_of_lt_of_le (by norm_num) (hTmin.trans ((le_max_left _ _).trans hT_ge))
  obtain ⟨hL2_26, hL3_6, hL2_31, hlogx0⟩ := tower_bounds_of_L3 hT_pos hLT_pos hL2_pos hL3_200
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hT1_e6 : Real.exp 6 ≤ T_j 1 T := by
    have h1 : Real.log (T_j 1 T) = Real.log (x0 T) := by
      unfold T_j x0; simp only [one_ne_zero, ↓reduceIte, β_j_one]
    rw [← Real.exp_log (T_j_pos 1 hT_pos), h1]
    exact Real.exp_le_exp.mpr (by linarith only [hlogx0, hL2_100])
  have hL2_C1' : C1' ^ 22 * (1 + |Real.log (1 / c)|) * 10 ^ 10 ≤ L_2 T :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL2_req_le
  have hL2_cube : (10 ^ 10 * (1 + |Real.log (1 / c)|) ^ 2) ^ 3 ≤ L_2 T :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL2_req_le
  have hL2_θ : θ₀⁻¹ ≤ L_2 T :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL2_req_le
  have hL2_CLG : 10 ^ 4 * C_LG ≤ L_2 T :=
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL2_req_le
  have hβ0_le_θ₀ : beta0 T ≤ θ₀ := by
    unfold beta0
    rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast]
    have h1 : θ₀⁻¹ ≤ (L_2 T) ^ 30 := hL2_θ.trans (le_self_pow₀ (by linarith only [hL2_100]) (by omega))
    simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hθ₀_pos) h1
  have hβ_le_θ₀ : β_j ℓ T ≤ θ₀ := β_j_le_theta0_of_le_K hθ_pos hθ_le hL2_pos hβ0_le_θ₀ hℓ1 hℓK
  have hc_ge_Kc : K_c ≤ c_bfh ℓ T := by
    have hβ_le_Kc : β_j ℓ T ≤ K_c ^ (-(90 : ℝ)) := hβ_le_θ₀.trans (min_le_right _ _)
    unfold c_bfh
    calc K_c = (K_c ^ (-(90 : ℝ))) ^ (-(1 / 90 : ℝ)) := by
          rw [← Real.rpow_mul (by linarith only [hKc_ge])]; norm_num
      _ ≤ (β_j ℓ T) ^ (-(1 / 90 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (β_j_pos ℓ hL2_pos) hβ_le_Kc (by norm_num)
  have hℓm1_le : ((ℓ - 1 : ℕ) : ℝ) ≤ 10 ^ 5 * L_3 T := by
    have h1 : ((ℓ - 1 : ℕ) : ℝ) ≤ (K_bfh θ T : ℝ) := by exact_mod_cast (by omega : ℓ - 1 ≤ K_bfh θ T)
    exact h1.trans (K_bfh_le_1e5_L3 hθ_pos (hθ_le.trans (by linarith only [hθ₀_le])) hL2_26 hL3_200)
  obtain ⟨hL3_sm, hC1_L2, hL2_z, hMVT⟩ :=
    multiscale_L2_consequences hB hC0 hCLG hT_gt1 hL2_26 hL3_200 hL3_6 hL2_31 hL2_C1' hL2_cube hL2_CLG
  obtain ⟨hδ_le_eighth, ha_ge_half⟩ :=
    delta_a_ell_bounds hB hC0 hℓ1 hL2_100 hL2_31 hL2_C1' (hKc_ge.trans hc_ge_Kc)
  exact ⟨hT_gt1, hL3_200, hL4_3, hL2_26, hL3_6, hL2_31, hT1_e6, hL3_sm,
    hβ_le_θ₀, hℓm1_le, hC1_L2, hc_ge_Kc, hL2_z, hMVT, hδ_le_eighth, ha_ge_half⟩

/-! ## 2. `μ_s = 0` Global Tilt MGF Bound (`ZERO z_ℓ Loss`) -/

/-- For `μ_s = 0` and `lam = u / σ²`, `exp(-lam * u) * Z_all ≤ exp(300 |lam|³) * exp(-u² / (2 σ²))`
with ZERO `z_ℓ` loss! -/
theorem steinhaus_Z_all_mu0_le {M m j : ℕ} {c T δ u : ℝ}
    (hc : 0 < c) (hmj : m + 1 ≤ j) (hT : 1 < T) (hL2 : 1000 ≤ L_2 T)
    (hLT_big : (L_2 T) ^ (31 : ℕ) ≤ L_T T) (hT1 : 2 ≤ T_j 1 T)
    (hL3_small : 100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T)
    (hδ_lb : c / L_T T ≤ δ) (hσ_pos : 0 < sigma_sq_ell_j (m + 1) j T δ)
    (hSi : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo M) :
    let lam := u / sigma_sq_ell_j (m + 1) j T δ
    let Ŷ : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
      steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSi i) (v_x (T_j j T) δ) (w_x (T_j j T) δ)
    Real.exp (-lam * u) *
        (∫ ω : SteinhausSpace M, Real.exp (lam * ∑ i : Fin (m + 1), Ŷ i ω) ∂(steinhausMeasure M)) ≤
      Real.exp (300 * |lam| ^ 3) * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ))) := by
  intro lam Ŷ
  have hL2_pos : 0 < L_2 T := by linarith only [hL2]
  have hdisj : ∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → Disjoint (S_block (i₁.1 + 1) T) (S_block (i₂.1 + 1) T) :=
    fun i₁ i₂ hne => S_block_pairwise_disjoint hT.le hL2_pos (by omega) (by omega)
      (by intro h; exact hne (Fin.ext (by omega)))
  have hfact := steinhaus_multiblock_tilt_prod_Z (fun i : Fin (m + 1) => S_block (i.1 + 1) T) hSi hdisj
    (v_x (T_j j T) δ) (w_x (T_j j T) δ) (fun _ => 0) (fun _ => 0) lam 0
  simp only [zero_mul, add_zero] at hfact
  have hblk : ∀ i : Fin (m + 1),
      ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ i ω) ∂(steinhausMeasure M) ≤
        Real.exp ((lam ^ 2 / 2) * blockVar (S_block (i.1 + 1) T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) +
          |lam| ^ 3 * ∑ p ∈ S_block (i.1 + 1) T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3) := fun i =>
    steinhaus_cubic_mgf_primeBlock (S_block (i.1 + 1) T) (hSi i) (v_x (T_j j T) δ) (w_x (T_j j T) δ) lam
  have hZ_le : ∫ ω : SteinhausSpace M, Real.exp (lam * ∑ i : Fin (m + 1), Ŷ i ω) ∂(steinhausMeasure M) ≤
      Real.exp ((lam ^ 2 / 2) * sigma_sq_ell_j (m + 1) j T δ + 300 * |lam| ^ 3) := by
    rw [← hfact]
    refine (Finset.prod_le_prod₀ (fun _ _ => MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le)
      fun i _ => hblk i).trans ?_
    rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine Real.exp_le_exp.mpr ?_
    have hvar_sum : ∑ i : Fin (m + 1), blockVar (S_block (i.1 + 1) T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) =
        sigma_sq_ell_j (m + 1) j T δ := by
      rw [sigma_sq_ell_j_eq_sum (by omega : 1 ≤ m + 1) hT.le hL2_pos hT1]
      refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
      · intro i _; have hi := i.isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i₁ _ i₂ _ heq; exact Fin.ext (by omega)
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro _ _; rfl
    have hcube_sum : ∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T,
          (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 ≤ 300 := by
      have hunion : (Finset.univ : Finset (Fin (m + 1))).biUnion (fun i => S_block (i.1 + 1) T) ⊆
          primeSet (T_j (m + 1) T) := fun p hp => by
        obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
        have hi := i.isLt
        exact primeSet_mono (T_j_mono (by omega : i.1 + 1 ≤ m + 1) hT.le hL2_pos)
          (S_block_subset_primeSet (by omega) T hpi)
      rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => by positivity).trans
        (sum_primeBlock_cube_le hc (by omega : 1 ≤ m + 1) hmj hT hL2 hLT_big hL3_small hδ_lb)
    rw [hvar_sum]
    have hmul := mul_le_mul_of_nonneg_left hcube_sum (pow_nonneg (abs_nonneg lam) 3)
    linarith only [hmul]
  calc Real.exp (-lam * u) *
          (∫ ω : SteinhausSpace M, Real.exp (lam * ∑ i : Fin (m + 1), Ŷ i ω) ∂(steinhausMeasure M))
      ≤ Real.exp (-lam * u) * Real.exp ((lam ^ 2 / 2) * sigma_sq_ell_j (m + 1) j T δ + 300 * |lam| ^ 3) :=
        mul_le_mul_of_nonneg_left hZ_le (Real.exp_pos _).le
    _ = Real.exp (300 * |lam| ^ 3) * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        dsimp only [lam]; field_simp [hσ_pos.ne']; ring

/-! ## 3. Homogeneous Prime & Prime-Square Power Dirichlet Representations -/

/-- Exact homogeneous `P`-smooth `dirichletPoly` representation of `(∑_{p ∈ P} γ p * p^{-it})^q`
together with the BFH Lemma 2.4 diagonal bound `∑ ‖q_coeff n‖² ≤ q! (∑ ‖γ p‖²)^q`. -/
theorem homog_prime_pow_dirichlet_repr {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {X_P : ℕ} (hXP1 : 1 ≤ X_P) (hP_le : ∀ p ∈ P, p ≤ X_P) (γ : ℕ → ℂ) (q : ℕ) :
    let X_Q : ℕ := X_P ^ q
    ∃ q_c : ℕ → ℂ,
      (∀ t : ℝ, (∑ p ∈ P, γ p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)) ^ q =
        ∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) ∧
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactors ⊆ P) ∧
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactorsList.length = q) ∧
      (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2 ≤ (Nat.factorial q : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q) := by
  intro X_Q
  have hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ q → n ≤ X_Q := fun n hsm hlen =>
    smooth_len_le_pow hP_le hXP1 hsm hlen
  let q_c : ℕ → ℂ := fun n =>
    if isSmoothOn P n ∧ n.primeFactorsList.length = q then
      (Nat.factorial q : ℂ) * multPow γ n * (multNu n : ℂ)
    else 0
  refine ⟨q_c, fun t => ?_, fun n _ hne => ?_, fun n _ hne => ?_, ?_⟩
  · let f : ℕ → ℂ := fun p => γ p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)
    have hpow := prime_sum_pow_eq_factorial_mul_sum hP f q X_Q hX
    rw [hpow, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [q_c]; split_ifs with h
    · have hmp : multPow f n = multPow γ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
        unfold multPow
        have h1 : ∏ p ∈ n.primeFactors, f p ^ n.factorization p =
            (∏ p ∈ n.primeFactors, γ p ^ n.factorization p) *
            ∏ p ∈ n.primeFactors, ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) ^ n.factorization p := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun p _ => mul_pow _ _ _
        rw [h1]; congr 1
        have hprod_n : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℂ) = (n : ℂ) := by
          exact_mod_cast Nat.prod_factorization_pow_eq_self (by have := h.1.1; omega)
        rw [← hprod_n, Nat.cast_prod]
        have hcpow : ∀ s : Finset ℕ, (∀ p ∈ s, 0 < p) →
            (∏ p ∈ s, ((p ^ n.factorization p : ℕ) : ℂ)) ^ (-(t : ℂ) * Complex.I) =
              ∏ p ∈ s, ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) ^ n.factorization p := fun s hs => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s has ih =>
            have ha0 : (0 : ℝ) < (a ^ n.factorization a : ℕ) := Nat.cast_pos.mpr (pow_pos (hs a (Finset.mem_insert_self a s)) _)
            have hs0 : (0 : ℝ) < (∏ p ∈ s, p ^ n.factorization p : ℕ) :=
              Nat.cast_pos.mpr (Finset.prod_pos fun p hp => pow_pos (hs p (Finset.mem_insert_of_mem hp)) _)
            rw [Finset.prod_insert has, Finset.prod_insert has, ← Nat.cast_prod,
              ← Complex.ofReal_natCast (a ^ n.factorization a), ← Complex.ofReal_natCast (∏ p ∈ s, p ^ n.factorization p),
              Complex.mul_cpow_ofReal_nonneg ha0.le hs0.le,
              Complex.ofReal_natCast (∏ p ∈ s, p ^ n.factorization p), Nat.cast_prod,
              ← ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
            congr 1
            have hpow_z : ∀ k : ℕ, ((a ^ k : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
                ((a : ℂ) ^ (-(t : ℂ) * Complex.I)) ^ k := fun k => by
              induction k with
              | zero => simp
              | succ k ih =>
                rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast (a ^ k), ← Complex.ofReal_natCast a,
                  Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
                  Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]
            simpa only [Complex.ofReal_natCast] using hpow_z (n.factorization a)
        rw [hcpow n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)]
      rw [hmp]; ring
    · simp
  · dsimp only [q_c] at hne; split_ifs at hne with h
    · exact h.1.2
    · exact absurd rfl hne
  · dsimp only [q_c] at hne; split_ifs at hne with h
    · exact h.2
    · exact absurd rfl hne
  · set Sq := (Finset.Icc 1 X_Q).filter (fun n => isSmoothOn P n ∧ n.primeFactorsList.length = q)
    have hsum_eq : ∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2 =
        (Nat.factorial q : ℝ) ^ 2 * ∑ n ∈ Sq, ‖multPow γ n‖ ^ 2 * (multNu n) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [q_c]; split_ifs
      · rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg (multNu_pos n).le]; ring
      · simp
    rw [hsum_eq, prime_sum_pow_eq_factorial_mul_sum_real hP (fun p => ‖γ p‖ ^ 2) q X_Q hX,
      ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hnu2 : multNu n ^ 2 ≤ multNu n := by nlinarith only [multNu_pos n, multNu_le_one n]
    have hmp_sq : ‖multPow γ n‖ ^ 2 = ∏ p ∈ n.primeFactors, (‖γ p‖ ^ 2) ^ n.factorization p := by
      unfold multPow; rw [norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => by rw [norm_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    rw [hmp_sq]
    have hfac_sq : (Nat.factorial q : ℝ) ^ 2 = (Nat.factorial q : ℝ) * (Nat.factorial q : ℝ) := sq _
    rw [hfac_sq]
    have hnonneg : 0 ≤ (Nat.factorial q : ℝ) * (Nat.factorial q : ℝ) *
        ∏ p ∈ n.primeFactors, (‖γ p‖ ^ 2) ^ n.factorization p := by positivity
    calc (Nat.factorial q : ℝ) * (Nat.factorial q : ℝ) *
            ((∏ p ∈ n.primeFactors, (‖γ p‖ ^ 2) ^ n.factorization p) * multNu n ^ 2)
        = ((Nat.factorial q : ℝ) * (Nat.factorial q : ℝ) *
            ∏ p ∈ n.primeFactors, (‖γ p‖ ^ 2) ^ n.factorization p) * multNu n ^ 2 := by ring
      _ ≤ ((Nat.factorial q : ℝ) * (Nat.factorial q : ℝ) *
            ∏ p ∈ n.primeFactors, (‖γ p‖ ^ 2) ^ n.factorization p) * multNu n :=
          mul_le_mul_of_nonneg_left hnu2 hnonneg
      _ = (Nat.factorial q : ℝ) * (Nat.factorial q : ℝ) *
            ((∏ p ∈ n.primeFactors, (‖γ p‖ ^ 2) ^ n.factorization p) * multNu n) := by ring

/-- Exact homogeneous `P`-smooth `dirichletPoly` representation of `(∑_{p ∈ P} γ p * (p²)^{-it})^q`
together with the BFH Lemma 2.4 diagonal bound `∑ ‖q_sq_c m‖² ≤ q! (∑ ‖γ p‖²)^q`. -/
theorem homog_primeSq_pow_dirichlet_repr {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {X_P : ℕ} (hXP1 : 1 ≤ X_P) (hP_le : ∀ p ∈ P, p ≤ X_P) (γ : ℕ → ℂ) (q : ℕ) :
    let X_Q : ℕ := X_P ^ (2 * q)
    ∃ q_c : ℕ → ℂ,
      (∀ t : ℝ, (∑ p ∈ P, γ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) ^ q =
        ∑ m ∈ Finset.Icc 1 X_Q, q_c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) ∧
      (∀ m ∈ Finset.Icc 1 X_Q, q_c m ≠ 0 → m.primeFactors ⊆ P) ∧
      (∀ m ∈ Finset.Icc 1 X_Q, q_c m ≠ 0 → m.primeFactorsList.length = 2 * q) ∧
      (∑ m ∈ Finset.Icc 1 X_Q, ‖q_c m‖ ^ 2 ≤ (Nat.factorial q : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q) := by
  intro X_Q
  obtain ⟨q_lin, hdet_lin, hsupp_lin, hhom_lin, hdiag_lin⟩ :=
    homog_prime_pow_dirichlet_repr hP hXP1 hP_le γ q
  let q_c : ℕ → ℂ := fun m => if Nat.sqrt m ^ 2 = m then q_lin (Nat.sqrt m) else 0
  have hXQ_sq : X_Q = (X_P ^ q) ^ 2 := by dsimp only [X_Q]; rw [← pow_mul, mul_comm]
  have hsq_mem : ∀ n ∈ Finset.Icc 1 (X_P ^ q), n ^ 2 ∈ Finset.Icc 1 X_Q := fun n hn => by
    rw [Finset.mem_Icc] at hn ⊢; rw [hXQ_sq]
    exact ⟨by nlinarith only [hn.1], Nat.pow_le_pow_left hn.2 2⟩
  have hsq_cpow : ∀ (n : ℕ) (t : ℝ), 1 ≤ n →
      ((n ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) = (n : ℂ) ^ (-((2 * t : ℝ) : ℂ) * Complex.I) := fun n t hn1 => by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sq, Nat.cast_mul, ← Complex.ofReal_natCast n,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg n),
      ← Complex.cpow_add _ _ (by simpa [Complex.ofReal_natCast] using hn_ne)]
    congr 1; push_cast; ring
  have hsqrt_le : ∀ {m : ℕ}, m ∈ Finset.Icc 1 X_Q → Nat.sqrt m ^ 2 = m →
      Nat.sqrt m ∈ Finset.Icc 1 (X_P ^ q) := fun {m} hm hsq => by
    rw [Finset.mem_Icc] at hm ⊢; rw [hXQ_sq] at hm
    refine ⟨?_, (Nat.sqrt_le_sqrt hm.2).trans_eq (Nat.sqrt_eq' (X_P ^ q))⟩
    by_contra h0; push Not at h0; have : Nat.sqrt m = 0 := by omega
    rw [this] at hsq; norm_num at hsq; omega
  refine ⟨q_c, fun t => ?_, fun m hm hne => ?_, fun m hm hne => ?_, ?_⟩
  · have h2t : (∑ p ∈ P, γ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) ^ q =
        (∑ p ∈ P, γ p * (p : ℂ) ^ (-((2 * t : ℝ) : ℂ) * Complex.I)) ^ q := by
      congr 1; refine Finset.sum_congr rfl fun p hp => ?_; rw [hsq_cpow p t (hP p hp).one_le]
    rw [h2t, hdet_lin (2 * t)]
    have hsum_img : ∑ n ∈ Finset.Icc 1 (X_P ^ q), q_lin n * (n : ℂ) ^ (-((2 * t : ℝ) : ℂ) * Complex.I) =
        ∑ m ∈ (Finset.Icc 1 (X_P ^ q)).image (fun n => n ^ 2), q_c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I) := by
      rw [Finset.sum_image (fun a _ b _ h => by nlinarith only [h])]
      refine Finset.sum_congr rfl fun n hn => ?_
      dsimp only [q_c]; rw [Nat.sqrt_eq' n, ite_eq_left rfl, hsq_cpow n t (Finset.mem_Icc.mp hn).1]
    rw [hsum_img]
    refine Finset.sum_subset (fun m hm => by obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm; exact hsq_mem n hn) ?_
    intro m hm hnot
    dsimp only [q_c]; split_ifs with hsq
    · exact absurd ((Finset.mem_image (f := fun n => n ^ 2)).mpr ⟨Nat.sqrt m, hsqrt_le hm hsq, hsq⟩) hnot
    · simp
  · dsimp only [q_c] at hne; split_ifs at hne with hsq
    · rw [← hsq, Nat.primeFactors_pow _ (by omega : 2 ≠ 0)]
      exact hsupp_lin _ (hsqrt_le hm hsq) hne
    · exact absurd rfl hne
  · dsimp only [q_c] at hne; split_ifs at hne with hsq
    · have hmem := hsqrt_le hm hsq
      have hn0 : Nat.sqrt m ≠ 0 := by have := (Finset.mem_Icc.mp hmem).1; omega
      rw [← hsq, sq, Nat.perm_primeFactorsList_mul hn0 hn0 |>.length_eq, List.length_append, hhom_lin _ hmem hne]
      ring
    · exact absurd rfl hne
  · have hsum_eq : ∑ m ∈ Finset.Icc 1 X_Q, ‖q_c m‖ ^ 2 = ∑ n ∈ Finset.Icc 1 (X_P ^ q), ‖q_lin n‖ ^ 2 := by
      have himg : ∑ n ∈ Finset.Icc 1 (X_P ^ q), ‖q_lin n‖ ^ 2 =
          ∑ m ∈ (Finset.Icc 1 (X_P ^ q)).image (fun n => n ^ 2), ‖q_c m‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => by nlinarith only [h])]
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [q_c]; rw [Nat.sqrt_eq' n, ite_eq_left rfl]
      rw [himg]; symm
      refine Finset.sum_subset (fun m hm => by obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm; exact hsq_mem n hn) ?_
      intro m hm hnot
      dsimp only [q_c]; split_ifs with hsq
      · exact absurd ((Finset.mem_image (f := fun n => n ^ 2)).mpr ⟨Nat.sqrt m, hsqrt_le hm hsq, hsq⟩) hnot
      · simp
    rw [hsum_eq]; exact hdiag_lin

/-! ## 4. Shared Continuity, Measurability & Shift-Scalar Helpers -/

lemma continuous_finset_sum_ab {α β γ : Type*} [TopologicalSpace α] [AddCommMonoid γ]
    [TopologicalSpace γ] [ContinuousAdd γ] (s : Finset β) (f : β → α → γ)
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a => ∑ b ∈ s, f b a) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma continuous_finset_prod_ab {α β γ : Type*} [TopologicalSpace α] [CommMonoid γ]
    [TopologicalSpace γ] [ContinuousMul γ] (s : Finset β) (f : β → α → γ)
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a => ∏ b ∈ s, f b a) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    simp_rw [Finset.prod_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).mul (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma continuous_dirichletPoly_sum (X_Q : ℕ) (q : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ n ∈ Finset.Icc 1 X_Q, q n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
  refine continuous_finset_sum_ab _ _ fun n hn => continuous_const.mul ?_
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  have heq : (fun t : ℝ => (n : ℂ) ^ (-(t : ℂ) * Complex.I)) = fun t : ℝ => Complex.exp ((-(t : ℂ) * Complex.I) * Complex.log (n : ℂ)) := by
    ext t; rw [Complex.cpow_def_of_ne_zero hn_ne, mul_comm]
  rw [heq]; exact Complex.continuous_exp.comp (((Complex.continuous_ofReal.neg).mul continuous_const).mul continuous_const)

lemma continuous_S_ell_j (ℓ j : ℕ) (T δ : ℝ) : Continuous (S_ell_j ℓ j T δ) := by
  unfold S_ell_j S_ell_x S_sub P_sub Q_sq_sub
  refine Complex.continuous_re.comp (Continuous.add ?_ ?_)
  · refine continuous_finset_sum_ab _ _ fun p hp => continuous_const.mul ?_
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (primeSet_prime _ p hp).ne_zero
    have heq : (fun t : ℝ => (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ => Complex.exp ((-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) * Complex.log (p : ℂ)) := by
      ext t; rw [Complex.cpow_def_of_ne_zero hp_ne, mul_comm]
    rw [heq]
    exact Complex.continuous_exp.comp
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg).mul continuous_const)
  · refine continuous_finset_sum_ab _ _ fun p hp => continuous_const.mul ?_
    have hp_ne : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 (primeSet_prime _ p hp).ne_zero)
    have heq : (fun t : ℝ => ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ => Complex.exp ((-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) * Complex.log ((p ^ 2 : ℕ) : ℂ)) := by
      ext t; rw [Complex.cpow_def_of_ne_zero hp_ne, mul_comm]
    rw [heq]
    exact Complex.continuous_exp.comp
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg).mul continuous_const)

lemma measurableSet_G_ell_j (V T δ : ℝ) (ℓ j : ℕ) (u : ℝ) :
    MeasurableSet (G_ell_j V T δ ℓ j u) := by
  unfold G_ell_j
  have h1 : MeasurableSet {t | ∀ i ∈ Finset.Icc 1 (ℓ - 1),
      S_ell_j i j T δ t ∈ Set.Icc (L_ell V i T) (U_ell V i T)} := by
    have heq : {t | ∀ i ∈ Finset.Icc 1 (ℓ - 1),
        S_ell_j i j T δ t ∈ Set.Icc (L_ell V i T) (U_ell V i T)} =
        ⋂ i ∈ Finset.Icc 1 (ℓ - 1), (S_ell_j i j T δ) ⁻¹' Set.Icc (L_ell V i T) (U_ell V i T) := by
      ext t; simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun i _ =>
      (continuous_S_ell_j i j T δ).measurable measurableSet_Icc
  exact h1.inter ((continuous_S_ell_j ℓ j T δ).measurable measurableSet_Icc)

/-- Universal scalar bound on the `k ≥ 2` and small-prime `p ≤ P₀` shift prefactor in `ratShift`. -/
lemma prop32_shift_scalars_le {T : ℝ} {X₁ X₂ : ℕ}
    (hT : 1 < T) (hL2 : (10 ^ 26 : ℝ) ≤ L_2 T) (hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hX₁_pos : 1 ≤ X₁) (hX₂_pos : 1 ≤ X₂) (hX₁X₂ : (X₁ : ℝ) * (X₂ : ℝ) ≤ T / (L_T T) ^ 5) :
    let P₀ : ℕ := ⌊(L_T T) ^ ((3 : ℝ) / 2)⌋₊
    (8 / L_T T) * (1280 * Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ)) +
      2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ))) ≤ 40000 := by
  intro P₀
  have hT_pos : 0 < T := by linarith only [hT]
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hL2_pos : 0 < L_2 T := by linarith only [hL2]
  have hLT_ge10 : 10 ≤ L_T T := by
    have h1 : (10 : ℝ) ≤ (L_2 T) ^ 31 :=
      (by linarith only [hL2] : (10 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2]) (by omega))
    linarith only [h1, hL2_31]
  have hmax_le_T : ((max X₁ X₂ : ℕ) : ℝ) ≤ T := by
    have h1 : (max X₁ X₂ : ℕ) ≤ X₁ * X₂ := max_le (Nat.le_mul_of_pos_right X₁ (by omega))
      (Nat.le_mul_of_pos_left X₂ (by omega))
    have h2 : ((max X₁ X₂ : ℕ) : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast h1
    have h3 : T / (L_T T) ^ 5 ≤ T := div_le_self hT_pos.le (one_le_pow₀ (by linarith only [hLT_ge10]))
    exact h2.trans (hX₁X₂.trans h3)
  have hterm1 : (8 / L_T T) * (1280 * Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ))) ≤ 30000 := by
    have hlog : Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ)) ≤ 2 * L_T T := by
      have hpos : (0 : ℝ) < ((max X₁ X₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max X₁ X₂)
      have hle : 2 * ((max X₁ X₂ : ℕ) : ℝ) ≤ 2 * T := by linarith only [hmax_le_T]
      calc Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ)) ≤ Real.log (2 * T) := Real.log_le_log (by positivity) hle
        _ = Real.log 2 + L_T T := Real.log_mul (by norm_num) hT_pos.ne'
        _ ≤ 2 * L_T T := by linarith [Real.log_two_lt_d9, hLT_ge10]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 1280))
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hLT_pos.le)
    have heq : (8 / L_T T) * (1280 * (2 * L_T T)) = 20480 := by field_simp [hLT_pos.ne']; ring
    linarith only [hmul, heq]
  have hterm2 : (8 / L_T T) * (2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ))) ≤ 10000 := by
    have hP₀_le : (P₀ : ℝ) ≤ (L_T T) ^ ((3 : ℝ) / 2) := Nat.floor_le (Real.rpow_nonneg hLT_pos.le _)
    have hsqrt : Real.sqrt (P₀ : ℝ) ≤ (L_T T) ^ ((3 : ℝ) / 4) := by
      calc Real.sqrt (P₀ : ℝ) ≤ Real.sqrt ((L_T T) ^ ((3 : ℝ) / 2)) := Real.sqrt_le_sqrt hP₀_le
        _ = (L_T T) ^ ((3 : ℝ) / 4) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLT_pos.le]; congr 1; norm_num
    have hmax2 : max 2 (P₀ : ℝ) ≤ (L_T T) ^ 2 := by
      refine max_le ?_ (hP₀_le.trans ?_)
      · nlinarith only [hLT_ge10]
      · rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hLT_ge10]) (by norm_num)
    have hlogP : Real.log (max 2 (P₀ : ℝ)) ≤ 2 * L_2 T := by
      calc Real.log (max 2 (P₀ : ℝ)) ≤ Real.log ((L_T T) ^ 2) :=
            Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hmax2
        _ = 2 * L_2 T := by rw [Real.log_pow]; push_cast; rfl
    have hL2_le : L_2 T ≤ (L_T T) ^ ((1 : ℝ) / 4) := by
      have h4 : (L_2 T) ^ 4 ≤ L_T T := (pow_le_pow_right₀ (by linarith only [hL2]) (by omega : 4 ≤ 31)).trans hL2_31
      have h4' : (L_2 T) ^ 4 ≤ ((L_T T) ^ ((1 : ℝ) / 4)) ^ 4 := by
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hLT_pos.le]
        norm_num; exact h4
      by_contra hlt; push Not at hlt
      linarith only [h4', pow_lt_pow_left₀ hlt (Real.rpow_nonneg hLT_pos.le _) (by omega : 4 ≠ 0)]
    have hprod : Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ)) ≤ 2 * L_T T := by
      calc Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ))
          ≤ (L_T T) ^ ((3 : ℝ) / 4) * (2 * (L_T T) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul hsqrt (hlogP.trans (by linarith only [hL2_le]))
              (Real.log_nonneg (le_trans (by norm_num) (le_max_left _ _))) (Real.rpow_nonneg hLT_pos.le _)
        _ = 2 * ((L_T T) ^ ((3 : ℝ) / 4) * (L_T T) ^ ((1 : ℝ) / 4)) := by ring
        _ = 2 * L_T T := by rw [← Real.rpow_add hLT_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2))
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hLT_pos.le)
    have heq : (8 / L_T T) * (2 * (2 * L_T T)) = 32 := by field_simp [hLT_pos.ne']; ring
    linarith only [hmul, heq]
  linarith only [hterm1, hterm2, mul_add (8 / L_T T) (1280 * Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ)))
    (2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ)))]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `exists_T0_multiscale` at `c = 1, B = 60, C0 = 100, C_LG = 10, T_min = 10`. -/
example :
    ∃ θ₀ T₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      max (10 : ℝ) (Real.exp (Real.exp (Real.exp (Real.exp 3)))) ≤ T₀ := by
  obtain ⟨θ₀, T₀, hθ₀, hθ₁, hT₀, _⟩ :=
    exists_T0_multiscale (c := 1) (B := 60) (C0 := 100) (C_LG := 10) (T_min := 10)
      one_pos (by norm_num) (by norm_num) (by norm_num) le_rfl
  exact ⟨θ₀, T₀, hθ₀, hθ₁, hT₀⟩

end MicroWindow.SeamAB
