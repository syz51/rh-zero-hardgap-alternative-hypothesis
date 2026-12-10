/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHProp51Len
import Mathlib.Tactic

/-!
# companion Pillar B — Uniform `blkBumpEps` & `blkDerivEps` Decay Bounds (`BFHProp51Eps`)

100% pure-Mathlib (`Bucket B = 0`) bounds on `blkBumpEps` and `blkDerivEps` for `1 ≤ ℓ ≤ j ≤ K`:
1. `bfhVarConst`, `bfhSigmaSq`, `bfhGridBox`.
2. `bfh_eps_bounds`: uniform exponential decay `|I_0| ε_0 ≤ exp(-10000 L_2 T)` on block `0` and
   `|I_i| exp(|lam| U_max i) ε_i ≤ exp(-c_{i+1}^2)` on every block `i ≥ 1` for both `blkBumpEps`
   and `blkDerivEps` (feeding `bfh_multiblockEnv_unified_le` in `BFHProp51Env`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT
open MicroWindow.Localization
open MicroWindow.SeamC
open HardGapBarrier1.HadamardBFH

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 1. Variance Envelope & Grid Box Definitions -/

/-- Variance additive constant `C_var(c)` from `bfh_total_variance_upper`. -/
def bfhVarConst (c : ℝ) : ℝ :=
  250 + 40 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + (40 + 4 * |Real.log (1 / c)|) ^ 2

/-- Upper total variance `σ^2 = (1/2) L_δ + C_var(c) (1 + z_ℓ^2)`. -/
def bfhSigmaSq (c T δ : ℝ) (ℓ : ℕ) : ℝ :=
  (1 / 2 : ℝ) * L_delta δ + bfhVarConst c * (1 + (z_bfh ℓ T) ^ 2)

/-- Per-block integer grid box covering `|y| ≤ bfhUbd T B_bd ℓ i`. -/
def bfhGridBox (T B_bd : ℝ) (ℓ : ℕ) (i : Fin ℓ) : Finset ℤ :=
  blkGridBox (bfhDelta T ℓ i) (bfhUbd T B_bd ℓ i)

lemma bfhVarConst_pos (c : ℝ) : 0 < bfhVarConst c := by
  unfold bfhVarConst; positivity

/-! ## 2. Elementary Exponential-vs-Polynomial & Geometric Helpers -/

lemma rpow_one_sub_100_101_1_90_ge :
    1 / 12000 ≤ 1 - (100 / 101 : ℝ) ^ (1 / 90 : ℝ) := by
  have hlog : Real.log (100 / 101 : ℝ) ≤ -(1 / 101 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 101); linarith only [this]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 100 / 101)]
  have hexp : Real.exp (Real.log (100 / 101 : ℝ) * (1 / 90)) ≤ Real.exp (-(1 / 9090 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [hlog])
  have heinv : Real.exp (-(1 / 9090 : ℝ)) ≤ 1 - 1 / 12000 := by
    rw [Real.exp_neg, ← one_div]
    have hlb : 1 + (1 / 9090 : ℝ) ≤ Real.exp (1 / 9090 : ℝ) := by linarith [Real.add_one_le_exp (1 / 9090 : ℝ)]
    exact (one_div_le_one_div_of_le (by norm_num) hlb).trans (by norm_num)
  linarith only [hexp, heinv]

lemma prod_factor_le_exp {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (1 + a) * Real.exp b + d ≤ Real.exp (a + b + d) := by
  have h1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have h2 : (1 + a) * Real.exp b ≤ Real.exp (a + b) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos b).le
  have h3 : 1 ≤ Real.exp (a + b) := Real.one_le_exp (by linarith only [ha, hb])
  have h4 : d ≤ Real.exp (a + b) * d := le_mul_of_one_le_left hd h3
  have h5 : Real.exp (a + b) + d ≤ Real.exp (a + b) * (1 + d) := by linarith only [h4]
  have h6 : 1 + d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  have h7 : Real.exp (a + b) * (1 + d) ≤ Real.exp (a + b) * Real.exp d :=
    mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
  rw [← Real.exp_add] at h7; linarith only [h2, h5, h7]

/-! ## 3. Uniform `blkBumpEps` & `blkDerivEps` Decay Bounds -/

private lemma bfh_eps_of_Eder (S : Finset ℕ) (v w : ℕ → ℂ) (Δ X a U_max : ℝ)
    (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) (ha : 0 ≤ a)
    (hEder : 4 * Real.pi * Δ ^ 8 + (4 * Real.pi * Δ ^ 8 + a) * U_max - a * (X - 1) +
      (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) ≤ -Δ ^ 2) :
    blkBumpEps S v w Δ X a U_max ≤ (1 + 8 * Δ ^ 32) * Real.exp (-Δ ^ 2) ∧
    blkDerivEps S v w Δ X a U_max ≤ (400 * X * Δ ^ 12 + 32 * Real.pi * Δ ^ 40) * Real.exp (-Δ ^ 2) := by
  have hEbump : (4 * Real.pi * Δ ^ 8 + a) * U_max - a * (2 * X) +
      (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) ≤ -Δ ^ 2 := by
    have h1 : 0 ≤ 4 * Real.pi * Δ ^ 8 := by positivity
    have h2 : a * (X - 1) ≤ a * (2 * X) := mul_le_mul_of_nonneg_left (by linarith only [hX]) ha
    linarith only [hEder, h1, h2]
  have hdeg_le : ((bfhBumpPoly Δ X).natDegree : ℝ) ≤ 200 * X * Δ ^ 8 := by
    have h1 : ((bfhBumpPoly Δ X).natDegree : ℝ) ≤ (bfhDeg Δ X : ℝ) := by
      exact_mod_cast bfhBumpPoly_natDegree_le_bfhDeg Δ X
    have h2 : (bfhDeg Δ X : ℝ) ≤ 200 * X * Δ ^ 8 := Nat.floor_le (by positivity)
    linarith only [h1, h2]
  constructor
  · unfold blkBumpEps
    have h1 := Real.exp_le_exp.mpr hEbump
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * Δ ^ 32)
    linarith only [h2]
  · unfold blkDerivEps
    have hcomb : Real.exp (4 * Real.pi * Δ ^ 8) *
        Real.exp ((4 * Real.pi * Δ ^ 8 + a) * U_max - a * (X - 1) +
          (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2)) ≤ Real.exp (-Δ ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hEder])
    have h1 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 32 * Real.pi * Δ ^ 40)
    have h2 : 2 * ((bfhBumpPoly Δ X).natDegree : ℝ) * Δ ^ 4 ≤ 400 * X * Δ ^ 12 := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_le (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity : 0 ≤ Δ ^ 4)
      linarith only [hmul, show 2 * (200 * X * Δ ^ 8) * Δ ^ 4 = 400 * X * Δ ^ 12 by ring]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-Δ ^ 2)).le
    linarith only [h1, h3]

private lemma bfh_eps_blk0 {c B_bd θ T δ : ℝ} {ℓ j : ℕ}
    (hc : 0 < c) (hB60 : 60 ≤ B_bd) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hM_ge : 10 ^ 6 * (B_bd + bfhMaxS1Ac c + ((16 + 2 * |Real.log (1 / c)|) ^ 2 + 10) + 100) ^ 2 ≤ L_2 T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (hδ_ub : δ ≤ 1 / 2)
    (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T) :
    ((bfhGridBox T B_bd ℓ ⟨0, by omega⟩).card : ℝ) *
        blkBumpEps (bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩) (bfhV T δ j) (bfhW T δ j)
          (bfhDelta T ℓ ⟨0, by omega⟩) (bfhX c T B_bd ℓ ⟨0, by omega⟩)
          (bfhA T ℓ ⟨0, by omega⟩) (bfhUmax T B_bd ℓ ⟨0, by omega⟩) ≤ Real.exp (-10000 * L_2 T) ∧
    ((bfhGridBox T B_bd ℓ ⟨0, by omega⟩).card : ℝ) *
        blkDerivEps (bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩) (bfhV T δ j) (bfhW T δ j)
          (bfhDelta T ℓ ⟨0, by omega⟩) (bfhX c T B_bd ℓ ⟨0, by omega⟩)
          (bfhA T ℓ ⟨0, by omega⟩) (bfhUmax T B_bd ℓ ⟨0, by omega⟩) ≤ Real.exp (-10000 * L_2 T) := by
  set Ac : ℝ := (16 + 2 * |Real.log (1 / c)|) ^ 2 + 10
  have hAc10 : 10 ≤ Ac := by dsimp only [Ac]; linarith [sq_nonneg (16 + 2 * |Real.log (1 / c)|)]
  have hS1Ac_pos : 0 ≤ bfhMaxS1Ac c := by unfold bfhMaxS1Ac; positivity
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  have hΔ0_eq : bfhDelta T ℓ i₀ = 200 * Real.sqrt (L_2 T) := by unfold bfhDelta; simp [i₀]
  have hΔ0_sq : (bfhDelta T ℓ i₀) ^ 2 = 40000 * L_2 T := by
    rw [hΔ0_eq, mul_pow, Real.sq_sqrt hL2_pos.le]; norm_num
  have hΔ0_ge10 : 10 ≤ bfhDelta T ℓ i₀ := by
    rw [hΔ0_eq]; have : 1 ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt zero_le_one hL2_pos.le]; linarith only [hL2_huge]
    linarith only [this]
  have hX0_eq : bfhX c T B_bd ℓ i₀ = 1000 * (bfhDelta T ℓ i₀) ^ 8 * (B_bd + bfhMaxS1Ac c + 100) * L_2 T := by
    unfold bfhX; simp [i₀]
  have hX0_ge1 : 1 ≤ bfhX c T B_bd ℓ i₀ := by
    rw [hX0_eq]; have h1 : (1 : ℝ) ≤ (bfhDelta T ℓ i₀) ^ 8 := one_le_pow₀ (by linarith only [hΔ0_ge10])
    have h2 : (1 : ℝ) ≤ B_bd + bfhMaxS1Ac c + 100 := by linarith only [hB60, hS1Ac_pos]
    have h3 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
    calc (1 : ℝ) ≤ 1000 * 1 * 1 * 1 := by norm_num
      _ ≤ 1000 * (bfhDelta T ℓ i₀) ^ 8 * (B_bd + bfhMaxS1Ac c + 100) * L_2 T := by gcongr
  have hV0 := (bfh_block_sq_sum_le (B_bd := B_bd) hc hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK i₀).1 rfl
  have hU0_eq : bfhUmax T B_bd ℓ i₀ = 2 * ((B_bd + 40) * L_2 T) + 6 := by unfold bfhUmax bfhUbd; simp [i₀]
  have hEder0 : 4 * Real.pi * (bfhDelta T ℓ i₀) ^ 8 +
      (4 * Real.pi * (bfhDelta T ℓ i₀) ^ 8 + bfhA T ℓ i₀) * bfhUmax T B_bd ℓ i₀ -
      bfhA T ℓ i₀ * (bfhX c T B_bd ℓ i₀ - 1) +
      (4 * Real.pi * (bfhDelta T ℓ i₀) ^ 8 + bfhA T ℓ i₀) ^ 2 / 2 *
        (∑ p ∈ bfhBlockS c B_bd T j ℓ i₀, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2) ≤
      -(bfhDelta T ℓ i₀) ^ 2 := by
    have ha_eq : bfhA T ℓ i₀ = 4 * Real.pi * (bfhDelta T ℓ i₀) ^ 8 := rfl
    have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    have hpi3 : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hΔ8_ge : (1 : ℝ) ≤ (bfhDelta T ℓ i₀) ^ 8 := one_le_pow₀ (by linarith only [hΔ0_ge10])
    have hfac : 4 * Real.pi * (bfhDelta T ℓ i₀) ^ 8 +
        (4 * Real.pi * (bfhDelta T ℓ i₀) ^ 8 + bfhA T ℓ i₀) * bfhUmax T B_bd ℓ i₀ -
        bfhA T ℓ i₀ * (bfhX c T B_bd ℓ i₀ - 1) +
        (4 * Real.pi * (bfhDelta T ℓ i₀) ^ 8 + bfhA T ℓ i₀) ^ 2 / 2 *
          (∑ p ∈ bfhBlockS c B_bd T j ℓ i₀, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2) =
        bfhA T ℓ i₀ * (2 + 2 * bfhUmax T B_bd ℓ i₀ +
          8 * Real.pi * (bfhDelta T ℓ i₀) ^ 8 *
            (∑ p ∈ bfhBlockS c B_bd T j ℓ i₀, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2) -
          bfhX c T B_bd ℓ i₀) := by rw [ha_eq]; ring
    rw [hfac]
    have hU2 : 2 + 2 * bfhUmax T B_bd ℓ i₀ ≤ 10 * (B_bd + 100) * L_2 T := by
      rw [hU0_eq]; nlinarith only [hB60, hL2_huge]
    have hV_term : 8 * Real.pi * (bfhDelta T ℓ i₀) ^ 8 *
        (∑ p ∈ bfhBlockS c B_bd T j ℓ i₀, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2) ≤
        128 * (bfhDelta T ℓ i₀) ^ 8 * bfhMaxS1Ac c * L_2 T := by
      have h1 := mul_le_mul_of_nonneg_left hV0 (by positivity : 0 ≤ 8 * Real.pi * (bfhDelta T ℓ i₀) ^ 8)
      have h2 : 8 * Real.pi ≤ 32 := by linarith only [hpi4]
      have h3 : 0 ≤ (bfhDelta T ℓ i₀) ^ 8 * (4 * bfhMaxS1Ac c * L_2 T) := by positivity
      nlinarith only [h1, h2, h3]
    have hbr : 2 + 2 * bfhUmax T B_bd ℓ i₀ +
        8 * Real.pi * (bfhDelta T ℓ i₀) ^ 8 *
          (∑ p ∈ bfhBlockS c B_bd T j ℓ i₀, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2) -
        bfhX c T B_bd ℓ i₀ ≤ -(500 : ℝ) * (bfhDelta T ℓ i₀) ^ 8 * L_2 T := by
      rw [hX0_eq]
      have h1 : 10 * (B_bd + 100) * L_2 T ≤ 10 * (bfhDelta T ℓ i₀) ^ 8 * (B_bd + 100) * L_2 T := by
        have : 0 ≤ 10 * (B_bd + 100) * L_2 T := by positivity
        have hmul := le_mul_of_one_le_left this hΔ8_ge; linarith only [hmul]
      have hL8 : 0 ≤ (bfhDelta T ℓ i₀) ^ 8 * L_2 T := by positivity
      nlinarith only [hU2, h1, hV_term, hB60, hS1Ac_pos, hL8]
    have ha_ge : 12 ≤ bfhA T ℓ i₀ := by rw [ha_eq]; nlinarith only [hpi3, hΔ8_ge]
    have hmul := mul_le_mul_of_nonneg_left hbr (by linarith only [ha_ge] : 0 ≤ bfhA T ℓ i₀)
    have hΔ2_le : (bfhDelta T ℓ i₀) ^ 2 ≤ 12 * (500 * (bfhDelta T ℓ i₀) ^ 8 * L_2 T) := by
      have hΔ8_10 : (10 : ℝ) ≤ (bfhDelta T ℓ i₀) ^ 8 :=
        (by norm_num : (10 : ℝ) ≤ 10 ^ 8).trans (pow_le_pow_left₀ (by norm_num) hΔ0_ge10 8)
      rw [hΔ0_sq]; nlinarith only [hΔ8_10, hL2_pos]
    have h500_nn : 0 ≤ 500 * (bfhDelta T ℓ i₀) ^ 8 * L_2 T := by positivity
    nlinarith only [hmul, ha_ge, hΔ2_le, h500_nn]
  obtain ⟨hb0, hd0⟩ := bfh_eps_of_Eder _ _ _ _ _ _ _ hΔ0_ge10 hX0_ge1 (by unfold bfhA; positivity) hEder0
  have hcard0 : ((bfhGridBox T B_bd ℓ i₀).card : ℝ) ≤ (L_2 T) ^ 3 := by
    have h1 := blkGridBox_card_le (U_bd := bfhUbd T B_bd ℓ i₀) hΔ0_ge10 (by unfold bfhUbd; simp [i₀]; positivity)
    have hU_eq : bfhUbd T B_bd ℓ i₀ = (B_bd + 40) * L_2 T := by unfold bfhUbd; simp [i₀]
    unfold bfhGridBox; rw [hU_eq, hΔ0_eq] at h1 ⊢
    have hsq_le : Real.sqrt (L_2 T) ≤ L_2 T := by rw [Real.sqrt_le_left hL2_pos.le]; nlinarith only [hL2_huge]
    have hB40 : 400 * (B_bd + 42) + 5 ≤ L_2 T := by
      have h1' : (B_bd + bfhMaxS1Ac c + Ac + 100) ≤ (B_bd + bfhMaxS1Ac c + Ac + 100) ^ 2 := by
        nlinarith only [hB60, hS1Ac_pos, hAc10]
      nlinarith only [hM_ge, h1', hB60, hS1Ac_pos, hAc10]
    have hmul := mul_le_mul (show 2 * ((B_bd + 40) * L_2 T + 2) ≤ 2 * (B_bd + 42) * L_2 T by nlinarith only [hL2_huge])
      (show 200 * Real.sqrt (L_2 T) ≤ 200 * L_2 T by linarith only [hsq_le]) (by positivity) (by positivity)
    have hL2_2 : (1 : ℝ) ≤ (L_2 T) ^ 2 := by nlinarith only [hL2_huge]
    have hmul2 := mul_le_mul_of_nonneg_right hB40 (sq_nonneg (L_2 T))
    have heq1 : (400 * (B_bd + 42) + 5) * (L_2 T) ^ 2 = 2 * (B_bd + 42) * L_2 T * (200 * L_2 T) + 5 * (L_2 T) ^ 2 := by ring
    have heq2 : L_2 T * (L_2 T) ^ 2 = (L_2 T) ^ 3 := by ring
    linarith only [h1, hmul, hmul2, hL2_2, heq1, heq2]
  have hpre_le : ((bfhGridBox T B_bd ℓ i₀).card : ℝ) *
      (400 * bfhX c T B_bd ℓ i₀ * (bfhDelta T ℓ i₀) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i₀) ^ 40) ≤
      Real.exp (30000 * L_2 T) := by
    have hΔ0_le : bfhDelta T ℓ i₀ ≤ L_2 T := by
      rw [hΔ0_eq]; have : (200 : ℝ) ^ 2 ≤ L_2 T := by linarith only [hL2_huge]
      have h1 : 200 * Real.sqrt (L_2 T) ≤ Real.sqrt (L_2 T) * Real.sqrt (L_2 T) :=
        mul_le_mul_of_nonneg_right (by rw [Real.le_sqrt (by norm_num) hL2_pos.le]; exact this) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hL2_pos.le] at h1
    have hX0_le : bfhX c T B_bd ℓ i₀ ≤ (L_2 T) ^ 11 := by
      rw [hX0_eq]
      have h1 : 1000 * (B_bd + bfhMaxS1Ac c + 100) ≤ (L_2 T) ^ 2 := by
        have : B_bd + bfhMaxS1Ac c + 100 ≤ (B_bd + bfhMaxS1Ac c + Ac + 100) ^ 2 := by nlinarith only [hB60, hS1Ac_pos, hAc10]
        have : L_2 T ≤ (L_2 T) ^ 2 := by nlinarith only [hL2_huge]
        nlinarith only [hM_ge, this, hB60, hS1Ac_pos, hAc10]
      have hΔ8 : (bfhDelta T ℓ i₀) ^ 8 ≤ (L_2 T) ^ 8 := pow_le_pow_left₀ (by linarith only [hΔ0_ge10]) hΔ0_le 8
      calc 1000 * (bfhDelta T ℓ i₀) ^ 8 * (B_bd + bfhMaxS1Ac c + 100) * L_2 T
          = (1000 * (B_bd + bfhMaxS1Ac c + 100)) * (bfhDelta T ℓ i₀) ^ 8 * L_2 T := by ring
        _ ≤ (L_2 T) ^ 2 * (L_2 T) ^ 8 * L_2 T := by gcongr
        _ = (L_2 T) ^ 11 := by ring
    have hΔ40 : (bfhDelta T ℓ i₀) ^ 40 ≤ (L_2 T) ^ 40 := pow_le_pow_left₀ (by linarith only [hΔ0_ge10]) hΔ0_le 40
    have hΔ12 : (bfhDelta T ℓ i₀) ^ 12 ≤ (L_2 T) ^ 12 := pow_le_pow_left₀ (by linarith only [hΔ0_ge10]) hΔ0_le 12
    have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    have hpow_le : (L_2 T) ^ 23 ≤ (L_2 T) ^ 40 := pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num)
    have hsum_le : 400 * bfhX c T B_bd ℓ i₀ * (bfhDelta T ℓ i₀) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i₀) ^ 40 ≤
        600 * (L_2 T) ^ 40 := by
      have h1 : bfhX c T B_bd ℓ i₀ * (bfhDelta T ℓ i₀) ^ 12 ≤ (L_2 T) ^ 11 * (L_2 T) ^ 12 :=
        mul_le_mul hX0_le hΔ12 (by positivity) (by positivity)
      rw [show (L_2 T) ^ 11 * (L_2 T) ^ 12 = (L_2 T) ^ 23 by ring] at h1
      have h2 : 32 * Real.pi * (bfhDelta T ℓ i₀) ^ 40 ≤ 128 * (L_2 T) ^ 40 := by
        have : 0 ≤ (bfhDelta T ℓ i₀) ^ 40 := by positivity
        nlinarith only [hpi4, hΔ40, this]
      have hassoc : 400 * bfhX c T B_bd ℓ i₀ * (bfhDelta T ℓ i₀) ^ 12 = 400 * (bfhX c T B_bd ℓ i₀ * (bfhDelta T ℓ i₀) ^ 12) := by ring
      have hL40_nn : 0 ≤ (L_2 T) ^ 40 := by positivity
      linarith only [h1, hpow_le, h2, hassoc, hL40_nn]
    have hprod_le : ((bfhGridBox T B_bd ℓ i₀).card : ℝ) *
        (400 * bfhX c T B_bd ℓ i₀ * (bfhDelta T ℓ i₀) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i₀) ^ 40) ≤
        600 * (L_2 T) ^ 43 := by
      have := mul_le_mul hcard0 hsum_le (by positivity) (by positivity)
      linarith only [this, show (L_2 T) ^ 3 * (600 * (L_2 T) ^ 40) = 600 * (L_2 T) ^ 43 by ring]
    have hexp_ge : 600 * (L_2 T) ^ 43 ≤ Real.exp (30000 * L_2 T) := by
      have h1 : (L_2 T) ≤ Real.exp (L_2 T) := by linarith [Real.add_one_le_exp (L_2 T)]
      have h43 : (L_2 T) ^ 43 ≤ (Real.exp (L_2 T)) ^ 43 := pow_le_pow_left₀ hL2_pos.le h1 43
      rw [← Real.exp_nat_mul] at h43
      have h600 : (600 : ℝ) ≤ Real.exp (10 * L_2 T) := by linarith [Real.add_one_le_exp (10 * L_2 T), hL2_huge]
      calc 600 * (L_2 T) ^ 43 ≤ Real.exp (10 * L_2 T) * Real.exp (43 * L_2 T) :=
            mul_le_mul h600 h43 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (53 * L_2 T) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (30000 * L_2 T) := Real.exp_le_exp.mpr (by linarith only [hL2_pos])
    exact hprod_le.trans hexp_ge
  have hbump_le_pre : 1 + 8 * (bfhDelta T ℓ i₀) ^ 32 ≤
      400 * bfhX c T B_bd ℓ i₀ * (bfhDelta T ℓ i₀) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i₀) ^ 40 := by
    have hΔ32 : (bfhDelta T ℓ i₀) ^ 32 ≤ (bfhDelta T ℓ i₀) ^ 40 :=
      pow_le_pow_right₀ (by linarith only [hΔ0_ge10]) (by norm_num)
    have h1 : (1 : ℝ) ≤ (bfhDelta T ℓ i₀) ^ 40 := one_le_pow₀ (by linarith only [hΔ0_ge10])
    have hpi3 : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hX_nn : 0 ≤ 400 * bfhX c T B_bd ℓ i₀ * (bfhDelta T ℓ i₀) ^ 12 := by positivity
    nlinarith only [hΔ32, h1, hpi3, hX_nn]
  have hcomb : Real.exp (30000 * L_2 T) * Real.exp (-(bfhDelta T ℓ i₀) ^ 2) = Real.exp (-10000 * L_2 T) := by
    rw [hΔ0_sq, ← Real.exp_add]; ring_nf
  have hcard0_nn : (0 : ℝ) ≤ ((bfhGridBox T B_bd ℓ i₀).card : ℝ) := Nat.cast_nonneg _
  constructor
  · calc _ ≤ ((bfhGridBox T B_bd ℓ i₀).card : ℝ) * ((1 + 8 * (bfhDelta T ℓ i₀) ^ 32) * Real.exp (-(bfhDelta T ℓ i₀) ^ 2)) :=
          mul_le_mul_of_nonneg_left hb0 hcard0_nn
      _ ≤ (((bfhGridBox T B_bd ℓ i₀).card : ℝ) *
            (400 * bfhX c T B_bd ℓ i₀ * (bfhDelta T ℓ i₀) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i₀) ^ 40)) *
            Real.exp (-(bfhDelta T ℓ i₀) ^ 2) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbump_le_pre hcard0_nn) (Real.exp_pos _).le
      _ ≤ Real.exp (30000 * L_2 T) * Real.exp (-(bfhDelta T ℓ i₀) ^ 2) :=
          mul_le_mul_of_nonneg_right hpre_le (Real.exp_pos _).le
      _ = Real.exp (-10000 * L_2 T) := hcomb
  · calc _ ≤ ((bfhGridBox T B_bd ℓ i₀).card : ℝ) *
          ((400 * bfhX c T B_bd ℓ i₀ * (bfhDelta T ℓ i₀) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i₀) ^ 40) *
            Real.exp (-(bfhDelta T ℓ i₀) ^ 2)) := mul_le_mul_of_nonneg_left hd0 hcard0_nn
      _ = (((bfhGridBox T B_bd ℓ i₀).card : ℝ) *
            (400 * bfhX c T B_bd ℓ i₀ * (bfhDelta T ℓ i₀) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i₀) ^ 40)) *
            Real.exp (-(bfhDelta T ℓ i₀) ^ 2) := by ring
      _ ≤ Real.exp (30000 * L_2 T) * Real.exp (-(bfhDelta T ℓ i₀) ^ 2) :=
          mul_le_mul_of_nonneg_right hpre_le (Real.exp_pos _).le
      _ = Real.exp (-10000 * L_2 T) := hcomb

private lemma bfh_eps_blki {c B_bd θ T δ lam : ℝ} {ℓ j : ℕ}
    (hc : 0 < c) (hB60 : 60 ≤ B_bd) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (hδ_ub : δ ≤ 1 / 2)
    (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    (hlam : |lam| ≤ 4 * (B_bd + 40))
    (i : Fin ℓ) (hi0 : i.1 ≠ 0)
    (hci_ge : 1000 * (B_bd + 40) + 1000 * ((16 + 2 * |Real.log (1 / c)|) ^ 2 + 10) ≤ c_bfh (i.1 + 1) T) :
    ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) *
      blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
        (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i) ≤
      Real.exp (-(c_bfh (i.1 + 1) T) ^ 2) ∧
    ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) *
      blkDerivEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
        (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i) ≤
      Real.exp (-(c_bfh (i.1 + 1) T) ^ 2) := by
  set Ac : ℝ := (16 + 2 * |Real.log (1 / c)|) ^ 2 + 10
  have hAc10 : 10 ≤ Ac := by dsimp only [Ac]; linarith [sq_nonneg (16 + 2 * |Real.log (1 / c)|)]
  set ci := c_bfh (i.1 + 1) T
  have hci_ge10k : 10000 ≤ ci := by linarith only [hci_ge, hB60, hAc10]
  have hci_ge100 : 100 ≤ ci := by linarith only [hci_ge10k]
  have hΔi_eq : bfhDelta T ℓ i = 2 * ci := by unfold bfhDelta; simp [hi0, ci]
  have hΔi_sq : (bfhDelta T ℓ i) ^ 2 = 4 * ci ^ 2 := by rw [hΔi_eq]; ring
  have hΔi_ge10 : 10 ≤ bfhDelta T ℓ i := by rw [hΔi_eq]; linarith only [hci_ge100]
  have hXi_eq : bfhX c T B_bd ℓ i = 10 ^ 9 * (bfhDelta T ℓ i) ^ 8 * Ac * ci ^ 2 := by unfold bfhX; simp [hi0, Ac, ci]
  have hXi_ge1 : 1 ≤ bfhX c T B_bd ℓ i := by
    rw [hXi_eq]; have h1 : (1 : ℝ) ≤ (bfhDelta T ℓ i) ^ 8 := one_le_pow₀ (by linarith only [hΔi_ge10])
    have h2 : (1 : ℝ) ≤ ci ^ 2 := by nlinarith only [hci_ge100]
    calc (1 : ℝ) ≤ 10 ^ 9 * 1 * 10 * 1 := by norm_num
      _ ≤ 10 ^ 9 * (bfhDelta T ℓ i) ^ 8 * Ac * ci ^ 2 := by gcongr
  have hVi := (bfh_block_sq_sum_le (B_bd := B_bd) hc hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK i).2 hi0
  have hUi_eq : bfhUmax T B_bd ℓ i = 20 * ci + 6 := by unfold bfhUmax bfhUbd; simp [hi0, ci]; ring
  have hEder_i : 4 * Real.pi * (bfhDelta T ℓ i) ^ 8 +
      (4 * Real.pi * (bfhDelta T ℓ i) ^ 8 + bfhA T ℓ i) * bfhUmax T B_bd ℓ i -
      bfhA T ℓ i * (bfhX c T B_bd ℓ i - 1) +
      (4 * Real.pi * (bfhDelta T ℓ i) ^ 8 + bfhA T ℓ i) ^ 2 / 2 *
        (∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2) ≤
      -(bfhDelta T ℓ i) ^ 2 := by
    have ha_eq : bfhA T ℓ i = 4 * Real.pi * (bfhDelta T ℓ i) ^ 8 := rfl
    have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    have hpi3 : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hΔ8_ge : (1 : ℝ) ≤ (bfhDelta T ℓ i) ^ 8 := one_le_pow₀ (by linarith only [hΔi_ge10])
    have hfac : 4 * Real.pi * (bfhDelta T ℓ i) ^ 8 +
        (4 * Real.pi * (bfhDelta T ℓ i) ^ 8 + bfhA T ℓ i) * bfhUmax T B_bd ℓ i -
        bfhA T ℓ i * (bfhX c T B_bd ℓ i - 1) +
        (4 * Real.pi * (bfhDelta T ℓ i) ^ 8 + bfhA T ℓ i) ^ 2 / 2 *
          (∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2) =
        bfhA T ℓ i * (2 + 2 * bfhUmax T B_bd ℓ i +
          8 * Real.pi * (bfhDelta T ℓ i) ^ 8 *
            (∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2) -
          bfhX c T B_bd ℓ i) := by rw [ha_eq]; ring
    rw [hfac]
    have hU2 : 2 + 2 * bfhUmax T B_bd ℓ i ≤ ci ^ 2 := by rw [hUi_eq]; nlinarith only [hci_ge100]
    have hV_term : 8 * Real.pi * (bfhDelta T ℓ i) ^ 8 *
        (∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2) ≤
        10 ^ 8 * (bfhDelta T ℓ i) ^ 8 * Ac * ci ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hVi (by positivity : 0 ≤ 8 * Real.pi * (bfhDelta T ℓ i) ^ 8)
      have h2 : 8 * Real.pi * (3 * 10 ^ 6) ≤ 10 ^ 8 := by linarith only [hpi4]
      have h3 : 0 ≤ (bfhDelta T ℓ i) ^ 8 * Ac * ci ^ 2 := by positivity
      have h4 : 8 * Real.pi * (bfhDelta T ℓ i) ^ 8 * (3 * 10 ^ 6 * Ac * ci ^ 2) =
          (8 * Real.pi * (3 * 10 ^ 6)) * ((bfhDelta T ℓ i) ^ 8 * Ac * ci ^ 2) := by ring
      have h5 := mul_le_mul_of_nonneg_right h2 h3
      linarith only [h1, h4, h5]
    have hbr : 2 + 2 * bfhUmax T B_bd ℓ i +
        8 * Real.pi * (bfhDelta T ℓ i) ^ 8 *
          (∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 2) -
        bfhX c T B_bd ℓ i ≤ -ci ^ 2 := by
      rw [hXi_eq]
      have h1 : 0 ≤ (bfhDelta T ℓ i) ^ 8 * Ac * ci ^ 2 := by positivity
      have h2 : ci ^ 2 ≤ (bfhDelta T ℓ i) ^ 8 * Ac * ci ^ 2 := by
        have h3 : 1 ≤ (bfhDelta T ℓ i) ^ 8 * Ac := by nlinarith only [hΔ8_ge, hAc10]
        exact le_mul_of_one_le_left (sq_nonneg _) h3
      nlinarith only [hU2, hV_term, h2, h1]
    have ha_ge : 12 ≤ bfhA T ℓ i := by rw [ha_eq]; nlinarith only [hpi3, hΔ8_ge]
    have hmul := mul_le_mul_of_nonneg_left hbr (by linarith only [ha_ge] : 0 ≤ bfhA T ℓ i)
    rw [hΔi_sq]; nlinarith only [hmul, ha_ge, sq_nonneg ci]
  obtain ⟨hbi, hdi⟩ := bfh_eps_of_Eder _ _ _ _ _ _ _ hΔi_ge10 hXi_ge1 (by unfold bfhA; positivity) hEder_i
  have hcardi : ((bfhGridBox T B_bd ℓ i).card : ℝ) ≤ 100 * ci ^ 2 := by
    have h1 := blkGridBox_card_le (U_bd := bfhUbd T B_bd ℓ i) hΔi_ge10 (by unfold bfhUbd; simp [hi0]; linarith only [hci_ge100])
    have hU_eq : bfhUbd T B_bd ℓ i = 10 * ci := by unfold bfhUbd; simp [hi0, ci]
    unfold bfhGridBox; rw [hU_eq, hΔi_eq] at h1 ⊢; nlinarith only [h1, hci_ge100]
  have hlamU : |lam| * bfhUmax T B_bd ℓ i ≤ ci ^ 2 := by
    rw [hUi_eq]
    have h1 : |lam| * (20 * ci + 6) ≤ (4 * (B_bd + 40)) * (21 * ci) :=
      mul_le_mul hlam (by linarith only [hci_ge100]) (by linarith only [hci_ge100]) (by positivity)
    have h2 : 4 * (B_bd + 40) * 21 ≤ ci := by linarith only [hci_ge, hAc10, hB60]
    nlinarith only [h1, h2, hci_ge100]
  have hpre_i : ((bfhGridBox T B_bd ℓ i).card : ℝ) *
      (400 * bfhX c T B_bd ℓ i * (bfhDelta T ℓ i) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i) ^ 40) ≤
      Real.exp (2 * ci ^ 2) := by
    have hAc_le : Ac ≤ ci := by linarith only [hci_ge, hB60, hAc10]
    have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    have hX_le : 400 * bfhX c T B_bd ℓ i * (bfhDelta T ℓ i) ^ 12 ≤ (10 ^ 20 : ℝ) * ci ^ 23 := by
      rw [hXi_eq, hΔi_eq]
      have hc22 : 0 ≤ ci ^ 22 := by positivity
      have hnum : (400 * 10 ^ 9 * (2 : ℝ) ^ 8 * (2 : ℝ) ^ 12 : ℝ) ≤ 10 ^ 20 := by norm_num
      have h1 : 400 * (10 ^ 9 * (2 * ci) ^ 8 * Ac * ci ^ 2) * (2 * ci) ^ 12 =
          (400 * 10 ^ 9 * (2 : ℝ) ^ 8 * (2 : ℝ) ^ 12) * Ac * ci ^ 22 := by ring
      rw [h1]
      have ha1 := mul_le_mul hnum hAc_le (by linarith only [hAc10]) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right ha1 hc22
      linarith only [h3, show (10 ^ 20 : ℝ) * ci * ci ^ 22 = (10 ^ 20 : ℝ) * ci ^ 23 by ring]
    have hD40_le : 32 * Real.pi * (bfhDelta T ℓ i) ^ 40 ≤ (2 : ℝ) ^ 48 * ci ^ 40 := by
      rw [hΔi_eq, mul_pow]
      have h1 : 32 * Real.pi * (2 : ℝ) ^ 40 ≤ (2 : ℝ) ^ 48 := by linarith only [hpi4]
      have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ci ^ 40)
      linarith only [h3, show 32 * Real.pi * ((2 : ℝ) ^ 40 * ci ^ 40) = (32 * Real.pi * (2 : ℝ) ^ 40) * ci ^ 40 by ring]
    have hci23 : ci ^ 23 ≤ ci ^ 40 := pow_le_pow_right₀ (by linarith only [hci_ge100]) (by norm_num)
    have hsum : 400 * bfhX c T B_bd ℓ i * (bfhDelta T ℓ i) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i) ^ 40 ≤
        (10 ^ 20 + (2 : ℝ) ^ 48) * ci ^ 40 := by nlinarith only [hX_le, hD40_le, hci23]
    have hmul := mul_le_mul hcardi hsum (by positivity) (by positivity)
    have h100 : 100 * ((10 : ℝ) ^ 20 + (2 : ℝ) ^ 48) ≤ ci ^ 18 := by
      have hnum : 100 * ((10 : ℝ) ^ 20 + (2 : ℝ) ^ 48) ≤ (10000 : ℝ) ^ 6 := by norm_num
      have h1 : (10000 : ℝ) ^ 6 ≤ ci ^ 6 := pow_le_pow_left₀ (by norm_num) hci_ge10k 6
      have h2 : ci ^ 6 ≤ ci ^ 18 := pow_le_pow_right₀ (by linarith only [hci_ge100]) (by norm_num)
      exact hnum.trans (h1.trans h2)
    have hmul2 := mul_le_mul_of_nonneg_right h100 (by positivity : 0 ≤ ci ^ 42)
    have heq1 : 100 * ci ^ 2 * ((10 ^ 20 + (2 : ℝ) ^ 48) * ci ^ 40) = (100 * ((10 : ℝ) ^ 20 + (2 : ℝ) ^ 48)) * ci ^ 42 := by ring
    have heq2 : ci ^ 18 * ci ^ 42 = ci ^ 60 := by ring
    have hprod_le : ((bfhGridBox T B_bd ℓ i).card : ℝ) *
        (400 * bfhX c T B_bd ℓ i * (bfhDelta T ℓ i) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i) ^ 40) ≤ ci ^ 60 := by
      linarith only [hmul, hmul2, heq1, heq2]
    have hci60_exp : ci ^ 60 ≤ Real.exp (2 * ci ^ 2) := by
      have h1 : ci ≤ Real.exp ci := by linarith [Real.add_one_le_exp ci]
      have h60 : ci ^ 60 ≤ (Real.exp ci) ^ 60 := pow_le_pow_left₀ (by linarith only [hci_ge100]) h1 60
      rw [← Real.exp_nat_mul] at h60; push_cast at h60
      exact h60.trans (Real.exp_le_exp.mpr (by nlinarith only [hci_ge100]))
    exact hprod_le.trans hci60_exp
  have hbump_le_pre : 1 + 8 * (bfhDelta T ℓ i) ^ 32 ≤
      400 * bfhX c T B_bd ℓ i * (bfhDelta T ℓ i) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i) ^ 40 := by
    have hΔ32 : (bfhDelta T ℓ i) ^ 32 ≤ (bfhDelta T ℓ i) ^ 40 := pow_le_pow_right₀ (by linarith only [hΔi_ge10]) (by norm_num)
    have h1 : (1 : ℝ) ≤ (bfhDelta T ℓ i) ^ 40 := one_le_pow₀ (by linarith only [hΔi_ge10])
    have hpi3 : 3 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hX_nn : 0 ≤ 400 * bfhX c T B_bd ℓ i * (bfhDelta T ℓ i) ^ 12 := by positivity
    nlinarith only [hΔ32, h1, hpi3, hX_nn]
  have hcomb : Real.exp (2 * ci ^ 2) * Real.exp (ci ^ 2) * Real.exp (-(bfhDelta T ℓ i) ^ 2) = Real.exp (-ci ^ 2) := by
    rw [hΔi_sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hexp_lam : Real.exp (|lam| * bfhUmax T B_bd ℓ i) ≤ Real.exp (ci ^ 2) := Real.exp_le_exp.mpr hlamU
  have hcardi_nn : (0 : ℝ) ≤ ((bfhGridBox T B_bd ℓ i).card : ℝ) := Nat.cast_nonneg _
  have hce_nn : 0 ≤ ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) :=
    mul_nonneg hcardi_nn (Real.exp_pos _).le
  constructor
  · calc _ ≤ ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) *
          ((1 + 8 * (bfhDelta T ℓ i) ^ 32) * Real.exp (-(bfhDelta T ℓ i) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbi hce_nn
      _ = (((bfhGridBox T B_bd ℓ i).card : ℝ) * (1 + 8 * (bfhDelta T ℓ i) ^ 32)) *
            Real.exp (|lam| * bfhUmax T B_bd ℓ i) * Real.exp (-(bfhDelta T ℓ i) ^ 2) := by ring
      _ ≤ (Real.exp (2 * ci ^ 2)) * Real.exp (ci ^ 2) * Real.exp (-(bfhDelta T ℓ i) ^ 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hexp_lam (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
          exact (mul_le_mul_of_nonneg_left hbump_le_pre hcardi_nn).trans hpre_i
      _ = Real.exp (-ci ^ 2) := hcomb
  · calc _ ≤ ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) *
          ((400 * bfhX c T B_bd ℓ i * (bfhDelta T ℓ i) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i) ^ 40) *
            Real.exp (-(bfhDelta T ℓ i) ^ 2)) := mul_le_mul_of_nonneg_left hdi hce_nn
      _ = (((bfhGridBox T B_bd ℓ i).card : ℝ) *
            (400 * bfhX c T B_bd ℓ i * (bfhDelta T ℓ i) ^ 12 + 32 * Real.pi * (bfhDelta T ℓ i) ^ 40)) *
            Real.exp (|lam| * bfhUmax T B_bd ℓ i) * Real.exp (-(bfhDelta T ℓ i) ^ 2) := by ring
      _ ≤ Real.exp (2 * ci ^ 2) * Real.exp (ci ^ 2) * Real.exp (-(bfhDelta T ℓ i) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hpre_i hexp_lam (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (-ci ^ 2) := hcomb

/-- Uniform exponential decay of BOTH `blkBumpEps` and `blkDerivEps` on block `0` and all blocks `i ≥ 1`. -/
lemma bfh_eps_bounds (c B_bd : ℝ) (hc : 0 < c) (hB60 : 60 ≤ B_bd) :
    ∃ θ_e : ℝ, 0 < θ_e ∧ θ_e ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ_e →
        ∃ T_e : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T_e ∧
          ∀ {T δ : ℝ}, T_e ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
            ∀ {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ), ℓ ≤ j → j ≤ K_bfh θ T →
              ∀ lam : ℝ, |lam| ≤ 4 * (B_bd + 40) →
                (((bfhGridBox T B_bd ℓ ⟨0, by omega⟩).card : ℝ) *
                    blkBumpEps (bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩) (bfhV T δ j) (bfhW T δ j)
                      (bfhDelta T ℓ ⟨0, by omega⟩) (bfhX c T B_bd ℓ ⟨0, by omega⟩)
                      (bfhA T ℓ ⟨0, by omega⟩) (bfhUmax T B_bd ℓ ⟨0, by omega⟩) ≤
                  Real.exp (-10000 * L_2 T)) ∧
                (((bfhGridBox T B_bd ℓ ⟨0, by omega⟩).card : ℝ) *
                    blkDerivEps (bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩) (bfhV T δ j) (bfhW T δ j)
                      (bfhDelta T ℓ ⟨0, by omega⟩) (bfhX c T B_bd ℓ ⟨0, by omega⟩)
                      (bfhA T ℓ ⟨0, by omega⟩) (bfhUmax T B_bd ℓ ⟨0, by omega⟩) ≤
                  Real.exp (-10000 * L_2 T)) ∧
                (∀ i : Fin ℓ, i.1 ≠ 0 →
                  ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) *
                    blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
                      (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i) ≤
                    Real.exp (-(c_bfh (i.1 + 1) T) ^ 2) ∧
                  ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) *
                    blkDerivEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
                      (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i) ≤
                    Real.exp (-(c_bfh (i.1 + 1) T) ^ 2)) := by
  set Ac : ℝ := (16 + 2 * |Real.log (1 / c)|) ^ 2 + 10
  set C_req : ℝ := 1000 * (B_bd + 40) + 1000 * Ac
  set θ_e : ℝ := min (Real.exp (-450)) (Real.exp (-90 * C_req))
  have hθe_pos : 0 < θ_e := by dsimp only [θ_e]; positivity
  have hθe_le : θ_e ≤ 1 / 10 := by
    refine (min_le_left _ _).trans ?_
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (450 : ℝ)])
  refine ⟨θ_e, hθe_pos, hθe_le, fun θ hθ hθ_le => ?_⟩
  have hθ1 : θ ≤ 1 / 10 := hθ_le.trans hθe_le
  set L_req : ℝ := max (1 / θ) (10 ^ 6 * (B_bd + bfhMaxS1Ac c + Ac + 100) ^ 2)
  set T_e : ℝ := max (Real.exp (Real.exp (Real.exp 200))) (Real.exp (Real.exp L_req))
  refine ⟨T_e, le_max_left _ _, fun {T δ} hT hδ_lo hδ_hi hδ_ub {ℓ j} hℓ1 hℓj hjK lam hlam => ?_⟩
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := (le_max_left _ _).trans hT
  have hTL : Real.exp (Real.exp L_req) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hL2_ge : L_req ≤ L_2 T := by
    have h1 : Real.exp L_req ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp L_req)]; exact Real.log_le_log (Real.exp_pos _) hTL
    unfold L_2; rw [← Real.log_exp L_req]; exact Real.log_le_log (Real.exp_pos _) h1
  have hθ_gt : beta0 T ≤ θ := by
    have h1 : 1 / θ ≤ L_2 T := (le_max_left _ _).trans hL2_ge
    have h2 : L_2 T ≤ (L_2 T) ^ (30 : ℝ) := by
      have hnat : L_2 T ≤ (L_2 T) ^ (30 : ℕ) := by
        simpa using pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 30)
      simpa [Real.rpow_natCast] using hnat
    unfold beta0; rw [Real.rpow_neg hL2_pos.le, ← one_div]
    refine (div_le_iff₀ (Real.rpow_pos_of_pos hL2_pos _)).mpr ?_
    have h3 : 1 ≤ θ * L_2 T := by have := (div_le_iff₀ hθ).mp h1; linarith only [this]
    exact h3.trans (mul_le_mul_of_nonneg_left h2 hθ.le)
  have hM_ge : 10 ^ 6 * (B_bd + bfhMaxS1Ac c + Ac + 100) ^ 2 ≤ L_2 T := (le_max_right _ _).trans hL2_ge
  have h0 := bfh_eps_blk0 hc hB60 hθ hθ1 hθ_gt hT200 hM_ge hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK
  refine ⟨h0.1, h0.2, fun i hi0 => ?_⟩
  have hci_ge : C_req ≤ c_bfh (i.1 + 1) T := by
    have hb_le : beta_j (i.1 + 1) T ≤ Real.exp (-90 * C_req) :=
      (beta_j_le_theta hθ hθ_gt hT200 (by have := i.2; omega)).trans (hθ_le.trans (min_le_right _ _))
    have hb_pos := beta_j_pos (j := i.1 + 1) hT200
    have h1 := Real.rpow_le_rpow_of_nonpos hb_pos hb_le (by norm_num : (-(1 / 90 : ℝ)) ≤ 0)
    have h2 : (Real.exp (-90 * C_req)) ^ (-(1 / 90 : ℝ)) = Real.exp C_req := by rw [← Real.exp_mul]; ring_nf
    have h3 : C_req ≤ Real.exp C_req := by linarith [Real.add_one_le_exp C_req]
    change C_req ≤ (beta_j (i.1 + 1) T) ^ (-(1 / 90 : ℝ)); linarith only [h1, h2, h3]
  exact bfh_eps_blki hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK hlam i hi0 hci_ge

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfhVarConst 1 > 0`. -/
example : 0 < bfhVarConst 1 := bfhVarConst_pos 1

end MicroWindow.LargeLambda
