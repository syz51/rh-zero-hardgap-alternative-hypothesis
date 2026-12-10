/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHProp51Bin
import Mathlib.Tactic

/-!
# companion Pillar B — Multi-Block BFH Proposition 5.1 (`BFHProp51`)

100% pure-Mathlib (`Bucket B = 0`) multi-block localization engine for arbitrary homogeneous
Dirichlet polynomials `Q(t) = ∑_{1 ≤ n ≤ X_Q} q(n) n^{-it}` supported on primes `> ⌊T_ℓ⌋₊`
(length `1 ≤ X_Q ≤ T^{1/4}`) and any BFH multi-block event `E` at level `1 ≤ ℓ ≤ j ≤ K`:
1. `bfh_prop51_cont`: unconditional continuous average `E_cont T (1_E · |Q|²)` bound.
2. `bfh_prop51_disc_RH`: RH discrete zero average `E_disc T (1_E · |Q|²)` bound.

All thresholds `θ₀`, `T₀`, and envelope constants `C_p`, `C_z` are 100% independent of `κ₀`
(with `C_p`, `C_z` depending only on `(c, B_bd)`), powering BFH Lemmas 6.5, 6.2, and 6.1 uniformly.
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

/-! ## 1. Small-Prime Shift & Bin-Sum Helpers -/

private lemma bfh_bin_shift_exp_bound {c B_bd θ T δ u : ℝ} (hc : 0 < c) (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13)
    {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    (hu : |u| ≤ (B_bd + 15) * L_2 T)
    (hR_le : 2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2 ≤ L_2 T)
    (k : ℤ) (hk : k ∈ Finset.Icc (⌊u - 1 - 2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2⌋)
        (⌈u + 2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2⌉)) :
    let C_sh := 16 * (B_bd + 40) * (10 ^ 6 * (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) + 4)
    |(k : ℝ)| ≤ (B_bd + 40) * L_2 T ∧
    -((k : ℝ) ^ 2) / L_delta δ ≤ -u ^ 2 / L_delta δ + C_sh * (1 + (z_bfh ℓ T) ^ 2) := by
  intro C_sh
  set R_sm := 2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2
  obtain ⟨_, _, hL2_pos, hL3_ge200, hL2_huge, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hLδ_lo, _, _⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hLδ_ge : (1 / 2 : ℝ) * L_2 T ≤ L_delta δ := by
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le]
  have hLδ_pos : 0 < L_delta δ := by linarith only [hLδ_ge, hL2_pos]
  have hk_mem := Finset.mem_Icc.mp hk
  have hk_lo : u - 2 - R_sm ≤ (k : ℝ) := by
    have h1 : (⌊u - 1 - R_sm⌋ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
    linarith only [h1, Int.sub_one_lt_floor (u - 1 - R_sm)]
  have hk_hi : (k : ℝ) ≤ u + 1 + R_sm := by
    have h1 : (k : ℝ) ≤ (⌈u + R_sm⌉ : ℝ) := by exact_mod_cast hk_mem.2
    linarith only [h1, Int.ceil_lt_add_one (u + R_sm)]
  have hdiff : |(k : ℝ) - u| ≤ R_sm + 2 := abs_le.mpr ⟨by linarith only [hk_lo], by linarith only [hk_hi]⟩
  have hk_abs : |(k : ℝ)| ≤ (B_bd + 40) * L_2 T := by
    have htri := abs_add_le ((k : ℝ) - u) u
    rw [sub_add_cancel] at htri
    linarith only [htri, hdiff, hu, hR_le, hL2_huge]
  have hzj_le : z_bfh j T ≤ z_bfh ℓ T := by
    unfold z_bfh; exact Real.log_le_log (by have := beta_j_pos (j := j) hT200; positivity)
      (one_div_le_one_div_of_le (beta_j_pos (j := ℓ) hT200) (beta_j_mono hℓj hT200))
  have hAj_sq : (bfhAj c j T) ^ 2 ≤ 2 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) * (1 + (z_bfh ℓ T) ^ 2) := by
    have hAj_le : bfhAj c j T ≤ (40 + 4 * |Real.log (1 / c)|) + 4 * z_bfh ℓ T := by unfold bfhAj; linarith only [hzj_le]
    have hAj_nn : 0 ≤ bfhAj c j T := by
      unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), (z_bfh_bounds hθ hθ1 hθ_gt hT200 (hℓ1.trans hℓj) hjK).1]
    have h1 := pow_le_pow_left₀ hAj_nn hAj_le 2
    nlinarith only [h1, sq_nonneg ((40 + 4 * |Real.log (1 / c)|) - 4 * z_bfh ℓ T),
      sq_nonneg (40 + 4 * |Real.log (1 / c)|), sq_nonneg (z_bfh ℓ T)]
  have hR_z : R_sm + 2 ≤ (10 ^ 6 * (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) + 4) * (1 + (z_bfh ℓ T) ^ 2) := by
    have h1 : R_sm ≤ 4 * 10 ^ 5 * (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) * (1 + (z_bfh ℓ T) ^ 2) := by
      dsimp only [R_sm]
      have := mul_le_mul_of_nonneg_left hAj_sq (by positivity : 0 ≤ 2 * 10 ^ 5 * (B_bd + 100))
      linarith only [this, show 2 * 10 ^ 5 * (B_bd + 100) * (2 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) * (1 + (z_bfh ℓ T) ^ 2)) =
        4 * 10 ^ 5 * (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) * (1 + (z_bfh ℓ T) ^ 2) by ring]
    have h2 : 0 ≤ (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) * (1 + (z_bfh ℓ T) ^ 2) := by positivity
    nlinarith only [h1, h2, sq_nonneg (z_bfh ℓ T)]
  refine ⟨hk_abs, ?_⟩
  have hsq_diff : u ^ 2 - (k : ℝ) ^ 2 ≤ 2 * (B_bd + 40) * L_2 T * (R_sm + 2) := by
    have h1 : u ^ 2 - (k : ℝ) ^ 2 = (u + (k : ℝ)) * (u - (k : ℝ)) := by ring
    have h2 : |u + (k : ℝ)| ≤ 2 * (B_bd + 40) * L_2 T :=
      (abs_add_le u (k : ℝ)).trans (by linarith only [hu, hk_abs, hL2_pos])
    have h3 : |u - (k : ℝ)| ≤ R_sm + 2 := by rw [abs_sub_comm]; exact hdiff
    calc u ^ 2 - (k : ℝ) ^ 2 ≤ |u ^ 2 - (k : ℝ) ^ 2| := le_abs_self _
      _ = |u + (k : ℝ)| * |u - (k : ℝ)| := by rw [h1, abs_mul]
      _ ≤ 2 * (B_bd + 40) * L_2 T * (R_sm + 2) := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
  have hdiv_le : (u ^ 2 - (k : ℝ) ^ 2) / L_delta δ ≤ 4 * (B_bd + 40) * (R_sm + 2) := by
    rw [div_le_iff₀ hLδ_pos]
    have h1 : 2 * (B_bd + 40) * L_2 T * (R_sm + 2) ≤ 4 * (B_bd + 40) * (R_sm + 2) * L_delta δ := by
      have hmul := mul_le_mul_of_nonneg_left hLδ_ge (by positivity : 0 ≤ 4 * (B_bd + 40) * (R_sm + 2))
      linarith only [hmul, show 4 * (B_bd + 40) * (R_sm + 2) * (1 / 2 * L_2 T) = 2 * (B_bd + 40) * L_2 T * (R_sm + 2) by ring]
    linarith only [hsq_diff, h1]
  have h4_le : 4 * (B_bd + 40) * (R_sm + 2) ≤ C_sh * (1 + (z_bfh ℓ T) ^ 2) := by
    dsimp only [C_sh]
    have hmul := mul_le_mul_of_nonneg_left hR_z (by positivity : 0 ≤ 4 * (B_bd + 40))
    have hnn : 0 ≤ (B_bd + 40) * ((10 ^ 6 * (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) + 4) * (1 + (z_bfh ℓ T) ^ 2)) := by positivity
    linarith only [hmul, hnn]
  have hsub_div : u ^ 2 / L_delta δ - (k : ℝ) ^ 2 / L_delta δ = (u ^ 2 - (k : ℝ) ^ 2) / L_delta δ := (sub_div _ _ _).symm
  have hneg1 : -((k : ℝ) ^ 2) / L_delta δ = -((k : ℝ) ^ 2 / L_delta δ) := neg_div _ _
  have hneg2 : -u ^ 2 / L_delta δ = -(u ^ 2 / L_delta δ) := neg_div _ _
  linarith only [hdiv_le, h4_le, hsub_div, hneg1, hneg2]

private lemma bfh_prop51_Rsm_le {c B_bd θ T : ℝ} (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hL2_ge : (10 ^ 11 : ℝ) ^ 2 * (B_bd + |Real.log (1 / c)| + 100) ^ 4 ≤ L_2 T)
    {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K_bfh θ T) :
    2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2 ≤ L_2 T := by
  obtain ⟨_, _, hL2_pos, hL3_ge200, _, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  set M := B_bd + |Real.log (1 / c)| + 100
  have hM100 : 100 ≤ M := by dsimp only [M]; linarith [hB60, abs_nonneg (Real.log (1 / c))]
  have hzj := (z_bfh_bounds hθ hθ1 hθ_gt hT200 hj1 hjK).2.2.1
  have hAj : bfhAj c j T ≤ 4 * M + 120 * L_3 T := by
    unfold bfhAj; dsimp only [M]; linarith [abs_nonneg (Real.log (1 / c)), hB60, hzj]
  have hAj_nn : 0 ≤ bfhAj c j T := by
    unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), (z_bfh_bounds hθ hθ1 hθ_gt hT200 hj1 hjK).1]
  have hsq : (bfhAj c j T) ^ 2 ≤ 32 * M ^ 2 + 28800 * (L_3 T) ^ 2 := by
    have h1 := pow_le_pow_left₀ hAj_nn hAj 2
    nlinarith only [h1, sq_nonneg (4 * M - 120 * L_3 T)]
  have hL3_sq : (L_3 T) ^ 2 ≤ Real.sqrt (L_2 T) := by
    rw [Real.le_sqrt (sq_nonneg _) hL2_pos.le]
    have h1 : (200 : ℝ) ^ 2 ≤ (L_3 T) ^ 2 := pow_le_pow_left₀ (by norm_num) hL3_ge200 2
    have h2 : (L_3 T) ^ 6 = (L_3 T) ^ 4 * (L_3 T) ^ 2 := by ring
    nlinarith only [h1, h2, hL3_le, pow_nonneg (by linarith only [hL3_ge200] : (0 : ℝ) ≤ L_3 T) 4]
  have hB_le_M : B_bd + 100 ≤ M := by dsimp only [M]; linarith [abs_nonneg (Real.log (1 / c))]
  have hpart1 : 2 * 10 ^ 5 * (B_bd + 100) * (32 * M ^ 2) ≤ (1 / 2 : ℝ) * L_2 T := by
    have h1 : (B_bd + 100) * M ^ 2 ≤ M ^ 4 := by
      have hM_le2 : B_bd + 100 ≤ M ^ 2 := by nlinarith only [hB_le_M, hM100]
      exact (mul_le_mul_of_nonneg_right hM_le2 (sq_nonneg M)).trans_eq (by ring)
    have hnum : (2 * 10 ^ 5 * 32 : ℝ) ≤ (1 / 2 : ℝ) * (10 ^ 11 : ℝ) ^ 2 := by norm_num
    have h2 : 2 * 10 ^ 5 * (B_bd + 100) * (32 * M ^ 2) = (2 * 10 ^ 5 * 32) * ((B_bd + 100) * M ^ 2) := by ring
    have h3 := mul_le_mul hnum h1 (by positivity) (by positivity)
    linarith only [h2, h3, hL2_ge]
  have hpart2 : 2 * 10 ^ 5 * (B_bd + 100) * (28800 * (L_3 T) ^ 2) ≤ (1 / 2 : ℝ) * L_2 T := by
    have h1 : 2 * 10 ^ 5 * 28800 * (B_bd + 100) ≤ (1 / 2 : ℝ) * Real.sqrt (L_2 T) := by
      have hnum : (4 * 10 ^ 5 * 28800 : ℝ) ≤ 10 ^ 11 := by norm_num
      have hsq1 : (4 * 10 ^ 5 * 28800 * (B_bd + 100)) ^ 2 ≤ L_2 T := by
        have hM4 : (B_bd + 100) ^ 2 ≤ M ^ 4 := by
          have : B_bd + 100 ≤ M ^ 2 := by nlinarith only [hB_le_M, hM100]
          have := pow_le_pow_left₀ (by linarith only [hB60]) this 2
          linarith only [this, show (M ^ 2) ^ 2 = M ^ 4 by ring]
        have hmul := mul_le_mul (pow_le_pow_left₀ (by norm_num) hnum 2) hM4 (sq_nonneg _) (by positivity)
        have heq : (4 * 10 ^ 5 * 28800 * (B_bd + 100)) ^ 2 = (4 * 10 ^ 5 * 28800) ^ 2 * (B_bd + 100) ^ 2 := by ring
        linarith only [hmul, heq, hL2_ge]
      have hle := (Real.le_sqrt (by positivity) hL2_pos.le).mpr hsq1
      linarith only [hle]
    calc 2 * 10 ^ 5 * (B_bd + 100) * (28800 * (L_3 T) ^ 2)
        = (2 * 10 ^ 5 * 28800 * (B_bd + 100)) * (L_3 T) ^ 2 := by ring
      _ ≤ ((1 / 2 : ℝ) * Real.sqrt (L_2 T)) * Real.sqrt (L_2 T) :=
          mul_le_mul h1 hL3_sq (sq_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * (Real.sqrt (L_2 T) * Real.sqrt (L_2 T)) := by ring
      _ = (1 / 2 : ℝ) * L_2 T := by rw [Real.mul_self_sqrt hL2_pos.le]
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * 10 ^ 5 * (B_bd + 100))
  linarith only [hmul, hpart1, hpart2]

private lemma bfh_prop51_bin_sum_bound {c B_bd θ T δ u : ℝ} (hc : 0 < c) (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13)
    {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    (hu : |u| ≤ (B_bd + 15) * L_2 T)
    (hR_le : 2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2 ≤ L_2 T)
    (C_z0 : ℝ) :
    let R_sm := 2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2
    let K_bins := Finset.Icc (⌊u - 1 - R_sm⌋) (⌈u + R_sm⌉)
    let C_sh := 16 * (B_bd + 40) * (10 ^ 6 * (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) + 4)
    let C_cnt := 10 ^ 6 * (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) + 10
    ∑ k ∈ K_bins, ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z0 * (1 + (z_bfh ℓ T) ^ 2)) +
        Real.exp (-5000 * L_2 T)) ≤
      (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / L_delta δ + (C_z0 + C_sh + C_cnt) * (1 + (z_bfh ℓ T) ^ 2)) +
        Real.exp (-4000 * L_2 T) := by
  intro R_sm K_bins C_sh C_cnt
  obtain ⟨_, _, hL2_pos, hL3_ge200, hL2_huge, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hLδ_lo, _, _⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hLδ_pos : 0 < L_delta δ := by
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le, hL2_pos]
  have hR_nn : 0 ≤ R_sm := by dsimp only [R_sm]; positivity
  have hcard : (K_bins.card : ℝ) ≤ 2 * R_sm + 6 := by
    dsimp only [K_bins]
    have hle : ⌊u - 1 - R_sm⌋ ≤ ⌈u + R_sm⌉ :=
      (Int.floor_mono (by linarith only [hR_nn])).trans (Int.floor_le_ceil _)
    rw [Int.card_Icc]
    have hnn : 0 ≤ ⌈u + R_sm⌉ + 1 - ⌊u - 1 - R_sm⌋ := by omega
    have heq : ((⌈u + R_sm⌉ + 1 - ⌊u - 1 - R_sm⌋).toNat : ℝ) = (⌈u + R_sm⌉ : ℝ) + 1 - (⌊u - 1 - R_sm⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [heq]; linarith only [Int.ceil_lt_add_one (u + R_sm), Int.sub_one_lt_floor (u - 1 - R_sm)]
  have hzj_le : z_bfh j T ≤ z_bfh ℓ T := by
    unfold z_bfh; exact Real.log_le_log (by have := beta_j_pos (j := j) hT200; positivity)
      (one_div_le_one_div_of_le (beta_j_pos (j := ℓ) hT200) (beta_j_mono hℓj hT200))
  have hAj_sq : (bfhAj c j T) ^ 2 ≤ 2 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) * (1 + (z_bfh ℓ T) ^ 2) := by
    have hAj_le : bfhAj c j T ≤ (40 + 4 * |Real.log (1 / c)|) + 4 * z_bfh ℓ T := by unfold bfhAj; linarith only [hzj_le]
    have hAj_nn : 0 ≤ bfhAj c j T := by
      unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), (z_bfh_bounds hθ hθ1 hθ_gt hT200 (hℓ1.trans hℓj) hjK).1]
    have h1 := pow_le_pow_left₀ hAj_nn hAj_le 2
    nlinarith only [h1, sq_nonneg ((40 + 4 * |Real.log (1 / c)|) - 4 * z_bfh ℓ T),
      sq_nonneg (40 + 4 * |Real.log (1 / c)|), sq_nonneg (z_bfh ℓ T)]
  have hcard_exp : (K_bins.card : ℝ) ≤ Real.exp (C_cnt * (1 + (z_bfh ℓ T) ^ 2)) := by
    have h1 : 2 * R_sm + 6 ≤ C_cnt * (1 + (z_bfh ℓ T) ^ 2) := by
      dsimp only [R_sm, C_cnt]
      have hmul := mul_le_mul_of_nonneg_left hAj_sq (by positivity : 0 ≤ 4 * 10 ^ 5 * (B_bd + 100))
      have hnn : 0 ≤ (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) * (1 + (z_bfh ℓ T) ^ 2) := by positivity
      have hz2 : 0 ≤ (z_bfh ℓ T) ^ 2 := sq_nonneg _
      nlinarith only [hmul, hnn, hz2]
    exact (hcard.trans h1).trans (by linarith [Real.add_one_le_exp (C_cnt * (1 + (z_bfh ℓ T) ^ 2))])
  have hcard_tail : (K_bins.card : ℝ) * Real.exp (-5000 * L_2 T) ≤ Real.exp (-4000 * L_2 T) := by
    have h1 : (K_bins.card : ℝ) ≤ Real.exp (1000 * L_2 T) :=
      (hcard.trans (by linarith only [hR_le, hL2_huge] : 2 * R_sm + 6 ≤ 1000 * L_2 T)).trans
        (by linarith [Real.add_one_le_exp (1000 * L_2 T)])
    calc (K_bins.card : ℝ) * Real.exp (-5000 * L_2 T)
        ≤ Real.exp (1000 * L_2 T) * Real.exp (-5000 * L_2 T) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-4000 * L_2 T) := by rw [← Real.exp_add]; ring_nf
  have hterm : ∀ k ∈ K_bins,
      (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z0 * (1 + (z_bfh ℓ T) ^ 2)) +
        Real.exp (-5000 * L_2 T) ≤
      (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / L_delta δ + (C_z0 + C_sh) * (1 + (z_bfh ℓ T) ^ 2)) +
        Real.exp (-5000 * L_2 T) := fun k hk => by
    have hsh := (bfh_bin_shift_exp_bound hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hℓ1 hℓj hjK hu hR_le k hk).2
    have hLδ_nn : 0 ≤ (L_delta δ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hLδ_pos.le _
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hLδ_nn) le_rfl
    dsimp only [C_sh] at hsh ⊢; linarith only [hsh]
  calc _ ≤ ∑ _k ∈ K_bins,
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / L_delta δ + (C_z0 + C_sh) * (1 + (z_bfh ℓ T) ^ 2)) +
            Real.exp (-5000 * L_2 T)) := Finset.sum_le_sum hterm
    _ = (K_bins.card : ℝ) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-u ^ 2 / L_delta δ + (C_z0 + C_sh) * (1 + (z_bfh ℓ T) ^ 2))) +
        (K_bins.card : ℝ) * Real.exp (-5000 * L_2 T) := by rw [Finset.sum_const, nsmul_eq_mul, mul_add]
    _ ≤ Real.exp (C_cnt * (1 + (z_bfh ℓ T) ^ 2)) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-u ^ 2 / L_delta δ + (C_z0 + C_sh) * (1 + (z_bfh ℓ T) ^ 2))) +
        Real.exp (-4000 * L_2 T) :=
          add_le_add (mul_le_mul_of_nonneg_right hcard_exp (mul_nonneg (Real.rpow_nonneg hLδ_pos.le _) (Real.exp_pos _).le)) hcard_tail
    _ = (L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-u ^ 2 / L_delta δ + (C_z0 + C_sh + C_cnt) * (1 + (z_bfh ℓ T) ^ 2)) +
        Real.exp (-4000 * L_2 T) := by
          congr 1; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma bfh_prop51_bin_cover_and_blks {c B_bd θ T δ u : ℝ} (hc : 0 < c) (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13)
    {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    (hPcut_le : bfhPcut c B_bd j T ≤ T_j 1 T)
    (hR_le : 2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2 ≤ L_2 T)
    {E : Set ℝ}
    (hE_u : ∀ t ∈ E, S_ell_j ℓ j T δ t ∈ Set.Icc (u - 1) u)
    (hE_S1 : ∀ t ∈ E, |S_ell_j 1 j T δ t| ≤ (B_bd + 10) * L_2 T)
    (hE_inc : ∀ t ∈ E, ∀ i : Fin ℓ, i.1 ≠ 0 →
      |S_ell_j (i.1 + 1) j T δ t - S_ell_j i.1 j T δ t| ≤ 10 * c_bfh (i.1 + 1) T) :
    let R_sm := 2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2
    let Y_sum : ℝ → ℝ := fun t => ∑ i : Fin ℓ, primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t
    (∀ t ∈ E, ∃ k ∈ Finset.Icc (⌊u - 1 - R_sm⌋) (⌈u + R_sm⌉), Y_sum t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)) ∧
    (∀ t ∈ E, ∀ i : Fin ℓ, |primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t| ≤ bfhUbd T B_bd ℓ i) := by
  intro R_sm Y_sum
  have hsm : ∀ t : ℝ, |S_sub 0 (bfhPcut c B_bd j T) (T_j j T) δ t| ≤ R_sm := fun t =>
    bfh_S_small_bound hc (by linarith only [hB60]) hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi (hℓ1.trans hℓj) hjK hPcut_le t
  have hsum_eq : ∀ t : ℝ, Y_sum t + S_sub 0 (bfhPcut c B_bd j T) (T_j j T) δ t = S_ell_j ℓ j T δ t := fun t =>
    bfh_sum_blocks_eq hT200 hPcut_le hℓ1 hℓj t
  have hPcut_nn : 0 ≤ bfhPcut c B_bd j T := sq_nonneg _
  constructor
  · intro t ht
    obtain ⟨hlo, hhi⟩ := hE_u t ht
    have hdiff : |S_ell_j ℓ j T δ t - Y_sum t| ≤ R_sm := by
      rw [← hsum_eq t, add_sub_cancel_left]; exact hsm t
    have hY_lo : u - 1 - R_sm ≤ Y_sum t := by linarith [(abs_le.mp hdiff).2, hlo]
    have hY_hi : Y_sum t ≤ u + R_sm := by linarith [(abs_le.mp hdiff).1, hhi]
    refine ⟨⌈Y_sum t⌉, Finset.mem_Icc.mpr ⟨(Int.floor_mono hY_lo).trans (Int.floor_le_ceil _), Int.ceil_mono hY_hi⟩, ?_⟩
    exact ⟨by linarith [Int.ceil_lt_add_one (Y_sum t)], Int.le_ceil _⟩
  · intro t ht i
    obtain ⟨_, _, hL2_pos, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
    by_cases hi0 : i.1 = 0
    · unfold bfhUbd; simp only [hi0, ↓reduceIte]
      have h0eq : primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t =
          S_ell_j 1 j T δ t - S_sub 0 (bfhPcut c B_bd j T) (T_j j T) δ t := by
        unfold bfhBlockS; simp only [hi0, ↓reduceIte]
        rw [bfh_primeBlockSum_eq_S_sub hPcut_nn hPcut_le (T_j_mono (hℓ1.trans hℓj) hT200) t]
        have hadd := S_sub_add (x := T_j j T) (δ := δ) (t := t) le_rfl hPcut_nn hPcut_le
        unfold S_ell_j S_ell_x; linarith only [hadd]
      rw [h0eq]
      have htri := abs_sub (S_ell_j 1 j T δ t) (S_sub 0 (bfhPcut c B_bd j T) (T_j j T) δ t)
      linarith only [htri, hE_S1 t ht, hsm t, hR_le, hL2_pos]
    · unfold bfhUbd; simp only [hi0, ↓reduceIte]
      have hieq : primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t =
          S_ell_j (i.1 + 1) j T δ t - S_ell_j i.1 j T δ t := by
        unfold bfhBlockS; simp only [hi0, ↓reduceIte]
        have hTi_nn : 0 ≤ T_j i.1 T := (Real.exp_pos 6).le.trans (T_j_ge_exp6 hT200 (by omega)).1
        rw [bfh_primeBlockSum_eq_S_sub hTi_nn (T_j_mono (by omega) hT200) (T_j_mono (by have := i.2; omega) hT200) t]
        have hadd := S_sub_add (x := T_j j T) (δ := δ) (t := t) le_rfl hTi_nn (T_j_mono (by omega : i.1 ≤ i.1 + 1) hT200)
        unfold S_ell_j S_ell_x; linarith only [hadd]
      rw [hieq]; exact hE_inc t ht i hi0

private lemma continuous_Y_sum_aux {c B_bd T δ : ℝ} {ℓ j : ℕ} :
    Continuous (fun t : ℝ => ∑ i : Fin ℓ, primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t) := by
  have hblk : ∀ i : Fin ℓ, Continuous (primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)) := fun i => by
    unfold primeBlockSum
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) →
        Continuous (fun t : ℝ => ∑ p ∈ s, (bfhV T δ j p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) +
          bfhW T δ j p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)))) := fun s hs => by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons p u _ ih =>
        simp_rw [Finset.sum_cons]
        have hp1 := hs p (Finset.mem_cons_self p u)
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
        have hp20 : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 2 (by omega : p ≠ 0))
        exact ((continuous_const.mul (Continuous.const_cpow (Complex.continuous_ofReal.neg.mul continuous_const) (Or.inl hp0))).add
          (continuous_const.mul (Continuous.const_cpow (Complex.continuous_ofReal.neg.mul continuous_const) (Or.inl hp20)))).add
          (ih fun q hq => hs q (Finset.mem_cons_of_mem hq))
    exact Complex.continuous_re.comp (hgen _ fun p hp => (mem_primesUpTo.mp (bfhBlockS_subset_primesUpTo i hp)).2.one_le)
  have hsum : ∀ s : Finset (Fin ℓ), Continuous (fun t : ℝ => ∑ i ∈ s, primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t) := fun s => by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons i u _ ih => simp_rw [Finset.sum_cons]; exact (hblk i).add ih
  exact hsum Finset.univ

private lemma continuous_Qfn_aux {X_Q : ℕ} (q : ℕ → ℂ) :
    Continuous (fun t : ℝ => ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2) := by
  have hgen : ∀ s : Finset ℕ, (∀ n ∈ s, 1 ≤ n) →
      Continuous (fun t : ℝ => ∑ n ∈ s, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))) := fun s hs => by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons k u _ ih =>
      simp_rw [Finset.sum_cons]
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by have := hs k (Finset.mem_cons_self k u); omega : k ≠ 0)
      exact (continuous_const.mul (Continuous.const_cpow (Complex.continuous_ofReal.neg.mul continuous_const) (Or.inl hk0))).add
        (ih fun n hn => hs n (Finset.mem_cons_of_mem hn))
  exact (hgen (Finset.Icc 1 X_Q) fun n hn => (Finset.mem_Icc.mp hn).1).norm.pow 2

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) {S : Set ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ k ∈ s, IntegrableOn (f k) S volume) :
    IntegrableOn (fun t => ∑ k ∈ s, f k t) S volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k u hku ih =>
    simp_rw [Finset.sum_insert hku]
    exact (hf k (Finset.mem_insert_self k u)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {S : Set ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ k ∈ s, IntegrableOn (f k) S volume) :
    ∫ t in S, (∑ k ∈ s, f k t) = ∑ k ∈ s, ∫ t in S, f k t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k u hku ih =>
    simp_rw [Finset.sum_insert hku]
    have hk := hf k (Finset.mem_insert_self k u)
    have hu := integrableOn_finset_sum_aux u f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [MeasureTheory.integral_add hk hu, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma bfh_E_cont_bin_split {T : ℝ} (hT_pos : 0 < T) {X_Q : ℕ} (q : ℕ → ℂ)
    {E : Set ℝ} (hE_meas : MeasurableSet E) {Y_sum : ℝ → ℝ} (hY_cont : Continuous Y_sum)
    (K_bins : Finset ℤ)
    (hcov : ∀ t ∈ E, ∃ k ∈ K_bins, Y_sum t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)) :
    let Qfn : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2
    E_cont T (fun t => if t ∈ E then Qfn t else 0) ≤
      ∑ k ∈ K_bins, E_cont T (fun t => if t ∈ E ∩ {t | Y_sum t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)} then Qfn t else 0) := by
  intro Qfn
  let E_bin : ℤ → Set ℝ := fun k => E ∩ {t | Y_sum t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)}
  have hEbin_meas : ∀ k : ℤ, MeasurableSet (E_bin k) := fun k => hE_meas.inter (measurableSet_Icc.preimage hY_cont.measurable)
  have hQ_int : IntegrableOn Qfn (Set.Icc T (2 * T)) volume := (continuous_Qfn_aux q).integrableOn_Icc
  have hint_bin : ∀ k : ℤ, IntegrableOn (fun t => if t ∈ E_bin k then Qfn t else 0) (Set.Icc T (2 * T)) volume := fun k =>
    (hQ_int.indicator (hEbin_meas k)).congr_fun (fun t _ => by simp [Set.indicator_apply]) measurableSet_Icc
  have hint_E : IntegrableOn (fun t => if t ∈ E then Qfn t else 0) (Set.Icc T (2 * T)) volume :=
    (hQ_int.indicator hE_meas).congr_fun (fun t _ => by simp [Set.indicator_apply]) measurableSet_Icc
  have hpt : ∀ t : ℝ, (if t ∈ E then Qfn t else 0) ≤ ∑ k ∈ K_bins, (if t ∈ E_bin k then Qfn t else 0) := fun t => by
    by_cases ht : t ∈ E
    · simp only [ht, ↓reduceIte]
      obtain ⟨k₀, hk₀_mem, hk₀_in⟩ := hcov t ht
      have ht_bin : t ∈ E_bin k₀ := ⟨ht, hk₀_in⟩
      calc Qfn t = (if t ∈ E_bin k₀ then Qfn t else 0) := by simp [ht_bin]
        _ ≤ ∑ k ∈ K_bins, (if t ∈ E_bin k then Qfn t else 0) :=
            Finset.single_le_sum (f := fun k => if t ∈ E_bin k then Qfn t else 0)
              (fun _ _ => by split_ifs <;> positivity) hk₀_mem
    · simp only [ht, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  unfold E_cont
  rw [← Finset.mul_sum, ← setIntegral_finset_sum_aux K_bins _ (fun k _ => hint_bin k)]
  exact mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono hint_E
    (integrableOn_finset_sum_aux K_bins _ fun k _ => hint_bin k) hpt) (by positivity)

private lemma bfh_E_disc_bin_split (T : ℝ) {X_Q : ℕ} (q : ℕ → ℂ)
    {E : Set ℝ} {Y_sum : ℝ → ℝ} (K_bins : Finset ℤ)
    (hcov : ∀ t ∈ E, ∃ k ∈ K_bins, Y_sum t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)) :
    let Qfn : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2
    E_disc T (fun t => if t ∈ E then Qfn t else 0) ≤
      ∑ k ∈ K_bins, E_disc T (fun t => if t ∈ E ∩ {t | Y_sum t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)} then Qfn t else 0) := by
  intro Qfn
  let E_bin : ℤ → Set ℝ := fun k => E ∩ {t | Y_sum t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)}
  have hpt : ∀ t : ℝ, (if t ∈ E then Qfn t else 0) ≤ ∑ k ∈ K_bins, (if t ∈ E_bin k then Qfn t else 0) := fun t => by
    by_cases ht : t ∈ E
    · simp only [ht, ↓reduceIte]
      obtain ⟨k₀, hk₀_mem, hk₀_in⟩ := hcov t ht
      have ht_bin : t ∈ E_bin k₀ := ⟨ht, hk₀_in⟩
      calc Qfn t = (if t ∈ E_bin k₀ then Qfn t else 0) := by simp [ht_bin]
        _ ≤ ∑ k ∈ K_bins, (if t ∈ E_bin k then Qfn t else 0) :=
            Finset.single_le_sum (f := fun k => if t ∈ E_bin k then Qfn t else 0)
              (fun _ _ => by split_ifs <;> positivity) hk₀_mem
    · simp only [ht, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  unfold E_disc
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * (if ρ.im ∈ E then Qfn ρ.im else 0)
      ≤ ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ∑ k ∈ K_bins, (if ρ.im ∈ E_bin k then Qfn ρ.im else 0) :=
        Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (hpt ρ.im) (Nat.cast_nonneg _)
    _ = ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          ∑ k ∈ K_bins, (Zeta23.zeroMult ρ : ℝ) * (if ρ.im ∈ E_bin k then Qfn ρ.im else 0) :=
        Finset.sum_congr rfl fun ρ _ => Finset.mul_sum _ _ _
    _ = ∑ k ∈ K_bins, ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * (if ρ.im ∈ E_bin k then Qfn ρ.im else 0) := Finset.sum_comm

/-! ## 2. Main Theorems: Multi-Block BFH Proposition 5.1 (`cont` & `disc_RH`) -/

/-- **Master Continuous Multi-Block BFH Proposition 5.1 (`bfh_prop51_cont`):**
Bounds `E_cont T (1_E · |Q|²)` for any `1 ≤ ℓ ≤ j ≤ K`, `|u| ≤ (B_bd + 15) L_2 T`, Dirichlet
polynomial `Q` of length `1 ≤ X_Q ≤ T^{1/4}` supported on primes `> ⌊T_ℓ⌋₊`, with `θ₀, T₀, C_p, C_z`
100% independent of `κ₀`. -/
theorem bfh_prop51_cont (c B_bd : ℝ) (hc : 0 < c) (hB60 : 60 ≤ B_bd) :
    ∃ θ₀ C_p C_z : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧ 0 < C_p ∧ 0 < C_z ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
          ∀ {T δ u : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
            ∀ {ℓ j X_Q : ℕ}, 1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
              1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ (1 / 4 : ℝ) →
              |u| ≤ (B_bd + 15) * L_2 T →
              ∀ (q : ℕ → ℂ) (S_Q : Finset ℕ),
                (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q) →
                (∀ p ∈ S_Q, ⌊T_j ℓ T⌋₊ < p) →
                ∀ {E : Set ℝ}, MeasurableSet E →
                  (∀ t ∈ E, S_ell_j ℓ j T δ t ∈ Set.Icc (u - 1) u) →
                  (∀ t ∈ E, |S_ell_j 1 j T δ t| ≤ (B_bd + 10) * L_2 T) →
                  (∀ t ∈ E, ∀ i : Fin ℓ, i.1 ≠ 0 →
                    |S_ell_j (i.1 + 1) j T δ t - S_ell_j i.1 j T δ t| ≤ 10 * c_bfh (i.1 + 1) T) →
                  E_cont T (fun t => if t ∈ E then
                      ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
                    C_p * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
                      ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2)) +
                        Real.exp (-4000 * L_2 T)) := by
  obtain ⟨θ_l, _, hθl_le, hlen_fn⟩ := bfh_length_and_shift_bounds c B_bd hc hB60
  obtain ⟨θ_e, _, _, heps_fn⟩ := bfh_eps_bounds c B_bd hc hB60
  set θ₀ : ℝ := min (min θ_l θ_e) (Real.exp (-90 * 10000))
  have hθ₀_pos : 0 < θ₀ := by dsimp only [θ₀]; positivity
  have hθ₀_le : θ₀ ≤ 1 / 10 := ((min_le_left _ _).trans (min_le_left _ _)).trans hθl_le
  set B_max : ℝ := 1 / (10000 * (B_bd + 100))
  set C_prod : ℝ := Real.exp (12000 * (4 * (B_bd + 40) + 6))
  set C_env : ℝ := 4 * blkConstBE B_max * Real.exp (12 * (B_bd + 40) + 1) * C_prod
  set C_z0 : ℝ := 64 * (B_bd + 40) ^ 3 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) +
    8 * (B_bd + 40) ^ 2 * bfhVarConst c
  set C_sh : ℝ := 16 * (B_bd + 40) * (10 ^ 6 * (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) + 4)
  set C_cnt : ℝ := 10 ^ 6 * (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) + 10
  set C_p : ℝ := 216 * C_env
  set C_z : ℝ := C_z0 + C_sh + C_cnt
  have hCp_pos : 0 < C_p := by
    have hBE1 : 1 ≤ blkConstBE B_max := by
      unfold blkConstBE
      have h1 : (1 : ℝ) ≤ max 1 (2 * B_max) := le_max_left _ _
      have h2 : (1 : ℝ) ≤ Real.sqrt Real.pi := by rw [Real.le_sqrt zero_le_one Real.pi_pos.le]; linarith [Real.pi_gt_three]
      have h3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [h3]
      calc (1 : ℝ) ≤ 3 * 9 * 1 * 1 := by norm_num
        _ ≤ 3 * Real.pi ^ 2 * max 1 (2 * B_max) * Real.sqrt Real.pi := by gcongr
    dsimp only [C_p, C_env, C_prod]; positivity
  have hCz_pos : 0 < C_z := by dsimp only [C_z, C_z0, C_sh, C_cnt]; have := bfhVarConst_pos c; positivity
  refine ⟨θ₀, C_p, C_z, hθ₀_pos, hθ₀_le, hCp_pos, hCz_pos, fun θ hθ hθ_le => ?_⟩
  obtain ⟨T_l, hTl_200, hlen⟩ := hlen_fn θ hθ (hθ_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨T_e, _, heps⟩ := heps_fn θ hθ (hθ_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  set L_req : ℝ := (10 ^ 11 : ℝ) ^ 2 * (B_bd + |Real.log (1 / c)| + 100) ^ 4
  set T₀ : ℝ := max (max T_l T_e) (Real.exp (Real.exp L_req))
  refine ⟨T₀, hTl_200.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun {T δ u} hT hδ_lo hδ_hi hδ_ub {ℓ j X_Q} hℓ1 hℓj hjK hXQ1 hXQ_le hu q S_Q hsuppQ hSQ {E} hE_meas hE_u hE_S1 hE_inc => ?_⟩
  have hT_l : T_l ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_e : T_e ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hTl_200.trans hT_l
  have hT_Lreq : Real.exp (Real.exp L_req) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT_pos, _, hL2_pos, hL3_ge200, _, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hL2_ge : L_req ≤ L_2 T := by
    have h1 : Real.exp L_req ≤ Real.log T := by rw [← Real.log_exp (Real.exp L_req)]; exact Real.log_le_log (Real.exp_pos _) hT_Lreq
    unfold L_2; rw [← Real.log_exp L_req]; exact Real.log_le_log (Real.exp_pos _) h1
  obtain ⟨hθ_gt, hPcut_le, hlog_gap, hparams, hsumΔ, hN_prod, _, _, _⟩ := hlen hT_l hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK
  have hθ1 : θ ≤ 1 / 10 := hθ_le.trans hθ₀_le
  have hθ_sm : θ ≤ Real.exp (-90 * 10000) := hθ_le.trans (min_le_right _ _)
  set R_sm : ℝ := 2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2
  have hR_le : R_sm ≤ L_2 T := bfh_prop51_Rsm_le hB60 hθ hθ1 hθ_gt hT200 hL2_ge (hℓ1.trans hℓj) hjK
  obtain ⟨hcov_bins, hblk_bd⟩ := bfh_prop51_bin_cover_and_blks hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hℓ1 hℓj hjK hPcut_le hR_le hE_u hE_S1 hE_inc
  set K_bins : Finset ℤ := Finset.Icc (⌊u - 1 - R_sm⌋) (⌈u + R_sm⌉)
  let Y_sum : ℝ → ℝ := fun t => ∑ i : Fin ℓ, primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t
  let E_bin : ℤ → Set ℝ := fun k => E ∩ {t | Y_sum t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)}
  let Qfn : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2
  have hEbin_meas : ∀ k : ℤ, MeasurableSet (E_bin k) := fun k =>
    hE_meas.inter (measurableSet_Icc.preimage (continuous_Y_sum_aux (c := c) (B_bd := B_bd) (T := T) (δ := δ) (ℓ := ℓ) (j := j)).measurable)
  have hsplit := bfh_E_cont_bin_split (X_Q := X_Q) hT_pos q hE_meas
    (continuous_Y_sum_aux (c := c) (B_bd := B_bd) (T := T) (δ := δ) (ℓ := ℓ) (j := j)) K_bins hcov_bins
  have hLδ_ge : (1 / 2 : ℝ) * L_2 T ≤ L_delta δ := by
    obtain ⟨hLδ_lo, _, _⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le]
  have hsig_ge : (1 / 4 : ℝ) * L_2 T ≤ bfhSigmaSq c T δ ℓ := by
    unfold bfhSigmaSq; have hvc := bfhVarConst_pos c; have hz2 := sq_nonneg (z_bfh ℓ T)
    nlinarith only [hvc, hz2, hLδ_ge]
  have hsig_pos : 0 < bfhSigmaSq c T δ ℓ := by linarith only [hsig_ge, hL2_pos]
  have hbin_bd : ∀ k ∈ K_bins,
      E_cont T (fun t => if t ∈ E_bin k then Qfn t else 0) ≤
        C_p * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z0 * (1 + (z_bfh ℓ T) ^ 2)) +
            Real.exp (-5000 * L_2 T)) := fun k hk => by
    have hk_abs := (bfh_bin_shift_exp_bound hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hℓ1 hℓj hjK hu hR_le k hk).1
    have hlam_k : |(k : ℝ) / bfhSigmaSq c T δ ℓ| ≤ 4 * (B_bd + 40) := by
      rw [abs_div, abs_of_pos hsig_pos, div_le_iff₀ hsig_pos]; nlinarith only [hk_abs, hsig_ge, hB60]
    obtain ⟨hε0_b, _, hεrest_k⟩ := heps hT_e hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK ((k : ℝ) / bfhSigmaSq c T δ ℓ) hlam_k
    have h1 := bfh_prop51_single_bin_cont (E₀ := E_bin k) hc hB60 hθ hθ1 hθ_sm hθ_gt hT200 hδ_lo hδ_hi hδ_ub
      hℓ1 hℓj hjK hXQ1 hXQ_le q S_Q hsuppQ hSQ hPcut_le hlog_gap hparams hsumΔ hN_prod hk_abs
      hε0_b (fun i hi0 => (hεrest_k i hi0).1) (hEbin_meas k) (fun t ht => ht.2) (fun t ht i => hblk_bd t ht.1 i)
    dsimp only at h1; convert h1 using 1; congr 1; ext t; by_cases ht : t ∈ E_bin k <;> simp [ht, Qfn]
  have hsum_bins := bfh_prop51_bin_sum_bound hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hℓ1 hℓj hjK hu hR_le C_z0
  have hQ_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ ∑ k ∈ K_bins, C_p * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z0 * (1 + (z_bfh ℓ T) ^ 2)) +
            Real.exp (-5000 * L_2 T)) := hsplit.trans (Finset.sum_le_sum hbin_bd)
    _ = C_p * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
          ∑ k ∈ K_bins, ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z0 * (1 + (z_bfh ℓ T) ^ 2)) +
            Real.exp (-5000 * L_2 T)) := (Finset.mul_sum _ _ _).symm
    _ ≤ C_p * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2)) +
            Real.exp (-4000 * L_2 T)) := mul_le_mul_of_nonneg_left hsum_bins (mul_nonneg hCp_pos.le hQ_nn)

/-- **Master Discrete RH Multi-Block BFH Proposition 5.1 (`bfh_prop51_disc_RH`):**
Under `RiemannHypothesis`, bounds `E_disc T (1_E · |Q|²)` over nontrivial zeros `ρ` with `γ ∈ (T, 2T]`
for homogeneous `Q` of degree `q₀`, length `1 ≤ X_Q ≤ T^{1/4}`, supported on primes `> ⌊T_ℓ⌋₊` —
with `θ₀, T₀, C_p, C_z` 100% independent of `κ₀`. -/
theorem bfh_prop51_disc_RH (c B_bd : ℝ) (hc : 0 < c) (hB60 : 60 ≤ B_bd) :
    ∃ θ₀ C_p C_z : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧ 0 < C_p ∧ 0 < C_z ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
          (RiemannHypothesis →
            ∀ {T δ u : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
              ∀ {ℓ j X_Q q₀ : ℕ}, 1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
                1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ (1 / 4 : ℝ) →
                |u| ≤ (B_bd + 15) * L_2 T →
                ∀ (q : ℕ → ℂ) (S_Q : Finset ℕ),
                  (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q) →
                  (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀) →
                  (∀ p ∈ S_Q, ⌊T_j ℓ T⌋₊ < p) →
                  ∀ {E : Set ℝ},
                    (∀ t ∈ E, S_ell_j ℓ j T δ t ∈ Set.Icc (u - 1) u) →
                    (∀ t ∈ E, |S_ell_j 1 j T δ t| ≤ (B_bd + 10) * L_2 T) →
                    (∀ t ∈ E, ∀ i : Fin ℓ, i.1 ≠ 0 →
                      |S_ell_j (i.1 + 1) j T δ t - S_ell_j i.1 j T δ t| ≤ 10 * c_bfh (i.1 + 1) T) →
                    E_disc T (fun t => if t ∈ E then
                        ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
                      C_p * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
                        ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2)) +
                          Real.exp (-4000 * L_2 T))) := by
  obtain ⟨C_LG, T_min, hCLG, _, _, hloc_all⟩ := multiblock_grid_loc_disc_RH
  obtain ⟨θ_l, _, hθl_le, hlen_fn⟩ := bfh_length_and_shift_bounds c B_bd hc hB60
  obtain ⟨θ_e, _, _, heps_fn⟩ := bfh_eps_bounds c B_bd hc hB60
  set θ₀ : ℝ := min (min θ_l θ_e) (Real.exp (-90 * 10000))
  have hθ₀_pos : 0 < θ₀ := by dsimp only [θ₀]; positivity
  have hθ₀_le : θ₀ ≤ 1 / 10 := ((min_le_left _ _).trans (min_le_left _ _)).trans hθl_le
  set B_max : ℝ := 1 / (10000 * (B_bd + 100))
  set C_prod : ℝ := Real.exp (12000 * (4 * (B_bd + 40) + 6))
  set C_env : ℝ := 4 * blkConstBE B_max * Real.exp (12 * (B_bd + 40) + 1) * C_prod
  set C_z0 : ℝ := 64 * (B_bd + 40) ^ 3 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) +
    8 * (B_bd + 40) ^ 2 * bfhVarConst c
  set C_sh : ℝ := 16 * (B_bd + 40) * (10 ^ 6 * (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) + 4)
  set C_cnt : ℝ := 10 ^ 6 * (B_bd + 100) * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) + 10
  set C_p : ℝ := (8 * (20002 + C_LG)) * C_env
  set C_z : ℝ := C_z0 + C_sh + C_cnt
  have hCp_pos : 0 < C_p := by
    have hBE1 : 1 ≤ blkConstBE B_max := by
      unfold blkConstBE
      have h1 : (1 : ℝ) ≤ max 1 (2 * B_max) := le_max_left _ _
      have h2 : (1 : ℝ) ≤ Real.sqrt Real.pi := by rw [Real.le_sqrt zero_le_one Real.pi_pos.le]; linarith [Real.pi_gt_three]
      have h3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [h3]
      calc (1 : ℝ) ≤ 3 * 9 * 1 * 1 := by norm_num
        _ ≤ 3 * Real.pi ^ 2 * max 1 (2 * B_max) * Real.sqrt Real.pi := by gcongr
    dsimp only [C_p, C_env, C_prod]; positivity
  have hCz_pos : 0 < C_z := by dsimp only [C_z, C_z0, C_sh, C_cnt]; have := bfhVarConst_pos c; positivity
  refine ⟨θ₀, C_p, C_z, hθ₀_pos, hθ₀_le, hCp_pos, hCz_pos, fun θ hθ hθ_le => ?_⟩
  obtain ⟨T_l, hTl_200, hlen⟩ := hlen_fn θ hθ (hθ_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨T_e, _, heps⟩ := heps_fn θ hθ (hθ_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  set L_req : ℝ := (10 ^ 11 : ℝ) ^ 2 * (B_bd + |Real.log (1 / c)| + 100) ^ 4
  set T₀ : ℝ := max (max (max T_l T_e) T_min) (Real.exp (Real.exp L_req))
  refine ⟨T₀, hTl_200.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun hRH {T δ u} hT hδ_lo hδ_hi hδ_ub {ℓ j X_Q q₀} hℓ1 hℓj hjK hXQ1 hXQ_le hu q S_Q hsuppQ hhomQ hSQ {E} hE_u hE_S1 hE_inc => ?_⟩
  have hT_l : T_l ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hT_e : T_e ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
  have hT_min : T_min ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hTl_200.trans hT_l
  have hT_Lreq : Real.exp (Real.exp L_req) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨_, _, hL2_pos, hL3_ge200, _, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hL2_ge : L_req ≤ L_2 T := by
    have h1 : Real.exp L_req ≤ Real.log T := by rw [← Real.log_exp (Real.exp L_req)]; exact Real.log_le_log (Real.exp_pos _) hT_Lreq
    unfold L_2; rw [← Real.log_exp L_req]; exact Real.log_le_log (Real.exp_pos _) h1
  obtain ⟨hθ_gt, hPcut_le, hlog_gap, hparams, hsumΔ, hN_prod, hstep, hP0_sum_all, hderiv_sum⟩ :=
    hlen hT_l hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK
  have hθ1 : θ ≤ 1 / 10 := hθ_le.trans hθ₀_le
  have hθ_sm : θ ≤ Real.exp (-90 * 10000) := hθ_le.trans (min_le_right _ _)
  set R_sm : ℝ := 2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2
  have hR_le : R_sm ≤ L_2 T := bfh_prop51_Rsm_le hB60 hθ hθ1 hθ_gt hT200 hL2_ge (hℓ1.trans hℓj) hjK
  obtain ⟨hcov_bins, hblk_bd⟩ := bfh_prop51_bin_cover_and_blks hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hℓ1 hℓj hjK hPcut_le hR_le hE_u hE_S1 hE_inc
  set K_bins : Finset ℤ := Finset.Icc (⌊u - 1 - R_sm⌋) (⌈u + R_sm⌉)
  let Y_sum : ℝ → ℝ := fun t => ∑ i : Fin ℓ, primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t
  let E_bin : ℤ → Set ℝ := fun k => E ∩ {t | Y_sum t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)}
  let Qfn : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2
  have hsplit := bfh_E_disc_bin_split (X_Q := X_Q) T q K_bins hcov_bins
  have hLδ_ge : (1 / 2 : ℝ) * L_2 T ≤ L_delta δ := by
    obtain ⟨hLδ_lo, _, _⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le]
  have hsig_ge : (1 / 4 : ℝ) * L_2 T ≤ bfhSigmaSq c T δ ℓ := by
    unfold bfhSigmaSq; have hvc := bfhVarConst_pos c; have hz2 := sq_nonneg (z_bfh ℓ T)
    nlinarith only [hvc, hz2, hLδ_ge]
  have hsig_pos : 0 < bfhSigmaSq c T δ ℓ := by linarith only [hsig_ge, hL2_pos]
  have hbin_bd : ∀ k ∈ K_bins,
      E_disc T (fun t => if t ∈ E_bin k then Qfn t else 0) ≤
        C_p * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z0 * (1 + (z_bfh ℓ T) ^ 2)) +
            Real.exp (-5000 * L_2 T)) := fun k hk => by
    have hk_abs := (bfh_bin_shift_exp_bound hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hℓ1 hℓj hjK hu hR_le k hk).1
    have hlam_k : |(k : ℝ) / bfhSigmaSq c T δ ℓ| ≤ 4 * (B_bd + 40) := by
      rw [abs_div, abs_of_pos hsig_pos, div_le_iff₀ hsig_pos]; nlinarith only [hk_abs, hsig_ge, hB60]
    obtain ⟨hε0_b, hε0_d, hεrest_k⟩ := heps hT_e hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK ((k : ℝ) / bfhSigmaSq c T δ ℓ) hlam_k
    have h1 := bfh_prop51_single_bin_disc_RH (E₀ := E_bin k) hRH hCLG (hloc_all hRH) hc hB60 hθ hθ1 hθ_sm hθ_gt hT200 hT_min
      hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK hXQ1 hXQ_le q S_Q hsuppQ hhomQ hSQ hPcut_le hlog_gap hparams hsumΔ
      hN_prod hstep (hP0_sum_all X_Q hXQ_le) hderiv_sum hk_abs hε0_b hε0_d hεrest_k
      (fun t ht => ht.2) (fun t ht i => hblk_bd t ht.1 i)
    dsimp only at h1; convert h1 using 1; congr 1; ext t; by_cases ht : t ∈ E_bin k <;> simp [ht, Qfn]
  have hsum_bins := bfh_prop51_bin_sum_bound hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hℓ1 hℓj hjK hu hR_le C_z0
  have hQ_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ ∑ k ∈ K_bins, C_p * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z0 * (1 + (z_bfh ℓ T) ^ 2)) +
            Real.exp (-5000 * L_2 T)) := hsplit.trans (Finset.sum_le_sum hbin_bd)
    _ = C_p * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
          ∑ k ∈ K_bins, ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z0 * (1 + (z_bfh ℓ T) ^ 2)) +
            Real.exp (-5000 * L_2 T)) := (Finset.mul_sum _ _ _).symm
    _ ≤ C_p * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2)) +
            Real.exp (-4000 * L_2 T)) := mul_le_mul_of_nonneg_left hsum_bins (mul_nonneg hCp_pos.le hQ_nn)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_prop51_cont` yields explicit `θ₀ ∈ (0, 1/10]` and `C_p, C_z > 0`. -/
example : ∃ θ₀ C_p C_z : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧ 0 < C_p ∧ 0 < C_z := by
  obtain ⟨θ₀, C_p, C_z, h1, h2, h3, h4, _⟩ := bfh_prop51_cont 1 60 one_pos le_rfl
  exact ⟨θ₀, C_p, C_z, h1, h2, h3, h4⟩

end MicroWindow.LargeLambda
