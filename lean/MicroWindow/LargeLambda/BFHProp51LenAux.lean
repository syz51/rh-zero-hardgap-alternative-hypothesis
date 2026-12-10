/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHProp51Var
import Mathlib.Tactic

/-!
# companion Pillar B — Geometric Beta-Sum & `P_cut` Log-Gap Helpers (`BFHProp51LenAux`)

100% pure-Mathlib (`Bucket B = 0`) helper lemmas split from `BFHProp51Len`:
1. `rpow_one_sub_100_101_ge`: `1 / 4000 ≤ 1 - (100 / 101)^α` for `α ≥ 1 / 30`.
2. `sum_erase_beta_j_rpow_le`: geometric sum bound `∑_{i ≠ 0} (beta_j (i+1) T)^α ≤ 4000 (beta_j ℓ T)^α`.
3. `bfh_len_Pcut_and_gap`: `bfhPcut ≤ T_1` and the `(3/4) L_δ` log-gap bound feeding `BFHProp51Len`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT MicroWindow.Localization
open MicroWindow.SeamC HardGapBarrier1.HadamardBFH
open HardGapBarrier1.ShellLowerBound

namespace MicroWindow.LargeLambda

noncomputable section

lemma rpow_one_sub_100_101_ge {α : ℝ} (hα : 1 / 30 ≤ α) :
    1 / 4000 ≤ 1 - (100 / 101 : ℝ) ^ α := by
  have h1 : (100 / 101 : ℝ) ^ α ≤ (100 / 101 : ℝ) ^ (1 / 30 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα
  have h2 : (100 / 101 : ℝ) ^ (1 / 30 : ℝ) ≤ 1 - 1 / 4000 := by
    have hlog : Real.log (100 / 101 : ℝ) ≤ -(1 / 101 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 101); linarith only [this]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 100 / 101)]
    have hexp : Real.exp (Real.log (100 / 101 : ℝ) * (1 / 30)) ≤ Real.exp (-(1 / 3030 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [hlog])
    have heinv : Real.exp (-(1 / 3030 : ℝ)) ≤ 1 - 1 / 4000 := by
      rw [Real.exp_neg, ← one_div]
      have hlb : 1 + (1 / 3030 : ℝ) ≤ Real.exp (1 / 3030 : ℝ) := by linarith [Real.add_one_le_exp (1 / 3030 : ℝ)]
      exact (one_div_le_one_div_of_le (by norm_num) hlb).trans (by norm_num)
    linarith only [hexp, heinv]
  linarith only [h1, h2]

lemma sum_erase_beta_j_rpow_le {T α : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hα : 1 / 30 ≤ α) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (beta_j (i.1 + 1) T) ^ α ≤
      4000 * (beta_j ℓ T) ^ α := by
  have h1 : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (beta_j (i.1 + 1) T) ^ α =
      ∑ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ)).image (fun i : Fin ℓ => i.1 + 1), (beta_j k T) ^ α := by
    rw [Finset.sum_image]; intro a _ b _ hab; exact Fin.ext (Nat.succ.inj hab)
  have hmap : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (beta_j (i.1 + 1) T) ^ α ≤
      ∑ k ∈ Finset.Icc 1 ℓ, (beta_j k T) ^ α := by
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => Real.rpow_nonneg (beta_j_pos hT).le _)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩
  have hgeo := sum_beta_j_rpow_le hT (by linarith only [hα] : 0 < α) hℓ
  have hden := rpow_one_sub_100_101_ge hα
  have hdiv := div_le_div_of_nonneg_left (a := (beta_j ℓ T) ^ α)
    (Real.rpow_nonneg (beta_j_pos (j := ℓ) hT).le α) (by norm_num : (0 : ℝ) < 1 / 4000) hden
  refine (hmap.trans hgeo).trans (hdiv.trans_eq ?_); ring

lemma bfh_len_Pcut_and_gap {c B_bd θ T δ : ℝ} (hc : 0 < c) (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hM_ge : (10 ^ 10 : ℝ) ^ 5 * (B_bd + bfhMaxS1Ac c + |Real.log (1 / c)| + 100) ^ 4 ≤ L_2 T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13)
    {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K_bfh θ T) :
    bfhPcut c B_bd j T ≤ T_j 1 T ∧
    (3 / 4 : ℝ) * L_delta δ ≤
      Real.log (min (1 / (4 * δ)) (Real.log (T_j 1 T) / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T))) -
        Real.log (Real.log (bfhPcut c B_bd j T)) := by
  obtain ⟨hT_pos, hLT_pos, hL2_pos, hL3_ge200, hL2_huge, hL3_le, _, _, _, _, _, _⟩ :=
    large_lambda_tower_L3 hT200
  obtain ⟨hLδ_lo, hLδ_hi, hδ_pos⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hS1Ac_pos : 0 ≤ bfhMaxS1Ac c := by unfold bfhMaxS1Ac; positivity
  set M_cB : ℝ := B_bd + bfhMaxS1Ac c + |Real.log (1 / c)| + 100
  have hMcB_ge100 : 100 ≤ M_cB := by dsimp only [M_cB]; linarith [abs_nonneg (Real.log (1 / c)), hB60, hS1Ac_pos]
  have h10_16 : (10 ^ 16 : ℝ) ≤ (10 ^ 10 : ℝ) ^ 5 := by norm_num
  have hMcB_le_L2 : 10 ^ 16 * M_cB ^ 4 ≤ L_2 T := by
    have h4 : 0 ≤ M_cB ^ 4 := by positivity
    exact (mul_le_mul_of_nonneg_right h10_16 h4).trans hM_ge
  have hAj_le : bfhAj c j T ≤ 4 * M_cB + 120 * L_3 T := by
    have hz := (z_bfh_bounds hθ hθ1 hθ_gt hT200 hj1 hjK).2.2.1
    unfold bfhAj; dsimp only [M_cB]; linarith [abs_nonneg (Real.log (1 / c)), hB60, hS1Ac_pos, hz]
  have hPcut_le_L2 : bfhPcut c B_bd j T ≤ (L_2 T) ^ 2 := by
    unfold bfhPcut
    have hB_le : B_bd + 100 ≤ M_cB := by dsimp only [M_cB]; linarith [abs_nonneg (Real.log (1 / c)), hS1Ac_pos]
    have h1 : 10 ^ 5 * M_cB * (4 * M_cB) ≤ L_2 T / 2 := by
      have hM4 : M_cB ^ 2 ≤ M_cB ^ 4 := pow_le_pow_right₀ (by linarith only [hMcB_ge100]) (by norm_num)
      nlinarith only [hM4, hMcB_le_L2]
    have h2 : 10 ^ 5 * M_cB * (120 * L_3 T) ≤ L_2 T / 2 := by
      have hL3_6 : L_3 T ≤ Real.sqrt (L_2 T) := by
        have : (L_3 T) ^ 2 ≤ L_2 T := by
          have h1' : (200 : ℝ) ^ 4 ≤ L_3 T ^ 4 := pow_le_pow_left₀ (by norm_num) hL3_ge200 4
          have h2' : L_3 T ^ 6 = L_3 T ^ 2 * L_3 T ^ 4 := by ring
          nlinarith only [h1', h2', hL3_le]
        rw [Real.le_sqrt (by linarith only [hL3_ge200]) hL2_pos.le]; exact this
      have hM_rt : 10 ^ 8 * M_cB ≤ Real.sqrt (L_2 T) := by
        rw [Real.le_sqrt (by positivity) hL2_pos.le]
        have hM4 : M_cB ^ 2 ≤ M_cB ^ 4 := pow_le_pow_right₀ (by linarith only [hMcB_ge100]) (by norm_num)
        have : (10 ^ 8 * M_cB) ^ 2 = 10 ^ 16 * M_cB ^ 2 := by ring
        nlinarith only [hM4, hMcB_le_L2, this]
      have hprod := mul_le_mul hM_rt hL3_6 (by linarith only [hL3_ge200]) (by positivity)
      rw [Real.mul_self_sqrt hL2_pos.le] at hprod; nlinarith only [hprod, hMcB_ge100, hL3_ge200]
    have hAj_nn : 0 ≤ bfhAj c j T := by
      unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), (z_bfh_bounds hθ hθ1 hθ_gt hT200 hj1 hjK).1]
    have hmul := mul_le_mul hB_le hAj_le hAj_nn (by linarith only [hMcB_ge100])
    have hbase : 10 ^ 5 * (B_bd + 100) * bfhAj c j T ≤ L_2 T := by
      have h105 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 10 ^ 5)
      nlinarith only [h105, h1, h2]
    exact pow_le_pow_left₀ (by positivity) hbase 2
  have hPcut_le_T1 : bfhPcut c B_bd j T ≤ T_j 1 T := by
    have hT1_ge := (T_j_ge_exp6 hT200 le_rfl).2.2
    have hexp_le : (L_2 T) ^ 2 ≤ Real.exp (L_2 T) := by
      have h := Real.sum_le_exp_of_nonneg hL2_pos.le 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h
      have h3 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 3 / 6 := by
        have h1 : (6 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (L_2 T))
        linarith only [h2, show L_2 T * (L_2 T) ^ 2 = (L_2 T) ^ 3 by ring]
      nlinarith only [h, h3, hL2_pos]
    have hT1_pos : 0 < T_j 1 T := lt_of_lt_of_le (Real.exp_pos 6) (T_j_ge_exp6 hT200 le_rfl).1
    have hT1_exp : Real.exp (L_2 T) ≤ T_j 1 T := by rw [← Real.exp_log hT1_pos]; exact Real.exp_le_exp.mpr hT1_ge
    linarith only [hPcut_le_L2, hexp_le, hT1_exp]
  refine ⟨hPcut_le_T1, ?_⟩
  have hlogPcut : Real.log (Real.log (bfhPcut c B_bd j T)) ≤ 2 * L_3 T := by
    have hPcut_ge4 : 4 ≤ bfhPcut c B_bd j T := by
      have hz_pos := (z_bfh_bounds hθ hθ1 hθ_gt hT200 hj1 hjK).1
      have hAj : 40 ≤ bfhAj c j T := by unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), hz_pos]
      unfold bfhPcut; have h1 : 100 ≤ 10 ^ 5 * (B_bd + 100) * bfhAj c j T := by nlinarith only [hB60, hAj]
      nlinarith only [h1]
    have h1 : Real.log (bfhPcut c B_bd j T) ≤ 2 * L_3 T := by
      have hlp := Real.log_le_log (by linarith only [hPcut_ge4]) hPcut_le_L2
      rw [Real.log_pow] at hlp; push_cast at hlp; unfold L_2 at hlp; unfold L_3; linarith only [hlp]
    have hlp_pos : 0 < Real.log (bfhPcut c B_bd j T) := Real.log_pos (by linarith only [hPcut_ge4])
    linarith [Real.log_le_sub_one_of_pos hlp_pos, h1]
  have hlog1 : L_delta δ - 2 ≤ Real.log (1 / (4 * δ)) := by
    rw [show 1 / (4 * δ) = (1 / δ) / 4 by ring, Real.log_div (by positivity) (by norm_num)]
    have hlog4 : Real.log 4 ≤ 2 := by
      have h1 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), h1]
    unfold L_delta; linarith only [hlog4]
  have hlog2 : L_2 T - 32 * L_3 T - 10 * M_cB ≤
      Real.log (Real.log (T_j 1 T) / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T)) := by
    have hlogT1 : Real.log (T_j 1 T) = L_T T / (L_2 T) ^ 30 := by
      unfold T_j beta_j beta0 L_T; simp only [Nat.sub_self, pow_zero, one_mul]
      rw [Real.log_rpow hT_pos, Real.rpow_neg hL2_pos.le, mul_comm, ← div_eq_mul_inv]
      congr 1; exact_mod_cast Real.rpow_natCast (L_2 T) 30
    have hD_pos : 0 < 100 + 8 * |Real.log (1 / c)| + 240 * L_3 T := by linarith [abs_nonneg (Real.log (1 / c)), hL3_ge200]
    have hD_le : 100 + 8 * |Real.log (1 / c)| + 240 * L_3 T ≤ 10 * M_cB * L_3 T := by
      have h1 : 100 + 8 * |Real.log (1 / c)| + 240 * L_3 T ≤ 8 * M_cB + 240 * L_3 T := by
        dsimp only [M_cB]; linarith [abs_nonneg (Real.log (1 / c)), hB60, hS1Ac_pos]
      nlinarith only [h1, hMcB_ge100, hL3_ge200]
    have hlogD : Real.log (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T) ≤ 2 * L_3 T + 10 * M_cB := by
      have h3 := (Real.log_le_log hD_pos hD_le).trans_eq
        (by rw [Real.log_mul (by positivity) (by linarith only [hL3_ge200]),
                Real.log_mul (by norm_num) (by linarith only [hMcB_ge100])])
      have hl10 : Real.log 10 ≤ 10 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
      have hlM : Real.log M_cB ≤ M_cB := by linarith [Real.log_le_sub_one_of_pos (by linarith only [hMcB_ge100] : 0 < M_cB)]
      have hlL3 : Real.log (L_3 T) ≤ L_3 T := by linarith [Real.log_le_sub_one_of_pos (by linarith only [hL3_ge200] : 0 < L_3 T)]
      linarith only [h3, hl10, hlM, hlL3, hMcB_ge100, hL3_ge200]
    rw [hlogT1, Real.log_div (by positivity) hD_pos.ne', Real.log_div hLT_pos.ne' (by positivity), Real.log_pow]
    push_cast; unfold L_T L_2 L_3 at *; linarith only [hlogD]
  have hL2_small : 40 * L_3 T + 12 * M_cB + 10 ≤ (1 / 4 : ℝ) * L_delta δ := by
    have h1 : 200 * L_3 T ≤ L_2 T / 16 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200, hL3_le]
    have h2 : 12 * M_cB + 10 ≤ L_2 T / 16 := by
      have hM4 : M_cB ≤ M_cB ^ 4 := by simpa using pow_le_pow_right₀ (by linarith only [hMcB_ge100]) (by norm_num : 1 ≤ 4)
      have hM4_nn : 0 ≤ M_cB ^ 4 := by positivity
      linarith only [hM4, hM4_nn, hMcB_le_L2, hMcB_ge100]
    linarith only [hLδ_lo, h1, h2, hL3_ge200]
  have hmin_ge : L_delta δ - (35 * L_3 T + 12 * M_cB + 2) ≤
      Real.log (min (1 / (4 * δ)) (Real.log (T_j 1 T) / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T))) := by
    rcases min_cases (1 / (4 * δ)) (Real.log (T_j 1 T) / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; linarith only [hlog1, hL3_ge200, hMcB_ge100]
    · rw [heq]; have habs : |Real.log (1 / c)| ≤ M_cB := by dsimp only [M_cB]; linarith [hB60, hS1Ac_pos]
      linarith only [hlog2, hLδ_hi, habs, hL3_ge200, hMcB_ge100]
  linarith only [hmin_ge, hlogPcut, hL2_small, hL3_ge200, hMcB_ge100]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `rpow_one_sub_100_101_ge` at `α = 1 / 30`. -/
example : 1 / 4000 ≤ 1 - (100 / 101 : ℝ) ^ (1 / 30 : ℝ) :=
  rpow_one_sub_100_101_ge le_rfl

end MicroWindow.LargeLambda
