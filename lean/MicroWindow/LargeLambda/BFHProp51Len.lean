/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHProp51LenAux
import Mathlib.Tactic

/-!
# companion Pillar B — Multi-Block Length, Degree & Prime-Shift Bounds (`BFHProp51Len`)

100% pure-Mathlib (`Bucket B = 0`) modular parameter, `∑ 6 Δ_i^{-3} ≤ 1/2`, `N_prod ≤ T^{1/100}`,
`P₀`-step, `P₀`-sum, and prime-shift derivative sum `≤ 1` bounds for `BFHProp51` (with `θ₀`
independent of `κ₀`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT
open MicroWindow.Localization
open MicroWindow.SeamC
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.ShellLowerBound

namespace MicroWindow.LargeLambda

noncomputable section

private lemma bfh_len_params_and_sumΔ {c B_bd θ T : ℝ} (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_exp : θ ≤ Real.exp (-450)) (hθ_gt : beta0 T ≤ θ)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K_bfh θ T) :
    (∀ i : Fin ℓ, 10 ≤ bfhDelta T ℓ i ∧ 1 ≤ bfhX c T B_bd ℓ i ∧ 0 ≤ bfhA T ℓ i) ∧
    (∑ i : Fin ℓ, 6 * (bfhDelta T ℓ i) ^ (-3 : ℤ) ≤ 1 / 2) := by
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hS1Ac_pos : 0 ≤ bfhMaxS1Ac c := by unfold bfhMaxS1Ac; positivity
  have hAc10 : 10 ≤ (16 + 2 * |Real.log (1 / c)|) ^ 2 + 10 := by linarith [sq_nonneg (16 + 2 * |Real.log (1 / c)|)]
  have hparams : ∀ i : Fin ℓ, 10 ≤ bfhDelta T ℓ i ∧ 1 ≤ bfhX c T B_bd ℓ i ∧ 0 ≤ bfhA T ℓ i := fun i => by
    have hΔ : 10 ≤ bfhDelta T ℓ i := by
      unfold bfhDelta; split_ifs with hi0
      · have hsq : 1 ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt zero_le_one hL2_pos.le]; linarith only [hL2_huge]
        linarith only [hsq]
      · have hb_le : beta_j (i.1 + 1) T ≤ Real.exp (-450) :=
          (beta_j_le_theta hθ hθ_gt hT200 (by have := i.2; omega)).trans hθ_exp
        have h1 := Real.rpow_le_rpow_of_nonpos (beta_j_pos (j := i.1 + 1) hT200) hb_le (by norm_num : (-(1 / 90 : ℝ)) ≤ 0)
        have hval : (Real.exp (-450)) ^ (-(1 / 90 : ℝ)) = Real.exp 5 := by rw [← Real.exp_mul]; norm_num
        have he5 : (10 : ℝ) ≤ Real.exp 5 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
          norm_num at h; linarith only [h]
        unfold c_bfh; linarith only [h1, hval, he5]
    refine ⟨hΔ, ?_, by unfold bfhA; positivity⟩
    have hΔ8 : (1 : ℝ) ≤ (bfhDelta T ℓ i) ^ 8 := one_le_pow₀ (by linarith only [hΔ])
    unfold bfhX; split_ifs with hi0
    · calc (1 : ℝ) ≤ 1000 * 1 * 1 * 1 := by norm_num
        _ ≤ 1000 * (bfhDelta T ℓ i) ^ 8 * (B_bd + bfhMaxS1Ac c + 100) * L_2 T := by
            have h1 : (1 : ℝ) ≤ B_bd + bfhMaxS1Ac c + 100 := by linarith only [hB60, hS1Ac_pos]
            have h2 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
            gcongr
    · have hc1 : (1 : ℝ) ≤ (c_bfh (i.1 + 1) T) ^ 2 := by
        have hpos := (c_bfh_pos_and_anti (i := i.1 + 1) le_rfl hT200).1
        have hlog := z_bfh_bounds hθ hθ1 hθ_gt hT200 (by omega : 1 ≤ i.1 + 1) (by have := i.2; omega)
        have hge1 : 1 ≤ c_bfh (i.1 + 1) T := by
          rw [← Real.exp_log hpos, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [hlog.1, hlog.2.1])
        nlinarith only [hge1]
      calc (1 : ℝ) ≤ 10 ^ 9 * 1 * 10 * 1 := by norm_num
        _ ≤ 10 ^ 9 * (bfhDelta T ℓ i) ^ 8 * ((16 + 2 * |Real.log (1 / c)|) ^ 2 + 10) * (c_bfh (i.1 + 1) T) ^ 2 := by gcongr
  refine ⟨hparams, ?_⟩
  have h0 : 6 * (bfhDelta T ℓ ⟨0, by omega⟩) ^ (-3 : ℤ) ≤ 1 / 4 := by
    have hΔ0 : (200 : ℝ) ≤ bfhDelta T ℓ ⟨0, by omega⟩ := by
      unfold bfhDelta; simp only [↓reduceIte]
      have : 1 ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt zero_le_one hL2_pos.le]; linarith only [hL2_huge]
      linarith only [this]
    rw [zpow_neg]; norm_cast
    have h3 : (200 : ℝ) ^ 3 ≤ (bfhDelta T ℓ ⟨0, by omega⟩) ^ 3 := pow_le_pow_left₀ (by norm_num) hΔ0 3
    have hinv : ((bfhDelta T ℓ ⟨0, by omega⟩) ^ 3)⁻¹ ≤ (200 ^ 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
    linarith only [hinv]
  have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), 6 * (bfhDelta T ℓ i) ^ (-3 : ℤ) ≤ 1 / 4 := by
    have hterm : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
        6 * (bfhDelta T ℓ i) ^ (-3 : ℤ) ≤ (beta_j (i.1 + 1) T) ^ (1 / 30 : ℝ) := fun i hi => by
      have hi0 : i.1 ≠ 0 := by intro h; exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hΔeq : bfhDelta T ℓ i = 2 * c_bfh (i.1 + 1) T := by unfold bfhDelta; simp [hi0]
      have hb_pos := beta_j_pos (j := i.1 + 1) hT200
      rw [hΔeq, zpow_neg]; norm_cast; rw [mul_pow, mul_inv]
      have hc3 : ((c_bfh (i.1 + 1) T) ^ 3)⁻¹ = (beta_j (i.1 + 1) T) ^ (1 / 30 : ℝ) := by
        unfold c_bfh; rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le, ← Real.rpow_neg hb_pos.le]; norm_num
      rw [hc3]; have hnn : 0 ≤ (beta_j (i.1 + 1) T) ^ (1 / 30 : ℝ) := Real.rpow_nonneg hb_pos.le _
      nlinarith only [hnn]
    have hnum : (beta_j ℓ T) ^ (1 / 30 : ℝ) ≤ Real.exp (-15) := by
      have hb_le : beta_j ℓ T ≤ Real.exp (-450) := (beta_j_le_theta hθ hθ_gt hT200 hℓK).trans hθ_exp
      have h1 := Real.rpow_le_rpow (beta_j_pos hT200).le hb_le (by norm_num : (0 : ℝ) ≤ 1 / 30)
      have hval : (Real.exp (-450)) ^ (1 / 30 : ℝ) = Real.exp (-15) := by rw [← Real.exp_mul]; norm_num
      linarith only [h1, hval]
    have he15 : Real.exp (-15) ≤ 1 / 10 ^ 5 := by
      rw [Real.exp_neg, ← one_div]; refine one_div_le_one_div_of_le (by norm_num) ?_
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 15) 9
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; linarith only [h]
    have h2 := ((Finset.sum_le_sum hterm).trans (sum_erase_beta_j_rpow_le hT200 le_rfl hℓ1)).trans
      (mul_le_mul_of_nonneg_left (hnum.trans he15) (by norm_num))
    linarith only [h2]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ℓ))]
  linarith only [h0, hrest]

private lemma bfh_len_Nprod_le {c B_bd θ T : ℝ} (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ_len : θ ≤ (1 / ((10 ^ 8 : ℝ) ^ 3 * ((16 + 2 * |Real.log (1 / c)|) ^ 2 + 10))) ^ 2)
    (hθ_gt : beta0 T ≤ θ) (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hM_ge : (10 ^ 10 : ℝ) ^ 5 * (B_bd + bfhMaxS1Ac c + |Real.log (1 / c)| + 100) ^ 4 ≤ L_2 T)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K_bfh θ T)
    (hparams : ∀ i : Fin ℓ, 10 ≤ bfhDelta T ℓ i ∧ 1 ≤ bfhX c T B_bd ℓ i ∧ 0 ≤ bfhA T ℓ i) :
    (∏ i : Fin ℓ, ((bfhBlockB T ℓ i) ^ 2) ^
      (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  set Ac : ℝ := (16 + 2 * |Real.log (1 / c)|) ^ 2 + 10
  have hAc10 : 10 ≤ Ac := by dsimp only [Ac]; linarith [sq_nonneg (16 + 2 * |Real.log (1 / c)|)]
  set K_len : ℝ := (10 ^ 8 : ℝ) ^ 3 * Ac
  have hS1Ac_pos : 0 ≤ bfhMaxS1Ac c := by unfold bfhMaxS1Ac; positivity
  set M_cB : ℝ := B_bd + bfhMaxS1Ac c + |Real.log (1 / c)| + 100
  have hMcB_ge100 : 100 ≤ M_cB := by dsimp only [M_cB]; linarith [abs_nonneg (Real.log (1 / c)), hB60, hS1Ac_pos]
  let d : Fin ℓ → ℕ := fun i => (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree
  have hd_le : ∀ i : Fin ℓ, (d i : ℝ) ≤ 200 * bfhX c T B_bd ℓ i * (bfhDelta T ℓ i) ^ 8 := fun i => by
    have h1 : (d i : ℝ) ≤ (bfhDeg (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) : ℝ) := by
      exact_mod_cast bfhBumpPoly_natDegree_le_bfhDeg (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)
    have h2 : (bfhDeg (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) : ℝ) ≤ 200 * bfhX c T B_bd ℓ i * (bfhDelta T ℓ i) ^ 8 :=
      Nat.floor_le (by have := (hparams i).1; have := (hparams i).2.1; positivity)
    linarith only [h1, h2]
  have hfactor : ∀ i : Fin ℓ, (((bfhBlockB T ℓ i) ^ 2) ^ (d i) : ℝ) ≤
      Real.exp ((2 * (d i : ℝ) * beta_j (i.1 + 1) T) * Real.log T) := fun i => by
    have hT_pos_i : 0 < T_j (i.1 + 1) T := lt_of_lt_of_le (Real.exp_pos 6) (T_j_ge_exp6 hT200 (by omega)).1
    have hB_le : (bfhBlockB T ℓ i : ℝ) ≤ T_j (i.1 + 1) T := Nat.floor_le hT_pos_i.le
    calc (((bfhBlockB T ℓ i) ^ 2) ^ (d i) : ℝ)
        = (bfhBlockB T ℓ i : ℝ) ^ (2 * d i) := by rw [← pow_mul]
      _ ≤ (T_j (i.1 + 1) T) ^ (2 * d i) := pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le _
      _ = Real.exp (((2 * d i : ℕ) : ℝ) * Real.log (T_j (i.1 + 1) T)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hT_pos_i, mul_comm]
      _ = Real.exp ((2 * (d i : ℝ) * beta_j (i.1 + 1) T) * Real.log T) := by
          unfold T_j; rw [Real.log_rpow hT_pos]; push_cast; ring_nf
  have hsum0 : 2 * (d ⟨0, by omega⟩ : ℝ) * beta_j 1 T ≤ 1 / 200 := by
    have hΔ0_8 : (bfhDelta T ℓ ⟨0, by omega⟩) ^ 8 = (200 : ℝ) ^ 8 * (L_2 T) ^ 4 := by
      unfold bfhDelta; simp only [↓reduceIte, mul_pow]
      rw [show Real.sqrt (L_2 T) ^ 8 = (Real.sqrt (L_2 T) ^ 2) ^ 4 by ring, Real.sq_sqrt hL2_pos.le]
    have hd0 : 2 * (d ⟨0, by omega⟩ : ℝ) ≤ (10 ^ 11 : ℝ) ^ 4 * M_cB * (L_2 T) ^ 9 := by
      have h1 := hd_le ⟨0, by omega⟩
      have hX0 : bfhX c T B_bd ℓ ⟨0, by omega⟩ = 1000 * (bfhDelta T ℓ ⟨0, by omega⟩) ^ 8 *
          (B_bd + bfhMaxS1Ac c + 100) * L_2 T := by unfold bfhX; simp
      rw [hX0, hΔ0_8] at h1
      have hB_le : B_bd + bfhMaxS1Ac c + 100 ≤ M_cB := by dsimp only [M_cB]; linarith [abs_nonneg (Real.log (1 / c))]
      have hc : 2 * 200 * 1000 * (200 : ℝ) ^ 8 * (200 : ℝ) ^ 8 ≤ (10 ^ 11 : ℝ) ^ 4 := by norm_num
      have h2 : 2 * (200 * (1000 * ((200 : ℝ) ^ 8 * (L_2 T) ^ 4) * (B_bd + bfhMaxS1Ac c + 100) * L_2 T) *
          ((200 : ℝ) ^ 8 * (L_2 T) ^ 4)) ≤ (10 ^ 11 : ℝ) ^ 4 * M_cB * (L_2 T) ^ 9 := by
        calc _ = (2 * 200 * 1000 * (200 : ℝ) ^ 8 * (200 : ℝ) ^ 8) * (B_bd + bfhMaxS1Ac c + 100) * (L_2 T) ^ 9 := by ring
          _ ≤ (10 ^ 11 : ℝ) ^ 4 * M_cB * (L_2 T) ^ 9 := by gcongr
      linarith only [h1, h2]
    have hb1 : beta_j 1 T = ((L_2 T) ^ 30)⁻¹ := by
      unfold beta_j beta0; simp only [Nat.sub_self, pow_zero, one_mul]
      rw [Real.rpow_neg hL2_pos.le]; norm_cast
    rw [hb1]
    have hM_le : (10 ^ 11 : ℝ) ^ 4 * M_cB ≤ L_2 T := by
      have h10 : (10 ^ 11 : ℝ) ^ 4 ≤ (10 ^ 10 : ℝ) ^ 5 := by norm_num
      have hM4 : M_cB ≤ M_cB ^ 4 := by simpa using pow_le_pow_right₀ (by linarith only [hMcB_ge100]) (by norm_num : 1 ≤ 4)
      exact (mul_le_mul h10 hM4 (by linarith only [hMcB_ge100]) (by positivity)).trans hM_ge
    have h1 : (10 ^ 11 : ℝ) ^ 4 * M_cB * (L_2 T) ^ 9 * ((L_2 T) ^ 30)⁻¹ ≤ (L_2 T) ^ 10 * ((L_2 T) ^ 30)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right hM_le (by positivity : 0 ≤ (L_2 T) ^ 9 * ((L_2 T) ^ 30)⁻¹)
      linarith only [hmul, show L_2 T * ((L_2 T) ^ 9 * ((L_2 T) ^ 30)⁻¹) = (L_2 T) ^ 10 * ((L_2 T) ^ 30)⁻¹ by ring]
    have h2 : (L_2 T) ^ 10 * ((L_2 T) ^ 30)⁻¹ = ((L_2 T) ^ 20)⁻¹ := by field_simp [hL2_pos.ne']
    have h3 : ((L_2 T) ^ 20)⁻¹ ≤ 1 / 200 := by
      rw [one_div]; refine inv_anti₀ (by norm_num) ?_
      have hpow : L_2 T ≤ (L_2 T) ^ 20 := by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num : 1 ≤ 20)
      linarith only [hL2_huge, hpow]
    exact (mul_le_mul_of_nonneg_right hd0 (by positivity)).trans (h1.trans (h2.le.trans h3))
  have hsum_rest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), 2 * (d i : ℝ) * beta_j (i.1 + 1) T ≤ 1 / 200 := by
    have hterm : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
        2 * (d i : ℝ) * beta_j (i.1 + 1) T ≤ 3 * 10 ^ 16 * Ac * (beta_j (i.1 + 1) T) ^ (4 / 5 : ℝ) := fun i hi => by
      have hi0 : i.1 ≠ 0 := by intro h; exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hb_pos := beta_j_pos (j := i.1 + 1) hT200
      have hΔeq : bfhDelta T ℓ i = 2 * c_bfh (i.1 + 1) T := by unfold bfhDelta; simp [hi0]
      have hXeq : bfhX c T B_bd ℓ i = 10 ^ 9 * (bfhDelta T ℓ i) ^ 8 * Ac * (c_bfh (i.1 + 1) T) ^ 2 := by
        unfold bfhX; simp [hi0, Ac]
      have h1 := hd_le i; rw [hXeq, hΔeq] at h1
      have hc18 : (c_bfh (i.1 + 1) T) ^ 18 * beta_j (i.1 + 1) T = (beta_j (i.1 + 1) T) ^ (4 / 5 : ℝ) := by
        calc (c_bfh (i.1 + 1) T) ^ 18 * beta_j (i.1 + 1) T
            = (beta_j (i.1 + 1) T) ^ (-(1 / 5 : ℝ)) * (beta_j (i.1 + 1) T) ^ (1 : ℝ) := by
              unfold c_bfh; rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le, Real.rpow_one]; norm_num
          _ = (beta_j (i.1 + 1) T) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hb_pos]; norm_num
      have h2 : 2 * (d i : ℝ) ≤ 3 * 10 ^ 16 * Ac * (c_bfh (i.1 + 1) T) ^ 18 := by
        have hc18_nn : 0 ≤ (c_bfh (i.1 + 1) T) ^ 18 := by have := (c_bfh_pos_and_anti (i := i.1 + 1) le_rfl hT200).1; positivity
        have hcalc : 2 * (200 * (10 ^ 9 * (2 * c_bfh (i.1 + 1) T) ^ 8 * Ac * (c_bfh (i.1 + 1) T) ^ 2) *
            (2 * c_bfh (i.1 + 1) T) ^ 8) = (2 * 200 * 10 ^ 9 * 2 ^ 16) * Ac * (c_bfh (i.1 + 1) T) ^ 18 := by ring
        have hnum : (2 * 200 * 10 ^ 9 * 2 ^ 16 : ℝ) ≤ 3 * 10 ^ 16 := by norm_num
        nlinarith only [h1, hcalc, hnum, hAc10, hc18_nn]
      calc 2 * (d i : ℝ) * beta_j (i.1 + 1) T
          ≤ (3 * 10 ^ 16 * Ac * (c_bfh (i.1 + 1) T) ^ 18) * beta_j (i.1 + 1) T := mul_le_mul_of_nonneg_right h2 hb_pos.le
        _ = 3 * 10 ^ 16 * Ac * ((c_bfh (i.1 + 1) T) ^ 18 * beta_j (i.1 + 1) T) := by ring
        _ = 3 * 10 ^ 16 * Ac * (beta_j (i.1 + 1) T) ^ (4 / 5 : ℝ) := by rw [hc18]
    have hbℓ_le : beta_j ℓ T ≤ (1 / K_len) ^ 2 := (beta_j_le_theta hθ hθ_gt hT200 hℓK).trans hθ_len
    have hb45 : (beta_j ℓ T) ^ (4 / 5 : ℝ) ≤ 1 / K_len := by
      have h1 : (beta_j ℓ T) ^ (4 / 5 : ℝ) ≤ (beta_j ℓ T) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (beta_j_pos hT200) (by linarith [beta_j_le_theta hθ hθ_gt hT200 hℓK, hθ1]) (by norm_num)
      have h2 : (beta_j ℓ T) ^ (1 / 2 : ℝ) ≤ ((1 / K_len) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (beta_j_pos hT200).le hbℓ_le (by norm_num)
      have h3 : ((1 / K_len) ^ 2) ^ (1 / 2 : ℝ) = 1 / K_len := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by dsimp only [K_len]; positivity)]
      linarith only [h1, h2, h3]
    calc ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), 2 * (d i : ℝ) * beta_j (i.1 + 1) T
        ≤ ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), 3 * 10 ^ 16 * Ac * (beta_j (i.1 + 1) T) ^ (4 / 5 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = 3 * 10 ^ 16 * Ac * ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (beta_j (i.1 + 1) T) ^ (4 / 5 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * 10 ^ 16 * Ac * (4000 * (1 / K_len)) :=
          mul_le_mul_of_nonneg_left ((sum_erase_beta_j_rpow_le hT200 (by norm_num) hℓ1).trans
            (mul_le_mul_of_nonneg_left hb45 (by norm_num))) (by positivity)
      _ = 12 * 10 ^ 19 * Ac / ((10 ^ 8 : ℝ) ^ 3 * Ac) := by dsimp only [K_len]; ring
      _ = 12 / 10 ^ 5 := by field_simp [(by linarith only [hAc10] : Ac ≠ 0)]
      _ ≤ 1 / 200 := by norm_num
  have hsum_tot : ∑ i : Fin ℓ, 2 * (d i : ℝ) * beta_j (i.1 + 1) T ≤ 1 / 100 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ℓ))]; linarith only [hsum0, hsum_rest]
  calc ∏ i : Fin ℓ, ((bfhBlockB T ℓ i : ℝ) ^ 2) ^ (d i)
      ≤ ∏ i : Fin ℓ, Real.exp ((2 * (d i : ℝ) * beta_j (i.1 + 1) T) * Real.log T) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hfactor i
    _ = Real.exp ((∑ i : Fin ℓ, 2 * (d i : ℝ) * beta_j (i.1 + 1) T) * Real.log T) := by
        rw [← Real.exp_sum, ← Finset.sum_mul]
    _ ≤ Real.exp ((1 / 100 : ℝ) * Real.log T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum_tot hLT_pos.le)
    _ = T ^ (1 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hT_pos, mul_comm]

private lemma bfh_len_shift_bounds {c B_bd θ T δ : ℝ} (hc : 0 < c) (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ_sh : θ ≤ (1 / (10 ^ 15 * (100 + 4 * |Real.log (1 / c)|))) ^ 2)
    (hθ_gt : beta0 T ≤ θ) (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hM_ge : (10 ^ 10 : ℝ) ^ 5 * (B_bd + bfhMaxS1Ac c + |Real.log (1 / c)| + 100) ^ 4 ≤ L_2 T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (hδ_ub : δ ≤ 1 / 2)
    {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    (hPcut_le_T1 : bfhPcut c B_bd j T ≤ T_j 1 T)
    (hparams : ∀ i : Fin ℓ, 10 ≤ bfhDelta T ℓ i ∧ 1 ≤ bfhX c T B_bd ℓ i ∧ 0 ≤ bfhA T ℓ i)
    (hN_prod : (∏ i : Fin ℓ, ((bfhBlockB T ℓ i) ^ 2) ^
      (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree : ℝ) ≤ T ^ (1 / 100 : ℝ)) :
    (∀ i : Fin ℓ, ∀ p ∈ bfhBlockS c B_bd T j ℓ i, bfhP0 c T < p →
      2 * ‖bfhV T δ j p‖ ≤ (1 / 2 : ℝ) * (bfhDelta T ℓ i) ^ (-4 : ℤ)) ∧
    (∀ X_Q : ℕ, (X_Q : ℝ) ≤ T ^ (1 / 4 : ℝ) →
      let N_prod := ∏ i : Fin ℓ, ((bfhBlockB T ℓ i) ^ 2) ^ (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree
      (8 / Real.log T) * (1280 * Real.log (2 * (max (X_Q * N_prod) N_prod : ℝ)) +
        ∑ p ∈ primesUpTo (bfhP0 c T), Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤ 20000) ∧
    ((8 / Real.log T) * ∑ m : Fin ℓ,
      (∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
        (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖) *
      (800 * (bfhDelta T ℓ m) ^ 12) ≤ 1) := by
  obtain ⟨hT_pos, hLT_pos, hL2_pos, hL3_ge200, hL2_huge, hL3_le, hL2_31, _, _, _, _, _⟩ :=
    large_lambda_tower_L3 hT200
  have hlogT_pos : 0 < Real.log T := hLT_pos
  have hS1Ac_pos : 0 ≤ bfhMaxS1Ac c := by unfold bfhMaxS1Ac; positivity
  set M_cB : ℝ := B_bd + bfhMaxS1Ac c + |Real.log (1 / c)| + 100
  have hMcB_ge100 : 100 ≤ M_cB := by dsimp only [M_cB]; linarith [abs_nonneg (Real.log (1 / c)), hB60, hS1Ac_pos]
  have hMcB_le_L2 : 10 ^ 16 * M_cB ^ 4 ≤ L_2 T := by
    have h10 : (10 ^ 16 : ℝ) ≤ (10 ^ 10 : ℝ) ^ 5 := by norm_num
    exact (mul_le_mul_of_nonneg_right h10 (by positivity : 0 ≤ M_cB ^ 4)).trans hM_ge
  set K_sh : ℝ := 10 ^ 15 * (100 + 4 * |Real.log (1 / c)|)
  obtain ⟨hv_le, _, _⟩ := bfh_coeff_and_small_bounds hc (by linarith only [hB60]) hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hδ_ub
    hℓ1 hℓj hjK hPcut_le_T1
  have hΔ_le_Δ0 : ∀ i : Fin ℓ, bfhDelta T ℓ i ≤ 200 * Real.sqrt (L_2 T) := fun i => by
    unfold bfhDelta; split_ifs with hi0
    · exact le_rfl
    · have hc_le : c_bfh (i.1 + 1) T ≤ c_bfh 1 T := (c_bfh_pos_and_anti (by omega) hT200).2
      rw [c_bfh_one_eq hT200] at hc_le
      have h1 : (L_2 T) ^ (1 / 3 : ℝ) ≤ Real.sqrt (L_2 T) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_huge]) (by norm_num)
      linarith only [hc_le, h1, Real.sqrt_nonneg (L_2 T)]
  have hstep : ∀ i : Fin ℓ, ∀ p ∈ bfhBlockS c B_bd T j ℓ i, bfhP0 c T < p →
      2 * ‖bfhV T δ j p‖ ≤ (1 / 2 : ℝ) * (bfhDelta T ℓ i) ^ (-4 : ℤ) := fun i p hp hP0 => by
    have hΔ_pos : 0 < bfhDelta T ℓ i := by linarith only [(hparams i).1]
    have hAj_ub : bfhAj c j T ≤ 40 + 4 * |Real.log (1 / c)| + 120 * L_3 T := by
      have hz := (z_bfh_bounds hθ hθ1 hθ_gt hT200 (hℓ1.trans hℓj) hjK).2.2.1
      unfold bfhAj; linarith only [hz]
    have hp_gt : 16 * (40 + 4 * |Real.log (1 / c)| + 120 * L_3 T) ^ 2 * (200 * Real.sqrt (L_2 T)) ^ 8 < (p : ℝ) := by
      have h1 : (bfhP0 c T : ℝ) < (p : ℝ) := by exact_mod_cast hP0
      have h2 : 16 * (40 + 4 * |Real.log (1 / c)| + 120 * L_3 T) ^ 2 * (200 * Real.sqrt (L_2 T)) ^ 8 < (bfhP0 c T : ℝ) := by
        unfold bfhP0; push_cast; exact Nat.lt_floor_add_one _
      linarith only [h1, h2]
    have hAj_pos : 0 < bfhAj c j T := by
      unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), (z_bfh_bounds hθ hθ1 hθ_gt hT200 (hℓ1.trans hℓj) hjK).1]
    have hsq_ge : 4 * bfhAj c j T * (bfhDelta T ℓ i) ^ 4 ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg p)]
      have h1 : (4 * bfhAj c j T * (bfhDelta T ℓ i) ^ 4) ^ 2 = 16 * (bfhAj c j T) ^ 2 * (bfhDelta T ℓ i) ^ 8 := by ring
      have h2 : (bfhAj c j T) ^ 2 ≤ (40 + 4 * |Real.log (1 / c)| + 120 * L_3 T) ^ 2 := pow_le_pow_left₀ hAj_pos.le hAj_ub 2
      have h3 : (bfhDelta T ℓ i) ^ 8 ≤ (200 * Real.sqrt (L_2 T)) ^ 8 := pow_le_pow_left₀ hΔ_pos.le (hΔ_le_Δ0 i) 8
      have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
      nlinarith only [h1, h4, hp_gt]
    have h1 := hv_le i p hp
    have h2 : 2 * ((bfhAj c j T / 2) / Real.sqrt (p : ℝ)) = bfhAj c j T / Real.sqrt (p : ℝ) := by ring
    have h3 : bfhAj c j T / Real.sqrt (p : ℝ) ≤ (1 / 2 : ℝ) * (bfhDelta T ℓ i) ^ (-4 : ℤ) := by
      rw [zpow_neg]; norm_cast
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith only [hp_gt, show (0 : ℝ) ≤ 16 * (40 + 4 * |Real.log (1 / c)| + 120 * L_3 T) ^ 2 * (200 * Real.sqrt (L_2 T)) ^ 8 by positivity]))]
      have hmul := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ (1 / 2 : ℝ) * ((bfhDelta T ℓ i) ^ 4)⁻¹)
      have hcan : (1 / 2 : ℝ) * ((bfhDelta T ℓ i) ^ 4)⁻¹ * (4 * bfhAj c j T * (bfhDelta T ℓ i) ^ 4) = 2 * bfhAj c j T := by
        field_simp [hΔ_pos.ne']; ring
      linarith only [hmul, hcan, hAj_pos]
    linarith only [h1, h2, h3]
  have hP0_sum : ∀ X_Q : ℕ, (X_Q : ℝ) ≤ T ^ (1 / 4 : ℝ) →
      let N_prod := ∏ i : Fin ℓ, ((bfhBlockB T ℓ i) ^ 2) ^ (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree
      (8 / Real.log T) * (1280 * Real.log (2 * (max (X_Q * N_prod) N_prod : ℝ)) +
        ∑ p ∈ primesUpTo (bfhP0 c T), Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤ 20000 := fun X_Q hXQ => by
    intro N_prod
    have hT_ge1 : (1 : ℝ) ≤ T := by
      have := Real.add_one_le_exp (Real.exp (Real.exp 200)); have := Real.exp_pos (Real.exp 200); linarith
    have hN_cast : (N_prod : ℝ) ≤ T ^ (1 / 100 : ℝ) := by dsimp only [N_prod]; push_cast; exact hN_prod
    have hmax_le : 2 * (max (X_Q * N_prod) N_prod : ℝ) ≤ T := by
      have h1 : (X_Q * N_prod : ℝ) ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 100 : ℝ) :=
        mul_le_mul hXQ hN_cast (Nat.cast_nonneg _) (by positivity)
      have h2 : (N_prod : ℝ) ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 100 : ℝ) :=
        hN_cast.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hT_ge1 (by norm_num)))
      have hmax : (max (X_Q * N_prod) N_prod : ℝ) ≤ T ^ (26 / 100 : ℝ) := by
        have hadd : T ^ (1 / 4 : ℝ) * T ^ (1 / 100 : ℝ) = T ^ (26 / 100 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
        exact max_le (h1.trans_eq hadd) (h2.trans_eq hadd)
      have h2T : (2 : ℝ) ≤ T ^ (74 / 100 : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos]
        have h1' : (2 : ℝ) ≤ Real.log T * (74 / 100) := by
          have : L_2 T ≤ Real.log T := by have := Real.log_le_sub_one_of_pos hlogT_pos; unfold L_2; linarith only [this]
          linarith only [this, hL2_huge]
        linarith [Real.add_one_le_exp (Real.log T * (74 / 100)), h1']
      calc 2 * (max (X_Q * N_prod) N_prod : ℝ) ≤ T ^ (74 / 100 : ℝ) * T ^ (26 / 100 : ℝ) :=
            mul_le_mul h2T hmax (by positivity) (by positivity)
        _ = T ^ (1 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
        _ = T := Real.rpow_one T
    have hlog_max : Real.log (2 * (max (X_Q * N_prod) N_prod : ℝ)) ≤ Real.log T := by
      by_cases h0 : (max (X_Q * N_prod) N_prod : ℝ) = 0
      · rw [h0, mul_zero, Real.log_zero]; exact hlogT_pos.le
      · exact Real.log_le_log (by positivity) hmax_le
    have hP0_sq : (bfhP0 c T : ℝ) ^ 2 ≤ Real.log T := by
      have hP0_le : (bfhP0 c T : ℝ) ≤ (L_2 T) ^ 8 := by
        have hP0R : (bfhP0 c T : ℝ) = (⌊16 * (40 + 4 * |Real.log (1 / c)| + 120 * L_3 T) ^ 2 *
            (200 * Real.sqrt (L_2 T)) ^ 8⌋₊ : ℝ) + 1 := by unfold bfhP0; push_cast; rfl
        have hfl := Nat.floor_le (by positivity : 0 ≤ 16 * (40 + 4 * |Real.log (1 / c)| + 120 * L_3 T) ^ 2 *
            (200 * Real.sqrt (L_2 T)) ^ 8)
        have hbase : 40 + 4 * |Real.log (1 / c)| + 120 * L_3 T ≤ L_2 T := by
          have h1 : 40 + 4 * |Real.log (1 / c)| ≤ 4 * M_cB := by dsimp only [M_cB]; linarith [abs_nonneg (Real.log (1 / c)), hB60, hS1Ac_pos]
          have h2 : 4 * M_cB ≤ L_2 T / 2 := by
            have hM4 : M_cB ≤ M_cB ^ 4 := by simpa using pow_le_pow_right₀ (by linarith only [hMcB_ge100]) (by norm_num : 1 ≤ 4)
            have hM4_nn : 0 ≤ M_cB ^ 4 := by positivity
            linarith only [hM4, hM4_nn, hMcB_le_L2]
          have h3 : 120 * L_3 T ≤ L_2 T / 2 := by
            have h1' : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
            have h2' : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
            nlinarith only [h1', h2', hL3_ge200, hL3_le]
          linarith only [h1, h2, h3]
        have hsq8 : (200 * Real.sqrt (L_2 T)) ^ 8 = (200 : ℝ) ^ 8 * (L_2 T) ^ 4 := by
          rw [mul_pow, show Real.sqrt (L_2 T) ^ 8 = (Real.sqrt (L_2 T) ^ 2) ^ 4 by ring, Real.sq_sqrt hL2_pos.le]
        have hterm : 16 * (40 + 4 * |Real.log (1 / c)| + 120 * L_3 T) ^ 2 * (200 * Real.sqrt (L_2 T)) ^ 8 ≤
            (16 * (200 : ℝ) ^ 8) * (L_2 T) ^ 6 := by
          rw [hsq8]
          have hsq := pow_le_pow_left₀ (by linarith [abs_nonneg (Real.log (1 / c)), hL3_ge200]) hbase 2
          nlinarith only [hsq, show (0 : ℝ) ≤ (200 : ℝ) ^ 8 * (L_2 T) ^ 4 by positivity]
        have hL2_ge : 16 * (200 : ℝ) ^ 8 + 1 ≤ (L_2 T) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hL2_huge 2; norm_num at this ⊢; linarith only [this]
        have hL6 : (16 * (200 : ℝ) ^ 8) * (L_2 T) ^ 6 + 1 ≤ (L_2 T) ^ 8 := by
          have h1 : (1 : ℝ) ≤ (L_2 T) ^ 6 := one_le_pow₀ (by linarith only [hL2_huge])
          have h2 : (L_2 T) ^ 8 = (L_2 T) ^ 2 * (L_2 T) ^ 6 := by ring
          nlinarith only [hL2_ge, h1, h2]
        linarith only [hP0R, hfl, hterm, hL6]
      have h1 : (bfhP0 c T : ℝ) ^ 2 ≤ ((L_2 T) ^ 8) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hP0_le 2
      have h2 : ((L_2 T) ^ 8) ^ 2 ≤ (L_2 T) ^ 31 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num)
      change (bfhP0 c T : ℝ) ^ 2 ≤ L_T T; linarith only [h1, h2, hL2_31]
    have hsumP0 : ∑ p ∈ primesUpTo (bfhP0 c T), Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤ (bfhP0 c T : ℝ) ^ 2 := by
      have hcard : ((primesUpTo (bfhP0 c T)).card : ℝ) ≤ (bfhP0 c T : ℝ) := by
        have hsub : primesUpTo (bfhP0 c T) ⊆ Finset.Icc 1 (bfhP0 c T) := fun p hp =>
          Finset.mem_Icc.mpr ⟨(mem_primesUpTo.mp hp).2.one_le, (mem_primesUpTo.mp hp).1⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
      calc ∑ p ∈ primesUpTo (bfhP0 c T), Real.log (p : ℝ) / Real.sqrt (p : ℝ)
          ≤ ∑ _p ∈ primesUpTo (bfhP0 c T), (bfhP0 c T : ℝ) := Finset.sum_le_sum fun p hp => by
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (mem_primesUpTo.mp hp).2.pos
            have hp_le : (p : ℝ) ≤ (bfhP0 c T : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1
            have hsq1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by rw [Real.le_sqrt zero_le_one hp_pos.le]; exact_mod_cast (mem_primesUpTo.mp hp).2.one_le
            have hlog_le : Real.log (p : ℝ) ≤ (p : ℝ) := by linarith [Real.log_le_sub_one_of_pos hp_pos]
            exact (div_le_self (Real.log_nonneg (by exact_mod_cast (mem_primesUpTo.mp hp).2.one_le)) hsq1).trans (hlog_le.trans hp_le)
        _ = ((primesUpTo (bfhP0 c T)).card : ℝ) * (bfhP0 c T : ℝ) := by simp
        _ ≤ (bfhP0 c T : ℝ) ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
    have hnum : 1280 * Real.log (2 * (max (X_Q * N_prod) N_prod : ℝ)) +
        ∑ p ∈ primesUpTo (bfhP0 c T), Real.log (p : ℝ) / Real.sqrt (p : ℝ) ≤ 1281 * Real.log T := by
      linarith only [hlog_max, hsumP0, hP0_sq]
    have hmul := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ 8 / Real.log T)
    have hcan : (8 / Real.log T) * (1281 * Real.log T) = 10248 := by field_simp [hlogT_pos.ne']; ring
    linarith only [hmul, hcan]
  refine ⟨hstep, hP0_sum, ?_⟩
  have hsingle : ∀ m : Fin ℓ,
      ∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
        (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖ ≤
      (bfhAj c j T / 2) * (beta_j (m.1 + 1) T * Real.log T) *
        ∑ p ∈ bfhBlockS c B_bd T j ℓ m, (1 : ℝ) / (p : ℝ) := fun m => by
    have hTm_pos : 0 < T_j (m.1 + 1) T := lt_of_lt_of_le (Real.exp_pos 6) (T_j_ge_exp6 hT200 (by omega)).1
    calc _ ≤ ∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
            ((bfhAj c j T / 2) * (beta_j (m.1 + 1) T * Real.log T)) * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum fun p hp => by
            have hpS := (Finset.mem_filter.mp hp).1
            have hmem := mem_primesUpTo.mp (bfhBlockS_subset_primesUpTo m hpS)
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hmem.2.pos
            have hp_le : (p : ℝ) ≤ T_j (m.1 + 1) T := le_trans (by exact_mod_cast hmem.1) (Nat.floor_le hTm_pos.le)
            have hlogp : Real.log (p : ℝ) ≤ beta_j (m.1 + 1) T * Real.log T := by
              have := Real.log_le_log hp_pos hp_le; unfold T_j at this; rwa [Real.log_rpow hT_pos] at this
            have h1 := mul_le_mul (div_le_div_of_nonneg_right hlogp (Real.sqrt_nonneg (p : ℝ))) (hv_le m p hpS) (norm_nonneg _)
              (div_nonneg (mul_nonneg (beta_j_pos (j := m.1 + 1) hT200).le hlogT_pos.le) (Real.sqrt_nonneg (p : ℝ)))
            refine h1.trans_eq ?_; rw [div_mul_div_comm, Real.mul_self_sqrt hp_pos.le]; ring
      _ = ((bfhAj c j T / 2) * (beta_j (m.1 + 1) T * Real.log T)) *
            ∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p), (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
          (by have := (z_bfh_bounds hθ hθ1 hθ_gt hT200 (hℓ1.trans hℓj) hjK).1; have := beta_j_pos (j := m.1 + 1) hT200; unfold bfhAj; positivity)
  have hm0 : (8 / Real.log T) *
      ((∑ p ∈ (bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩).filter (fun p => bfhP0 c T < p),
        (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖) *
      (800 * (bfhDelta T ℓ ⟨0, by omega⟩) ^ 12)) ≤ 1 / 2 := by
    have hS0_sum : ∑ p ∈ bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩, (1 : ℝ) / (p : ℝ) ≤ 2 * L_2 T := by
      have hT1_ge4 : 4 ≤ T_j 1 T := by
        have h1 := (T_j_ge_exp6 hT200 le_rfl).1; have h2 : (4 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
        linarith only [h1, h2]
      have hm := (abs_le.mp (mertens_second_approx hT1_ge4)).2
      have hsub : bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩ ⊆ (Finset.Icc 1 ⌊T_j 1 T⌋₊).filter Nat.Prime := fun p hp => by
        have hmem := mem_primesUpTo.mp (bfhBlockS_subset_primesUpTo ⟨0, by omega⟩ hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmem.2.one_le, hmem.1⟩, hmem.2⟩
      have hlog1 : Real.log (Real.log (T_j 1 T)) ≤ L_2 T := by
        have h1 : Real.log (T_j 1 T) ≤ Real.log T := by
          unfold T_j beta_j; simp only [Nat.sub_self, pow_zero, one_mul]; rw [Real.log_rpow hT_pos]
          exact mul_le_of_le_one_left hlogT_pos.le (by linarith [(beta0_pos_and_le hT200).2])
        exact Real.log_le_log (lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT200 le_rfl).2.2) h1
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hsub fun _ _ _ => by positivity
      linarith only [hle, hm, hlog1, hL2_huge]
    have hAj_lt : bfhAj c j T ≤ L_2 T := by
      have hz := (z_bfh_bounds hθ hθ1 hθ_gt hT200 (hℓ1.trans hℓj) hjK).2.2.1
      have h1 : 4 * M_cB ≤ L_2 T / 2 := by
        have hM4 : M_cB ≤ M_cB ^ 4 := by simpa using pow_le_pow_right₀ (by linarith only [hMcB_ge100]) (by norm_num : 1 ≤ 4)
        have hM4_nn : 0 ≤ M_cB ^ 4 := by positivity
        linarith only [hM4, hM4_nn, hMcB_le_L2]
      have h2 : 120 * L_3 T ≤ L_2 T / 2 := by
        have h1' : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
        have h2' : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
        nlinarith only [h1', h2', hL3_ge200, hL3_le]
      unfold bfhAj; dsimp only [M_cB] at h1; linarith [abs_nonneg (Real.log (1 / c)), hB60, hS1Ac_pos, hz, h1, h2]
    have hΔ0_12 : (bfhDelta T ℓ ⟨0, by omega⟩) ^ 12 = (200 : ℝ) ^ 12 * (L_2 T) ^ 6 := by
      unfold bfhDelta; simp only [↓reduceIte, mul_pow]
      rw [show Real.sqrt (L_2 T) ^ 12 = (Real.sqrt (L_2 T) ^ 2) ^ 6 by ring, Real.sq_sqrt hL2_pos.le]
    have hb1 : beta_j 1 T = ((L_2 T) ^ 30)⁻¹ := by
      unfold beta_j beta0; simp only [Nat.sub_self, pow_zero, one_mul]; rw [Real.rpow_neg hL2_pos.le]; norm_cast
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((hsingle ⟨0, by omega⟩).trans
      (mul_le_mul_of_nonneg_left hS0_sum (by have := (z_bfh_bounds hθ hθ1 hθ_gt hT200 (hℓ1.trans hℓj) hjK).1; have := beta_j_pos (j := 1) hT200; unfold bfhAj; positivity)))
      (by positivity : 0 ≤ 800 * (bfhDelta T ℓ ⟨0, by omega⟩) ^ 12)) (by positivity : 0 ≤ 8 / Real.log T)
    refine h2.trans ?_; rw [hΔ0_12, hb1]
    have hcan : (8 / Real.log T) * ((bfhAj c j T / 2) * (((L_2 T) ^ 30)⁻¹ * Real.log T) * (2 * L_2 T) *
        (800 * ((200 : ℝ) ^ 12 * (L_2 T) ^ 6))) = (6400 * (200 : ℝ) ^ 12) * bfhAj c j T * ((L_2 T) ^ 23)⁻¹ := by
      field_simp [hlogT_pos.ne', hL2_pos.ne']; ring
    rw [hcan]
    have hL22 : (6400 * (200 : ℝ) ^ 12) * L_2 T * ((L_2 T) ^ 23)⁻¹ ≤ 1 / 2 := by
      have hsim : (6400 * (200 : ℝ) ^ 12) * L_2 T * ((L_2 T) ^ 23)⁻¹ = (6400 * (200 : ℝ) ^ 12) / (L_2 T) ^ 22 := by
        field_simp [hL2_pos.ne']
      rw [hsim, div_le_iff₀ (by positivity)]
      have hpow : (10 ^ 26 : ℝ) ^ 2 ≤ (L_2 T) ^ 2 := pow_le_pow_left₀ (by positivity) hL2_huge 2
      have hpow22 : (L_2 T) ^ 2 ≤ (L_2 T) ^ 22 := pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num)
      norm_num at hpow ⊢; linarith only [hpow, hpow22]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAj_lt (by positivity)) (by positivity)).trans hL22
  have hrest : (8 / Real.log T) * ∑ m ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
      (∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
        (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖) *
      (800 * (bfhDelta T ℓ m) ^ 12) ≤ 1 / 2 := by
    rw [Finset.mul_sum]
    have hterm : ∀ m ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
        (8 / Real.log T) * ((∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
          (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖) * (800 * (bfhDelta T ℓ m) ^ 12)) ≤
        10 ^ 9 * (100 + 4 * |Real.log (1 / c)|) * (beta_j (m.1 + 1) T) ^ (4 / 5 : ℝ) := fun m hm => by
      have hm0 : m.1 ≠ 0 := by intro h; exact (Finset.mem_erase.mp hm).1 (Fin.ext h)
      have hb_pos := beta_j_pos (j := m.1 + 1) hT200
      have hS_eq : bfhBlockS c B_bd T j ℓ m = primeIoc (T_j m.1 T) (T_j (m.1 + 1) T) := by unfold bfhBlockS; simp [hm0]
      have hsum45 : ∑ p ∈ bfhBlockS c B_bd T j ℓ m, (1 : ℝ) / (p : ℝ) ≤ 45 := by rw [hS_eq]; exact sum_inv_prime_Ioc_T_le hT200 (by omega)
      have hΔeq : bfhDelta T ℓ m = 2 * c_bfh (m.1 + 1) T := by unfold bfhDelta; simp [hm0]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((hsingle m).trans
        (mul_le_mul_of_nonneg_left hsum45 (by have := (z_bfh_bounds hθ hθ1 hθ_gt hT200 (hℓ1.trans hℓj) hjK).1; unfold bfhAj; positivity)))
        (by positivity : 0 ≤ 800 * (bfhDelta T ℓ m) ^ 12)) (by positivity : 0 ≤ 8 / Real.log T)
      refine h1.trans ?_; rw [hΔeq, mul_pow]
      have hcan : (8 / Real.log T) * ((bfhAj c j T / 2) * (beta_j (m.1 + 1) T * Real.log T) * 45 *
          (800 * (2 ^ 12 * (c_bfh (m.1 + 1) T) ^ 12))) =
          (4 * 45 * 800 * 2 ^ 12) * bfhAj c j T * (beta_j (m.1 + 1) T * (c_bfh (m.1 + 1) T) ^ 12) := by
        field_simp [hlogT_pos.ne']; ring
      rw [hcan]
      have hbc12 : beta_j (m.1 + 1) T * (c_bfh (m.1 + 1) T) ^ 12 = (beta_j (m.1 + 1) T) ^ (13 / 15 : ℝ) := by
        calc beta_j (m.1 + 1) T * (c_bfh (m.1 + 1) T) ^ 12
            = (beta_j (m.1 + 1) T) ^ (1 : ℝ) * (beta_j (m.1 + 1) T) ^ (-(2 / 15 : ℝ)) := by
              unfold c_bfh; rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le, Real.rpow_one]; norm_num
          _ = (beta_j (m.1 + 1) T) ^ (13 / 15 : ℝ) := by rw [← Real.rpow_add hb_pos]; norm_num
      rw [hbc12]
      have hzj_le : z_bfh j T ≤ z_bfh (m.1 + 1) T := by
        unfold z_bfh; exact Real.log_le_log (by have := beta_j_pos (j := j) hT200; positivity)
          (one_div_le_one_div_of_le hb_pos (beta_j_mono (by have := m.2; omega) hT200))
      have hzm_le : z_bfh (m.1 + 1) T ≤ 15 * (beta_j (m.1 + 1) T) ^ (-(1 / 15 : ℝ)) := by
        have h1' : z_bfh (m.1 + 1) T = 15 * Real.log ((beta_j (m.1 + 1) T) ^ (-(1 / 15 : ℝ))) := by
          unfold z_bfh; rw [one_div, Real.log_inv, Real.log_rpow hb_pos]; ring
        rw [h1']; linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hb_pos (-(1 / 15 : ℝ)))]
      have hAj_b : bfhAj c j T * (beta_j (m.1 + 1) T) ^ (13 / 15 : ℝ) ≤
          (100 + 4 * |Real.log (1 / c)|) * (beta_j (m.1 + 1) T) ^ (4 / 5 : ℝ) := by
        have hb_le1 : beta_j (m.1 + 1) T ≤ 1 := (beta_j_le_theta hθ hθ_gt hT200 (by have := m.2; omega)).trans (by linarith only [hθ1])
        have hr1 : (beta_j (m.1 + 1) T) ^ (13 / 15 : ℝ) ≤ (beta_j (m.1 + 1) T) ^ (4 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hb_pos hb_le1 (by norm_num)
        have hr2 : (beta_j (m.1 + 1) T) ^ (-(1 / 15 : ℝ)) * (beta_j (m.1 + 1) T) ^ (13 / 15 : ℝ) =
            (beta_j (m.1 + 1) T) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hb_pos]; norm_num
        have hAj_bd : bfhAj c j T ≤ (40 + 4 * |Real.log (1 / c)|) + 60 * (beta_j (m.1 + 1) T) ^ (-(1 / 15 : ℝ)) := by
          unfold bfhAj; linarith only [hzj_le, hzm_le]
        have hmul := mul_le_mul_of_nonneg_right hAj_bd (Real.rpow_nonneg hb_pos.le (13 / 15 : ℝ))
        rw [add_mul, mul_assoc 60, hr2] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ 40 + 4 * |Real.log (1 / c)|)
        linarith only [hmul, hmul2]
      have hnum : (4 * 45 * 800 * 2 ^ 12 : ℝ) ≤ 10 ^ 9 := by norm_num
      have hr_nn : 0 ≤ (100 + 4 * |Real.log (1 / c)|) * (beta_j (m.1 + 1) T) ^ (4 / 5 : ℝ) := by positivity
      nlinarith only [hAj_b, hnum, hr_nn]
    have hbℓ_le : beta_j ℓ T ≤ (1 / K_sh) ^ 2 := (beta_j_le_theta hθ hθ_gt hT200 (hℓj.trans hjK)).trans hθ_sh
    have hb45 : (beta_j ℓ T) ^ (4 / 5 : ℝ) ≤ 1 / K_sh := by
      have h1 : (beta_j ℓ T) ^ (4 / 5 : ℝ) ≤ (beta_j ℓ T) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (beta_j_pos hT200) (by linarith [beta_j_le_theta hθ hθ_gt hT200 (hℓj.trans hjK), hθ1]) (by norm_num)
      have h2 : (beta_j ℓ T) ^ (1 / 2 : ℝ) ≤ ((1 / K_sh) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (beta_j_pos hT200).le hbℓ_le (by norm_num)
      have h3 : ((1 / K_sh) ^ 2) ^ (1 / 2 : ℝ) = 1 / K_sh := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by dsimp only [K_sh]; positivity)]
      linarith only [h1, h2, h3]
    calc _ ≤ ∑ m ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
            10 ^ 9 * (100 + 4 * |Real.log (1 / c)|) * (beta_j (m.1 + 1) T) ^ (4 / 5 : ℝ) := Finset.sum_le_sum hterm
      _ = 10 ^ 9 * (100 + 4 * |Real.log (1 / c)|) *
            ∑ m ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (beta_j (m.1 + 1) T) ^ (4 / 5 : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 10 ^ 9 * (100 + 4 * |Real.log (1 / c)|) * (4000 * (1 / K_sh)) :=
          mul_le_mul_of_nonneg_left ((sum_erase_beta_j_rpow_le hT200 (by norm_num) hℓ1).trans
            (mul_le_mul_of_nonneg_left hb45 (by norm_num))) (by positivity)
      _ = 4 * 10 ^ 12 * (100 + 4 * |Real.log (1 / c)|) / (10 ^ 15 * (100 + 4 * |Real.log (1 / c)|)) := by dsimp only [K_sh]; ring
      _ = 4 / 1000 := by field_simp [(by positivity : (100 + 4 * |Real.log (1 / c)|) ≠ 0)]; ring
      _ ≤ 1 / 2 := by norm_num
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ℓ)), mul_add]
  linarith only [hm0, hrest]

/-- Master parameter, degree (`N_prod ≤ T^{1/100}`), `P₀`, and prime-shift derivative bounds
for `BFHProp51` (with `θ₀` depending only on `c`, and `T_v` depending on `c, B_bd, θ`). -/
lemma bfh_length_and_shift_bounds (c B_bd : ℝ) (hc : 0 < c) (hB60 : 60 ≤ B_bd) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∃ T_v : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T_v ∧
          ∀ {T δ : ℝ}, T_v ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
            ∀ {ℓ j : ℕ}, 1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
              beta0 T ≤ θ ∧
              bfhPcut c B_bd j T ≤ T_j 1 T ∧
              ((3 / 4 : ℝ) * L_delta δ ≤
                Real.log (min (1 / (4 * δ)) (Real.log (T_j 1 T) / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T))) -
                  Real.log (Real.log (bfhPcut c B_bd j T))) ∧
              (∀ i : Fin ℓ, 10 ≤ bfhDelta T ℓ i ∧ 1 ≤ bfhX c T B_bd ℓ i ∧ 0 ≤ bfhA T ℓ i) ∧
              (∑ i : Fin ℓ, 6 * (bfhDelta T ℓ i) ^ (-3 : ℤ) ≤ 1 / 2) ∧
              ((∏ i : Fin ℓ, ((bfhBlockB T ℓ i) ^ 2) ^ (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree : ℝ) ≤
                T ^ (1 / 100 : ℝ)) ∧
              (∀ i : Fin ℓ, ∀ p ∈ bfhBlockS c B_bd T j ℓ i, bfhP0 c T < p →
                2 * ‖bfhV T δ j p‖ ≤ (1 / 2 : ℝ) * (bfhDelta T ℓ i) ^ (-4 : ℤ)) ∧
              (∀ X_Q : ℕ, (X_Q : ℝ) ≤ T ^ (1 / 4 : ℝ) →
                let N_prod := ∏ i : Fin ℓ, ((bfhBlockB T ℓ i) ^ 2) ^ (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree
                (8 / Real.log T) * (1280 * Real.log (2 * (max (X_Q * N_prod) N_prod : ℝ)) +
                  ∑ p ∈ primesUpTo (bfhP0 c T), Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤ 20000) ∧
              ((8 / Real.log T) * ∑ m : Fin ℓ,
                (∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
                  (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖) *
                (800 * (bfhDelta T ℓ m) ^ 12) ≤ 1) := by
  set K_len : ℝ := (10 ^ 8 : ℝ) ^ 3 * ((16 + 2 * |Real.log (1 / c)|) ^ 2 + 10)
  set K_sh : ℝ := 10 ^ 15 * (100 + 4 * |Real.log (1 / c)|)
  set θ₀ : ℝ := min (Real.exp (-450)) (min ((1 / K_len) ^ 2) ((1 / K_sh) ^ 2))
  have hθ₀_pos : 0 < θ₀ := by dsimp only [θ₀, K_len, K_sh]; positivity
  have hθ₀_le : θ₀ ≤ 1 / 10 := by
    refine (min_le_left _ _).trans ?_; rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (450 : ℝ)])
  refine ⟨θ₀, hθ₀_pos, hθ₀_le, fun θ hθ hθ_le => ?_⟩
  have hθ1 : θ ≤ 1 / 10 := hθ_le.trans hθ₀_le
  set L_req : ℝ := max (1 / θ) ((10 ^ 10 : ℝ) ^ 5 * (B_bd + bfhMaxS1Ac c + |Real.log (1 / c)| + 100) ^ 4)
  set T_v : ℝ := max (Real.exp (Real.exp (Real.exp 200))) (Real.exp (Real.exp L_req))
  refine ⟨T_v, le_max_left _ _, fun {T δ} hT hδ_lo hδ_hi hδ_ub {ℓ j} hℓ1 hℓj hjK => ?_⟩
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
  have hM_ge : (10 ^ 10 : ℝ) ^ 5 * (B_bd + bfhMaxS1Ac c + |Real.log (1 / c)| + 100) ^ 4 ≤ L_2 T :=
    (le_max_right _ _).trans hL2_ge
  obtain ⟨hPcut_le_T1, hlog_gap⟩ := bfh_len_Pcut_and_gap hc hB60 hθ hθ1 hθ_gt hT200 hM_ge hδ_lo hδ_hi (hℓ1.trans hℓj) hjK
  obtain ⟨hparams, hsumΔ⟩ := bfh_len_params_and_sumΔ hB60 hθ hθ1 (hθ_le.trans (min_le_left _ _)) hθ_gt hT200 hℓ1 (hℓj.trans hjK)
  have hN_prod := bfh_len_Nprod_le hB60 hθ hθ1 (hθ_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hθ_gt hT200 hM_ge hℓ1 (hℓj.trans hjK) hparams
  obtain ⟨hstep, hP0_sum, hderiv_sum⟩ := bfh_len_shift_bounds hc hB60 hθ hθ1
    (hθ_le.trans ((min_le_right _ _).trans (min_le_right _ _))) hθ_gt hT200 hM_ge hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK hPcut_le_T1 hparams hN_prod
  exact ⟨hθ_gt, hPcut_le_T1, hlog_gap, hparams, hsumΔ, hN_prod, hstep, hP0_sum, hderiv_sum⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_length_and_shift_bounds` yields explicit `θ₀ ∈ (0, 1/10]` for `c = 1, B_bd = 60`. -/
example : ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 := by
  obtain ⟨θ₀, h1, h2, _⟩ := bfh_length_and_shift_bounds 1 60 one_pos le_rfl
  exact ⟨θ₀, h1, h2⟩

end MicroWindow.LargeLambda
