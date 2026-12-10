/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.SeamBSplit
import Mathlib.Tactic

/-!
# companion Seam (b) — `Q_sq` and `Q_0` Block Markov Bounds (`SeamBBlockBounds`)

100% pure-Mathlib `Q_sq` and `Q_0` block Markov bounds for **Proposition 3.4 / Seam (b)**
(`S01` Prop. 3.1, upgraded BFH Lemmas 6.3–6.4, `this-series`, Wave 2A-2):
1. `seam_b_Qsq_prob_le`: prime-square block `(T_ℓ, √x]` (`q = 1`, yields `≤ C σ⁻¹ exp(-u²/(2σ²) - 10 W)`).
2. `seam_b_Q0_prob_le`: first prime block `(T_ℓ, T^{1/W}]` (`q_0 = ⌊a_ℓ W⌋₊`, yields `≤ C σ⁻¹ exp(-u²/(2σ²) - 10 W)`).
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

/-- **`Q_sq` Block Bound (`q = 1`, `P_cont` & `P_disc`):**
Since `T_ℓ ≥ T_1 ≥ exp(L_2^{10}) ≫ exp(100 W)`, even `q = 1` gives `≤ C σ⁻¹ exp(-u²/(2σ²) - 10 W)`! -/
lemma seam_b_Qsq_prob_le {C B C0 T δ V u W M_val : ℝ} {ℓ j J : ℕ}
    (hC : 0 ≤ C) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hT : 12 ≤ T)
    (hL2_26 : (10 ^ 26 : ℝ) ≤ L_2 T) (_hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hδ_pos : 0 < δ) (hC1'_L2 : (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / 1)|) ≤ L_2 T)
    (hℓ1 : 1 ≤ ℓ) (hW_pos : 0 < W) (hW_ub : W ≤ (B + C0 + 5) * L_2 T)
    (hJ_ge10 : 10 ≤ J) (hJ_le_logW : (J : ℝ) ≤ Real.log W) (hJ_div_W : (J : ℝ) / W ≤ 1 / 2)
    (hM_ge10 : 10 ≤ M_val) (hZ_2J : Z_lam (δ * Real.log (T ^ ((J : ℝ) / W))) ≤ 2 * (J : ℝ))
    (hT1_ge2 : 2 ≤ T_j 1 T) (ha_half : 1 / 2 ≤ a_ell (100 * (B + C0 + 10)) ℓ T)
    (hE_prop32 : ∀ {X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q_c : ℕ → ℂ},
      1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ (a_ell (100 * (B + C0 + 10)) ℓ T) →
      (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactors ⊆ S_Q) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactorsList.length = q₀) →
      E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ∧
      E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) :
    let x := T ^ ((J : ℝ) / W)
    let w₀ := W * M_val / (4 * (J : ℝ))
    let E_sq := G_ell_j V T δ ℓ j u ∩ {t | w₀ / 8 < ‖∑ p ∈ primeIoc (T_j ℓ T) (Real.sqrt x),
      (c_primeSq x δ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))) * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖}
    P_cont T E_sq ≤ C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W) ∧
    P_disc T E_sq ≤ C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W) := by
  intro x w₀ E_sq
  have hT_pos : 0 < T := by linarith only [hT]
  have hLT_pos : 0 < L_T T := Real.log_pos (by linarith only [hT])
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hw₀_pos : 0 < w₀ := div_pos (mul_pos hW_pos (by linarith only [hM_ge10])) (by positivity)
  set P := primeIoc (T_j ℓ T) (Real.sqrt x)
  set γ : ℕ → ℂ := fun p => c_primeSq x δ p * (((p : ℝ) : ℂ) ^ (-1 : ℂ))
  by_cases hP_empty : P = ∅
  · have hE_em : E_sq = ∅ := by
      have hP_empty' : primeIoc (T_j ℓ T) (Real.sqrt x) = ∅ := hP_empty
      ext t; simp only [E_sq, hP_empty', Finset.sum_empty, norm_zero, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and, not_lt]; intro _; linarith only [hw₀_pos]
    rw [hE_em]
    have hpc : P_cont T ∅ = 0 := by simp [P_cont]
    have hpd : P_disc T ∅ = 0 := by simp [P_disc]
    rw [hpc, hpd]; constructor <;> positivity
  · have hP_ne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP_empty
    set X_P : ℕ := ⌊Real.sqrt x⌋₊
    have hXP1 : 1 ≤ X_P := by
      obtain ⟨p, hp⟩ := hP_ne
      exact (primeIoc_prime _ _ p hp).one_le.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hP_le : ∀ p ∈ P, p ≤ X_P := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hP_gt : ∀ p ∈ P, Nat.Prime p ∧ T_j ℓ T < (p : ℝ) := fun p hp =>
      ⟨primeIoc_prime _ _ p hp, lt_of_lt_of_le (Nat.lt_floor_add_one _) (by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; exact_mod_cast this)⟩
    have hXP2_le : ((X_P ^ (2 * 1) : ℕ) : ℝ) ≤ T ^ (a_ell (100 * (B + C0 + 10)) ℓ T) := by
      push_cast
      have h1 : (X_P : ℝ) ^ 2 ≤ x := by
        have hfl : (X_P : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
        calc (X_P : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
          _ = x := Real.sq_sqrt (Real.rpow_nonneg hT_pos.le _)
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT]) (hJ_div_W.trans ha_half))
    have hE := fun (q_c : ℕ → ℂ) hsupp hhom => hE_prop32 (X_Q := X_P ^ (2 * 1)) (q₀ := 2 * 1) (S_Q := P) (q_c := q_c)
      (Nat.one_le_pow _ _ hXP1) hXP2_le hP_gt hsupp hhom
    have hmk := prop32_G_ell_j_primeSq_block_prob_of_bound (C := C) (T := T) (δ := δ) (V := V) (u := u)
      (lam_th := w₀ / 8) (ℓ := ℓ) (j := j) (X_P := X_P) (q := 1) (P := P) (γ := γ)
      hT_pos (by positivity) hC (fun p hp => (hP_gt p hp).1) hXP1 hP_le
      (fun q_c h1 h2 => (hE q_c h1 h2).1) (fun q_c h1 h2 => (hE q_c h1 h2).2)
    have hTℓ_ge2 : 2 ≤ T_j ℓ T := hT1_ge2.trans (T_j_mono hℓ1 (by linarith only [hT]) hL2_pos)
    have hTℓ_le_sqrtx : T_j ℓ T ≤ Real.sqrt x := by
      obtain ⟨p, hp⟩ := hP_ne
      have hpX : (p : ℝ) ≤ (X_P : ℝ) := by exact_mod_cast hP_le p hp
      exact (hP_gt p hp).2.le.trans (hpX.trans (Nat.floor_le (Real.sqrt_nonneg x)))
    have hvar_le : ∑ p ∈ P, ‖γ p‖ ^ 2 ≤ 32 * (J : ℝ) ^ 2 / T_j ℓ T := by
      have hterm : ∀ p ∈ P, ‖γ p‖ ^ 2 ≤ (16 * (J : ℝ) ^ 2) * ((1 : ℝ) / (p : ℝ) ^ 2) := fun p hp => by
        have hpr := primeIoc_prime _ _ p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        have hpsq_le : (p : ℝ) ^ 2 ≤ x := by
          have hpX : (p : ℝ) ≤ (X_P : ℝ) := by exact_mod_cast hP_le p hp
          have h1 : (p : ℝ) ≤ Real.sqrt x := hpX.trans (Nat.floor_le (Real.sqrt_nonneg x))
          calc (p : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ hp_pos.le h1 2
            _ = x := Real.sq_sqrt (Real.rpow_nonneg hT_pos.le _)
        have hb := abs_b_delta_prime_sq_le hpr hpsq_le hδ_pos
        have hx_gt1 : 1 < x := by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
          nlinarith only [hp2, hpsq_le]
        have hLx_pos : 0 < Real.log x := Real.log_pos hx_gt1
        have hu_nn : 0 ≤ 2 * Real.log (p : ℝ) / Real.log x :=
          div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hpr.one_le))) hLx_pos.le
        have hu_le1 : 2 * Real.log (p : ℝ) / Real.log x ≤ 1 := by
          rw [div_le_one hLx_pos]
          have := Real.log_le_log (pow_pos hp_pos 2) hpsq_le
          rw [Real.log_pow] at this; push_cast at this; exact this
        have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos hLx_pos)
        have hb_le : |b_delta (p ^ 2) x δ| ≤ 4 * (J : ℝ) := by
          have hprod : (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) ≤ 1 := by
            nlinarith only [hu_nn, hu_le1]
          have h1 : (2 * Real.log (p : ℝ) / Real.log x) * (1 - 2 * Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) ≤ 2 * (J : ℝ) :=
            (mul_le_of_le_one_left hZ_nn hprod).trans hZ_2J
          have hJ10 : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge10
          linarith only [hb, hu_le1, h1, hJ10]
        have hc_norm : ‖c_primeSq x δ p‖ ≤ 4 * (J : ℝ) := by
          unfold c_primeSq
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _)]
          have hp2δ : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith only [hδ_pos])
          exact (mul_le_of_le_one_right (abs_nonneg _) hp2δ).trans hb_le
        have hγ_norm : ‖γ p‖ ≤ 4 * (J : ℝ) / (p : ℝ) := by
          dsimp only [γ]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
          simp only [neg_re, one_re, Real.rpow_neg_one, ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right hc_norm hp_pos.le
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hγ_norm 2
        rw [div_pow, mul_pow] at hsq
        linarith only [hsq, show (4 : ℝ) ^ 2 * (J : ℝ) ^ 2 / (p : ℝ) ^ 2 = (16 * (J : ℝ) ^ 2) * (1 / (p : ℝ) ^ 2) by ring]
      calc ∑ p ∈ P, ‖γ p‖ ^ 2 ≤ ∑ p ∈ P, (16 * (J : ℝ) ^ 2) * ((1 : ℝ) / (p : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ = (16 * (J : ℝ) ^ 2) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (16 * (J : ℝ) ^ 2) * (2 / T_j ℓ T) := mul_le_mul_of_nonneg_left (sum_inv_prime_sq_Ioc_le hTℓ_ge2 hTℓ_le_sqrtx) (by positivity)
        _ = 32 * (J : ℝ) ^ 2 / T_j ℓ T := by ring
    have hfac_le : (Nat.factorial 1 : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ 1 / (w₀ / 8) ^ (2 * 1) ≤ Real.exp (-10 * W) := by
      simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, mul_one]
      have hlogTℓ : (L_2 T) ^ 10 ≤ Real.log (T_j ℓ T) := by
        have h1 : Real.log (T_j 1 T) ≤ Real.log (T_j ℓ T) :=
          Real.log_le_log (T_j_pos 1 hT_pos) (T_j_mono hℓ1 (by linarith only [hT]) hL2_pos)
        rw [log_T_j le_rfl hT_pos, β_j_one] at h1; unfold beta0 at h1
        rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast,
          ← div_eq_inv_mul] at h1
        have h40 := L2_pow40_le_LT hLT_pos hL2_26
        have hdiv : (L_2 T) ^ 10 ≤ L_T T / (L_2 T) ^ 30 := by rw [le_div_iff₀ (pow_pos hL2_pos 30), ← pow_add]; exact h40
        exact hdiv.trans h1
      have hJ_le_W : (J : ℝ) ≤ W := hJ_le_logW.trans ((Real.log_le_sub_one_of_pos hW_pos).trans (by linarith))
      have hw₀_ge1 : 1 ≤ w₀ := by
        dsimp only [w₀]; rw [one_le_div (by positivity)]
        have hm := mul_le_mul hJ_le_W (by linarith only [hM_ge10] : (4 : ℝ) ≤ M_val) (by norm_num) hW_pos.le
        linarith only [hm]
      have hratio : (∑ p ∈ P, ‖γ p‖ ^ 2) / (w₀ / 8) ^ 2 ≤ 2048 * (J : ℝ) ^ 2 / T_j ℓ T := by
        have h1 : (1 / 64 : ℝ) ≤ (w₀ / 8) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) (by linarith only [hw₀_ge1] : (1 / 8 : ℝ) ≤ w₀ / 8) 2
          linarith only [this]
        have h2 : (∑ p ∈ P, ‖γ p‖ ^ 2) / (w₀ / 8) ^ 2 ≤ (32 * (J : ℝ) ^ 2 / T_j ℓ T) / (1 / 64 : ℝ) :=
          div_le_div₀ (by positivity) hvar_le (by norm_num) h1
        linarith only [h2, show (32 * (J : ℝ) ^ 2 / T_j ℓ T) / (1 / 64 : ℝ) = 2048 * (J : ℝ) ^ 2 / T_j ℓ T by ring]
      refine hratio.trans ?_
      rw [div_le_iff₀ (T_j_pos ℓ hT_pos), ← Real.exp_log (T_j_pos ℓ hT_pos), ← Real.exp_add]
      have hBC : B + C0 + 5 ≤ L_2 T := by
        have h1 : B + C0 + 5 ≤ (100 * (B + C0 + 10)) ^ 12 :=
          (by linarith only [hB, hC0] : B + C0 + 5 ≤ 100 * (B + C0 + 10)).trans
            (le_self_pow₀ (by linarith only [hB, hC0]) (by decide))
        have hlog1 : (1 : ℝ) + |Real.log (1 / 1)| = 1 := by simp
        rw [hlog1, mul_one] at hC1'_L2; exact h1.trans hC1'_L2
      have hW_L2sq : W ≤ (L_2 T) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hBC hL2_pos.le; rw [← sq] at hm; exact hW_ub.trans hm
      have h10W : 10 * W ≤ (1 / 2 : ℝ) * (L_2 T) ^ 10 := by
        have h8 : (20 : ℝ) ≤ (L_2 T) ^ 8 :=
          (by linarith only [hL2_100] : (20 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_100]) (by decide))
        have hm := mul_le_mul_of_nonneg_right h8 (sq_nonneg (L_2 T))
        rw [← pow_add] at hm; change 20 * (L_2 T) ^ 2 ≤ (L_2 T) ^ 10 at hm
        linarith only [hm, hW_L2sq]
      have h2048 : 2048 * (J : ℝ) ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * (L_2 T) ^ 10) := by
        have hJ2 : (J : ℝ) ^ 2 ≤ (L_2 T) ^ 4 := by
          have := pow_le_pow_left₀ hJ_pos.le (hJ_le_W.trans hW_L2sq) 2; rwa [← pow_mul] at this
        have h5 : 2048 * (L_2 T) ^ 4 ≤ (1 / 2 : ℝ) * (L_2 T) ^ 10 := by
          have h6 : (4096 : ℝ) ≤ (L_2 T) ^ 6 :=
            (by linarith only [hL2_26] : (4096 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_100]) (by decide))
          have hm := mul_le_mul_of_nonneg_right h6 (pow_nonneg hL2_pos.le 4)
          rw [← pow_add] at hm; change 4096 * (L_2 T) ^ 4 ≤ (L_2 T) ^ 10 at hm
          linarith only [hm]
        exact ((mul_le_mul_of_nonneg_left hJ2 (by norm_num)).trans h5).trans
          ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _))
      exact h2048.trans (Real.exp_le_exp.mpr (by linarith only [h10W, hlogTℓ]))
    have hmul_bd : C * ((Nat.factorial 1 : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ 1 / (w₀ / 8) ^ (2 * 1)) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ≤
        C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfac_le hC) (inv_nonneg.mpr (Real.sqrt_nonneg (sigma_sq_ell_j ℓ j T δ))))
        (Real.exp_pos (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))).le
      refine h1.trans_eq ?_; rw [show -(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W =
        -(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) + -10 * W by ring, Real.exp_add]; ring
    exact ⟨hmk.1.trans hmul_bd, hmk.2.trans hmul_bd⟩

/-- **`Q_0` Block Bound (`q_0 = ⌊a_ℓ W⌋₊`, `P_cont` & `P_disc`):**
Gives `≤ C σ⁻¹ exp(-u²/(2σ²) - 10 W)` via Prop. 3.2 Markov! -/
lemma seam_b_Q0_prob_le {C B C0 T δ V u W M_val : ℝ} {ℓ j J : ℕ}
    (hC : 0 ≤ C) (hT : 12 ≤ T) (hL2_pos : 0 < L_2 T) (hδ_pos : 0 < δ)
    (hℓ1 : 1 ≤ ℓ) (hW_ge : (10 ^ 50 : ℝ) ≤ W) (hJ_ge10 : 10 ≤ J)
    (hJ_le_logW : (J : ℝ) ≤ Real.log W) (hM_ge10 : 10 ≤ M_val)
    (hZ_2J : Z_lam (δ * Real.log (T ^ ((J : ℝ) / W))) ≤ 2 * (J : ℝ))
    (hT1_e6 : Real.exp 6 ≤ T_j 1 T) (hTℓ_y1 : T_j ℓ T ≤ T ^ (1 / W))
    (hz_100 : z_bfh ℓ T ≤ 100 * Real.log W)
    (ha_half : 1 / 2 ≤ a_ell (100 * (B + C0 + 10)) ℓ T)
    (ha_le1 : a_ell (100 * (B + C0 + 10)) ℓ T ≤ 1)
    (hE_prop32 : ∀ {X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q_c : ℕ → ℂ},
      1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ (a_ell (100 * (B + C0 + 10)) ℓ T) →
      (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactors ⊆ S_Q) →
      (∀ n ∈ Finset.Icc 1 X_Q, q_c n ≠ 0 → n.primeFactorsList.length = q₀) →
      E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ∧
      E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 X_Q, q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) :
    let x := T ^ ((J : ℝ) / W)
    let w₀ := W * M_val / (4 * (J : ℝ))
    let E_0 := G_ell_j V T δ ℓ j u ∩ {t | w₀ / 8 < ‖∑ p ∈ primeIoc (T_j ℓ T) (T ^ (1 / W)),
      (c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}
    P_cont T E_0 ≤ C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W) ∧
    P_disc T E_0 ≤ C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W) := by
  intro x w₀ E_0
  have hT_pos : 0 < T := by linarith only [hT]
  have hW_100 : (100 : ℝ) ≤ W := le_trans (by norm_num) hW_ge
  have hW_pos : 0 < W := by linarith only [hW_100]
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hw₀_pos : 0 < w₀ := div_pos (mul_pos hW_pos (by linarith only [hM_ge10])) (by positivity)
  set P := primeIoc (T_j ℓ T) (T ^ (1 / W))
  set γ : ℕ → ℂ := fun p => c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))
  by_cases hP_empty : P = ∅
  · have hE_em : E_0 = ∅ := by
      have hP_empty' : primeIoc (T_j ℓ T) (T ^ (1 / W)) = ∅ := hP_empty
      ext t; simp only [E_0, hP_empty', Finset.sum_empty, norm_zero, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and, not_lt]; intro _; linarith only [hw₀_pos]
    rw [hE_em]
    have hpc : P_cont T ∅ = 0 := by simp [P_cont]
    have hpd : P_disc T ∅ = 0 := by simp [P_disc]
    rw [hpc, hpd]; constructor <;> positivity
  · have hP_ne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP_empty
    set X_P : ℕ := ⌊T ^ (1 / W)⌋₊
    set q₀ : ℕ := ⌊a_ell (100 * (B + C0 + 10)) ℓ T * W⌋₊
    have hXP1 : 1 ≤ X_P := by
      obtain ⟨p, hp⟩ := hP_ne
      exact (primeIoc_prime _ _ p hp).one_le.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hP_le : ∀ p ∈ P, p ≤ X_P := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hP_gt : ∀ p ∈ P, Nat.Prime p ∧ T_j ℓ T < (p : ℝ) := fun p hp =>
      ⟨primeIoc_prime _ _ p hp, lt_of_lt_of_le (Nat.lt_floor_add_one _) (by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; exact_mod_cast this)⟩
    have hXPq_le : ((X_P ^ q₀ : ℕ) : ℝ) ≤ T ^ (a_ell (100 * (B + C0 + 10)) ℓ T) := by
      push_cast
      have h1 : (X_P : ℝ) ^ q₀ ≤ (T ^ (1 / W)) ^ q₀ :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hT_pos.le _)) q₀
      rw [← Real.rpow_natCast (T ^ (1 / W)) q₀, ← Real.rpow_mul hT_pos.le] at h1
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT]) ?_)
      have hfl : (q₀ : ℝ) ≤ a_ell (100 * (B + C0 + 10)) ℓ T * W :=
        Nat.floor_le (mul_nonneg (by linarith only [ha_half]) hW_pos.le)
      rw [one_div, inv_mul_le_iff₀ hW_pos]; linarith only [hfl]
    have hE := fun (q_c : ℕ → ℂ) hsupp hhom => hE_prop32 (X_Q := X_P ^ q₀) (q₀ := q₀) (S_Q := P) (q_c := q_c)
      (Nat.one_le_pow _ _ hXP1) hXPq_le hP_gt hsupp hhom
    have hmk := prop32_G_ell_j_prime_block_prob_of_bound (C := C) (T := T) (δ := δ) (V := V) (u := u)
      (lam_th := w₀ / 8) (ℓ := ℓ) (j := j) (X_P := X_P) (q := q₀) (P := P) (γ := γ)
      hT_pos (by positivity) hC (fun p hp => (hP_gt p hp).1) hXP1 hP_le
      (fun q_c h1 h2 => (hE q_c h1 h2).1) (fun q_c h1 h2 => (hE q_c h1 h2).2)
    have hTℓ_e6 : Real.exp 6 ≤ T_j ℓ T := hT1_e6.trans (T_j_mono hℓ1 (by linarith only [hT]) hL2_pos)
    have hlogW_ge10 : (10 : ℝ) ≤ Real.log W := by
      rw [← Real.log_exp 10]; refine Real.log_le_log (Real.exp_pos 10) ?_
      have h1 : Real.exp 10 ≤ (3 : ℝ) ^ 10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 10
      have h2 : (3 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) (by norm_num) 10
      have h3 : (10 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 50 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact h1.trans (h2.trans (h3.trans hW_ge))
    have hlogW_pos : 0 < Real.log W := by linarith only [hlogW_ge10]
    have hvar_le : ∑ p ∈ P, ‖γ p‖ ^ 2 ≤ 50000 * Real.log W := by
      have hterm : ∀ p ∈ P, ‖γ p‖ ^ 2 ≤ 225 * ((1 : ℝ) / (p : ℝ)) := fun p hp => by
        have hpr := primeIoc_prime _ _ p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        have hpX : (p : ℝ) ≤ (X_P : ℝ) := by exact_mod_cast hP_le p hp
        have hpy1 : (p : ℝ) ≤ T ^ (1 / W) := hpX.trans (Nat.floor_le (Real.rpow_nonneg hT_pos.le _))
        have hpx : (p : ℝ) ≤ x := hpy1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT])
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ J)) hW_pos.le))
        have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).2
        have hlogx_eq : Real.log x = ((J : ℝ) / W) * Real.log T := Real.log_rpow hT_pos _
        have hlogx_pos : 0 < Real.log x := by rw [hlogx_eq]; exact mul_pos (div_pos hJ_pos hW_pos) (Real.log_pos (by linarith only [hT]))
        have hu_le : Real.log (p : ℝ) / Real.log x ≤ 1 / (J : ℝ) := by
          rw [div_le_div_iff₀ hlogx_pos hJ_pos, one_mul, hlogx_eq]
          have hlp : Real.log (p : ℝ) ≤ (1 / W) * Real.log T := by
            rw [← Real.log_rpow hT_pos]; exact Real.log_le_log hp_pos hpy1
          have hm := mul_le_mul_of_nonneg_right hlp hJ_pos.le
          linarith only [hm, show (1 / W) * Real.log T * (J : ℝ) = (J : ℝ) / W * Real.log T by ring]
        have hu_nn : 0 ≤ Real.log (p : ℝ) / Real.log x :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hlogx_pos.le
        have hu_le1 : Real.log (p : ℝ) / Real.log x ≤ 1 := hu_le.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ J)) hJ_pos.le)
        have hZ_nn : 0 ≤ Z_lam (δ * Real.log x) := Z_lam_nonneg (mul_pos hδ_pos hlogx_pos)
        have hb_le15 : |b_delta p x δ| ≤ 15 := by
          have h1 : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) * Z_lam (δ * Real.log x) ≤ 4 := by
            have ha : 2 * (Real.log (p : ℝ) / Real.log x) * (1 - Real.log (p : ℝ) / Real.log x) ≤ 2 / (J : ℝ) := by
              have : Real.log (p : ℝ) / Real.log x * (1 - Real.log (p : ℝ) / Real.log x) ≤ Real.log (p : ℝ) / Real.log x := by
                nlinarith only [hu_nn, hu_le1]
              linarith only [this, hu_le, show 2 * (1 / (J : ℝ)) = 2 / (J : ℝ) by ring]
            have hm := mul_le_mul ha hZ_2J hZ_nn (by positivity)
            rwa [show 2 / (J : ℝ) * (2 * (J : ℝ)) = 4 by field_simp [hJ_pos.ne']; ring] at hm
          linarith only [hb, hu_le1, h1]
        have hc_norm : ‖c_prime x δ p‖ ≤ 15 := by
          unfold c_prime
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
          have hpδ : (p : ℝ) ^ (-δ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith only [hδ_pos])
          exact (mul_le_of_le_one_right (abs_nonneg _) hpδ).trans hb_le15
        have hγ_norm : ‖γ p‖ ^ 2 ≤ 225 * (1 / (p : ℝ)) := by
          dsimp only [γ]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, mul_pow]
          have hre : ((-(1 / 2 : ℝ) : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
          rw [hre]
          have hrpow : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (p : ℝ) := by
            rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hp_pos.le]
            norm_num; rw [Real.rpow_neg_one, ← one_div]
          rw [hrpow]; exact mul_le_mul_of_nonneg_right (by have := pow_le_pow_left₀ (norm_nonneg _) hc_norm 2; linarith only [this]) (by positivity)
        exact hγ_norm
      have hmert := HarperComb.sum_inv_prime_Ioc_le (y := T_j ℓ T) (z := T ^ (1 / W))
        ((Real.exp_le_exp.mpr (by norm_num)).trans hTℓ_e6) hTℓ_y1
      have hlogTℓ_6 : 6 ≤ Real.log (T_j ℓ T) := by
        rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hTℓ_e6
      have h32_le : 32 / Real.log (T_j ℓ T) ≤ 6 := by
        rw [div_le_iff₀ (by linarith only [hlogTℓ_6])]; linarith only [hlogTℓ_6]
      have hlog_rat : Real.log (Real.log (T ^ (1 / W)) / Real.log (T_j ℓ T)) ≤ z_bfh ℓ T := by
        rw [Real.log_rpow hT_pos, log_T_j hℓ1 hT_pos]
        have hLT_pos : 0 < L_T T := Real.log_pos (by linarith only [hT])
        have heq : (1 / W * Real.log T) / (β_j ℓ T * L_T T) = (W * β_j ℓ T)⁻¹ := by
          unfold L_T at hLT_pos ⊢; field_simp [hW_pos.ne', (β_j_pos ℓ hL2_pos).ne', hLT_pos.ne']
        rw [heq]; unfold z_bfh
        refine Real.log_le_log (inv_pos.mpr (mul_pos hW_pos (β_j_pos ℓ hL2_pos))) ?_
        rw [one_div]; exact inv_anti₀ (β_j_pos ℓ hL2_pos) (le_mul_of_one_le_left (β_j_pos ℓ hL2_pos).le (by linarith only [hW_100]))
      change ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (T ^ (1 / W)) / Real.log (T_j ℓ T)) + 32 / Real.log (T_j ℓ T) at hmert
      have hsum_inv : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 200 * Real.log W := by
        linarith only [hmert, h32_le, hlog_rat, hz_100, hlogW_ge10]
      calc ∑ p ∈ P, ‖γ p‖ ^ 2 ≤ ∑ p ∈ P, 225 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
        _ = 225 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 225 * (200 * Real.log W) := mul_le_mul_of_nonneg_left hsum_inv (by norm_num)
        _ ≤ 50000 * Real.log W := by linarith only [hlogW_pos]
    have hfac_le : (Nat.factorial q₀ : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q₀ / (w₀ / 8) ^ (2 * q₀) ≤ Real.exp (-10 * W) := by
      have hfac := factorial_le_pow_self q₀
      have hdiv_eq : ((q₀ : ℝ) ^ q₀ * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q₀) / (w₀ / 8) ^ (2 * q₀) =
          ((q₀ : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) / (w₀ / 8) ^ 2) ^ q₀ := by
        symm; rw [div_pow, mul_pow, ← pow_mul (w₀ / 8) 2 q₀]
      have hstep1 : (Nat.factorial q₀ : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q₀ / (w₀ / 8) ^ (2 * q₀) ≤
          ((q₀ : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) / (w₀ / 8) ^ 2) ^ q₀ := by
        rw [← hdiv_eq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) q₀)) (by positivity)
      have hq₀_le_W : (q₀ : ℝ) ≤ W :=
        (Nat.floor_le (mul_nonneg (by linarith only [ha_half]) hW_pos.le)).trans (mul_le_of_le_one_left hW_pos.le ha_le1)
      have hq₀_ge : (1 / 4 : ℝ) * W ≤ (q₀ : ℝ) := by
        have hfl : a_ell (100 * (B + C0 + 10)) ℓ T * W - 1 < (q₀ : ℝ) := Nat.sub_one_lt_floor _
        have h1 : (1 / 2 : ℝ) * W ≤ a_ell (100 * (B + C0 + 10)) ℓ T * W := mul_le_mul_of_nonneg_right ha_half hW_pos.le
        linarith only [hfl, h1, hW_100]
      have hbase_le : (q₀ : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) / (w₀ / 8) ^ 2 ≤ Real.exp (-40) := by
        have hw₀_lb : W / (4 * Real.log W) ≤ w₀ := by
          dsimp only [w₀]
          calc W / (4 * Real.log W) ≤ W / (4 * (J : ℝ)) :=
                div_le_div_of_nonneg_left hW_pos.le (by positivity) (by linarith only [hJ_le_logW])
            _ ≤ W * M_val / (4 * (J : ℝ)) :=
                div_le_div_of_nonneg_right (le_mul_of_one_le_right hW_pos.le (by linarith only [hM_ge10])) (by positivity)
        have hnum : (q₀ : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ≤ W * (50000 * Real.log W) :=
          mul_le_mul hq₀_le_W hvar_le (Finset.sum_nonneg fun _ _ => by positivity) hW_pos.le
        have hden : (W / (32 * Real.log W)) ^ 2 ≤ (w₀ / 8) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          have := div_le_div_of_nonneg_right hw₀_lb (by norm_num : (0 : ℝ) ≤ 8)
          linarith only [this, show W / (4 * Real.log W) / 8 = W / (32 * Real.log W) by ring]
        have h1 : (q₀ : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) / (w₀ / 8) ^ 2 ≤ 51200000 * (Real.log W) ^ 3 / W := by
          have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
          refine hdiv.trans_eq ?_; field_simp [hW_pos.ne', hlogW_pos.ne']; ring
        refine h1.trans ?_
        have hlog3 : (Real.log W) ^ 3 ≤ 1000 * W ^ ((3 : ℝ) / 10) := by
          have := pow_le_pow_left₀ hlogW_pos.le (log_le_ten_rpow_tenth hW_pos) 3
          rw [mul_pow, ← Real.rpow_natCast (W ^ ((1 : ℝ) / 10)) 3, ← Real.rpow_mul hW_pos.le] at this
          norm_num at this ⊢; exact this
        have hW710 : 51200000 * 1000 * Real.exp 40 ≤ W ^ ((7 : ℝ) / 10) := by
          have he40 : Real.exp 40 ≤ (10 : ℝ) ^ 20 := by
            have h1 : Real.exp 40 ≤ (3 : ℝ) ^ 40 := by
              rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
              exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 40
            have h2 : (3 : ℝ) ^ 40 ≤ (10 : ℝ) ^ 20 := by
              rw [show (3 : ℝ) ^ 40 = ((3 : ℝ) ^ 2) ^ 20 by rw [← pow_mul]]
              exact pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ^ 2 ≤ 10) 20
            exact h1.trans h2
          have h512 : (51200000 : ℝ) * 1000 * Real.exp 40 ≤ (10 : ℝ) ^ 35 := by
            have ha : (51200000 : ℝ) * 1000 ≤ (10 : ℝ) ^ 11 := by norm_num
            have hb : (51200000 : ℝ) * 1000 * Real.exp 40 ≤ (10 : ℝ) ^ 11 * (10 : ℝ) ^ 20 :=
              mul_le_mul ha he40 (Real.exp_pos 40).le (by positivity)
            rw [← pow_add] at hb
            exact hb.trans (pow_le_pow_right₀ (by norm_num) (by decide))
          have h10_35 : (10 : ℝ) ^ 35 ≤ W ^ ((7 : ℝ) / 10) := by
            have hpow : ((10 : ℝ) ^ 35) ^ 10 ≤ (W ^ ((7 : ℝ) / 10)) ^ 10 := by
              rw [← Real.rpow_natCast (W ^ ((7 : ℝ) / 10)) 10, ← Real.rpow_mul hW_pos.le,
                show (7 : ℝ) / 10 * (10 : ℕ) = (7 : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul,
                show 35 * 10 = 50 * 7 by decide, pow_mul]
              exact pow_le_pow_left₀ (by positivity) hW_ge 7
            by_contra hlt; push Not at hlt
            linarith only [hpow, pow_lt_pow_left₀ hlt (Real.rpow_nonneg hW_pos.le _) (by decide : 10 ≠ 0)]
          exact h512.trans h10_35
        rw [Real.exp_neg, div_le_iff₀ hW_pos, mul_comm (Real.exp 40)⁻¹, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 40)]
        calc 51200000 * (Real.log W) ^ 3 * Real.exp 40
              ≤ 51200000 * (1000 * W ^ ((3 : ℝ) / 10)) * Real.exp 40 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 (by norm_num)) (Real.exp_pos 40).le
          _ = (51200000 * 1000 * Real.exp 40) * W ^ ((3 : ℝ) / 10) := by ring
          _ ≤ W ^ ((7 : ℝ) / 10) * W ^ ((3 : ℝ) / 10) :=
                mul_le_mul_of_nonneg_right hW710 (Real.rpow_nonneg hW_pos.le _)
          _ = W := by rw [← Real.rpow_add hW_pos]; norm_num
      exact hstep1.trans ((pow_le_pow_left₀ (by positivity) hbase_le q₀).trans (by
        rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith only [hq₀_ge])))
    have hmul_bd : C * ((Nat.factorial q₀ : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q₀ / (w₀ / 8) ^ (2 * q₀)) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ≤
        C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfac_le hC) (inv_nonneg.mpr (Real.sqrt_nonneg (sigma_sq_ell_j ℓ j T δ))))
        (Real.exp_pos (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))).le
      refine h1.trans_eq ?_; rw [show -(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W =
        -(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) + -10 * W by ring, Real.exp_add]; ring
    exact ⟨hmk.1.trans hmul_bd, hmk.2.trans hmul_bd⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_inv_prime_sq_Ioc_le` at `y = 2, z = 2`. -/
example : ∑ p ∈ primeIoc 2 2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / 2 :=
  sum_inv_prime_sq_Ioc_le le_rfl le_rfl

end MicroWindow.SeamAB
