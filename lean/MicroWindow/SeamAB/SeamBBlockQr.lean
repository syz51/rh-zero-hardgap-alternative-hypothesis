/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Core
import MicroWindow.SeamAB.SeamBBlockBounds
import Mathlib.Tactic

/-!
# companion Seam (b) — Dyadic `Q_r` Block Bound (`1 ≤ r < J`) (`SeamBBlockQr`)

100% pure-Mathlib proof of the upgraded BFH Lemma 6.4 dyadic prime-block bound (`S01` `(3.3)`,
`this-series`, Wave 2A-2), consuming:
- `Prop32MarkovCorollaries.prop32_G_ell_j_prime_block_prob_of_bound`
- `F141SeamC.sigma_r_sq_le`
- `SeamBSplit.factorial_le_exp_mul_self_pow`
- `F141MicroWindow.multiscale_h_min_and_rj_bound` (`h_8(m) = m - 1 - 8 log m ≥ 7 - 8 log 8` and `J ≤ (r + 1)(J - r)`)
to prove for every `1 ≤ r < J`:
`P_*(G_ℓ^{(j)}(u) ∩ {w₀ / (4 (J - r)²) < ‖Q_r‖}) ≤ C * (1 / J) * σ⁻¹ * exp(-u²/(2σ²) - W - W/(2 log W))`.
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

/-- **Dyadic `Q_r` Block Bound (`1 ≤ r < J`, `S01` `(3.3)`):**
For `q_r = ⌊a_ℓ W / (r + 1)⌋₊` and `M_val ≥ 10 ^ 10`, proves
`P_*(G_ℓ^{(j)}(u) ∩ {w₀ / (4 (J - r)²) < ‖Q_r‖}) ≤ C * (1 / J) * σ⁻¹ * exp(-u²/(2σ²) - W - W/(2 log W))`
for BOTH `P_cont` and `P_disc`. -/
theorem seam_b_Qr_prob_le {C B C0 T δ V u W M_val : ℝ} {ℓ j J r : ℕ}
    (hC : 0 ≤ C) (hT : 12 ≤ T) (hδ_pos : 0 < δ)
    (hW_ge : (10 ^ 50 : ℝ) ≤ W) (hW_le_LT : 32 * W ≤ L_T T)
    (hJ_ge10 : 10 ≤ J) (hJ_eq : J = ⌊Real.log W⌋₊)
    (hr1 : 1 ≤ r) (hrJ : r < J)
    (hM_ge : (10 ^ 10 : ℝ) ≤ M_val)
    (hZ_2J : Z_lam (δ * Real.log (T ^ ((J : ℝ) / W))) ≤ 2 * (J : ℝ))
    (hTℓ_y1 : T_j ℓ T ≤ T ^ (1 / W)) (hy1_e4 : Real.exp 4 ≤ T ^ (1 / W))
    (ha_half : 1 / 2 ≤ a_ell (100 * (B + C0 + 10)) ℓ T)
    (ha_le1 : a_ell (100 * (B + C0 + 10)) ℓ T ≤ 1)
    (ha_W : (1 - a_ell (100 * (B + C0 + 10)) ℓ T) * W ≤ 1)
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
    let E_r := G_ell_j V T δ ℓ j u ∩ {t | w₀ / (4 * ((J - r : ℕ) : ℝ) ^ 2) <
      ‖∑ p ∈ primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W)),
        (c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}
    P_cont T E_r ≤ C * (1 / (J : ℝ)) * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - W - W / (2 * Real.log W)) ∧
    P_disc T E_r ≤ C * (1 / (J : ℝ)) * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - W - W / (2 * Real.log W)) := by
  intro x w₀ E_r
  have hT_pos : 0 < T := by linarith only [hT]
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
  set m : ℕ := J - r
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hw₀_pos : 0 < w₀ := div_pos (mul_pos hW_pos (lt_of_lt_of_le (by positivity) hM_ge)) (by positivity)
  set P := primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W))
  set γ : ℕ → ℂ := fun p => c_prime x δ p * (((p : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ))
  set lam_r : ℝ := w₀ / (4 * (m : ℝ) ^ 2)
  have hlamr_pos : 0 < lam_r := div_pos hw₀_pos (by positivity)
  by_cases hP_empty : P = ∅
  · have hE_em : E_r = ∅ := by
      have hP_empty' : primeIoc (T ^ ((r : ℝ) / W)) (T ^ (((r + 1 : ℕ) : ℝ) / W)) = ∅ := hP_empty
      ext t; simp only [E_r, hP_empty', Finset.sum_empty, norm_zero, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and, not_lt]; intro _; exact hlamr_pos.le
    rw [hE_em]
    have hpc : P_cont T ∅ = 0 := by simp [P_cont]
    have hpd : P_disc T ∅ = 0 := by simp [P_disc]
    rw [hpc, hpd]; constructor <;> positivity
  · have hP_ne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP_empty
    set X_P : ℕ := ⌊T ^ (((r + 1 : ℕ) : ℝ) / W)⌋₊
    set a_val : ℝ := a_ell (100 * (B + C0 + 10)) ℓ T
    set q_r : ℕ := ⌊a_val * W / ((r + 1 : ℕ) : ℝ)⌋₊
    have hXP1 : 1 ≤ X_P := by
      obtain ⟨p, hp⟩ := hP_ne
      exact (primeIoc_prime _ _ p hp).one_le.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hP_le : ∀ p ∈ P, p ≤ X_P := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hTℓ_yr : T_j ℓ T ≤ T ^ ((r : ℝ) / W) := hTℓ_y1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT])
      (div_le_div_of_nonneg_right (by exact_mod_cast hr1) hW_pos.le))
    have hP_gt : ∀ p ∈ P, Nat.Prime p ∧ T_j ℓ T < (p : ℝ) := fun p hp =>
      ⟨primeIoc_prime _ _ p hp, lt_of_le_of_lt hTℓ_yr (lt_of_lt_of_le (Nat.lt_floor_add_one _) (by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; exact_mod_cast this))⟩
    have hXPq_le : ((X_P ^ q_r : ℕ) : ℝ) ≤ T ^ a_val := by
      push_cast
      have h1 : (X_P : ℝ) ^ q_r ≤ (T ^ (((r + 1 : ℕ) : ℝ) / W)) ^ q_r :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg hT_pos.le _)) q_r
      rw [← Real.rpow_natCast (T ^ (((r + 1 : ℕ) : ℝ) / W)) q_r, ← Real.rpow_mul hT_pos.le] at h1
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT]) ?_)
      have hfl : (q_r : ℝ) ≤ a_val * W / ((r + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
      have hm := mul_le_mul_of_nonneg_left hfl (div_nonneg hr1_pos.le hW_pos.le)
      refine hm.trans_eq ?_; field_simp [hW_pos.ne', hr1_pos.ne']
    have hE := fun (q_c : ℕ → ℂ) hsupp hhom => hE_prop32 (X_Q := X_P ^ q_r) (q₀ := q_r) (S_Q := P) (q_c := q_c)
      (Nat.one_le_pow _ _ hXP1) hXPq_le hP_gt hsupp hhom
    have hmk := prop32_G_ell_j_prime_block_prob_of_bound (C := C) (T := T) (δ := δ) (V := V) (u := u)
      (lam_th := lam_r) (ℓ := ℓ) (j := j) (X_P := X_P) (q := q_r) (P := P) (γ := γ)
      hT_pos hlamr_pos hC (fun p hp => (hP_gt p hp).1) hXP1 hP_le
      (fun q_c h1 h2 => (hE q_c h1 h2).1) (fun q_c h1 h2 => (hE q_c h1 h2).2)
    -- 1. Variance bound via `F141SeamC.sigma_r_sq_le`
    have hyr_e4 : Real.exp 4 ≤ T ^ ((r : ℝ) / W) := hy1_e4.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hT]) (div_le_div_of_nonneg_right (by exact_mod_cast hr1) hW_pos.le))
    have hsig_raw := sigma_r_sq_le (by linarith only [hT]) hW_pos hδ_pos hr1 hrJ hZ_2J hyr_e4
    have hvar_eq : ∑ p ∈ P, ‖γ p‖ ^ 2 = ∑ p ∈ P, ‖c_prime x δ p‖ ^ 2 / (p : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (primeIoc_prime _ _ p hp).pos
      dsimp only [γ]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, mul_pow]
      have hre : ((-(1 / 2 : ℝ) : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
      rw [hre]
      have hrp : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (p : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hp_pos.le]
        norm_num; exact Real.rpow_neg_one (p : ℝ)
      rw [hrp, div_eq_mul_inv]
    have hvar_le : ∑ p ∈ P, ‖γ p‖ ^ 2 ≤ 900 * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) := by
      rw [hvar_eq]
      have h1 : 1 / (r : ℝ) + 32 * W / ((r : ℝ) * Real.log T) ≤ 4 / ((r + 1 : ℕ) : ℝ) := by
        have hLT_pos : 0 < Real.log T := Real.log_pos (by linarith only [hT])
        have h32 : 32 * W / ((r : ℝ) * Real.log T) ≤ 1 / (r : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hr_pos hLT_pos) hr_pos, one_mul]
          have := mul_le_mul_of_nonneg_left hW_le_LT hr_pos.le
          unfold L_T at this; linarith only [this]
        have hr2 : 2 / (r : ℝ) ≤ 4 / ((r + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hr_pos hr1_pos]
          have : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by push_cast; linarith only [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1]
          linarith only [this]
        linarith only [h32, hr2, show 1 / (r : ℝ) + 1 / (r : ℝ) = 2 / (r : ℝ) by ring]
      calc ∑ p ∈ P, ‖c_prime x δ p‖ ^ 2 / (p : ℝ)
          ≤ (15 * (m : ℝ)) ^ 2 * (1 / (r : ℝ) + 32 * W / ((r : ℝ) * Real.log T)) := hsig_raw
        _ ≤ (15 * (m : ℝ)) ^ 2 * (4 / ((r + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = 900 * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ) := by ring
    -- 2. Stirling + `h_8(m)` + `(r + 1) * m ≥ J` (`S01` `(3.3)`)
    have hlogW_pos : 0 < Real.log W := by
      have : (10 : ℝ) ≤ Real.log W := by
        rw [← Real.log_exp 10]; refine Real.log_le_log (Real.exp_pos 10) ?_
        have h1 : Real.exp 10 ≤ (3 : ℝ) ^ 10 := by
          rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 10
        have h310 : (3 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 50 :=
          (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 10) 10).trans (pow_le_pow_right₀ (by norm_num) (by decide))
        linarith only [h1, h310, hW_ge]
      linarith only [this]
    have hJ_le_logW : (J : ℝ) ≤ Real.log W := by rw [hJ_eq]; exact Nat.floor_le hlogW_pos.le
    have hlogW_rpow := log_le_ten_rpow_tenth hW_pos
    have hW_div_J : (10 ^ 40 : ℝ) ≤ W / (J : ℝ) := by
      rw [le_div_iff₀ hJ_pos]
      have hJ_le : (J : ℝ) ≤ 10 * W ^ ((1 : ℝ) / 10) := hJ_le_logW.trans hlogW_rpow
      have hW910 : (10 ^ 41 : ℝ) ≤ W ^ ((9 : ℝ) / 10) := by
        calc (10 : ℝ) ^ 41 ≤ (10 : ℝ) ^ 45 := pow_le_pow_right₀ (by norm_num) (by decide)
          _ = ((10 : ℝ) ^ 50) ^ ((9 : ℝ) / 10) := by
              rw [← Real.rpow_natCast (10 : ℝ) 50, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ W ^ ((9 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) hW_ge (by norm_num)
      have hm := mul_le_mul hW910 hJ_le hJ_pos.le (by positivity)
      have hpow : W ^ ((9 : ℝ) / 10) * (10 * W ^ ((1 : ℝ) / 10)) = 10 * W := by
        rw [mul_left_comm, ← Real.rpow_add hW_pos, show (9 : ℝ) / 10 + 1 / 10 = 1 by norm_num, Real.rpow_one]
      rw [hpow] at hm
      linarith only [hm, show (10 ^ 41 : ℝ) * (J : ℝ) = 10 * (10 ^ 40 * (J : ℝ)) by norm_num; ring]
    have hr1_le_J : ((r + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ J)
    have hqr_ge_WJ : W / (3 * (J : ℝ)) ≤ (q_r : ℝ) := by
      have hfl : a_val * W / ((r + 1 : ℕ) : ℝ) - 1 < (q_r : ℝ) := Nat.sub_one_lt_floor _
      have h1 : W / (2 * (J : ℝ)) ≤ a_val * W / ((r + 1 : ℕ) : ℝ) := by
        calc W / (2 * (J : ℝ)) = ((1 / 2 : ℝ) * W) / (J : ℝ) := by ring
          _ ≤ (a_val * W) / (J : ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha_half hW_pos.le) hJ_pos.le
          _ ≤ (a_val * W) / ((r + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) hr1_pos hr1_le_J
      have hW_div_J_6 : (6 : ℝ) ≤ W / (J : ℝ) := (by norm_num : (6 : ℝ) ≤ (10 : ℝ) ^ 40).trans hW_div_J
      have h2 : 1 ≤ W / (6 * (J : ℝ)) := by
        linarith only [hW_div_J_6, show W / (6 * (J : ℝ)) = (1 / 6 : ℝ) * (W / (J : ℝ)) by ring]
      linarith only [hfl, h1, h2, show W / (2 * (J : ℝ)) - W / (6 * (J : ℝ)) = W / (3 * (J : ℝ)) by ring]
    have hqr_ge1 : 1 ≤ q_r := by
      have hW_div_J_3 : (3 : ℝ) ≤ W / (J : ℝ) := (by norm_num : (3 : ℝ) ≤ (10 : ℝ) ^ 40).trans hW_div_J
      have : (1 : ℝ) ≤ (q_r : ℝ) :=
        (by linarith only [hW_div_J_3, show W / (3 * (J : ℝ)) = (1 / 3 : ℝ) * (W / (J : ℝ)) by ring] :
          (1 : ℝ) ≤ W / (3 * (J : ℝ))).trans hqr_ge_WJ
      exact_mod_cast this
    have hqr_le : (q_r : ℝ) ≤ W / ((r + 1 : ℕ) : ℝ) :=
      (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left hW_pos.le ha_le1) hr1_pos.le)
    have hqr_r1_ge : W - (J : ℝ) - 1 ≤ (q_r : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      have hfl : a_val * W / ((r + 1 : ℕ) : ℝ) - 1 < (q_r : ℝ) := Nat.sub_one_lt_floor _
      have hm := mul_le_mul_of_nonneg_right hfl.le hr1_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hr1_pos.ne', one_mul] at hm
      linarith only [hm, hr1_le_J, ha_W, show a_val * W = W - (1 - a_val) * W by ring]
    -- Base bound: `(q_r * ∑ ‖γ p‖² / (e * lam_r²)) ≤ exp(-((r + 1) + 4))`
    have hbase_le : (q_r : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) / (Real.exp 1 * lam_r ^ 2) ≤ Real.exp (-(((r + 1 : ℕ) : ℝ) + 4)) := by
      have hrj := (multiscale_h_min_and_rj_bound.2.2.2 r J hr1 hrJ).2
      have hJ_div_r1 : (J : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        rw [div_le_iff₀ hr1_pos]; have : (J : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hrj
        linarith only [this]
      have hbase1 : (q_r : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) / (Real.exp 1 * lam_r ^ 2) ≤
          (230400 / Real.exp 1) * (m : ℝ) ^ 8 / (W * M_val ^ 2) := by
        have hnum : (q_r : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ≤ (W / ((r + 1 : ℕ) : ℝ)) * (900 * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ)) :=
          mul_le_mul hqr_le hvar_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        have h1 := div_le_div_of_nonneg_right hnum (mul_nonneg (Real.exp_pos 1).le (sq_nonneg lam_r))
        have hrew : (W / ((r + 1 : ℕ) : ℝ)) * (900 * (m : ℝ) ^ 2 / ((r + 1 : ℕ) : ℝ)) / (Real.exp 1 * lam_r ^ 2) =
            (230400 / Real.exp 1) * ((J : ℝ) / ((r + 1 : ℕ) : ℝ)) ^ 2 * (m : ℝ) ^ 6 / (W * M_val ^ 2) := by
          dsimp only [lam_r, w₀]; field_simp [hr1_pos.ne', (Real.exp_pos 1).ne', hW_pos.ne', hJ_pos.ne', hm_pos.ne',
            (lt_of_lt_of_le (by positivity) hM_ge).ne']; ring
        rw [hrew] at h1
        have hsq := pow_le_pow_left₀ (by positivity) hJ_div_r1 2
        have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 230400 / Real.exp 1)) (pow_nonneg hm_pos.le 6)) (by positivity : 0 ≤ W * M_val ^ 2)
        exact h1.trans (h2.trans_eq (by ring))
      refine hbase1.trans ?_
      rw [div_le_iff₀ (by positivity), ← Real.exp_log (by positivity : 0 < (230400 / Real.exp 1) * (m : ℝ) ^ 8),
        ← Real.exp_log hW_pos, ← Real.exp_log (pow_pos (lt_of_lt_of_le (by positivity) hM_ge) 2),
        ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_mul (by positivity) (pow_pos hm_pos 8).ne', Real.log_pow, Real.log_pow]
      push_cast
      have hh8 := multiscale_h_min_and_rj_bound.2.1 (m : ℝ) hm_pos
      have hJ_split : (J : ℝ) = ((r + 1 : ℕ) : ℝ) + ((m : ℝ) - 1) := by
        dsimp only [m]; have : r + (J - r) = J := Nat.add_sub_of_le hrJ.le
        have hcast : (r : ℝ) + ((J - r : ℕ) : ℝ) = (J : ℝ) := by exact_mod_cast this
        push_cast; linarith only [hcast]
      have hlogM : 20 ≤ Real.log M_val := by
        rw [← Real.log_exp 20]; refine Real.log_le_log (Real.exp_pos 20) ?_
        have he20 : Real.exp 20 ≤ (10 : ℝ) ^ 10 := by
          rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          have h1 : (Real.exp 1) ^ 20 ≤ (3 : ℝ) ^ 20 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 20
          have h2 : (3 : ℝ) ^ 20 = ((3 : ℝ) ^ 2) ^ 10 := by rw [← pow_mul]
          have h3 : ((3 : ℝ) ^ 2) ^ 10 ≤ (10 : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ^ 2 ≤ 10) 10
          linarith only [h1, h2, h3]
        exact he20.trans hM_ge
      have hlogC : Real.log (230400 / Real.exp 1) ≤ 15 := by
        rw [← Real.log_exp 15]; refine Real.log_le_log (by positivity) ?_
        have h1 : 230400 / Real.exp 1 ≤ 230400 := div_le_self (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
        have h2 : (230400 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
        -- Wait: `2^15 = 32768 < 230400`! Use `Real.exp 15 ≥ (2.7)^15 > 2.9e6 > 230400`!
        have h3 : (230400 : ℝ) ≤ Real.exp 15 := by
          rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          have hgt : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hp := pow_le_pow_left₀ (by norm_num) hgt 15
          have hnum : (230400 : ℝ) ≤ (27 / 10 : ℝ) ^ 15 := by norm_num
          linarith only [hp, hnum]
        exact h1.trans h3
      have hlog8 : Real.log 8 ≤ 3 := by
        rw [← Real.log_exp 3]; refine Real.log_le_log (by norm_num) ?_
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2e 3
        linarith only [hp, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num]
      push_cast at hJ_split
      linarith only [hJ_le_logW, hJ_split, hh8, hlogM, hlogC, hlog8]
    -- 3. Combine Stirling + `hbase_le` -> `≤ (1 / J) * exp(-W - W / (2 log W))`
    have hfac_le : (Nat.factorial q_r : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q_r / lam_r ^ (2 * q_r) ≤
        (1 / (J : ℝ)) * Real.exp (-W - W / (2 * Real.log W)) := by
      have hst := factorial_le_exp_mul_self_pow hqr_ge1
      have hstep1 : (Nat.factorial q_r : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q_r / lam_r ^ (2 * q_r) ≤
          Real.exp 1 * (q_r : ℝ) * ((q_r : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) / (Real.exp 1 * lam_r ^ 2)) ^ q_r := by
        have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hst
          (pow_nonneg (Finset.sum_nonneg (s := P) (f := fun p => ‖γ p‖ ^ 2) fun _ _ => sq_nonneg _) q_r))
          (pow_nonneg hlamr_pos.le (2 * q_r))
        refine h1.trans_eq ?_
        rw [div_pow (q_r : ℝ) (Real.exp 1), div_pow ((q_r : ℝ) * ∑ p ∈ P, ‖γ p‖ ^ 2),
          mul_pow (q_r : ℝ), mul_pow (Real.exp 1), ← pow_mul lam_r 2 q_r]
        field_simp [(Real.exp_pos 1).ne', hlamr_pos.ne']
      have hpow_le : ((q_r : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) / (Real.exp 1 * lam_r ^ 2)) ^ q_r ≤
          Real.exp (-((q_r : ℝ) * (((r + 1 : ℕ) : ℝ) + 4))) := by
        refine (pow_le_pow_left₀ (by positivity) hbase_le q_r).trans_eq ?_
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hpref : Real.exp 1 * (q_r : ℝ) ≤ (1 / (J : ℝ)) * Real.exp (Real.log (Real.exp 1 * W * (J : ℝ))) := by
        rw [Real.exp_log (by positivity)]
        have hqW : (q_r : ℝ) ≤ W := hqr_le.trans (div_le_self hW_pos.le (by exact_mod_cast Nat.succ_pos r))
        have heq : (1 / (J : ℝ)) * (Real.exp 1 * W * (J : ℝ)) = Real.exp 1 * W := by field_simp [hJ_pos.ne']
        rw [heq]; exact mul_le_mul_of_nonneg_left hqW (Real.exp_pos 1).le
      have hcomb := hstep1.trans (mul_le_mul hpref hpow_le (by positivity) (by positivity))
      rw [mul_assoc, ← Real.exp_add] at hcomb
      refine hcomb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      have hlog_pref : Real.log (Real.exp 1 * W * (J : ℝ)) ≤ 1 + 2 * Real.log W := by
        rw [Real.log_mul (by positivity) hJ_pos.ne', Real.log_mul (Real.exp_pos 1).ne' hW_pos.ne', Real.log_exp]
        have hlogJ : Real.log (J : ℝ) ≤ Real.log W := Real.log_le_log hJ_pos (hJ_le_logW.trans ((Real.log_le_sub_one_of_pos hW_pos).trans (by linarith)))
        linarith only [hlogJ]
      have hqr_logW : W / (3 * Real.log W) ≤ (q_r : ℝ) :=
        (div_le_div_of_nonneg_left hW_pos.le (by positivity) (by linarith only [hJ_le_logW])).trans hqr_ge_WJ
      have hslack_W : (J : ℝ) + 2 + 2 * Real.log W ≤ (5 / 6 : ℝ) * (W / Real.log W) := by
        have h1 : (J : ℝ) + 2 + 2 * Real.log W ≤ 4 * Real.log W := by
          have : (2 : ℝ) ≤ Real.log W := by linarith only [show (10 : ℝ) ≤ (J : ℝ) by exact_mod_cast hJ_ge10, hJ_le_logW]
          linarith only [hJ_le_logW, this]
        have h2 : 4 * Real.log W ≤ (5 / 6 : ℝ) * (W / Real.log W) := by
          rw [← mul_div_assoc, le_div_iff₀ hlogW_pos]
          have hsq : (Real.log W) ^ 2 ≤ 100 * W ^ ((1 : ℝ) / 5) := by
            have := pow_le_pow_left₀ hlogW_pos.le hlogW_rpow 2
            rw [mul_pow, ← Real.rpow_natCast (W ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hW_pos.le] at this
            norm_num at this ⊢; exact this
          have hW45 : (1000 : ℝ) ≤ W ^ ((4 : ℝ) / 5) := by
            calc (1000 : ℝ) ≤ (10 : ℝ) ^ 40 := by
                  have : (1000 : ℝ) = (10 : ℝ) ^ 3 := by norm_num
                  rw [this]; exact pow_le_pow_right₀ (by norm_num) (by decide)
              _ = ((10 : ℝ) ^ 50) ^ ((4 : ℝ) / 5) := by
                  rw [← Real.rpow_natCast (10 : ℝ) 50, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ W ^ ((4 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) hW_ge (by norm_num)
          have hm := mul_le_mul_of_nonneg_left hW45 (Real.rpow_nonneg hW_pos.le ((1 : ℝ) / 5))
          rw [← Real.rpow_add hW_pos, show (1 : ℝ) / 5 + 4 / 5 = 1 by norm_num, Real.rpow_one] at hm
          linarith only [hsq, hm, hW_pos, show 4 * Real.log W * Real.log W = 4 * (Real.log W) ^ 2 by ring]
        exact h1.trans h2
      linarith only [hlog_pref, hqr_r1_ge, hqr_logW, hslack_W,
        show (q_r : ℝ) * (((r + 1 : ℕ) : ℝ) + 4) = (q_r : ℝ) * ((r + 1 : ℕ) : ℝ) + 4 * (q_r : ℝ) by ring,
        show 4 * (W / (3 * Real.log W)) = (4 / 3 : ℝ) * (W / Real.log W) by ring,
        show W / (2 * Real.log W) = (1 / 2 : ℝ) * (W / Real.log W) by ring]
    have hmul_bd : C * ((Nat.factorial q_r : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q_r / lam_r ^ (2 * q_r)) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ≤
        C * (1 / (J : ℝ)) * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - W - W / (2 * Real.log W)) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfac_le hC) (inv_nonneg.mpr (Real.sqrt_nonneg (sigma_sq_ell_j ℓ j T δ))))
        (Real.exp_pos (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))).le
      refine h1.trans_eq ?_
      rw [show -(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - W - W / (2 * Real.log W) =
        -(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) + (-W - W / (2 * Real.log W)) by ring, Real.exp_add]; ring
    exact ⟨hmk.1.trans hmul_bd, hmk.2.trans hmul_bd⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `multiscale_h_min_and_rj_bound` at `r = 1, J = 2`. -/
example : 2 ≤ (1 + 1) * (2 - 1) :=
  (multiscale_h_min_and_rj_bound.2.2.2 1 2 le_rfl (by omega)).2

end MicroWindow.SeamAB
