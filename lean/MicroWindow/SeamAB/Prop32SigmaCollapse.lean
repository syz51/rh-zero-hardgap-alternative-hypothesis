/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.Prop32BlockGridBounds
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Master Multi-Scale Global-Tilt Sigma-Grid Collapse

100% pure-Mathlib global-tilt sigma-grid collapse shared identically by **Proposition 3.2**
(`μ_s = 0`) and **Proposition 3.3 / Seam (a)** (`μ_s = ±μ`) (`this-series`, Wave 2A-2):
1. `multiscale_deriv_weight_sum_le`: `(16 / L_T) * (w_0 * 10⁴ Δ₁¹² + ∑_{k : Fin m} w_{k+1} * 4000 c_{k+2}¹²) ≤ 1`.
2. `multiscale_sigma_grid_collapse`: master collapse bounding BOTH the main bump product sum
   and the `k = 1` prime-shift derivative sum by `C_B * σ⁻¹ * exp(-lam * u) * Z_all` with ZERO `2^ℓ` loss!
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open MicroWindow.RationalMVT
open MicroWindow.SeamC
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 1. Prime-Shift Derivative Weight Sum Bound -/

lemma primeSet_mono {x y : ℝ} (hxy : x ≤ y) : primeSet x ⊆ primeSet y := fun p hp => by
  have hf := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hf.1).1,
    (Finset.mem_Icc.mp hf.1).2.trans (Nat.floor_mono hxy)⟩, hf.2⟩

private lemma multiscale_deriv_tail_weight_le {c T δ : ℝ} {m j : ℕ}
    (hc : 0 < c) (hmj : m + 1 ≤ j) (hT : 1 < T) (hL2 : (10 ^ 20 : ℝ) ≤ L_2 T)
    (hLT_big : (L_2 T) ^ (31 : ℕ) ≤ L_T T) (hT1 : Real.exp 6 ≤ T_j 1 T)
    (hβm_le1 : β_j (m + 1) T ≤ 1) (hδ_lb : c / L_T T ≤ δ)
    (hcm : 10 ^ 6 * (1 + |Real.log (1 / c)|) ≤ c_bfh (m + 1) T) :
    (16 / L_T T) * ∑ k : Fin m,
        (∑ p ∈ S_block (k.1 + 2) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖) *
          (4000 * (c_bfh (k.1 + 2) T) ^ 12) ≤ 1 / 2 := by
  have hL2_pos : 0 < L_2 T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1
  have hβ_ge_6 : ∀ i : ℕ, 1 ≤ i → 6 ≤ β_j i T * L_T T := fun i hi => by
    have h1 : β_j 1 T ≤ β_j i T := β_j_mono hi hL2_pos
    have h2 : L_2 T ≤ β_j 1 T * L_T T := by
      rw [β_j_one]; unfold beta0
      rw [Real.rpow_neg hL2_pos.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        inv_mul_eq_div, le_div_iff₀ (pow_pos hL2_pos 30)]
      linarith [hLT_big, show L_2 T * (L_2 T) ^ 30 = (L_2 T) ^ 31 by ring]
    nlinarith
  have hpt : ∀ k : Fin m,
      (16 / L_T T) * ((∑ p ∈ S_block (k.1 + 2) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖) *
        (4000 * (c_bfh (k.1 + 2) T) ^ 12)) ≤
        (10 ^ 8 * (1 + |Real.log (1 / c)|)) * (β_j (k.1 + 2) T) ^ (77 / 90 : ℝ) := fun k => by
    have hk := k.isLt
    have hi2 : 1 ≤ k.1 + 2 := by omega
    have hij : k.1 + 2 ≤ j := by omega
    have hw := block_prime_shift_sum_le hi2 hij hT hL2_pos hT1_ge2 hδ_pos
    have hβi_le1 : β_j (k.1 + 2) T ≤ 1 := (β_j_mono (by omega : k.1 + 2 ≤ m + 1) hL2_pos).trans hβm_le1
    have hZi := Z_lam_T_j_le hc hi2 hij hT hL2_pos hβi_le1 hδ_lb
    have hβ_pos := β_j_pos (k.1 + 2) hL2_pos
    have hci_ge : 10 ^ 6 * (1 + |Real.log (1 / c)|) ≤ c_bfh (k.1 + 2) T :=
      hcm.trans (c_bfh_anti (by omega : k.1 + 2 ≤ m + 1) hL2_pos)
    have hci_pos : 0 < c_bfh (k.1 + 2) T := by nlinarith [abs_nonneg (Real.log (1 / c))]
    have hz_le_90c : z_bfh (k.1 + 2) T ≤ 90 * c_bfh (k.1 + 2) T := by
      rw [z_bfh_eq_90_log_c _ hL2_pos]; linarith [Real.log_le_sub_one_of_pos hci_pos]
    have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) :=
      Z_lam_nonneg (mul_pos hδ_pos (Real.log_pos (by linarith [T_j_mono (by omega : 1 ≤ j) hT.le hL2_pos])))
    have h15 : 11 + 2 * Z_lam (δ * Real.log (T_j j T)) ≤ 200 * (1 + |Real.log (1 / c)|) * c_bfh (k.1 + 2) T := by
      have hc1 : (1 : ℝ) ≤ c_bfh (k.1 + 2) T := by nlinarith [abs_nonneg (Real.log (1 / c))]
      nlinarith [abs_nonneg (Real.log (1 / c))]
    have hw' : ∑ p ∈ S_block (k.1 + 2) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖ ≤
        (200 * (1 + |Real.log (1 / c)|) * c_bfh (k.1 + 2) T) * (2 * β_j (k.1 + 2) T * L_T T) :=
      hw.trans (mul_le_mul h15 (by linarith only [hβ_ge_6 (k.1 + 2) hi2]) (by positivity) (by positivity))
    have hpow : β_j (k.1 + 2) T * (c_bfh (k.1 + 2) T) ^ 13 = (β_j (k.1 + 2) T) ^ (77 / 90 : ℝ) := by
      unfold c_bfh
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
      conv_lhs => lhs; rw [← Real.rpow_one (β_j (k.1 + 2) T)]
      rw [← Real.rpow_add hβ_pos]; congr 1; norm_num
    have hcancel : (16 / L_T T) * (((200 * (1 + |Real.log (1 / c)|) * c_bfh (k.1 + 2) T) *
        (2 * β_j (k.1 + 2) T * L_T T)) * (4000 * (c_bfh (k.1 + 2) T) ^ 12)) =
        (256 * 10 ^ 5 : ℝ) * (1 + |Real.log (1 / c)|) * (β_j (k.1 + 2) T * (c_bfh (k.1 + 2) T) ^ 13) := by
      field_simp [hLT_pos.ne']; ring
    have h1 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' (by positivity))
      (div_nonneg (by norm_num) hLT_pos.le)).trans_eq hcancel
    rw [hpow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hβ_pos.le _))
    nlinarith [abs_nonneg (Real.log (1 / c))]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ => hpt k).trans ?_
  rw [← Finset.mul_sum]
  have hsum_le : ∑ k : Fin m, (β_j (k.1 + 2) T) ^ (77 / 90 : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 (m + 1), (β_j i T) ^ (77 / 90 : ℝ) := by
    have hrew : ∑ k : Fin m, (β_j (k.1 + 2) T) ^ (77 / 90 : ℝ) =
        ∑ i ∈ Finset.Icc 2 (m + 1), (β_j i T) ^ (77 / 90 : ℝ) := by
      refine Finset.sum_bij (fun k _ => k.1 + 2) ?_ ?_ ?_ ?_
      · intro k _; have hk := k.isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ heq; exact Fin.ext (by omega)
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨⟨i - 2, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
      fun i _ _ => Real.rpow_nonneg (β_j_pos i hL2_pos).le _
  have hgeom := sum_β_j_rpow_le (α := 77 / 90) (by norm_num) (by omega : 1 ≤ m + 1) hL2_pos
  have hrat := r_rpow_ratio_le (α := 77 / 90) (by norm_num)
  have hβ_eq : (β_j (m + 1) T) ^ (77 / 90 : ℝ) = ((c_bfh (m + 1) T) ^ 77)⁻¹ := by
    unfold c_bfh
    rw [← Real.rpow_natCast, ← Real.rpow_mul (β_j_pos (m + 1) hL2_pos).le,
      ← Real.rpow_neg (β_j_pos (m + 1) hL2_pos).le]; congr 1; norm_num
  have h1 := hsum_le.trans (hgeom.trans (mul_le_mul_of_nonneg_right hrat
    (Real.rpow_nonneg (β_j_pos (m + 1) hL2_pos).le _)))
  rw [hβ_eq] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 10 ^ 8 * (1 + |Real.log (1 / c)|))
  refine hmul.trans ?_
  rw [show 10 ^ 8 * (1 + |Real.log (1 / c)|) * (20000 * ((c_bfh (m + 1) T) ^ 77)⁻¹) =
    2 * 10 ^ 12 * (1 + |Real.log (1 / c)|) / (c_bfh (m + 1) T) ^ 77 by ring]
  have hcm_ge1 : (1 : ℝ) ≤ c_bfh (m + 1) T := by nlinarith only [hcm, abs_nonneg (Real.log (1 / c))]
  rw [div_le_iff₀ (pow_pos (by linarith only [hcm_ge1]) 77)]
  have hcm3 : (10 ^ 6 * (1 + |Real.log (1 / c)|)) ^ 3 ≤ (c_bfh (m + 1) T) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hcm 3
  have h3_77 : (c_bfh (m + 1) T) ^ 3 ≤ (c_bfh (m + 1) T) ^ 77 :=
    pow_le_pow_right₀ hcm_ge1 (by omega)
  have h1log : (1 : ℝ) ≤ 1 + |Real.log (1 / c)| := by linarith [abs_nonneg (Real.log (1 / c))]
  have hcub : (1 : ℝ) + |Real.log (1 / c)| ≤ (1 + |Real.log (1 / c)|) ^ 3 := le_self_pow₀ h1log (by omega)
  have hpow3 : (10 ^ 6 * (1 + |Real.log (1 / c)|)) ^ 3 = 10 ^ 18 * (1 + |Real.log (1 / c)|) ^ 3 := by ring
  linarith

/-- Prime-shift derivative weight sum over all blocks `i = 1..m+1`:
`(16 / L_T T) * (w_0 * 10⁴ Δ₁¹² + ∑_{k : Fin m} w_{k+1} * 4000 c_{k+2}¹²) ≤ 1`. -/
lemma multiscale_deriv_weight_sum_le {c T δ C1' : ℝ} {m j : ℕ}
    (hc : 0 < c) (hmj : m + 1 ≤ j) (hT : 1 < T) (hL2 : (10 ^ 20 : ℝ) ≤ L_2 T)
    (hL3_6 : (L_3 T) ^ 6 ≤ L_2 T) (hLT_big : (L_2 T) ^ (31 : ℕ) ≤ L_T T)
    (hT1 : Real.exp 6 ≤ T_j 1 T) (hβm_le1 : β_j (m + 1) T ≤ 1) (hδ_lb : c / L_T T ≤ δ)
    (hC1' : 1000 ≤ C1') (hC1'_L2 : C1' ^ 12 * (1 + |Real.log (1 / c)|) ≤ L_2 T)
    (hcm : 10 ^ 6 * (1 + |Real.log (1 / c)|) ≤ c_bfh (m + 1) T) :
    let w_blk : Fin (m + 1) → ℝ := fun i =>
      ∑ p ∈ S_block (i.1 + 1) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖
    (16 / L_T T) * (w_blk 0 * (10 ^ 4 * (Δ_blk C1' 1 T) ^ 12) +
      ∑ k : Fin m, w_blk k.succ * (4000 * (c_bfh (k.1 + 2) T) ^ 12)) ≤ 1 := by
  intro w_blk
  have hL2_pos : 0 < L_2 T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1
  have hβ1_6 : 6 ≤ β_j 1 T * L_T T := by
    have h2 : L_2 T ≤ β_j 1 T * L_T T := by
      rw [β_j_one]; unfold beta0
      rw [Real.rpow_neg hL2_pos.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        inv_mul_eq_div, le_div_iff₀ (pow_pos hL2_pos 30)]
      linarith [hLT_big, show L_2 T * (L_2 T) ^ 30 = (L_2 T) ^ 31 by ring]
    linarith
  have hterm0 : (16 / L_T T) * (w_blk 0 * (10 ^ 4 * (Δ_blk C1' 1 T) ^ 12)) ≤ 1 / 2 := by
    have hw0 := block_prime_shift_sum_le (i := 1) (j := j) le_rfl (by omega) hT hL2_pos hT1_ge2 hδ_pos
    have hZ1 := Z_lam_T_j_le hc le_rfl (by omega : 1 ≤ j) hT hL2_pos
      ((β_j_mono (by omega : 1 ≤ m + 1) hL2_pos).trans hβm_le1) hδ_lb
    rw [z_bfh_one hL2_pos] at hZ1
    have hw0' : w_blk 0 ≤ (15 + 2 * |Real.log (1 / c)| + 60 * L_3 T) * (2 * β_j 1 T * L_T T) := by
      have h1 : 11 + 2 * Z_lam (δ * Real.log (T_j j T)) ≤ 15 + 2 * |Real.log (1 / c)| + 60 * L_3 T := by linarith
      have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) :=
        Z_lam_nonneg (mul_pos hδ_pos (Real.log_pos (by linarith [T_j_mono (by omega : 1 ≤ j) hT.le hL2_pos])))
      exact hw0.trans (mul_le_mul h1 (by linarith) (by positivity)
        (by linarith [abs_nonneg (Real.log (1 / c)), Real.log_nonneg (by linarith : (1 : ℝ) ≤ L_2 T)]))
    have hL3_le : L_3 T ≤ L_2 T := by
      have h1 : (1 : ℝ) ≤ L_3 T := by
        have hL2_eq : L_2 T = Real.log (Real.log T) := rfl
        unfold L_3; rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, hL2_eq])
      linarith [le_self_pow₀ h1 (by omega : 6 ≠ 0)]
    have hΔ1 : Δ_blk C1' 1 T = C1' * L_2 T := by simp [Δ_blk]
    have hβ1 : β_j 1 T = ((L_2 T) ^ 30)⁻¹ := by
      rw [β_j_one]; unfold beta0
      rw [Real.rpow_neg hL2_pos.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hcancel : (16 / L_T T) * (((15 + 2 * |Real.log (1 / c)| + 60 * L_3 T) * (2 * β_j 1 T * L_T T)) *
        (10 ^ 4 * (Δ_blk C1' 1 T) ^ 12)) =
        320000 * ((15 + 2 * |Real.log (1 / c)| + 60 * L_3 T) * C1' ^ 12) * (L_2 T) ^ 12 / (L_2 T) ^ 30 := by
      rw [hΔ1, mul_pow, hβ1]; field_simp [hLT_pos.ne', hL2_pos.ne']; ring
    have hle := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw0' (by positivity))
      (div_nonneg (by norm_num) hLT_pos.le)).trans_eq hcancel
    refine hle.trans ?_
    rw [div_le_iff₀ (pow_pos hL2_pos 30)]
    have hcoef : (15 + 2 * |Real.log (1 / c)| + 60 * L_3 T) * C1' ^ 12 ≤ 100 * (L_2 T) ^ 2 := by
      have h1 : C1' ^ 12 ≤ L_2 T := by nlinarith [abs_nonneg (Real.log (1 / c)), pow_nonneg (by linarith : (0 : ℝ) ≤ C1') 12]
      nlinarith [abs_nonneg (Real.log (1 / c)), pow_nonneg (by linarith : (0 : ℝ) ≤ C1') 12]
    have hmul12 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by norm_num : (0 : ℝ) ≤ 320000))
      (pow_nonneg hL2_pos.le 12)
    have hL2_14 : (L_2 T) ^ 14 * (10 ^ 20 : ℝ) ^ 16 ≤ (L_2 T) ^ 30 := by
      rw [show (L_2 T) ^ 30 = (L_2 T) ^ 14 * (L_2 T) ^ 16 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL2 16) (pow_nonneg hL2_pos.le 14)
    have hnum : (320000 : ℝ) * 100 ≤ (1 / 2 : ℝ) * (10 ^ 20 : ℝ) ^ 16 := by norm_num
    have hfin := mul_le_mul_of_nonneg_left hnum (pow_nonneg hL2_pos.le 14)
    linarith [hmul12, hL2_14, hfin, show 320000 * (100 * (L_2 T) ^ 2) * (L_2 T) ^ 12 = (L_2 T) ^ 14 * (320000 * 100) by ring]
  have hterm_tail := multiscale_deriv_tail_weight_le hc hmj hT hL2 hLT_big hT1 hβm_le1 hδ_lb hcm
  rw [mul_add]; exact add_le_add hterm0 hterm_tail |>.trans (by norm_num)

/-! ## 2. Master Multi-Scale Sigma-Grid Collapse -/

private lemma tail_grid_sum_abs_le_L2 {m : ℕ} {T C1' τ : ℝ}
    (hL2 : (10 ^ 20 : ℝ) ≤ L_2 T) (hL3_6 : (L_3 T) ^ 6 ≤ L_2 T) (hm_le : (m : ℝ) ≤ 10 ^ 5 * L_3 T)
    (n_tail : Fin m → ℤ)
    (hnt : ∀ k : Fin m, n_tail k ∈ tailGrid (Δ_blk C1' (k.1 + 2) T) τ (10 * c_bfh (k.1 + 2) T)) :
    |∑ k : Fin m, gridPoint (Δ_blk C1' (k.1 + 2) T) τ (n_tail k)| ≤ L_2 T := by
  have hL2_pos : 0 < L_2 T := by linarith only [hL2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k : Fin m, |gridPoint (Δ_blk C1' (k.1 + 2) T) τ (n_tail k)| ≤ 11 * (L_2 T) ^ (1 / 3 : ℝ) := fun k => by
    have hk := (Finset.mem_filter.mp (hnt k)).2
    have hc_le : c_bfh (k.1 + 2) T ≤ (L_2 T) ^ (1 / 3 : ℝ) := by rw [← c_bfh_one hL2_pos]; exact c_bfh_anti (by omega) hL2_pos
    have h1 : (1 : ℝ) ≤ (L_2 T) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith only [hL2]) (by norm_num)
    linarith only [hk, hc_le, h1]
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL3_16 : L_3 T ≤ (L_2 T) ^ (1 / 6 : ℝ) := by
    have h6 : (L_3 T) ^ 6 ≤ ((L_2 T) ^ (1 / 6 : ℝ)) ^ 6 := by
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hL2_pos.le]
      norm_num; exact hL3_6
    by_contra hlt; push Not at hlt
    linarith only [h6, pow_lt_pow_left₀ hlt (Real.rpow_nonneg hL2_pos.le _) (by omega : 6 ≠ 0)]
  have hhalf : (L_2 T) ^ (1 / 6 : ℝ) * (L_2 T) ^ (1 / 3 : ℝ) = (L_2 T) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hL2_pos]; norm_num
  have h106 : 11 * 10 ^ 5 * (L_2 T) ^ (1 / 2 : ℝ) ≤ L_2 T := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : 11 * 10 ^ 5 ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt (by norm_num) hL2_pos.le]; linarith only [hL2]
    nlinarith only [hsq, Real.mul_self_sqrt hL2_pos.le, Real.sqrt_nonneg (L_2 T)]
  calc (m : ℝ) * (11 * (L_2 T) ^ (1 / 3 : ℝ))
      ≤ (10 ^ 5 * (L_2 T) ^ (1 / 6 : ℝ)) * (11 * (L_2 T) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (hm_le.trans (mul_le_mul_of_nonneg_left hL3_16 (by positivity))) (by positivity)
    _ = 11 * 10 ^ 5 * ((L_2 T) ^ (1 / 6 : ℝ) * (L_2 T) ^ (1 / 3 : ℝ)) := by ring
    _ ≤ L_2 T := by rw [hhalf]; exact h106

private lemma collapse_deriv_postprocess {m : ℕ} {w0 D0 lam u σ LT Z0 Z_all C_B : ℝ}
    {wt Dt Zt et : Fin m → ℝ}
    (hLT : 0 < LT) (hσ : 0 < σ) (hZ0 : 0 ≤ Z0) (hZ_nn : ∀ k, 0 ≤ Zt k)
    (hZ_prod : Z0 * ∏ k : Fin m, Zt k = Z_all)
    (hw0 : 0 ≤ w0) (hwt : ∀ k, 0 ≤ wt k) (hD0 : 0 ≤ D0) (hDt : ∀ k, 0 ≤ Dt k)
    (hprod_Abt : ∏ k : Fin m, (et k * Zt k) ≤ Real.exp (|lam| + 1) * ∏ k : Fin m, Zt k)
    (hprod_erase : ∀ r : Fin m,
      ∏ k ∈ Finset.univ.erase r, (et k * Zt k) ≤ Real.exp (|lam| + 1) * ∏ k ∈ Finset.univ.erase r, Zt k)
    (hExp_tot : Real.exp (2 * |lam|) * (10000 * Real.exp (8 * |lam| + 1) * Real.exp (|lam| + 1)) ≤ C_B)
    (hwsum : (16 / LT) * (w0 * (10 ^ 4 * D0) + ∑ r : Fin m, wt r * (4000 * Dt r)) ≤ 1) :
    (16 / LT) * (Real.exp (-lam * u + 2 * |lam|) *
      (w0 * (10 ^ 8 * D0 * Real.exp (8 * |lam| + 1) * σ⁻¹ * Z0 * ∏ k : Fin m, (et k * Zt k)) +
        ∑ r : Fin m, wt r * (10000 * Real.exp (8 * |lam| + 1) * σ⁻¹ * Z0 *
          (4000 * Dt r * Zt r * ∏ k ∈ Finset.univ.erase r, (et k * Zt k))))) ≤
      C_B * σ⁻¹ * Real.exp (-lam * u) * Z_all := by
  have hZall_nn : 0 ≤ Z_all := by rw [← hZ_prod]; exact mul_nonneg hZ0 (Finset.prod_nonneg fun k _ => hZ_nn k)
  have h0_bd : w0 * (10 ^ 8 * D0 * Real.exp (8 * |lam| + 1) * σ⁻¹ * Z0 * ∏ k : Fin m, (et k * Zt k)) ≤
      (w0 * (10 ^ 4 * D0)) * (10000 * Real.exp (8 * |lam| + 1) * Real.exp (|lam| + 1) * σ⁻¹ * Z_all) := by
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hprod_Abt (show 0 ≤ 10 ^ 8 * D0 * Real.exp (8 * |lam| + 1) * σ⁻¹ * Z0 by positivity)) hw0
    refine h1.trans_eq ?_; rw [← hZ_prod]; ring
  have hr_bd : ∀ r : Fin m, wt r * (10000 * Real.exp (8 * |lam| + 1) * σ⁻¹ * Z0 *
        (4000 * Dt r * Zt r * ∏ k ∈ Finset.univ.erase r, (et k * Zt k))) ≤
      (wt r * (4000 * Dt r)) * (10000 * Real.exp (8 * |lam| + 1) * Real.exp (|lam| + 1) * σ⁻¹ * Z_all) := fun r => by
    have hDt_r := hDt r; have hZ_r := hZ_nn r
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hprod_erase r) (show 0 ≤ 4000 * Dt r * Zt r by positivity))
        (show 0 ≤ 10000 * Real.exp (8 * |lam| + 1) * σ⁻¹ * Z0 by positivity)) (hwt r)
    refine h1.trans_eq ?_
    have hZ_er : Zt r * ∏ k ∈ Finset.univ.erase r, Zt k = ∏ k : Fin m, Zt k :=
      Finset.mul_prod_erase Finset.univ Zt (Finset.mem_univ r)
    rw [← hZ_prod, ← hZ_er]; ring
  have hsum_bd : w0 * (10 ^ 8 * D0 * Real.exp (8 * |lam| + 1) * σ⁻¹ * Z0 * ∏ k : Fin m, (et k * Zt k)) +
        ∑ r : Fin m, wt r * (10000 * Real.exp (8 * |lam| + 1) * σ⁻¹ * Z0 *
          (4000 * Dt r * Zt r * ∏ k ∈ Finset.univ.erase r, (et k * Zt k))) ≤
      (w0 * (10 ^ 4 * D0) + ∑ r : Fin m, wt r * (4000 * Dt r)) *
        (10000 * Real.exp (8 * |lam| + 1) * Real.exp (|lam| + 1) * σ⁻¹ * Z_all) := by
    rw [add_mul, Finset.sum_mul]; exact add_le_add h0_bd (Finset.sum_le_sum fun r _ => hr_bd r)
  have hstep1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos (-lam * u + 2 * |lam|)).le)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 16) hLT.le)
  refine hstep1.trans ?_
  rw [show Real.exp (-lam * u + 2 * |lam|) = Real.exp (-lam * u) * Real.exp (2 * |lam|) from Real.exp_add _ _]
  set S_w : ℝ := w0 * (10 ^ 4 * D0) + ∑ r : Fin m, wt r * (4000 * Dt r)
  have hrew : (16 / LT) * (Real.exp (-lam * u) * Real.exp (2 * |lam|) *
      (S_w * (10000 * Real.exp (8 * |lam| + 1) * Real.exp (|lam| + 1) * σ⁻¹ * Z_all))) =
      ((16 / LT) * S_w) *
        ((Real.exp (2 * |lam|) * (10000 * Real.exp (8 * |lam| + 1) * Real.exp (|lam| + 1))) *
          (σ⁻¹ * Real.exp (-lam * u) * Z_all)) := by ring
  rw [hrew]
  calc _ ≤ 1 * (C_B * (σ⁻¹ * Real.exp (-lam * u) * Z_all)) :=
        mul_le_mul hwsum (mul_le_mul_of_nonneg_right hExp_tot (by positivity)) (by positivity) zero_le_one
    _ = C_B * σ⁻¹ * Real.exp (-lam * u) * Z_all := by ring

/-- **Master Multi-Scale Sigma-Grid Collapse (Shared by Prop. 3.2 & Prop. 3.3):**
Collapses BOTH the main bump product sum and the `k = 1` prime-shift derivative sum over
`Fintype.piFinset I_tail × block1Grid (Δ 0) τ (a_win n_tail)` into
`C_B * σ⁻¹ * exp(-lam * u) * Z_all` with ZERO `2^ℓ` loss! -/
theorem multiscale_sigma_grid_collapse {M m j : ℕ} {c B C0 T δ V u τ μ_s : ℝ}
    (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hmj : m + 1 ≤ j)
    (hT : 1 < T) (hL2 : (10 ^ 20 : ℝ) ≤ L_2 T) (hL3_6 : (L_3 T) ^ 6 ≤ L_2 T)
    (hLT_big : (L_2 T) ^ (31 : ℕ) ≤ L_T T) (hT1 : Real.exp 6 ≤ T_j 1 T)
    (hL3_small : 100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T)
    (hδ_lb : c / L_T T ≤ δ) (hδ_ub : δ * L_T T ≤ (L_2 T) ^ 13)
    (hβm_le1 : β_j (m + 1) T ≤ 1) (hm_le : (m : ℝ) ≤ 10 ^ 5 * L_3 T)
    (hV0 : 0 < V) (hVB : V ≤ B * L_2 T)
    (hu_mem : 1 ≤ m → u ∈ Set.Icc (L_ell' V (m + 1) T) (U_ell' V (m + 1) T))
    (hu_m0 : m = 0 → |u| ≤ (B + C0 + 2) * L_2 T)
    (hC1'_L2 : (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / c)|) ≤ L_2 T)
    (hcm : 10 ^ 7 * (1 + |Real.log (1 / c)| + 16 * (B + C0 + 10)) ^ 2 ≤ c_bfh (m + 1) T)
    (hL2_z : 15000 * (1 + |Real.log (1 / c)|) ^ 2 * (30 * L_3 T) ^ 2 ≤ L_2 T)
    (hSi : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo M)
    (v_F w_F : ℕ → ℂ)
    (hsmall : ∀ p ∈ primeSet (T_j (m + 1) T), |μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ 1 / 2)
    (hcross : ∀ i : Fin (m + 1),
      4 * (|u| / sigma_sq_ell_j (m + 1) j T δ) * |μ_s| *
        ∑ p ∈ S_block (i.1 + 1) T,
          (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) ≤
        (1 / 4 : ℝ) * (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) ^ 2)
    (hWF : ∀ i : Fin (m + 1),
      μ_s ^ 2 * ∑ p ∈ S_block (i.1 + 1) T, (‖v_F p‖ + ‖w_F p‖) ^ 2 ≤
        (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) ^ 10) :
    let C1' := 100 * (B + C0 + 10)
    let Δ : Fin (m + 1) → ℝ := fun i => Δ_blk C1' (i.1 + 1) T
    let X : Fin (m + 1) → ℝ := fun i => X_blk C1' (i.1 + 1) T
    let I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
    let a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
    let σ := Real.sqrt (sigma_sq_ell_j (m + 1) j T δ)
    let lam := u / sigma_sq_ell_j (m + 1) j T δ
    let Ŷ : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
      steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSi i) (v_x (T_j j T) δ) (w_x (T_j j T) δ)
    let F_hat : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
      steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSi i) v_F w_F
    let Eb : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat i ω) *
        (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    let Ed : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat i ω) *
        blockDerivEnv (Δ i) (X i) (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    let w_blk : Fin (m + 1) → ℝ := fun i =>
      ∑ p ∈ S_block (i.1 + 1) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖
    let Z_all := ∫ ω : SteinhausSpace M,
      Real.exp (lam * (∑ i : Fin (m + 1), Ŷ i ω) + μ_s * (∑ i : Fin (m + 1), F_hat i ω)) ∂(steinhausMeasure M)
    let C_B := 10 ^ 6 * Real.exp (200 * (B + C0 + 10))
    (∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        Eb 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k) ≤
      C_B * σ⁻¹ * Real.exp (-lam * u) * Z_all) ∧
    ((16 / L_T T) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        (w_blk 0 * (Ed 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
          ∑ r : Fin m, w_blk r.succ * (Eb 0 n₀ * (Ed r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb k.succ (n_tail k)))) ≤
      C_B * σ⁻¹ * Real.exp (-lam * u) * Z_all) := by
  intro C1' Δ X I_tail a_win σ lam Ŷ F_hat Eb Ed w_blk Z_all C_B
  have hL2_pos : 0 < L_2 T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hC1'_ge : 1000 ≤ C1' := by dsimp only [C1']; linarith
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 : (L_2 T) ^ 13 ≤ (1 / 2 : ℝ) * L_T T := by
      have h18 : (2 : ℝ) ≤ (L_2 T) ^ 18 := by
        have : (10 ^ 20 : ℝ) ^ 18 ≤ (L_2 T) ^ 18 := pow_le_pow_left₀ (by positivity) hL2 18
        linarith [show (2 : ℝ) ≤ (10 ^ 20 : ℝ) ^ 18 by norm_num]
      nlinarith [pow_pos hL2_pos 13, show (L_2 T) ^ 13 * (L_2 T) ^ 18 = (L_2 T) ^ 31 by ring]
    rw [← mul_le_mul_iff_left₀ hLT_pos]; linarith
  have hσ_lo := sigma_sq_block1_lower hc (by omega : 1 ≤ m + 1) hmj hT (by linarith) hLT_big hL3_small hδ_lb hδ_ub
  have hzm_ge1 : 1 ≤ z_bfh (m + 1) T := by
    rw [z_bfh_eq_90_log_c _ hL2_pos]
    have hcm_ge : Real.exp 1 ≤ c_bfh (m + 1) T := by
      have h1 : (1 : ℝ) ≤ (1 + |Real.log (1 / c)| + 16 * (B + C0 + 10)) ^ 2 :=
        one_le_pow₀ (by linarith [abs_nonneg (Real.log (1 / c))])
      linarith [Real.exp_one_lt_d9, show (10 ^ 7 : ℝ) ≤ c_bfh (m + 1) T by nlinarith only [hcm, h1]]
    have hlog1 : (1 : ℝ) ≤ Real.log (c_bfh (m + 1) T) := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hcm_ge
    linarith only [hlog1]
  have hσ_up := two_sigma_sq_upper hc (by omega : 1 ≤ m + 1) hmj hT (by linarith) hT1 hβm_le1 hzm_ge1 hδ_lb hδ_le_half
  have hz_le_z1 : z_bfh (m + 1) T ≤ 30 * L_3 T := by
    have h1 := z_bfh_anti (by omega : 1 ≤ m + 1) hL2_pos; rwa [z_bfh_one hL2_pos] at h1
  have hz_nn : 0 ≤ z_bfh (m + 1) T := by linarith only [hzm_ge1]
  have hσ_sq_ub : sigma_sq_ell_j (m + 1) j T δ ≤ L_2 T := by
    have h1 : 2 * sigma_sq_ell_j (m + 1) j T δ ≤
        L_2 T - z_bfh (m + 1) T + 15000 * (1 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2 :=
      hσ_up.trans (by linarith only [min_le_right (L_delta δ) (L_2 T - z_bfh (m + 1) T)])
    have h2 : (z_bfh (m + 1) T) ^ 2 ≤ (30 * L_3 T) ^ 2 := pow_le_pow_left₀ hz_nn hz_le_z1 2
    have h3 : 15000 * (1 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2 ≤ L_2 T :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hL2_z
    linarith only [h1, h3, hz_nn]
  have hvar1_ub : blockVar (S_block 1 T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) ≤ L_2 T := by
    refine (?_ : blockVar (S_block 1 T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) ≤
      sigma_sq_ell_j (m + 1) j T δ).trans hσ_sq_ub
    unfold sigma_sq_ell_j blockVar
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => primeSet_mono (T_j_mono (by omega : 1 ≤ m + 1) hT.le hL2_pos)
        (S_block_subset_primeSet le_rfl T hp))
      fun _ _ _ => by positivity) (by norm_num)
  set σ₁ := Real.sqrt (blockVar (S_block 1 T) (v_x (T_j j T) δ) (w_x (T_j j T) δ))
  have hσ₁_sq : σ₁ ^ 2 = blockVar (S_block 1 T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) := Real.sq_sqrt (by linarith only [hσ_lo.1, hL2_pos])
  have hσ₁_pos : 0 < σ₁ := Real.sqrt_pos.mpr (by linarith only [hσ_lo.1, hL2_pos])
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith only [hσ_lo.1, hσ_lo.2, hL2_pos])
  have hσ_cmp : σ ≤ 4 * σ₁ := by
    have hsq : σ ^ 2 ≤ (4 * σ₁) ^ 2 := by rw [Real.sq_sqrt (by linarith only [hσ_lo.2, hL2_pos]), mul_pow, hσ₁_sq]; linarith only [hσ_lo.1, hσ_sq_ub]
    nlinarith only [hsq, hσ_pos, hσ₁_pos]
  have hσ_le_L2 : σ ≤ L_2 T := by rw [Real.sqrt_le_left hL2_pos.le]; nlinarith only [hσ_sq_ub, hL2]
  have hu_le : |u| ≤ (B + C0 + 10) * L_2 T := by
    by_cases hm0 : m = 0
    · linarith only [hu_m0 hm0, hL2_pos]
    · have hu := hu_mem (by omega); unfold L_ell' U_ell' at hu
      have hc1 : c_bfh (m + 1) T ≤ L_2 T := by
        have h1 := c_bfh_anti (by omega : 1 ≤ m + 1) hL2_pos; rw [c_bfh_one hL2_pos] at h1
        exact h1.trans (show (L_2 T) ^ (1 / 3 : ℝ) ≤ L_2 T by
          conv_rhs => rw [← Real.rpow_one (L_2 T)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2]) (by norm_num))
      exact abs_le.mpr ⟨by nlinarith only [hu.1, hV0, hc1, hB, hC0, hL2_pos], by nlinarith only [hu.2, hVB, hc1, hB, hC0, hL2_pos]⟩
  have hlam_abs : |lam| = |u| / sigma_sq_ell_j (m + 1) j T δ := by
    dsimp only [lam]; rw [abs_div, abs_of_pos (a := sigma_sq_ell_j (m + 1) j T δ) (by linarith only [hσ_lo.2, hL2_pos])]
  have hlam_le : |lam| ≤ 16 * (B + C0 + 10) := by
    rw [hlam_abs, div_le_iff₀ (by linarith only [hσ_lo.2, hL2_pos])]; nlinarith only [hu_le, hσ_lo.2, hB, hC0]
  have hlam_le_C1' : |lam| ≤ C1' := by dsimp only [C1']; linarith only [hlam_le, hB, hC0]
  have ha_win_le : ∀ n_tail ∈ Fintype.piFinset I_tail, |a_win n_tail| + 2 ≤ (B + C0 + 20) * L_2 T := by
    intro n_tail hnt; rw [Fintype.mem_piFinset] at hnt
    have hsum_abs : |∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)| ≤ L_2 T :=
      tail_grid_sum_abs_le_L2 hL2 hL3_6 hm_le n_tail hnt
    dsimp only [a_win]; linarith only [abs_sub u (∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)), hu_le, hsum_abs, hL2]
  let Z : Fin (m + 1) → ℝ := fun i =>
    ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ i ω + μ_s * F_hat i ω) ∂(steinhausMeasure M)
  have hZ_nn : ∀ i, 0 ≤ Z i := fun i => MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  have hZ_prod : Z 0 * ∏ k : Fin m, Z k.succ = Z_all := by
    rw [← Fin.prod_univ_succ Z]
    exact steinhaus_multiblock_tilt_prod_Z (fun i => S_block (i.1 + 1) T) hSi
      (fun i₁ i₂ hne => S_block_pairwise_disjoint hT.le hL2_pos (by omega) (by omega)
        (by intro h; exact hne (Fin.ext (by omega))))
      (v_x (T_j j T) δ) (w_x (T_j j T) δ) v_F w_F lam μ_s
  have hblk1 : ∀ n_tail ∈ Fintype.piFinset I_tail,
      (∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail), Real.exp (lam * gridPoint (Δ 0) τ n₀) * Eb 0 n₀ ≤
        (10000 * Real.exp (8 * |lam| + 1) * σ⁻¹) * Z 0) ∧
      (∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail), Real.exp (lam * gridPoint (Δ 0) τ n₀) * Ed 0 n₀ ≤
        (10 ^ 8 * (Δ 0) ^ 12 * Real.exp (8 * |lam| + 1) * σ⁻¹) * Z 0) := fun n_tail hnt =>
    block1_bump_and_deriv_bounds (hSi 0) v_F w_F hC1'_ge hL2 hσ₁_pos hσ_pos hσ_cmp hσ_le_L2
      hσ₁_sq.le hvar1_ub
      (fun p hp => prime_block_norm_le_four hc (by omega) hmj hT (by linarith) hLT_big hL3_small hδ_lb
        (primeSet_mono (T_j_mono (by omega : 1 ≤ m + 1) hT.le hL2_pos) (S_block_subset_primeSet le_rfl T hp)))
      hlam_le_C1' (by positivity : (0 : ℝ) ≤ (B + C0 + 20) * L_2 T) (by dsimp only [C1']; nlinarith only [hB, hC0, hL2_pos])
      (fun p hp => hsmall p (primeSet_mono (T_j_mono (by omega : 1 ≤ m + 1) hT.le hL2_pos) (S_block_subset_primeSet le_rfl T hp)))
      (by simpa only [hlam_abs, Fin.val_zero, zero_add] using hcross 0)
      (by simpa only [Fin.val_zero, zero_add] using hWF 0) (ha_win_le n_tail hnt)
  have hblkt : ∀ k : Fin m,
      (∑ n ∈ I_tail k, Real.exp (lam * gridPoint (Δ k.succ) τ n) * Eb k.succ n ≤
        Real.exp (2 * (|lam| + 1) * (c_bfh (k.1 + 2) T)⁻¹) * Z k.succ) ∧
      (∑ n ∈ I_tail k, Real.exp (lam * gridPoint (Δ k.succ) τ n) * Ed k.succ n ≤
        (4000 * (c_bfh (k.1 + 2) T) ^ 12) * Z k.succ) := fun k => by
    have hk := k.isLt
    have hci_k : 10 ^ 7 * (1 + |Real.log (1 / c)| + |lam|) ^ 2 ≤ c_bfh (k.1 + 2) T := by
      have h1 : (1 + |Real.log (1 / c)| + |lam|) ^ 2 ≤ (1 + |Real.log (1 / c)| + 16 * (B + C0 + 10)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
        (hcm.trans (c_bfh_anti (by omega : k.1 + 2 ≤ m + 1) hL2_pos))
    exact tail_block_bump_and_deriv_bounds hc (by omega) (by omega) hT hL2_pos
      ((Real.exp_le_exp.mpr (by norm_num : (4 : ℝ) ≤ 6)).trans hT1)
      ((β_j_mono (by omega : k.1 + 2 ≤ m + 1) hL2_pos).trans hβm_le1) hδ_lb (hSi k.succ) v_F w_F hci_k
      (fun p hp => hsmall p (primeSet_mono (T_j_mono (by omega : k.1 + 2 ≤ m + 1) hT.le hL2_pos)
        (S_block_subset_primeSet (by omega) T hp)))
      (by simpa only [hlam_abs, Fin.val_succ, Δ_blk, show k.1 + 1 + 1 = k.1 + 2 by omega,
        show k.1 + 2 ≠ 1 by omega, ↓reduceIte] using hcross k.succ)
      (by simpa only [Fin.val_succ, Δ_blk, show k.1 + 1 + 1 = k.1 + 2 by omega,
        show k.1 + 2 ≠ 1 by omega, ↓reduceIte] using hWF k.succ)
  have hwin : ∀ n_tail ∈ Fintype.piFinset I_tail, ∀ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
      u - 2 ≤ gridPoint (Δ 0) τ n₀ + ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k) ∧
      gridPoint (Δ 0) τ n₀ + ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k) ≤ u := fun n_tail _ n₀ hn₀ => by
    have hm := (Finset.mem_filter.mp hn₀).2; dsimp only [a_win] at hm; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hcol := sigma_grid_bump_and_deriv_collapse (τ := fun _ => τ) (lam := lam) (u := u)
    I_tail (fun n_tail => block1Grid (Δ 0) τ (a_win n_tail)) hwin
    (Eb 0) (Ed 0) (fun _ => MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (bfhBumpSq_nonneg _ _ _))
    (fun _ => MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (blockDerivEnv_nonneg _ _ _))
    (fun k => Eb k.succ) (fun k => Ed k.succ)
    (fun _ _ => MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (bfhBumpSq_nonneg _ _ _))
    (fun _ _ => MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (blockDerivEnv_nonneg _ _ _))
    (Ab₀ := (10000 * Real.exp (8 * |lam| + 1) * σ⁻¹) * Z 0)
    (Ad₀ := (10 ^ 8 * (Δ 0) ^ 12 * Real.exp (8 * |lam| + 1) * σ⁻¹) * Z 0)
    (w₀ := w_blk 0)
    (Ab_t := fun k => Real.exp (2 * (|lam| + 1) * (c_bfh (k.1 + 2) T)⁻¹) * Z k.succ)
    (Ad_t := fun k => (4000 * (c_bfh (k.1 + 2) T) ^ 12) * Z k.succ)
    (w_t := fun k => w_blk k.succ)
    (by positivity) (by positivity)
    (Finset.sum_nonneg fun p hp => mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (primeSet_prime _ p (S_block_subset_primeSet le_rfl T hp)).one_le)) (Real.sqrt_nonneg _)) (norm_nonneg _))
    (fun r => Finset.sum_nonneg fun p hp => mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (primeSet_prime _ p (S_block_subset_primeSet (by omega) T hp)).one_le)) (Real.sqrt_nonneg _)) (norm_nonneg _))
    (fun n_tail hnt => (hblk1 n_tail hnt).1) (fun n_tail hnt => (hblk1 n_tail hnt).2)
    (fun k => (hblkt k).1) (fun k => (hblkt k).2)
  have htail_prod_exp : ∏ k : Fin m, Real.exp (2 * (|lam| + 1) * (c_bfh (k.1 + 2) T)⁻¹) ≤ Real.exp (|lam| + 1) := by
    rw [← Real.exp_sum, ← Finset.mul_sum]; refine Real.exp_le_exp.mpr ?_
    have hsum_inv : ∑ k : Fin m, (c_bfh (k.1 + 2) T)⁻¹ ≤ 1 / 2 := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      have hrew : ∑ k : Fin m, (c_bfh (k.1 + 2) T)⁻¹ = ∑ i ∈ Finset.Icc 2 (m + 1), (c_bfh i T)⁻¹ := by
        refine Finset.sum_bij (fun k _ => k.1 + 2) ?_ ?_ ?_ ?_
        · intro k _; have hk := k.isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ _ k₂ _ heq; exact Fin.ext (by omega)
        · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨⟨i - 2, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hrew]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num : 1 ≤ 2))
        fun i _ _ => inv_nonneg.mpr (c_bfh_pos i hL2_pos).le).trans ?_
      exact sum_inv_c_bfh_le_half (ℓ := m + 1) (by omega) hL2_pos (by
        have h1 : (1 : ℝ) ≤ (1 + |Real.log (1 / c)| + 16 * (B + C0 + 10)) ^ 2 :=
          one_le_pow₀ (by linarith only [hB, hC0, abs_nonneg (Real.log (1 / c))])
        nlinarith only [hcm, h1])
    nlinarith only [hsum_inv, abs_nonneg lam]
  have hprod_Abt : ∏ k : Fin m, (Real.exp (2 * (|lam| + 1) * (c_bfh (k.1 + 2) T)⁻¹) * Z k.succ) ≤
      Real.exp (|lam| + 1) * ∏ k : Fin m, Z k.succ := by
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right htail_prod_exp (Finset.prod_nonneg fun k _ => hZ_nn k.succ)
  have hprod_erase : ∀ r : Fin m,
      ∏ k ∈ Finset.univ.erase r, (Real.exp (2 * (|lam| + 1) * (c_bfh (k.1 + 2) T)⁻¹) * Z k.succ) ≤
        Real.exp (|lam| + 1) * ∏ k ∈ Finset.univ.erase r, Z k.succ := fun r => by
    rw [Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun k _ => hZ_nn k.succ)
    have h1 : ∏ k ∈ Finset.univ.erase r, Real.exp (2 * (|lam| + 1) * (c_bfh (k.1 + 2) T)⁻¹) ≤
        ∏ k : Fin m, Real.exp (2 * (|lam| + 1) * (c_bfh (k.1 + 2) T)⁻¹) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        (Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [abs_nonneg lam]))
          (inv_nonneg.mpr (c_bfh_pos (r.1 + 2) hL2_pos).le)))
    exact h1.trans htail_prod_exp
  have hExp_tot : Real.exp (2 * |lam|) * (10000 * Real.exp (8 * |lam| + 1) * Real.exp (|lam| + 1)) ≤ C_B := by
    dsimp only [C_B]
    have hprod_e : Real.exp (2 * |lam|) * (10000 * Real.exp (8 * |lam| + 1) * Real.exp (|lam| + 1)) =
        10000 * Real.exp (11 * |lam| + 2) := by
      rw [mul_assoc 10000, ← Real.exp_add, mul_left_comm (Real.exp (2 * |lam|)) 10000, ← Real.exp_add]
      congr 2; ring
    rw [hprod_e]
    exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (by linarith only [hlam_le, hB, hC0])) (Real.exp_pos _).le (by norm_num)
  have hZall_nn : 0 ≤ Z_all := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · refine hcol.1.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_Abt (by positivity : 0 ≤ 10000 * Real.exp (8 * |lam| + 1) * σ⁻¹ * Z 0))
      (Real.exp_pos (-lam * u + 2 * |lam|)).le
    refine h1.trans ?_
    rw [show Real.exp (-lam * u + 2 * |lam|) = Real.exp (-lam * u) * Real.exp (2 * |lam|) from Real.exp_add _ _]
    have hrew : Real.exp (-lam * u) * Real.exp (2 * |lam|) *
        (10000 * Real.exp (8 * |lam| + 1) * σ⁻¹ * Z 0 * (Real.exp (|lam| + 1) * ∏ k : Fin m, Z k.succ)) =
        (Real.exp (2 * |lam|) * (10000 * Real.exp (8 * |lam| + 1) * Real.exp (|lam| + 1))) *
          (σ⁻¹ * Real.exp (-lam * u) * (Z 0 * ∏ k : Fin m, Z k.succ)) := by ring
    rw [hrew, hZ_prod]
    exact (mul_le_mul_of_nonneg_right hExp_tot (by positivity)).trans_eq (by ring)
  · have hmul := mul_le_mul_of_nonneg_left hcol.2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 16) hLT_pos.le)
    refine hmul.trans ?_
    have hw_nn : ∀ i : Fin (m + 1), 0 ≤ w_blk i := fun i =>
      Finset.sum_nonneg fun p hp => mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (primeSet_prime _ p (S_block_subset_primeSet (by omega) T hp)).one_le)) (Real.sqrt_nonneg _)) (norm_nonneg _)
    have hcm_w : 10 ^ 6 * (1 + |Real.log (1 / c)|) ≤ c_bfh (m + 1) T := by
      have h1 : 1 + |Real.log (1 / c)| ≤ (1 + |Real.log (1 / c)| + 16 * (B + C0 + 10)) ^ 2 := by
        nlinarith only [hB, hC0, abs_nonneg (Real.log (1 / c))]
      nlinarith only [h1, hcm]
    have hwsum := multiscale_deriv_weight_sum_le hc hmj hT hL2 hL3_6 hLT_big
      hT1 hβm_le1 hδ_lb hC1'_ge hC1'_L2 hcm_w
    dsimp only at hwsum
    exact collapse_deriv_postprocess (w0 := w_blk 0) (D0 := (Δ 0) ^ 12) (lam := lam) (u := u)
      (σ := σ) (LT := L_T T) (Z0 := Z 0) (Z_all := Z_all) (C_B := C_B)
      (wt := fun k => w_blk k.succ) (Dt := fun k => (c_bfh (k.1 + 2) T) ^ 12)
      (Zt := fun k => Z k.succ) (et := fun k => Real.exp (2 * (|lam| + 1) * (c_bfh (k.1 + 2) T)⁻¹))
      hLT_pos hσ_pos (hZ_nn 0) (fun k => hZ_nn k.succ) hZ_prod (hw_nn 0) (fun k => hw_nn k.succ)
      (pow_nonneg (show 0 ≤ Δ 0 by dsimp only [Δ, Δ_blk]; simp only [Fin.val_zero, zero_add, ↓reduceIte]; dsimp only [C1']; positivity) 12)
      (fun k => pow_nonneg (c_bfh_pos (k.1 + 2) hL2_pos).le 12)
      hprod_Abt hprod_erase hExp_tot hwsum

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `poly_mul_exp_neg_sq_le` at `A = 1, x = 1000`. -/
example : (1 : ℝ) * (1000 : ℝ) ^ 42 * Real.exp (-(1 / 2 : ℝ) * (1000 : ℝ) ^ 2) ≤ (1000 : ℝ) ^ (-(2 : ℤ)) :=
  poly_mul_exp_neg_sq_le le_rfl (by norm_num)

end MicroWindow.SeamAB
