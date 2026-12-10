/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.SeamACumulant
import MicroWindow.SeamAB.SeamATiltedMGF
import MicroWindow.SeamAB.SeamARatShift
import MicroWindow.SeamAB.Prop32GridCover
import Mathlib.Tactic

/-!
# companion Seam (a) — Per-Grid-Point Rational Poly Bridge (`SeamAPointwiseBridge`)

100% pure-Mathlib per-grid-point `c_H` bridge, `ratDiag` exponential bound, and `ratShift`
bound for **Proposition 3.3 / Seam (a)** (`this-series`, Wave 2A-2).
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

private lemma prod_erase_zero_fin {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), f i = ∏ k : Fin m, f k.succ := by
  refine Finset.prod_bij (fun i hi => i.pred (Finset.mem_erase.mp hi).1) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ h
    rw [← Fin.succ_pred i₁ (Finset.mem_erase.mp hi₁).1, ← Fin.succ_pred i₂ (Finset.mem_erase.mp hi₂).1, h]
  · intro k _; exact ⟨k.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, Finset.mem_univ _⟩, Fin.pred_succ k⟩
  · intro i hi; rw [Fin.succ_pred i (Finset.mem_erase.mp hi).1]

private lemma prod_erase_succ_fin {m : ℕ} (f : Fin (m + 1) → ℝ) (r : Fin m) :
    ∏ i ∈ Finset.univ.erase r.succ, f i = f 0 * ∏ k ∈ Finset.univ.erase r, f k.succ := by
  have hmem0 : (0 : Fin (m + 1)) ∈ Finset.univ.erase r.succ :=
    Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero r).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hmem0]
  congr 1
  refine Finset.prod_bij (fun i hi => i.pred (Finset.mem_erase.mp hi).1) ?_ ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      (by rw [← heq, Fin.succ_pred]), Finset.mem_univ _⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [← Fin.succ_pred i₁ (Finset.mem_erase.mp hi₁).1, ← Fin.succ_pred i₂ (Finset.mem_erase.mp hi₂).1, heq]
  · intro k hk
    exact ⟨k.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k,
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hk).1 (Fin.succ_injective _ h), Finset.mem_univ _⟩⟩,
      Fin.pred_succ k⟩
  · intro i hi; rw [Fin.succ_pred i (Finset.mem_erase.mp hi).1]

/-- Per-grid-point `c_H` bridge, `ratDiag` bound, and `ratShift` bound for Seam (a) Prop. 3.3. -/
theorem seam_a_grid_point_bridge {m j M q : ℕ} {c B C0 T δ x w₀ μ : ℝ}
    (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hℓj : m + 1 ≤ j)
    (hT_gt1 : 1 < T) (hL2_26 : (10 ^ 26 : ℝ) ≤ L_2 T) (hL3_200 : 200 ≤ L_3 T)
    (hL3_6 : (L_3 T) ^ 6 ≤ L_2 T) (hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hT1_ge2 : 2 ≤ T_j 1 T) (hδ_lb : c / L_T T ≤ δ)
    (hC1_L2 : (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / c)|) ≤ L_2 T)
    (hcm_1e5 : (10 ^ 5 : ℝ) ≤ c_bfh (m + 1) T)
    (hTℓ_le_x : T_j (m + 1) T ≤ x)
    (hw₀_pos : 0 < w₀) (hμ_pos : 0 < μ) (hq_ge1 : 1 ≤ q) (hq_eq : q = ⌊μ * w₀ / 2⌋₊)
    (hBF_le_M : ⌊T_j (m + 1) T⌋₊ ≤ M)
    (hXrat_le_M : ⌊T_j (m + 1) T⌋₊ ^ (2 * q) *
      (∏ i : Fin (m + 1), (⌊T_j (i.1 + 1) T⌋₊) ^
        (2 * (bfhBumpPoly (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) (X_blk (100 * (B + C0 + 10)) (i.1 + 1) T)).natDegree)) ≤ M)
    (hlen1 : ((⌊T_j (m + 1) T⌋₊ ^ (2 * q) *
      (∏ i : Fin (m + 1), (⌊T_j (i.1 + 1) T⌋₊) ^
        (2 * (bfhBumpPoly (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) (X_blk (100 * (B + C0 + 10)) (i.1 + 1) T)).natDegree)) : ℕ) : ℝ) *
      ((⌊T_j (m + 1) T⌋₊ ^ (2 * q) *
      (∏ i : Fin (m + 1), (⌊T_j (i.1 + 1) T⌋₊) ^
        (2 * (bfhBumpPoly (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) (X_blk (100 * (B + C0 + 10)) (i.1 + 1) T)).natDegree)) : ℕ) : ℝ) ≤
      T / (L_T T) ^ 5)
    (hF_shift : (8 / L_T T) * Real.exp 2 * μ *
      (∑ p ∈ primeSet (T_j (m + 1) T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) *
        ‖v_x x δ p - v_x (T_j j T) δ p‖) ≤ 1)
    (hsmall : ∀ p ∈ primeSet (T_j (m + 1) T),
      μ * (‖v_x x δ p - v_x (T_j j T) δ p‖ + ‖w_x x δ p - w_x (T_j j T) δ p‖) ≤ 1 / 2)
    (hSiM : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo M)
    (τ : ℝ) (n_tail : Fin m → ℤ) (n₀ : ℤ) :
    let C1' : ℝ := 100 * (B + C0 + 10)
    let Δ : Fin (m + 1) → ℝ := fun i => Δ_blk C1' (i.1 + 1) T
    let X : Fin (m + 1) → ℝ := fun i => X_blk C1' (i.1 + 1) T
    let B_blk : Fin (m + 1) → ℕ := fun i => ⌊T_j (i.1 + 1) T⌋₊
    let B_F : ℕ := ⌊T_j (m + 1) T⌋₊
    let N_prod : ℕ := ∏ i : Fin (m + 1), (B_blk i) ^ (2 * (bfhBumpPoly (Δ i) (X i)).natDegree)
    let X_rat : ℕ := B_F ^ (2 * q) * N_prod
    let v_F : ℕ → ℂ := fun p => v_x x δ p - v_x (T_j j T) δ p
    let w_F : ℕ → ℂ := fun p => w_x x δ p - w_x (T_j j T) δ p
    let Ŷ : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
      steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSiM i) (v_x (T_j j T) δ) (w_x (T_j j T) δ)
    let F_hat : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
      steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSiM i) v_F w_F
    let F_fn : ℝ → ℝ := fun t => (S_ell_x (m + 1) x T δ t - S_ell_j (m + 1) j T δ t) ^ (2 * q)
    let Eb_p : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, Real.exp (μ * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    let Eb_m : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, Real.exp ((-μ) * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    let Ed_p : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, Real.exp (μ * F_hat i ω) * blockDerivEnv (Δ i) (X i) (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    let Ed_m : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, Real.exp ((-μ) * F_hat i ω) * blockDerivEnv (Δ i) (X i) (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    let w_blk : Fin (m + 1) → ℝ := fun i =>
      ∑ p ∈ S_block (i.1 + 1) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖
    ∃ c_H : ℕ × ℕ → ℂ,
      (∀ t : ℝ, F_fn t *
        ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
          ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
            (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k))) =
        ‖ratPoly X_rat X_rat c_H t‖ ^ 2) ∧
      (ratDiag X_rat X_rat c_H / w₀ ^ (2 * q) ≤
        Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k))) ∧
      ((8 / L_T T) * |ratShift X_rat X_rat c_H| / w₀ ^ (2 * q) ≤
        40001 * Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
        2 * (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) *
          ((w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k)))) +
           (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k)))))))) := by
  intro C1' Δ X B_blk B_F N_prod X_rat v_F w_F Ŷ F_hat F_fn Eb_p Eb_m Ed_p Ed_m w_blk
  have hT_pos : 0 < T := by linarith only [hT_gt1]
  have hLT_pos : 0 < L_T T := Real.log_pos hT_gt1
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hℓ1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hB_ge1 : ∀ i : Fin (m + 1), 1 ≤ B_blk i := fun i =>
    Nat.le_floor (by push_cast; linarith only [hT1_ge2, T_j_mono (by omega : 1 ≤ i.1 + 1) hT_gt1.le hL2_pos])
  have hBF_ge1 : 1 ≤ B_F := Nat.le_floor (by push_cast; linarith only [hT1_ge2, T_j_mono hℓ1 hT_gt1.le hL2_pos])
  have hN_ge1 : 1 ≤ N_prod := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (hB_ge1 i)
  have hXrat_ge1 : 1 ≤ X_rat := Nat.mul_pos (Nat.one_le_pow _ _ hBF_ge1) hN_ge1
  have hBM : ∀ i : Fin (m + 1), B_blk i ≤ M := fun i =>
    (Nat.floor_mono (T_j_mono (by have := i.isLt; omega : i.1 + 1 ≤ m + 1) hT_gt1.le hL2_pos)).trans hBF_le_M
  have hS_subB : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo (B_blk i) :=
    fun i => S_block_subset_primesUpTo (by omega) T
  have hSF_subB : primeSet (T_j (m + 1) T) ⊆ primesUpTo B_F := fun p hp =>
    mem_primesUpTo.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2, primeSet_prime _ p hp⟩
  have hSFM : primeSet (T_j (m + 1) T) ⊆ primesUpTo M := fun _ hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hSF_subB hp)).1.trans hBF_le_M, (mem_primesUpTo.mp (hSF_subB hp)).2⟩
  have hdisj : ∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → Disjoint (S_block (i₁.1 + 1) T) (S_block (i₂.1 + 1) T) :=
    fun i₁ i₂ hne => S_block_pairwise_disjoint hT_gt1.le hL2_pos (by omega) (by omega)
      (fun h => hne (Fin.ext (by omega)))
  set C_pref : ℝ := ((2 * (q : ℝ)) / (Real.exp 1 * μ * w₀)) ^ (2 * q)
  have hpref_le : C_pref ≤ Real.exp (-μ * w₀ + 2) := seam_a_moment_prefactor_le hμ_pos hw₀_pos hq_eq
  have hCpref_eq : ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) / w₀ ^ (2 * q) = C_pref := by
    dsimp only [C_pref]; rw [← div_pow, div_div]
  let u_vec : Fin (m + 1) → ℝ := Fin.cons (gridPoint (Δ 0) τ n₀) (fun k => gridPoint (Δ k.succ) τ (n_tail k))
  obtain ⟨c_H, hdet, hst⟩ := prod_Fpow_mul_blockBumps_eq_ratPoly (M := M) hBF_ge1 hBF_le_M
    (primeSet (T_j (m + 1) T)) hSF_subB v_F w_F B_blk hB_ge1 hBM (fun i => S_block (i.1 + 1) T) hS_subB
    (fun _ => v_x (T_j j T) δ) (fun _ => w_x (T_j j T) δ) u_vec (fun i => bfhBumpPoly (Δ i) (X i))
  have hdet_sq : ∀ t : ℝ, F_fn t *
      ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
        ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
          (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k))) =
      ‖ratPoly X_rat X_rat c_H t‖ ^ 2 := fun t => by
    rw [← hdet t, norm_sq_prod_Fpow_blockBumps, Fin.prod_univ_succ]
    have hF_eq : primeBlockSum (primeSet (T_j (m + 1) T)) v_F w_F t =
        S_ell_x (m + 1) x T δ t - S_ell_j (m + 1) j T δ t :=
      (S_ell_x_sub_S_ell_j_eq_primeBlockSum hT_gt1.le hL2_pos hℓj hTℓ_le_x t).symm
    dsimp only [F_fn, u_vec, Y_block]
    rw [hF_eq]; simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, zero_add]
  have hst_sq : ∀ ω : SteinhausSpace M, ‖steinhausRatPoly M X_rat X_rat c_H ω‖ ^ 2 =
      (∑ i : Fin (m + 1), F_hat i ω) ^ (2 * q) *
        ∏ i : Fin (m + 1), (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) := fun ω => by
    rw [← hst ω, norm_sq_prod_Fpow_blockBumps, steinhaus_F_eq_sum_blocks hT_gt1.le hL2_pos hT1_ge2 v_F w_F hSFM hSiM ω]
  have hdiag_raw := seam_a_ratDiag_le_exp_sum (max_le hXrat_le_M hXrat_le_M) c_H hq_ge1 hμ_pos
    (fun i => S_block (i.1 + 1) T) hSiM hdisj (v_x (T_j j T) δ) (w_x (T_j j T) δ) v_F w_F u_vec Δ X hst_sq
  dsimp only at hdiag_raw
  have hprod_p : (∏ i : Fin (m + 1), ∫ ω, Real.exp (μ * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) ∂(steinhausMeasure M)) =
      Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) := by
    rw [Fin.prod_univ_succ]; simp [Eb_p, u_vec]
  have hprod_m : (∏ i : Fin (m + 1), ∫ ω, Real.exp ((-μ) * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) ∂(steinhausMeasure M)) =
      Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k) := by
    rw [Fin.prod_univ_succ]; simp [Eb_m, u_vec]
  have hEb_sum_nn : 0 ≤ Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
      Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k) :=
    add_nonneg (mul_nonneg (MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (bfhBumpSq_nonneg _ _ _))
      (Finset.prod_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (bfhBumpSq_nonneg _ _ _)))
      (mul_nonneg (MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (bfhBumpSq_nonneg _ _ _))
      (Finset.prod_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (bfhBumpSq_nonneg _ _ _)))
  have hdiag_le : ratDiag X_rat X_rat c_H / w₀ ^ (2 * q) ≤
      Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
        Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) := by
    rw [hprod_p, hprod_m] at hdiag_raw
    have h1 := (div_le_div_of_nonneg_right hdiag_raw (pow_nonneg hw₀_pos.le (2 * q)))
    rw [mul_div_right_comm, hCpref_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hpref_le hEb_sum_nn)
  -- `ratShift` bound
  have hΔ_ge10 : ∀ i : Fin (m + 1), 10 ≤ Δ i := fun i => by
    dsimp only [Δ, Δ_blk]; split_ifs
    · dsimp only [C1']; nlinarith only [hB, hC0, hL2_100]
    · exact (by norm_num : (10 : ℝ) ≤ 10 ^ 5).trans (hcm_1e5.trans (c_bfh_anti (by have := i.isLt; omega) hL2_pos))
  have hX_ge1 : ∀ i : Fin (m + 1), 1 ≤ X i := fun i => by
    dsimp only [X, X_blk]; split_ifs
    · have h1 : (1 : ℝ) ≤ (C1' * L_2 T) ^ 10 := one_le_pow₀ (by dsimp only [C1']; nlinarith only [hB, hC0, hL2_100])
      linarith only [h1]
    · have hc_ge := hcm_1e5.trans (c_bfh_anti (by have := i.isLt; omega : i.1 + 1 ≤ m + 1) hL2_pos)
      have h1 : (1 : ℝ) ≤ (c_bfh (i.1 + 1) T) ^ 9 := one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 10 ^ 5).trans hc_ge)
      have h2 : (1 : ℝ) ≤ 1 + (z_bfh (i.1 + 1) T) ^ 2 := by linarith only [sq_nonneg (z_bfh (i.1 + 1) T)]
      nlinarith only [h1, h2]
  set P₀ : ℕ := ⌊(L_T T) ^ ((3 : ℝ) / 2)⌋₊
  have hv_small : ∀ (i : Fin (m + 1)) (p : ℕ), p ∈ S_block (i.1 + 1) T → P₀ < p →
      2 * ‖v_x (T_j j T) δ p‖ ≤ (Δ i) ^ (-(4 : ℤ)) := fun i p hp hP₀ => by
    have hpr := S_block_prime (i.1 + 1) T p hp
    have hp_le_fl : (p : ℝ) ≤ (⌊T_j (i.1 + 1) T⌋₊ : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (S_block_subset_primeSet (by omega) T hp)).1).2
    have hp_le_Tj : (p : ℝ) ≤ T_j j T :=
      hp_le_fl.trans ((Nat.floor_le (T_j_pos _ hT_pos).le).trans (T_j_mono (by have := i.isLt; omega) hT_gt1.le hL2_pos))
    have hlogTj : 0 < Real.log (T_j j T) :=
      Real.log_pos (by linarith only [hT1_ge2, T_j_mono (by omega : 1 ≤ j) hT_gt1.le hL2_pos])
    have hv_bd := norm_v_x_le hpr (lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb) hp_le_Tj hlogTj
    have hβ1_le1 : β_j 1 T ≤ 1 := by
      rw [β_j_one]; unfold beta0
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hL2_100]) (by norm_num)
    have hZ_Tj := Z_lam_T_j_le hc le_rfl (by omega : 1 ≤ j) hT_gt1 hL2_pos hβ1_le1 hδ_lb
    rw [z_bfh_one hL2_pos] at hZ_Tj
    have hΔ_le_L2 : Δ i ≤ C1' * L_2 T := by
      dsimp only [Δ, Δ_blk]; split_ifs
      · exact le_rfl
      · have hc_L2 : c_bfh (i.1 + 1) T ≤ L_2 T := (c_bfh_anti (by omega : 1 ≤ i.1 + 1) hL2_pos).trans (by
          unfold c_bfh; rw [β_j_one]; unfold beta0; rw [← Real.rpow_mul hL2_pos.le]
          calc (L_2 T) ^ (-(30 : ℝ) * -(1 / 90 : ℝ)) ≤ (L_2 T) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_100]) (by norm_num)
            _ = L_2 T := Real.rpow_one _)
        dsimp only [C1']; nlinarith only [hc_L2, hB, hC0, hL2_pos]
    have hΔ4_le : (Δ i) ^ 4 ≤ (L_2 T) ^ 5 := by
      have hC1_le : C1' ^ 4 ≤ L_2 T :=
        (pow_le_pow_right₀ (by dsimp only [C1']; linarith only [hB, hC0]) (by omega : 4 ≤ 12)).trans
          ((le_mul_of_one_le_right (by dsimp only [C1']; positivity) (by linarith only [abs_nonneg (Real.log (1 / c))])).trans hC1_L2)
      have h1 : (Δ i) ^ 4 ≤ C1' ^ 4 * (L_2 T) ^ 4 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [hΔ_ge10 i]) hΔ_le_L2 4
      have h2 := mul_le_mul_of_nonneg_right hC1_le (pow_nonneg hL2_pos.le 4)
      rw [← pow_succ'] at h2; exact h1.trans h2
    have hP₀_lt : (L_T T) ^ ((3 : ℝ) / 2) < (p : ℝ) := by
      have h1 : (P₀ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hP₀
      linarith only [h1, Nat.lt_floor_add_one ((L_T T) ^ ((3 : ℝ) / 2))]
    have hsqrt_ge : (L_T T) ^ ((3 : ℝ) / 4) ≤ Real.sqrt (p : ℝ) := by
      calc (L_T T) ^ ((3 : ℝ) / 4) = Real.sqrt ((L_T T) ^ ((3 : ℝ) / 2)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLT_pos.le]; congr 1; norm_num
        _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt hP₀_lt.le
    have h2v : 2 * ‖v_x (T_j j T) δ p‖ ≤ (L_2 T) ^ 2 / (L_T T) ^ ((3 : ℝ) / 4) := by
      have h1 : 2 * (11 + 2 * Z_lam (δ * Real.log (T_j j T))) ≤ (L_2 T) ^ 2 := by
        have hL3_le : 30 * L_3 T ≤ L_2 T := by
          have h1' : (30 : ℝ) * L_3 T ≤ (L_3 T) ^ 6 := by
            have h5 : (30 : ℝ) ≤ (L_3 T) ^ 5 := (by linarith only [hL3_200] : (30 : ℝ) ≤ L_3 T).trans
              (le_self_pow₀ (by linarith only [hL3_200]) (by omega))
            have hm := mul_le_mul_of_nonneg_right h5 (by linarith only [hL3_200] : (0 : ℝ) ≤ L_3 T)
            rwa [← pow_succ] at hm
          exact h1'.trans hL3_6
        have hlogc_le : 1 + |Real.log (1 / c)| ≤ L_2 T :=
          (le_mul_of_one_le_left (by linarith only [abs_nonneg (Real.log (1 / c))])
            (one_le_pow₀ (by linarith only [hB, hC0] : (1 : ℝ) ≤ 100 * (B + C0 + 10)))).trans hC1_L2
        nlinarith only [hZ_Tj, hL3_le, hlogc_le, hL2_100]
      calc 2 * ‖v_x (T_j j T) δ p‖ ≤ 2 * (11 + 2 * Z_lam (δ * Real.log (T_j j T))) / Real.sqrt (p : ℝ) := by
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hv_bd (by norm_num)
        _ ≤ (L_2 T) ^ 2 / (L_T T) ^ ((3 : ℝ) / 4) :=
            div_le_div₀ (by positivity) h1 (Real.rpow_pos_of_pos hLT_pos _) hsqrt_ge
    rw [zpow_neg, zpow_ofNat, ← one_div]
    refine h2v.trans ?_
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLT_pos _) (pow_pos (by linarith only [hΔ_ge10 i]) 4), one_mul]
    have h7 : (L_2 T) ^ 7 ≤ (L_T T) ^ ((3 : ℝ) / 4) := by
      have h4 : ((L_2 T) ^ 7) ^ 4 ≤ ((L_T T) ^ ((3 : ℝ) / 4)) ^ 4 := by
        rw [← pow_mul, ← Real.rpow_natCast ((L_T T) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hLT_pos.le]
        norm_num
        have h28 : (L_2 T) ^ 28 ≤ L_T T := (pow_le_pow_right₀ (by linarith only [hL2_100]) (by omega : 28 ≤ 31)).trans hL2_31
        have hLT1 : 1 ≤ L_T T := le_trans (by linarith only [hL2_100])
          ((le_self_pow₀ (by linarith only [hL2_100]) (by omega : 31 ≠ 0)).trans hL2_31)
        exact h28.trans (le_self_pow₀ hLT1 (by omega))
      by_contra hlt; push Not at hlt
      linarith only [h4, pow_lt_pow_left₀ hlt (Real.rpow_nonneg hLT_pos.le _) (by omega : 4 ≠ 0)]
    have hmul := mul_le_mul_of_nonneg_left hΔ4_le (sq_nonneg (L_2 T))
    rw [← pow_add] at hmul; exact hmul.trans h7
  have hμF_small : ∀ (i : Fin (m + 1)) (p : ℕ), p ∈ S_block (i.1 + 1) T → P₀ < p → μ * ‖v_F p‖ ≤ 1 / 2 := fun i p hp _ => by
    have hp' : p ∈ primeSet (T_j (m + 1) T) :=
      primeSet_mono (T_j_mono (by have := i.isLt; omega) hT_gt1.le hL2_pos) (S_block_subset_primeSet (by omega) T hp)
    have := hsmall p hp'; nlinarith only [this, hμ_pos, norm_nonneg (w_F p)]
  have hsh_raw := seam_a_ratShift_pointwise_bound (max_le hXrat_le_M hXrat_le_M) hXrat_ge1 hXrat_ge1 c_H hq_ge1 hμ_pos
    (fun i => S_block (i.1 + 1) T) hSiM hdisj (v_x (T_j j T) δ) (w_x (T_j j T) δ) v_F w_F u_vec Δ X hΔ_ge10 hX_ge1
    hst_sq P₀ hv_small hμF_small
  dsimp only at hsh_raw
  -- Simplify `hsh_raw` multiplied by `(8 / L_T T) / w₀ ^ (2 * q)`
  have hscal := prop32_shift_scalars_le hT_gt1 hL2_26 hL2_31 hXrat_ge1 hXrat_ge1 hlen1
  have hF_sum_eq : ∑ r : Fin (m + 1), ∑ p ∈ S_block (r.1 + 1) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖ =
      ∑ p ∈ primeSet (T_j (m + 1) T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖ := by
    have hbi : primeSet (T_j (m + 1) T) = (Finset.univ : Finset (Fin (m + 1))).biUnion (fun i => S_block (i.1 + 1) T) := by
      rw [primeSet_T_j_eq_biUnion hℓ1 hT_gt1.le hL2_pos hT1_ge2]
      ext p; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨hi1, hi2⟩, hp⟩; exact ⟨⟨i - 1, by omega⟩, by simpa [show i - 1 + 1 = i by omega] using hp⟩
      · rintro ⟨i, hp⟩; exact ⟨i.1 + 1, ⟨by omega, by have := i.isLt; omega⟩, hp⟩
    rw [hbi, Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)]
  have hsh_deriv_eq : ∑ r : Fin (m + 1),
        (∑ p ∈ S_block (r.1 + 1) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖) *
          ((∏ i ∈ Finset.univ.erase r, ∫ ω, Real.exp (μ * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) ∂(steinhausMeasure M)) *
              (∫ ω, Real.exp (μ * F_hat r ω) * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u_vec r) ∂(steinhausMeasure M)) +
           (∏ i ∈ Finset.univ.erase r, ∫ ω, Real.exp ((-μ) * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) ∂(steinhausMeasure M)) *
              (∫ ω, Real.exp ((-μ) * F_hat r ω) * blockDerivEnv (Δ r) (X r) (Ŷ r ω - u_vec r) ∂(steinhausMeasure M))) =
      (w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
        ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k)))) +
      (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
        ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k)))) := by
    rw [Fin.sum_univ_succ]
    have h0p : (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), ∫ ω, Real.exp (μ * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) ∂(steinhausMeasure M)) =
        ∏ k : Fin m, Eb_p k.succ (n_tail k) := by
      rw [prod_erase_zero_fin]; refine Finset.prod_congr rfl fun k _ => by dsimp only [Eb_p, u_vec]; rw [Fin.cons_succ]
    have h0m : (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), ∫ ω, Real.exp ((-μ) * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) ∂(steinhausMeasure M)) =
        ∏ k : Fin m, Eb_m k.succ (n_tail k) := by
      rw [prod_erase_zero_fin]; refine Finset.prod_congr rfl fun k _ => by dsimp only [Eb_m, u_vec]; rw [Fin.cons_succ]
    have hsp : ∀ r : Fin m,
        (∏ i ∈ Finset.univ.erase r.succ, ∫ ω, Real.exp (μ * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) ∂(steinhausMeasure M)) =
        Eb_p 0 n₀ * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k) := fun r => by
      rw [prod_erase_succ_fin]
      rfl
    have hsm : ∀ r : Fin m,
        (∏ i ∈ Finset.univ.erase r.succ, ∫ ω, Real.exp ((-μ) * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) ∂(steinhausMeasure M)) =
        Eb_m 0 n₀ * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k) := fun r => by
      rw [prod_erase_succ_fin]
      rfl
    rw [h0p, h0m]; simp_rw [hsp, hsm]
    have h0eq : (∫ ω, Real.exp (μ * F_hat 0 ω) * blockDerivEnv (Δ 0) (X 0) (Ŷ 0 ω - u_vec 0) ∂(steinhausMeasure M)) = Ed_p 0 n₀ ∧
        (∫ ω, Real.exp ((-μ) * F_hat 0 ω) * blockDerivEnv (Δ 0) (X 0) (Ŷ 0 ω - u_vec 0) ∂(steinhausMeasure M)) = Ed_m 0 n₀ := by
      simp [Ed_p, Ed_m, u_vec]
    have hseq : ∀ r : Fin m,
        (∫ ω, Real.exp (μ * F_hat r.succ ω) * blockDerivEnv (Δ r.succ) (X r.succ) (Ŷ r.succ ω - u_vec r.succ) ∂(steinhausMeasure M)) = Ed_p r.succ (n_tail r) ∧
        (∫ ω, Real.exp ((-μ) * F_hat r.succ ω) * blockDerivEnv (Δ r.succ) (X r.succ) (Ŷ r.succ ω - u_vec r.succ) ∂(steinhausMeasure M)) = Ed_m r.succ (n_tail r) := by
      intro r; simp [Ed_p, Ed_m, u_vec]
    rw [h0eq.1, h0eq.2]
    have hsum_rew : ∑ r : Fin m, w_blk r.succ *
          (Eb_p 0 n₀ * (∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k)) *
              (∫ ω, Real.exp (μ * F_hat r.succ ω) * blockDerivEnv (Δ r.succ) (X r.succ) (Ŷ r.succ ω - u_vec r.succ) ∂(steinhausMeasure M)) +
           Eb_m 0 n₀ * (∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k)) *
              (∫ ω, Real.exp ((-μ) * F_hat r.succ ω) * blockDerivEnv (Δ r.succ) (X r.succ) (Ŷ r.succ ω - u_vec r.succ) ∂(steinhausMeasure M))) =
        (∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k)))) +
        (∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by rw [(hseq r).1, (hseq r).2]; ring
    change w_blk 0 * ((∏ k : Fin m, Eb_p k.succ (n_tail k)) * Ed_p 0 n₀ + (∏ k : Fin m, Eb_m k.succ (n_tail k)) * Ed_m 0 n₀) + _ = _
    rw [hsum_rew]; ring
  refine ⟨c_H, hdet_sq, hdiag_le, ?_⟩
  rw [hprod_p, hprod_m, hF_sum_eq, hsh_deriv_eq] at hsh_raw
  set S_Eb := Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) + Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)
  set S_Ed := (w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
      ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k)))) +
    (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
      ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k))))
  have hSEd_nn : 0 ≤ S_Ed := by
    have hwb_nn : ∀ i : Fin (m + 1), 0 ≤ w_blk i := fun i => Finset.sum_nonneg fun p hp =>
      mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (S_block_prime _ T p hp).one_le)) (Real.sqrt_nonneg _)) (norm_nonneg _)
    have hE_nn : ∀ (μs : ℝ) (i : Fin (m + 1)) (n : ℤ),
        0 ≤ ∫ ω, Real.exp (μs * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M) ∧
        0 ≤ ∫ ω, Real.exp (μs * F_hat i ω) * blockDerivEnv (Δ i) (X i) (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M) := fun μs i n =>
      ⟨MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (bfhBumpSq_nonneg _ _ _),
       MeasureTheory.integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (blockDerivEnv_nonneg _ _ _)⟩
    refine add_nonneg (add_nonneg (mul_nonneg (hwb_nn 0) (mul_nonneg (hE_nn μ 0 n₀).2 (Finset.prod_nonneg fun k _ => (hE_nn μ k.succ (n_tail k)).1)))
      (Finset.sum_nonneg fun r _ => mul_nonneg (hwb_nn r.succ) (mul_nonneg (hE_nn μ 0 n₀).1 (mul_nonneg (hE_nn μ r.succ (n_tail r)).2
        (Finset.prod_nonneg fun k _ => (hE_nn μ k.succ (n_tail k)).1)))))
      (add_nonneg (mul_nonneg (hwb_nn 0) (mul_nonneg (hE_nn (-μ) 0 n₀).2 (Finset.prod_nonneg fun k _ => (hE_nn (-μ) k.succ (n_tail k)).1)))
      (Finset.sum_nonneg fun r _ => mul_nonneg (hwb_nn r.succ) (mul_nonneg (hE_nn (-μ) 0 n₀).1 (mul_nonneg (hE_nn (-μ) r.succ (n_tail r)).2
        (Finset.prod_nonneg fun k _ => (hE_nn (-μ) k.succ (n_tail k)).1)))))
  change |ratShift X_rat X_rat c_H| ≤
    (1280 * Real.log (2 * ((max X_rat X_rat : ℕ) : ℝ)) +
      2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ))) * ratDiag X_rat X_rat c_H +
    ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) *
      (Real.exp 2 * μ * (∑ p ∈ primeSet (T_j (m + 1) T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖) * S_Eb +
        Real.exp 1 * S_Ed) at hsh_raw
  have hmul_raw := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsh_raw (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hLT_pos.le))
    (pow_nonneg hw₀_pos.le (2 * q))
  rw [mul_add, add_div, mul_div_assoc, ← mul_assoc] at hmul_raw
  have hp1 : (8 / L_T T) * (1280 * Real.log (2 * ((max X_rat X_rat : ℕ) : ℝ)) +
      2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ))) * (ratDiag X_rat X_rat c_H / w₀ ^ (2 * q)) ≤
      40000 * Real.exp (-μ * w₀ + 2) * S_Eb :=
    (mul_le_mul hscal hdiag_le (div_nonneg (ratDiag_nonneg _ _ _) (pow_nonneg hw₀_pos.le _)) (by norm_num)).trans_eq (by ring)
  have hp2 : (8 / L_T T) * (((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) *
      (Real.exp 2 * μ * (∑ p ∈ primeSet (T_j (m + 1) T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖) * S_Eb +
        Real.exp 1 * S_Ed)) / w₀ ^ (2 * q) ≤
      Real.exp (-μ * w₀ + 2) * S_Eb + 2 * (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) * S_Ed)) := by
    have heq : (8 / L_T T) * (((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) *
          (Real.exp 2 * μ * (∑ p ∈ primeSet (T_j (m + 1) T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖) * S_Eb +
            Real.exp 1 * S_Ed)) / w₀ ^ (2 * q) =
        C_pref * (((8 / L_T T) * Real.exp 2 * μ * (∑ p ∈ primeSet (T_j (m + 1) T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖)) * S_Eb +
          ((8 * Real.exp 1 / L_T T) * S_Ed)) := by rw [← hCpref_eq]; ring
    rw [heq]
    have he1_le : 8 * Real.exp 1 / L_T T ≤ 2 * (16 / L_T T) := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : 8 * Real.exp 1 ≤ 32 := by linarith only [h1]
      have := div_le_div_of_nonneg_right h2 hLT_pos.le
      linarith only [this, show 32 / L_T T = 2 * (16 / L_T T) by ring]
    have hterm1 : ((8 / L_T T) * Real.exp 2 * μ * (∑ p ∈ primeSet (T_j (m + 1) T), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_F p‖)) * S_Eb ≤ S_Eb :=
      mul_le_of_le_one_left hEb_sum_nn hF_shift
    have hterm2 : (8 * Real.exp 1 / L_T T) * S_Ed ≤ 2 * ((16 / L_T T) * S_Ed) := by
      have := mul_le_mul_of_nonneg_right he1_le hSEd_nn
      linarith only [this, show 2 * (16 / L_T T) * S_Ed = 2 * ((16 / L_T T) * S_Ed) by ring]
    have hinner := add_le_add hterm1 hterm2
    have hC_nn : 0 ≤ C_pref := by dsimp only [C_pref]; positivity
    have hmul := (mul_le_mul_of_nonneg_left hinner hC_nn).trans (mul_le_mul_of_nonneg_right hpref_le (by
      have : 0 ≤ (16 / L_T T) * S_Ed := mul_nonneg (div_nonneg (by norm_num) hLT_pos.le) hSEd_nn
      linarith only [hEb_sum_nn, this]))
    linarith only [hmul, show Real.exp (-μ * w₀ + 2) * (S_Eb + 2 * ((16 / L_T T) * S_Ed)) =
      Real.exp (-μ * w₀ + 2) * S_Eb + 2 * (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) * S_Ed)) by ring]
  rw [← mul_div_assoc, mul_div_assoc (8 / L_T T * _)] at hmul_raw
  linarith only [hmul_raw, hp1, hp2]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `seam_a_moment_prefactor_le` at `μ = 1, w₀ = 2, q = 1`. -/
example : ((2 * (1 : ℝ)) / (Real.exp 1 * 1 * 2)) ^ (2 * 1) ≤ Real.exp (-1 * 2 + 2) :=
  seam_a_moment_prefactor_le one_pos (by norm_num) (by norm_num)

end MicroWindow.SeamAB
