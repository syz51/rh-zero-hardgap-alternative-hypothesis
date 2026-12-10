/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.Prop32MultiscaleSetup
import MicroWindow.SeamAB.Prop32GridCover
import MicroWindow.SeamAB.Prop32RatShift
import MicroWindow.RationalMVT.Main
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Per-Grid-Point Rational-Polynomial & `ratShift` Bridge (`Prop32GridBridge`)

Clean helper module decoupled from `Prop32OnGellj` so both modules remain strictly under 400 lines
with zero heartbeat pressure (`this-series`, Wave 2A-2):
1. `ratDiag_dirichletToRatCoeff` & `steinhaus_dirichletPoly_second_moment`
2. `prop32_grid_point_bridge`: per-grid-point `c_H` representation, `ratDiag` factorization, and `ratShift` bound.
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

lemma ratDiag_dirichletToRatCoeff (X_Q : ℕ) (q : ℕ → ℂ) :
    ratDiag X_Q 1 (dirichletToRatCoeff q) = ∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2 := by
  unfold ratDiag dirichletToRatCoeff
  refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
  · intro r hr; exact Finset.mem_Icc.mpr (mem_ratSet.mp hr).1
  · intro r₁ hr₁ r₂ hr₂ h
    have h1 := (mem_ratSet.mp hr₁).2.1
    have h2 := (mem_ratSet.mp hr₂).2.1
    exact Prod.ext h (by omega)
  · intro n hn
    refine ⟨(n, 1), mem_ratSet.mpr ⟨Finset.mem_Icc.mp hn, ⟨le_rfl, le_rfl⟩, Nat.coprime_one_right n⟩, rfl⟩
  · intro r hr
    have h1 := (mem_ratSet.mp hr).2.1
    simp [show r.2 = 1 by omega]

lemma steinhaus_dirichletPoly_second_moment {M X_Q : ℕ} (hXQM : X_Q ≤ M) (q : ℕ → ℂ) :
    ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M) =
      ∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2 := by
  unfold steinhausDirichletPoly
  by_cases hXQ0 : X_Q = 0
  · subst hXQ0; simp [steinhausRatPoly, ratSet]
  · have hM : max X_Q 1 ≤ M := max_le hXQM (by omega)
    rw [steinhaus_second_moment hM (dirichletToRatCoeff q), ratDiag_dirichletToRatCoeff]

private lemma prop32_hv_small {c B C0 T δ : ℝ} {m j : ℕ}
    (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hℓj : m + 1 ≤ j)
    (hT_gt1 : 1 < T) (hL3_200 : 200 ≤ L_3 T) (hL2_1000 : 1000 ≤ L_2 T)
    (hL3_6 : (L_3 T) ^ 6 ≤ L_2 T) (hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hT1_ge2 : 2 ≤ T_j 1 T) (hβm_le1 : β_j (m + 1) T ≤ 1)
    (hδ_lb : c / L_T T ≤ δ)
    (hC1_L2 : (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / c)|) ≤ L_2 T)
    (hcm_1e5 : 10 ^ 5 ≤ c_bfh (m + 1) T)
    (hS_subB : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo ⌊T_j (i.1 + 1) T⌋₊)
    (i : Fin (m + 1)) {p : ℕ} (hp : p ∈ S_block (i.1 + 1) T) (hpP₀ : ⌊(L_T T) ^ ((3 : ℝ) / 2)⌋₊ < p) :
    2 * ‖v_x (T_j j T) δ p‖ ≤ (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T) ^ (-(4 : ℤ)) := by
  set C1' : ℝ := 100 * (B + C0 + 10)
  have hT_pos : 0 < T := by linarith only [hT_gt1]
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_1000]
  have hLT_pos : 0 < L_T T := Real.log_pos hT_gt1
  have hΔ_ge10 : 10 ≤ Δ_blk C1' (i.1 + 1) T := by
    unfold Δ_blk; split_ifs
    · dsimp only [C1']; nlinarith only [hB, hC0, hL2_1000]
    · have hi := i.isLt; exact (by norm_num : (10 : ℝ) ≤ 10 ^ 5).trans (hcm_1e5.trans (c_bfh_anti (by omega) hL2_pos))
  have hpr := primeSet_prime _ p (S_block_subset_primeSet (by omega) T hp)
  have hΔ_le_L2 : Δ_blk C1' (i.1 + 1) T ≤ C1' * L_2 T := by
    unfold Δ_blk; split_ifs
    · exact le_rfl
    · have hc1 := c_bfh_anti (by omega : 1 ≤ i.1 + 1) hL2_pos; rw [c_bfh_one hL2_pos] at hc1
      have h1 : (L_2 T) ^ (1 / 3 : ℝ) ≤ L_2 T := by
        conv_rhs => rw [← Real.rpow_one (L_2 T)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_1000]) (by norm_num)
      have hC1_ge : (1 : ℝ) ≤ C1' := by dsimp only [C1']; linarith only [hB, hC0]
      nlinarith only [hc1, h1, hC1_ge, hL2_pos]
  have hp_gt : (L_T T) ^ ((3 : ℝ) / 2) / 2 ≤ (p : ℝ) := by
    have hfl : (L_T T) ^ ((3 : ℝ) / 2) - 1 < (⌊(L_T T) ^ ((3 : ℝ) / 2)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hP1 : (⌊(L_T T) ^ ((3 : ℝ) / 2)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpP₀
    linarith only [hfl, hP1, Real.rpow_pos_of_pos hLT_pos ((3 : ℝ) / 2)]
  have hsqrt_p : (L_2 T) ^ 20 ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (pow_nonneg hL2_pos.le 20) (Nat.cast_nonneg p)]
    have h1 : (L_2 T) ^ 40 * 2 ≤ (L_T T) ^ ((3 : ℝ) / 2) := by
      have hsq_lt : ((L_2 T) ^ 40 * 2) ^ 2 ≤ ((L_T T) ^ ((3 : ℝ) / 2)) ^ 2 := by
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hLT_pos.le]
        norm_num
        have h3 : ((L_2 T) ^ 31) ^ 3 ≤ (L_T T) ^ 3 := pow_le_pow_left₀ (pow_nonneg hL2_pos.le 31) hL2_31 3
        rw [← pow_mul] at h3
        have h13 : (4 : ℝ) * (L_2 T) ^ 80 ≤ (L_2 T) ^ 93 := by
          have h13_ge : L_2 T ≤ (L_2 T) ^ 13 := le_self_pow₀ (by linarith only [hL2_1000]) (by decide)
          have h4 : (4 : ℝ) ≤ (L_2 T) ^ 13 := le_trans (by linarith only [hL2_1000]) h13_ge
          have hm := mul_le_mul_of_nonneg_right h4 (pow_nonneg hL2_pos.le 80)
          rwa [← pow_add] at hm
        have hsq4 : ((L_2 T) ^ 40 * 2) ^ 2 = 4 * (L_2 T) ^ 80 := by rw [mul_pow, ← pow_mul]; norm_num; ring
        rw [hsq4]; exact h13.trans h3
      by_contra hlt; push Not at hlt
      linarith only [hsq_lt, pow_lt_pow_left₀ hlt (Real.rpow_nonneg hLT_pos.le _) (by decide : 2 ≠ 0)]
    have hsq20 : ((L_2 T) ^ 20) ^ 2 = (L_2 T) ^ 40 := by rw [← pow_mul]
    rw [hsq20]; linarith only [h1, hp_gt]
  have hvp_le : ‖v_x (T_j j T) δ p‖ ≤ (11 + 2 * (30 * L_3 T + |Real.log (1 / c)| + 2)) / Real.sqrt (p : ℝ) := by
    have hpTj : (p : ℝ) ≤ T_j j T :=
      (le_trans (by exact_mod_cast (mem_primesUpTo.mp (hS_subB i hp)).1)
        (Nat.floor_le (T_j_pos _ hT_pos).le)).trans (T_j_mono (by omega : i.1 + 1 ≤ j) hT_gt1.le hL2_pos)
    have hlogTj : 0 < Real.log (T_j j T) := Real.log_pos (by linarith only [hT1_ge2, T_j_mono (by omega : 1 ≤ j) hT_gt1.le hL2_pos])
    have hv1 := norm_v_x_le hpr (lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb) hpTj hlogTj
    have hZ1 := Z_lam_T_j_le hc le_rfl (by omega : 1 ≤ j) hT_gt1 hL2_pos
      ((β_j_mono (by omega : 1 ≤ m + 1) hL2_pos).trans hβm_le1) hδ_lb
    rw [z_bfh_one hL2_pos] at hZ1
    exact hv1.trans (div_le_div_of_nonneg_right (by linarith only [hZ1]) (Real.sqrt_nonneg _))
  have hΔ4_le : 2 * (11 + 2 * (30 * L_3 T + |Real.log (1 / c)| + 2)) * (Δ_blk C1' (i.1 + 1) T) ^ 4 ≤ (L_2 T) ^ 20 := by
    have hC1_4 : (Δ_blk C1' (i.1 + 1) T) ^ 4 ≤ (L_2 T) ^ 5 := by
      have h1 := pow_le_pow_left₀ (by linarith only [hΔ_ge10]) hΔ_le_L2 4
      have hC1_le : C1' ^ 4 ≤ L_2 T := by
        have h1' : (1 : ℝ) ≤ C1' := by dsimp only [C1']; linarith only [hB, hC0]
        have h2' : (1 : ℝ) ≤ 1 + |Real.log (1 / c)| := by linarith only [abs_nonneg (Real.log (1 / c))]
        have hp := pow_le_pow_right₀ h1' (by decide : 4 ≤ 12)
        nlinarith only [hp, h2', hC1_L2, pow_nonneg (by linarith only [h1'] : (0 : ℝ) ≤ C1') 12]
      rw [mul_pow] at h1
      have h2 := mul_le_mul_of_nonneg_right hC1_le (pow_nonneg hL2_pos.le 4)
      linarith only [h1, h2, show L_2 T * (L_2 T) ^ 4 = (L_2 T) ^ 5 by ring]
    have hcoef : 2 * (11 + 2 * (30 * L_3 T + |Real.log (1 / c)| + 2)) ≤ L_2 T := by
      have hlogc_le : |Real.log (1 / c)| ≤ L_2 T / 100 := by
        have h1' : (1000 : ℝ) ^ 12 ≤ C1' ^ 12 := pow_le_pow_left₀ (by norm_num) (by dsimp only [C1']; linarith only [hB, hC0]) 12
        nlinarith only [h1', hC1_L2, abs_nonneg (Real.log (1 / c))]
      have hL3_sm2 : 120 * L_3 T ≤ L_2 T / 2 := by
        have h200 : (240 : ℝ) ≤ (L_3 T) ^ 5 := (by norm_num : (240 : ℝ) ≤ (200 : ℝ) ^ 5).trans (pow_le_pow_left₀ (by norm_num) hL3_200 5)
        nlinarith only [h200, hL3_6, show (L_3 T) ^ 6 = (L_3 T) ^ 5 * L_3 T by ring, show (0 : ℝ) < L_3 T by linarith only [hL3_200]]
      linarith only [hL3_sm2, hlogc_le, hL2_1000]
    have hL6 : (L_2 T) ^ 6 ≤ (L_2 T) ^ 20 := pow_le_pow_right₀ (by linarith only [hL2_1000]) (by decide)
    have hm := mul_le_mul hcoef hC1_4 (pow_nonneg (by linarith only [hΔ_ge10]) 4) hL2_pos.le
    linarith only [hm, hL6, show L_2 T * (L_2 T) ^ 5 = (L_2 T) ^ 6 by ring]
  rw [zpow_neg, zpow_ofNat, ← one_div, le_div_iff₀ (pow_pos (by linarith only [hΔ_ge10]) 4)]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvp_le (by norm_num : (0 : ℝ) ≤ 2))
    (pow_nonneg (by linarith only [hΔ_ge10]) 4)
  refine h1.trans ?_
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpr.pos))]
  exact hΔ4_le.trans hsqrt_p

/-- Per-grid-point `c_H` representation, `ratDiag` factorization, and `ratShift` upper bound for Prop. 3.2. -/
theorem prop32_grid_point_bridge {c B C0 T δ : ℝ} {m j X_Q q₀ M : ℕ} {S_Q : Finset ℕ} {q : ℕ → ℂ}
    (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hℓj : m + 1 ≤ j)
    (hT_gt1 : 1 < T) (hL3_200 : 200 ≤ L_3 T) (hL2_1000 : 1000 ≤ L_2 T)
    (hL3_6 : (L_3 T) ^ 6 ≤ L_2 T) (hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hT1_ge2 : 2 ≤ T_j 1 T) (hβm_le1 : β_j (m + 1) T ≤ 1)
    (hδ_lb : c / L_T T ≤ δ)
    (hC1_L2 : (100 * (B + C0 + 10)) ^ 12 * (1 + |Real.log (1 / c)|) ≤ L_2 T)
    (hcm_1e5 : 10 ^ 5 ≤ c_bfh (m + 1) T)
    (hXQ1 : 1 ≤ X_Q) (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactors ⊆ S_Q)
    (hhomQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
    (hXQM : X_Q ≤ M)
    (hB_ge1 : ∀ i : Fin (m + 1), 1 ≤ ⌊T_j (i.1 + 1) T⌋₊)
    (hBM : ∀ i : Fin (m + 1), ⌊T_j (i.1 + 1) T⌋₊ ≤ M)
    (hS_subB : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo ⌊T_j (i.1 + 1) T⌋₊)
    (hSiM : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo M)
    (hdisjQ : ∀ i : Fin (m + 1), Disjoint S_Q (S_block (i.1 + 1) T))
    (hdisjS : Pairwise fun i₁ i₂ : Fin (m + 1) => Disjoint (S_block (i₁.1 + 1) T) (S_block (i₂.1 + 1) T))
    (hmaxM : max (X_Q * ∏ i : Fin (m + 1),
        (⌊T_j (i.1 + 1) T⌋₊) ^ (2 * (bfhBumpPoly (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T)
          (X_blk (100 * (B + C0 + 10)) (i.1 + 1) T)).natDegree))
        (∏ i : Fin (m + 1), (⌊T_j (i.1 + 1) T⌋₊) ^ (2 * (bfhBumpPoly (Δ_blk (100 * (B + C0 + 10)) (i.1 + 1) T)
          (X_blk (100 * (B + C0 + 10)) (i.1 + 1) T)).natDegree)) ≤ M)
    (τ : ℝ) (n_tail : Fin m → ℤ) (n₀ : ℤ) :
    let C1' : ℝ := 100 * (B + C0 + 10)
    let Δ : Fin (m + 1) → ℝ := fun i => Δ_blk C1' (i.1 + 1) T
    let X : Fin (m + 1) → ℝ := fun i => X_blk C1' (i.1 + 1) T
    let N_prod : ℕ := ∏ i : Fin (m + 1), (⌊T_j (i.1 + 1) T⌋₊) ^ (2 * (bfhBumpPoly (Δ i) (X i)).natDegree)
    let X₁ : ℕ := X_Q * N_prod
    let X₂ : ℕ := N_prod
    let E_Q : ℝ := ∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2
    let Q_fn : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 X_Q, q n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
    let Ŷ : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
      steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSiM i) (v_x (T_j j T) δ) (w_x (T_j j T) δ)
    let Eb : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    let Ed : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, blockDerivEnv (Δ i) (X i) (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    let w_blk : Fin (m + 1) → ℝ := fun i =>
      ∑ p ∈ S_block (i.1 + 1) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖
    ∃ c_H : ℕ × ℕ → ℂ,
      (∀ t : ℝ, Q_fn t *
        ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
          ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
            (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k))) =
        ‖ratPoly X₁ X₂ c_H t‖ ^ 2) ∧
      (ratDiag X₁ X₂ c_H = E_Q * (Eb 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k))) ∧
      (let P₀ : ℕ := ⌊(L_T T) ^ ((3 : ℝ) / 2)⌋₊
       |ratShift X₁ X₂ c_H| ≤
        (1280 * Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ)) +
          2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ))) * ratDiag X₁ X₂ c_H +
        E_Q * (w_blk 0 * (Ed 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
          ∑ r : Fin m, w_blk r.succ * (Eb 0 n₀ * (Ed r.succ (n_tail r) *
            ∏ k ∈ Finset.univ.erase r, Eb k.succ (n_tail k))))) := by
  intro C1' Δ X N_prod X₁ X₂ E_Q Q_fn Ŷ Eb Ed w_blk
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_1000]
  have hEQ_nn : 0 ≤ E_Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hΔ_ge10 : ∀ i : Fin (m + 1), 10 ≤ Δ i := fun i => by
    dsimp only [Δ, Δ_blk]; split_ifs
    · dsimp only [C1']; nlinarith only [hB, hC0, hL2_1000]
    · have hi := i.isLt; exact (by norm_num : (10 : ℝ) ≤ 10 ^ 5).trans (hcm_1e5.trans (c_bfh_anti (by omega) hL2_pos))
  have hX_ge1 : ∀ i : Fin (m + 1), 1 ≤ X i := fun i => by
    dsimp only [X, X_blk]; split_ifs
    · have h1 : (1 : ℝ) ≤ (C1' * L_2 T) ^ 10 := one_le_pow₀ (by dsimp only [C1']; nlinarith only [hB, hC0, hL2_1000])
      linarith only [h1]
    · have hi := i.isLt
      have h1 : (1 : ℝ) ≤ (c_bfh (i.1 + 1) T) ^ 9 := one_le_pow₀ (by linarith only [hcm_1e5, c_bfh_anti (by omega : i.1 + 1 ≤ m + 1) hL2_pos])
      have h2 : (1 : ℝ) ≤ 1 + (z_bfh (i.1 + 1) T) ^ 2 := by linarith only [sq_nonneg (z_bfh (i.1 + 1) T)]
      nlinarith only [h1, h2]
  let u_vec : Fin (m + 1) → ℝ := Fin.cons (gridPoint (Δ 0) τ n₀) (fun k => gridPoint (Δ k.succ) τ (n_tail k))
  let B_blk : Fin (m + 1) → ℕ := fun i => ⌊T_j (i.1 + 1) T⌋₊
  obtain ⟨c_H, hdet, hst⟩ := prod_Q_mul_blockBumps_eq_ratPoly (M := M) (X_Q := X_Q) q
    B_blk hB_ge1 hBM (fun i => S_block (i.1 + 1) T) hS_subB
    (fun _ => v_x (T_j j T) δ) (fun _ => w_x (T_j j T) δ) u_vec (fun i => bfhBumpPoly (Δ i) (X i))
  have hdet_sq : ∀ t : ℝ, Q_fn t *
      ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
        ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
          (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k))) =
      ‖ratPoly X₁ X₂ c_H t‖ ^ 2 := fun t => by
    rw [← hdet t, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow, Fin.prod_univ_succ]
    congr 1
    have hterm : ∀ i : Fin (m + 1),
        ‖(((bfhBumpPoly (Δ i) (X i)).eval
          (primeBlockSum (S_block (i.1 + 1) T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) t - u_vec i) : ℝ) : ℂ)‖ ^ 2 =
        (bfhBumpSq (Δ i) (X i)).eval (Y_block (i.1 + 1) (T_j j T) T δ t - u_vec i) := fun i => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, bfhBumpSq_eval]; rfl
    simp_rw [hterm]
    dsimp only [u_vec]; simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, zero_add, Fin.val_succ]
  set P₀ : ℕ := ⌊(L_T T) ^ ((3 : ℝ) / 2)⌋₊
  have hv_small : ∀ (i : Fin (m + 1)) (p : ℕ), p ∈ S_block (i.1 + 1) T → P₀ < p →
      2 * ‖v_x (T_j j T) δ p‖ ≤ (Δ i) ^ (-(4 : ℤ)) := fun i _ hp hpP₀ =>
    prop32_hv_small hc hB hC0 hℓj hT_gt1 hL3_200 hL2_1000 hL3_6 hL2_31 hT1_ge2 hβm_le1 hδ_lb hC1_L2 hcm_1e5 hS_subB i hp hpP₀
  have hshift := ratShift_primeBlock_pointwise_bound (P₀ := P₀) hXQ1 q S_Q hsuppQ hhomQ
    B_blk hB_ge1 hBM (fun i => S_block (i.1 + 1) T) hS_subB hdisjQ hdisjS
    (fun _ => v_x (T_j j T) δ) (fun _ => w_x (T_j j T) δ) u_vec Δ X hΔ_ge10 hX_ge1
    hv_small c_H hmaxM hst
  have hdiag_eq : ratDiag X₁ X₂ c_H = E_Q * (Eb 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) := by
    have h1 := hshift.1
    dsimp only [X₁, X₂, N_prod, B_blk, E_Q, Eb, Ŷ, u_vec] at h1 ⊢
    rw [steinhaus_dirichletPoly_second_moment hXQM q] at h1
    conv_rhs at h1 => rw [Fin.prod_univ_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ] using h1
  refine ⟨c_H, hdet_sq, hdiag_eq, ?_⟩
  have h2 := hshift.2
  dsimp only at h2
  rw [← hshift.1, steinhaus_dirichletPoly_second_moment hXQM q, ← Nat.cast_max] at h2
  have hP₀_le := sum_small_primes_log_div_sqrt_le P₀
  have hdiag_nn : 0 ≤ ratDiag X₁ X₂ c_H := ratDiag_nonneg X₁ X₂ c_H
  have hterm1 : (1280 * Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ)) +
        ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ratDiag X₁ X₂ c_H ≤
      (1280 * Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ)) +
        2 * Real.sqrt (P₀ : ℝ) * Real.log (max 2 (P₀ : ℝ))) * ratDiag X₁ X₂ c_H :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl hP₀_le) hdiag_nn
  have hsplit : ∑ r : Fin (m + 1),
      (∏ i ∈ Finset.univ.erase r, ∫ ω, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) ∂(steinhausMeasure M)) *
      (∑ p ∈ (S_block (r.1 + 1) T).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖) *
      (∫ ω, blockDerivEnv (Δ r) (X r) (Ŷ r ω - u_vec r) ∂(steinhausMeasure M)) ≤
      w_blk 0 * (Ed 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
      ∑ r : Fin m, w_blk r.succ * (Eb 0 n₀ * (Ed r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb k.succ (n_tail k))) := by
    rw [Fin.sum_univ_succ]
    have hfilt_le : ∀ r : Fin (m + 1),
        ∑ p ∈ (S_block (r.1 + 1) T).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖ ≤
          w_blk r := fun r =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
        mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (primeSet_prime _ p (S_block_subset_primeSet (by omega) T hp)).one_le))
          (Real.sqrt_nonneg _)) (norm_nonneg _)
    have hEd_nn : ∀ i : Fin (m + 1), 0 ≤ ∫ ω, blockDerivEnv (Δ i) (X i) (Ŷ i ω - u_vec i) ∂(steinhausMeasure M) :=
      fun _ => MeasureTheory.integral_nonneg fun _ => blockDerivEnv_nonneg _ _ _
    refine add_le_add ?_ (Finset.sum_le_sum fun r _ => ?_)
    · have hprod0 : ∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
          ∫ ω, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) ∂(steinhausMeasure M) =
          ∏ k : Fin m, Eb k.succ (n_tail k) := by
        refine Finset.prod_bij (fun i hi => i.pred (Finset.mem_erase.mp hi).1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 := (Finset.mem_erase.mp hi₁).1; have h2 := (Finset.mem_erase.mp hi₂).1
          rw [← Fin.succ_pred i₁ h1, ← Fin.succ_pred i₂ h2, h]
        · intro k _; exact ⟨k.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, Finset.mem_univ _⟩, Fin.pred_succ k⟩
        · intro i hi
          have h1 := (Finset.mem_erase.mp hi).1
          have hsucc : (i.pred h1).succ = i := Fin.succ_pred i h1
          conv_lhs => rw [← hsucc]
          dsimp only [Eb, u_vec]; rw [Fin.cons_succ]
      rw [hprod0]
      have hEd0 : ∫ ω, blockDerivEnv (Δ 0) (X 0) (Ŷ 0 ω - u_vec 0) ∂(steinhausMeasure M) = Ed 0 n₀ := rfl
      rw [hEd0]
      have hEb_nn : ∀ (k : Fin m), 0 ≤ Eb k.succ (n_tail k) := fun k =>
        MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfilt_le 0)
        (Finset.prod_nonneg (s := Finset.univ) fun k _ => hEb_nn k)) (hEd0 ▸ hEd_nn 0)
      exact h1.trans_eq (by ring)
    · have hprodr : ∏ i ∈ Finset.univ.erase r.succ,
          ∫ ω, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - u_vec i) ∂(steinhausMeasure M) =
          Eb 0 n₀ * ∏ k ∈ Finset.univ.erase r, Eb k.succ (n_tail k) := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase r.succ) _
          (Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero r).symm, Finset.mem_univ _⟩)]
        congr 1
        refine Finset.prod_bij (fun i hi => i.pred (Finset.mem_erase.mp hi).1) ?_ ?_ ?_ ?_
        · intro i hi
          have hne0 := (Finset.mem_erase.mp hi).1
          have hner := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          exact Finset.mem_erase.mpr ⟨fun h => hner (by rw [← Fin.succ_pred i hne0, h]), Finset.mem_univ _⟩
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 := (Finset.mem_erase.mp hi₁).1; have h2 := (Finset.mem_erase.mp hi₂).1
          rw [← Fin.succ_pred i₁ h1, ← Fin.succ_pred i₂ h2, h]
        · intro k hk
          have hkr := (Finset.mem_erase.mp hk).1
          refine ⟨k.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k,
            Finset.mem_erase.mpr ⟨fun h => hkr (Fin.succ_injective _ h), Finset.mem_univ _⟩⟩, Fin.pred_succ k⟩
        · intro i hi
          have hne := (Finset.mem_erase.mp hi).1
          have hsucc : (i.pred hne).succ = i := Fin.succ_pred i hne
          conv_lhs => rw [← hsucc]
          dsimp only [Eb, u_vec]; rw [Fin.cons_succ]
      rw [hprodr]
      have hEdr : ∫ ω, blockDerivEnv (Δ r.succ) (X r.succ) (Ŷ r.succ ω - u_vec r.succ) ∂(steinhausMeasure M) =
          Ed r.succ (n_tail r) := rfl
      rw [hEdr]
      have hEb0_nn : 0 ≤ Eb 0 n₀ := MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _
      have hEb_nn : ∀ k : Fin m, 0 ≤ Eb k.succ (n_tail k) := fun k =>
        MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hfilt_le r.succ)
        (mul_nonneg hEb0_nn (Finset.prod_nonneg (s := Finset.univ.erase r) fun k _ => hEb_nn k)))
        (hEdr ▸ hEd_nn r.succ)
      exact h1.trans_eq (by ring)
  exact h2.trans (add_le_add hterm1 (mul_le_mul_of_nonneg_left hsplit hEQ_nn))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `ratDiag_dirichletToRatCoeff` at `X_Q = 1, q = fun _ => 1`. -/
example : ratDiag 1 1 (dirichletToRatCoeff (fun _ => (1 : ℂ))) =
    ∑ _n ∈ Finset.Icc 1 1, ‖(1 : ℂ)‖ ^ 2 :=
  ratDiag_dirichletToRatCoeff 1 (fun _ => (1 : ℂ))

end MicroWindow.SeamAB
