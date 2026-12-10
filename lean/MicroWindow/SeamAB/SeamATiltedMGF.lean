/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.SeamAParams
import Mathlib.Tactic

/-!
# companion Seam (a) — Global Tilted MGF & Block-Sum Bridges (`SeamATiltedMGF`)

100% pure-Mathlib tilted MGF and length-budget helpers for **Proposition 3.3 / Seam (a)**
(`this-series`, Wave 2A-2):
1. `seam_a_Z_all_tilted_le`: global tilted MGF bound at `μ_s = ±μ` yielding `-10 W` decay.
2. `seam_a_length_budget`: `(B_F^{2q} N_prod)^{5/2} ≤ T / L_T^5`.
3. `steinhaus_F_eq_sum_blocks` & `S_ell_x_sub_S_ell_j_eq_primeBlockSum`: block-sum identities.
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

/-! ## 3. Global Tilted MGF Bound for `μ_s = ±μ` (`S01` `(2.8)` + `10 W` Decay) -/

/-- Combines `seam_a_joint_cumulant_le`, `seam_a_F_sums_le`, `sum_primeBlock_cube_le`, and
`seam_a_exponent_slack_le` to bound `exp(-lam u - μ w₀ + 2) * Z_all(lam, ±μ)` by
`exp(300 * A_B³ + 2) * exp(-u²/(2σ²) - 10 W)`. -/
theorem seam_a_Z_all_tilted_le {M m j : ℕ} {c B C0 T δ u x W w₀ μ μ_s : ℝ}
    (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) (hmj : m + 1 ≤ j)
    (hT : 1 < T) (hL2_26 : (10 ^ 26 : ℝ) ≤ L_2 T) (hL2_31 : (L_2 T) ^ (31 : ℕ) ≤ L_T T)
    (hT1_e6 : Real.exp 6 ≤ T_j 1 T)
    (hL3_small : 100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T)
    (hδ_lb : c / L_T T ≤ δ) (hβm_le : β_j (m + 1) T ≤ 1 / 100)
    (hTℓ_le_sqrtx : T_j (m + 1) T ≤ Real.sqrt x)
    (hσ_pos : 0 < sigma_sq_ell_j (m + 1) j T δ)
    (hlam_le : |u / sigma_sq_ell_j (m + 1) j T δ| ≤ 16 * (B + C0 + 10))
    (hμ_eq : μ = w₀ / (2 * C1_seamA c B C0 * (z_bfh (m + 1) T) ^ 2))
    (hμs_abs : |μ_s| = μ)
    (hslack : 80 * C1_seamA c B C0 * W * (z_bfh (m + 1) T) ^ 2 +
      4 * (C1_seamA c B C0) ^ 2 * (z_bfh (m + 1) T) ^ 4 ≤ w₀ ^ 2)
    (hSi : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo M)
    (hsmall : ∀ p ∈ primeSet (T_j (m + 1) T),
      |μ_s| * (‖v_x x δ p - v_x (T_j j T) δ p‖ + ‖w_x x δ p - w_x (T_j j T) δ p‖) ≤ 1 / 2) :
    let lam := u / sigma_sq_ell_j (m + 1) j T δ
    let v_F : ℕ → ℂ := fun p => v_x x δ p - v_x (T_j j T) δ p
    let w_F : ℕ → ℂ := fun p => w_x x δ p - w_x (T_j j T) δ p
    let Ŷ : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
      steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSi i) (v_x (T_j j T) δ) (w_x (T_j j T) δ)
    let F_hat : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
      steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSi i) v_F w_F
    Real.exp (-μ * w₀ + 2) * (Real.exp (-lam * u) *
        (∫ ω : SteinhausSpace M, Real.exp (lam * (∑ i : Fin (m + 1), Ŷ i ω) +
          μ_s * (∑ i : Fin (m + 1), F_hat i ω)) ∂(steinhausMeasure M))) ≤
      Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W) := by
  intro lam v_F w_F Ŷ F_hat
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  have hdisj : ∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → Disjoint (S_block (i₁.1 + 1) T) (S_block (i₂.1 + 1) T) :=
    fun i₁ i₂ hne => S_block_pairwise_disjoint hT.le hL2_pos (by omega) (by omega)
      (by intro h; exact hne (Fin.ext (by omega)))
  have hfact := steinhaus_multiblock_tilt_prod_Z (fun i : Fin (m + 1) => S_block (i.1 + 1) T) hSi hdisj
    (v_x (T_j j T) δ) (w_x (T_j j T) δ) v_F w_F lam μ_s
  have h4_all : ∀ p ∈ primeSet (T_j (m + 1) T), ‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖ ≤ 4 :=
    fun _ hp => prime_block_norm_le_four hc (by omega) hmj hT (le_trans (by norm_num) hL2_26) hL2_31 hL3_small hδ_lb hp
  have hunion : (Finset.univ : Finset (Fin (m + 1))).biUnion (fun i => S_block (i.1 + 1) T) ⊆
      primeSet (T_j (m + 1) T) := fun p hp => by
    obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
    have hi := i.isLt
    exact primeSet_mono (T_j_mono (by omega : i.1 + 1 ≤ m + 1) hT.le hL2_pos)
      (S_block_subset_primeSet (by omega) T hpi)
  have hblk : ∀ i : Fin (m + 1),
      ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ i ω + μ_s * F_hat i ω) ∂(steinhausMeasure M) ≤
        Real.exp ((lam ^ 2 / 2) * blockVar (S_block (i.1 + 1) T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) +
          |lam| ^ 3 * ∑ p ∈ S_block (i.1 + 1) T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 +
          |μ_s| * |lam| * Real.exp (4 * |lam|) *
            ∑ p ∈ S_block (i.1 + 1) T, (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) +
          μ_s ^ 2 * ∑ p ∈ S_block (i.1 + 1) T, (‖v_F p‖ + ‖w_F p‖) ^ 2) := fun i =>
    seam_a_joint_cumulant_le (S_block (i.1 + 1) T) (hSi i) (v_x (T_j j T) δ) (w_x (T_j j T) δ) v_F w_F lam μ_s
      (fun p hp => h4_all p (hunion (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)))
      (fun p hp => hsmall p (hunion (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)))
  have hvar_sum : ∑ i : Fin (m + 1), blockVar (S_block (i.1 + 1) T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) =
      sigma_sq_ell_j (m + 1) j T δ := by
    rw [sigma_sq_ell_j_eq_sum (by omega : 1 ≤ m + 1) hT.le hL2_pos hT1_ge2]
    refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
    · intro i _; have hi := i.isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by omega)
    · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro _ _; rfl
  have hcube_sum : ∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T,
      (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 ≤ 300 := by
    rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => by positivity).trans
      (sum_primeBlock_cube_le hc (by omega : 1 ≤ m + 1) hmj hT (le_trans (by norm_num) hL2_26) hL2_31 hL3_small hδ_lb)
  have hF_sums := seam_a_F_sums_le hc (by omega : 1 ≤ m + 1) hmj hT hL2_pos hT1_e6 (hβm_le.trans (by norm_num)) hδ_lb hTℓ_le_sqrtx
  set K_z : ℝ := 1 + |Real.log (1 / c)| + z_bfh (m + 1) T
  have hcross_sum : ∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T,
      (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖) ≤ 3400 * K_z ^ 2 := by
    rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => by positivity).trans hF_sums.2
  have hsq_sum : ∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T, (‖v_F p‖ + ‖w_F p‖) ^ 2 ≤ 7200 * K_z ^ 2 := by
    rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ => by positivity).trans hF_sums.1
  have hZ_le : ∫ ω : SteinhausSpace M, Real.exp (lam * (∑ i : Fin (m + 1), Ŷ i ω) +
        μ_s * (∑ i : Fin (m + 1), F_hat i ω)) ∂(steinhausMeasure M) ≤
      Real.exp ((lam ^ 2 / 2) * sigma_sq_ell_j (m + 1) j T δ +
        300 * (16 * (B + C0 + 10)) ^ 3 +
        C1_seamA c B C0 * (z_bfh (m + 1) T) ^ 2 * (μ + μ ^ 2)) := by
    rw [← hfact]
    refine (Finset.prod_le_prod₀ (fun _ _ => MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le)
      fun i _ => hblk i).trans ?_
    rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hvar_sum]
    refine Real.exp_le_exp.mpr ?_
    have hz_ge1 : 1 ≤ z_bfh (m + 1) T := by
      unfold z_bfh; rw [one_div, Real.log_inv]
      have h1 : Real.log (β_j (m + 1) T) ≤ Real.log (1 / 100 : ℝ) := Real.log_le_log (β_j_pos _ hL2_pos) hβm_le
      have h2 : Real.log (1 / 100 : ℝ) = -Real.log 100 := by rw [one_div, Real.log_inv]
      have h3 : 1 ≤ Real.log 100 := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith only [h1, h2, h3]
    have hKz2 : K_z ^ 2 ≤ (2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2 := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ 2
      dsimp only [K_z]; nlinarith only [hz_ge1, abs_nonneg (Real.log (1 / c))]
    have hμ_nn : 0 ≤ μ := by rw [← hμs_abs]; exact abs_nonneg μ_s
    have hμ_sq : μ_s ^ 2 = μ ^ 2 := by rw [← sq_abs μ_s, hμs_abs]
    have ht_cube : |lam| ^ 3 * ∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T,
          (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 ≤ 300 * (16 * (B + C0 + 10)) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hcube_sum (pow_nonneg (abs_nonneg lam) 3)
      have h2 := pow_le_pow_left₀ (abs_nonneg lam) hlam_le 3
      linarith only [h1, h2]
    have ht_cross : |μ_s| * |lam| * Real.exp (4 * |lam|) *
          (∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T,
            (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) * (‖v_F p‖ + ‖w_F p‖)) ≤
        C1_seamA c B C0 * (z_bfh (m + 1) T) ^ 2 * μ := by
      rw [hμs_abs]
      have he_le : Real.exp (4 * |lam|) ≤ Real.exp (4 * (16 * (B + C0 + 10))) := Real.exp_le_exp.mpr (by linarith only [hlam_le])
      have h1 := mul_le_mul_of_nonneg_left (hcross_sum.trans (mul_le_mul_of_nonneg_left hKz2 (by norm_num)))
        (show 0 ≤ μ * |lam| * Real.exp (4 * |lam|) by positivity)
      have h2 : |lam| * Real.exp (4 * |lam|) ≤ 1 + (16 * (B + C0 + 10)) * Real.exp (4 * (16 * (B + C0 + 10))) := by
        have := mul_le_mul hlam_le he_le (Real.exp_pos _).le (by linarith only [hB, hC0])
        linarith only [this]
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hμ_nn)
        (show 0 ≤ 3400 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2) by positivity)
      dsimp only [C1_seamA]
      have hnn : 0 ≤ μ * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
          ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2) := by positivity
      linarith only [h1, h3, hnn,
        show μ * |lam| * Real.exp (4 * |lam|) * (3400 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) =
          μ * (|lam| * Real.exp (4 * |lam|)) * (3400 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) by ring,
        show 10000 * (2 + |Real.log (1 / c)|) ^ 2 * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
            (z_bfh (m + 1) T) ^ 2 * μ =
          10000 * (μ * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
            ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) by ring,
        show μ * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
            (3400 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) =
          3400 * (μ * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
            ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) by ring]
    have ht_sq : μ_s ^ 2 * (∑ i : Fin (m + 1), ∑ p ∈ S_block (i.1 + 1) T, (‖v_F p‖ + ‖w_F p‖) ^ 2) ≤
        C1_seamA c B C0 * (z_bfh (m + 1) T) ^ 2 * μ ^ 2 := by
      rw [hμ_sq]
      have h1 := mul_le_mul_of_nonneg_left (hsq_sum.trans (mul_le_mul_of_nonneg_left hKz2 (by norm_num))) (sq_nonneg μ)
      dsimp only [C1_seamA]
      have h2 : (1 : ℝ) ≤ 1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by
        have : 0 ≤ 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10))) := by positivity
        linarith only [this]
      have h3 : 7200 ≤ 10000 * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) := by linarith only [h2]
      have hm := mul_le_mul_of_nonneg_right h3
        (show 0 ≤ μ ^ 2 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2) by positivity)
      linarith only [h1, hm,
        show μ ^ 2 * (7200 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) =
          7200 * (μ ^ 2 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) by ring,
        show 10000 * (2 + |Real.log (1 / c)|) ^ 2 * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
            (z_bfh (m + 1) T) ^ 2 * μ ^ 2 =
          10000 * (1 + 16 * (B + C0 + 10) * Real.exp (4 * (16 * (B + C0 + 10)))) *
            (μ ^ 2 * ((2 + |Real.log (1 / c)|) ^ 2 * (z_bfh (m + 1) T) ^ 2)) by ring]
    linarith only [ht_cube, ht_cross, ht_sq,
      mul_add (C1_seamA c B C0 * (z_bfh (m + 1) T) ^ 2) μ (μ ^ 2)]
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hZ_le (Real.exp_pos (-lam * u)).le) (Real.exp_pos (-μ * w₀ + 2)).le
  rw [← Real.exp_add, ← Real.exp_add] at h1
  rw [← Real.exp_add]
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hlam_eq : -lam * u + (lam ^ 2 / 2) * sigma_sq_ell_j (m + 1) j T δ =
      -(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) := by
    dsimp only [lam]; field_simp [hσ_pos.ne']; ring
  have hz_pos : 0 < z_bfh (m + 1) T := by
    unfold z_bfh; rw [one_div, Real.log_inv]
    have h1' : Real.log (β_j (m + 1) T) ≤ Real.log (1 / 100 : ℝ) := Real.log_le_log (β_j_pos _ hL2_pos) hβm_le
    have h2' : Real.log (1 / 100 : ℝ) = -Real.log 100 := by rw [one_div, Real.log_inv]
    have h3' : 1 ≤ Real.log 100 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    linarith only [h1', h2', h3']
  have hC1_pos : 0 < C1_seamA c B C0 := lt_of_lt_of_le (by norm_num) (C1_seamA_ge_10000 hB hC0)
  have hslack_bd := seam_a_exponent_slack_le hC1_pos hz_pos hslack
  rw [← hμ_eq] at hslack_bd
  linarith only [hlam_eq, hslack_bd]


lemma seam_a_length_budget {T C1' : ℝ} {m q B_F N_prod : ℕ}
    (hT : 1 < T) (hL2_100 : (100 : ℝ) ≤ L_2 T) (hL2_31 : (L_2 T) ^ 31 ≤ L_T T)
    (hBF_le : (B_F : ℝ) ≤ T_j (m + 1) T) (h2qβ : (2 * (q : ℝ)) * β_j (m + 1) T ≤ 1 / 8)
    (hN_le : (N_prod : ℝ) ≤ T ^ ((1 / 2 : ℝ) * δ_ell C1' (m + 1) T))
    (hδ_8 : δ_ell C1' (m + 1) T ≤ 1 / 8) :
    let X : ℕ := B_F ^ (2 * q) * N_prod
    (X : ℝ) * (X : ℝ) ≤ T / (L_T T) ^ 5 ∧
    (X : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 2) ≤ T / (L_T T) ^ 5 := by
  intro X
  have hT_pos : 0 < T := by linarith only [hT]
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hX_le : (X : ℝ) ≤ T ^ ((3 : ℝ) / 16) := by
    have hBF_pow : ((B_F ^ (2 * q) : ℕ) : ℝ) ≤ T ^ ((1 : ℝ) / 8) := by
      push_cast
      have h1 : (B_F : ℝ) ^ (2 * q) ≤ (T_j (m + 1) T) ^ (2 * q) := pow_le_pow_left₀ (Nat.cast_nonneg _) hBF_le _
      have h2 : (T_j (m + 1) T) ^ (2 * q) = T ^ ((2 * (q : ℝ)) * β_j (m + 1) T) := by
        unfold T_j; simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; push_cast; congr 1; ring
      exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le hT.le h2qβ))
    have hN_pow : (N_prod : ℝ) ≤ T ^ ((1 : ℝ) / 16) :=
      hN_le.trans (Real.rpow_le_rpow_of_exponent_le hT.le (by linarith only [hδ_8]))
    calc (X : ℝ) = ((B_F ^ (2 * q) : ℕ) : ℝ) * (N_prod : ℝ) := by dsimp only [X]; push_cast; rfl
      _ ≤ T ^ ((1 : ℝ) / 8) * T ^ ((1 : ℝ) / 16) :=
          mul_le_mul hBF_pow hN_pow (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
      _ = T ^ ((3 : ℝ) / 16) := by rw [← Real.rpow_add hT_pos]; norm_num
  have hLT5_le : (L_T T) ^ 5 ≤ T ^ ((17 : ℝ) / 32) := by
    rw [← Real.exp_log (pow_pos hLT_pos 5), ← Real.exp_log (Real.rpow_pos_of_pos hT_pos _)]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_pow, Real.log_rpow hT_pos]
    have hL2_le : 10 * L_2 T ≤ L_T T := by
      have h30 : (10 : ℝ) ≤ (L_2 T) ^ 30 :=
        (by linarith only [hL2_100] : (10 : ℝ) ≤ L_2 T).trans (le_self_pow₀ (by linarith only [hL2_100]) (by omega))
      have hm : 10 * L_2 T ≤ (L_2 T) ^ 31 := by
        simpa only [← pow_succ] using mul_le_mul_of_nonneg_right h30 hL2_pos.le
      linarith only [hm, hL2_31]
    change (5 : ℝ) * L_2 T ≤ (17 / 32 : ℝ) * L_T T
    linarith only [hL2_le, hL2_pos]
  have h52 : (X : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 2) ≤ T / (L_T T) ^ 5 := by
    have h1 : (X : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 2) ≤ T ^ ((15 : ℝ) / 32) := by
      have h32 : (X : ℝ) ^ ((3 : ℝ) / 2) ≤ (T ^ ((3 : ℝ) / 16)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hX_le (by norm_num)
      rw [← Real.rpow_mul hT_pos.le] at h32
      calc (X : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 2)
          ≤ T ^ ((3 : ℝ) / 16) * T ^ ((3 : ℝ) / 16 * ((3 : ℝ) / 2)) :=
            mul_le_mul hX_le h32 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hT_pos.le _)
        _ = T ^ ((15 : ℝ) / 32) := by rw [← Real.rpow_add hT_pos]; norm_num
    refine h1.trans ?_
    rw [le_div_iff₀ (pow_pos hLT_pos 5)]
    calc T ^ ((15 : ℝ) / 32) * (L_T T) ^ 5
        ≤ T ^ ((15 : ℝ) / 32) * T ^ ((17 : ℝ) / 32) :=
          mul_le_mul_of_nonneg_left hLT5_le (Real.rpow_nonneg hT_pos.le _)
      _ = T := by rw [← Real.rpow_add hT_pos]; norm_num
  have h2 : (X : ℝ) * (X : ℝ) ≤ (X : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 2) := by
    by_cases hX0 : X = 0
    · simp [hX0]
    · have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      have h1 : (X : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 2) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  exact ⟨h2.trans h52, h52⟩

lemma steinhaus_F_eq_sum_blocks {M m : ℕ} {T : ℝ} (hT : 1 ≤ T) (hL2 : 0 < L_2 T)
    (hT1 : 2 ≤ T_j 1 T) (v_F w_F : ℕ → ℂ)
    (hSFM : primeSet (T_j (m + 1) T) ⊆ primesUpTo M)
    (hSiM : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo M) (ω : SteinhausSpace M) :
    steinhausPrimeBlockSum M (primeSet (T_j (m + 1) T)) hSFM v_F w_F ω =
      ∑ i : Fin (m + 1), steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSiM i) v_F w_F ω := by
  have hdisj : ∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → Disjoint (S_block (i₁.1 + 1) T) (S_block (i₂.1 + 1) T) :=
    fun i₁ i₂ hne => S_block_pairwise_disjoint hT hL2 (by omega) (by omega) (fun h => hne (Fin.ext (by omega)))
  have hbi : primeSet (T_j (m + 1) T) = (Finset.univ : Finset (Fin (m + 1))).biUnion (fun i => S_block (i.1 + 1) T) := by
    rw [primeSet_T_j_eq_biUnion (by omega : 1 ≤ m + 1) hT hL2 hT1]
    ext p; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, hp⟩; exact ⟨⟨i - 1, by omega⟩, by simpa [show i - 1 + 1 = i by omega] using hp⟩
    · rintro ⟨i, hp⟩; exact ⟨i.1 + 1, ⟨by omega, by have := i.isLt; omega⟩, hp⟩
  unfold steinhausPrimeBlockSum
  rw [← Complex.re_sum]
  congr 1
  have hattach : ∀ (S : Finset ℕ) (hS : S ⊆ primesUpTo M),
      ∑ p ∈ S.attach, (v_F p.1 * fourier (1 : ℤ) (ω ⟨p.1, hS p.2⟩) + w_F p.1 * fourier (2 : ℤ) (ω ⟨p.1, hS p.2⟩)) =
      ∑ p ∈ S, if hp : p ∈ primesUpTo M then
        v_F p * fourier (1 : ℤ) (ω ⟨p, hp⟩) + w_F p * fourier (2 : ℤ) (ω ⟨p, hp⟩) else 0 := fun S hS => by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun p _ => by simp only [hS p.2, ↓reduceDIte]
  rw [hattach _ hSFM, hbi, Finset.sum_biUnion (fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne)]
  exact Finset.sum_congr rfl fun i _ => (hattach _ (hSiM i)).symm

lemma S_ell_x_sub_S_ell_j_eq_primeBlockSum {ℓ j : ℕ} {x T δ : ℝ}
    (hT : 1 ≤ T) (hL2 : 0 < L_2 T) (hℓj : ℓ ≤ j) (hTℓx : T_j ℓ T ≤ x) (t : ℝ) :
    S_ell_x ℓ x T δ t - S_ell_j ℓ j T δ t =
      primeBlockSum (primeSet (T_j ℓ T)) (fun p => v_x x δ p - v_x (T_j j T) δ p)
        (fun p => w_x x δ p - w_x (T_j j T) δ p) t := by
  have hTℓ_nn : 0 ≤ T_j ℓ T := (T_j_pos ℓ (by linarith only [hT])).le
  unfold S_ell_j
  rw [S_ell_x_eq_primeBlockSum hTℓ_nn hTℓx t,
    S_ell_x_eq_primeBlockSum hTℓ_nn (T_j_mono hℓj hT hL2) t]
  unfold primeBlockSum
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun p _ => by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `log_le_ten_rpow_tenth` at `y = 1`. -/
example : Real.log 1 ≤ 10 * (1 : ℝ) ^ ((1 : ℝ) / 10) :=
  log_le_ten_rpow_tenth one_pos

end MicroWindow.SeamAB
