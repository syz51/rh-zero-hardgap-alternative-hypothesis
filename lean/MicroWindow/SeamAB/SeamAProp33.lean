/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.SeamAPointwiseBridge
import MicroWindow.RationalMVT.Main
import Mathlib.Tactic

/-!
# companion Seam (a) — Proposition 3.3 Unified Moment-Tilt (`SeamAProp33`)

100% pure-Mathlib proof of **Proposition 3.3 (`S01` Prop. 2.3)** — the unified Seam (a)
moment-tilt bound on `G_ℓ^{(j)}(u) ∩ {S_ℓ^{(x)} - S_ℓ^{(j)} > w₀}` for BOTH continuous `P_cont`
(unconditional) and discrete `P_disc` (under `RiemannHypothesis`) across the full uniform range
`c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T) ^ 13` (`this-series`, Wave 2A-2):
1. `f141_prop33_seam_a_both`: master Prop. 3.3 yielding
   `P_*(G_ℓ^{(j)}(u) ∩ {S_ℓ^{(x)} - S_ℓ^{(j)} > w₀}) ≤ C * σ⁻¹ * exp(-u² / (2 σ²) - 10 W)`.
2. `f141_prop33_seam_a_cont` & `f141_prop33_seam_a_disc`: standalone continuous & discrete exports.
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

theorem f141_prop33_seam_a_both {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        let J := ⌊Real.log W⌋₊
        let x := T ^ ((J : ℝ) / W)
        let M_val := min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T))
        let w₀ := W * M_val / (4 * (J : ℝ))
        (P_cont T (G_ell_j V T δ ℓ j u ∩ {t | w₀ < S_ell_x ℓ x T δ t - S_ell_j ℓ j T δ t}) ≤
          C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W)) ∧
        (RiemannHypothesis →
          P_disc T (G_ell_j V T δ ℓ j u ∩ {t | w₀ < S_ell_x ℓ x T δ t - S_ell_j ℓ j T δ t}) ≤
          C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W)) := by
  obtain ⟨C_LG, T_LG, hCLG_pos, hTLG_ge, hLG_E0⟩ := rational_lg_mvt_E0
  obtain ⟨T_N, hTN_ge, hN_lb⟩ := Ncount_lower_bound_of_RvM
  set T_min : ℝ := max (max T_LG T_N) 10
  have hTmin_ge10 : 10 ≤ T_min := le_max_right _ _
  obtain ⟨θ₁, T₁, hθ₁_pos, hθ₁_le, hT₁_ge, hsetup⟩ :=
    exists_T0_multiscale hc hB hC0 hCLG_pos hTmin_ge10
  set K_W : ℝ := 2 * max (Real.exp (Real.exp (10 + |Real.log c|)))
    ((10 ^ 12 * C1_seamA c B C0 * (2 + |Real.log (1 / c)|)) ^ 5)
  have hKW_ge1 : 1 ≤ K_W := by
    have h1 : (1 : ℝ) ≤ Real.exp (Real.exp (10 + |Real.log c|)) := Real.one_le_exp (Real.exp_pos _).le
    have h2 := le_max_left (Real.exp (Real.exp (10 + |Real.log c|)))
      ((10 ^ 12 * C1_seamA c B C0 * (2 + |Real.log (1 / c)|)) ^ 5)
    dsimp only [K_W]; linarith only [h1, h2]
  set θ₀ : ℝ := min θ₁ (K_W ^ (-(90 : ℝ)))
  have hθ₀_pos : 0 < θ₀ := lt_min hθ₁_pos (Real.rpow_pos_of_pos (by linarith only [hKW_ge1]) _)
  have hθ₀_le_θ₁ : θ₀ ≤ θ₁ := min_le_left _ _
  have hθ₀_le : θ₀ ≤ 1 / 100 := hθ₀_le_θ₁.trans hθ₁_le
  set T₀ : ℝ := max T₁ (Real.exp (Real.exp (θ₀⁻¹)))
  have hT₀_ge_T₁ : T₁ ≤ T₀ := le_max_left _ _
  have hT₀_ge_e4 : Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ :=
    (le_max_right T_min _).trans (hT₁_ge.trans hT₀_ge_T₁)
  set C1' : ℝ := 100 * (B + C0 + 10)
  set C_B : ℝ := 10 ^ 6 * Real.exp (200 * (B + C0 + 10))
  set C_final : ℝ := 10 ^ 6 * C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2)
  refine ⟨C_final, θ₀, T₀, by positivity, hθ₀_pos, hθ₀_le, hT₀_ge_e4, ?_⟩
  intro θ T δ V u ℓ j hθ_pos hθ_le hT_ge hδ_lb hδ_ub hV0 hVB hℓ1 hℓj hjK hu_ge2 hu_eq1 W J x M_val w₀
  have hℓK : ℓ ≤ K_bfh θ T := hℓj.trans hjK
  obtain ⟨hT_gt1, hL3_200, _, hL2_26, hL3_6, hL2_31, hT1_e6, hL3_sm,
    hβℓ_le_θ₁, hℓm1_le, hC1_L2, hc_ge_Kc, hL2_z, hMVT_bd, hδ_ell_8, _⟩ :=
    hsetup hθ_pos (hθ_le.trans hθ₀_le_θ₁) (hT₀_ge_T₁.trans hT_ge) hℓ1 hℓK
  have hT_pos : 0 < T := by linarith only [hT_gt1]
  have hLT_pos : 0 < L_T T := Real.log_pos hT_gt1
  have hL2_100 : (100 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_100]
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  have hTmin_le : T_min ≤ T := (le_max_left _ _).trans (hT₁_ge.trans (hT₀_ge_T₁.trans hT_ge))
  -- Stronger `c_bfh ℓ T ≥ K_W` from `θ ≤ θ₀` and `T ≥ exp(exp(θ₀⁻¹))`
  have hβℓ_le_θ₀ : β_j ℓ T ≤ θ₀ := by
    have hL2_ge_inv : θ₀⁻¹ ≤ L_2 T := by
      have h1 : Real.exp (Real.exp (θ₀⁻¹)) ≤ T := (le_max_right _ _).trans hT_ge
      have h2 : Real.exp (θ₀⁻¹) ≤ L_T T := by
        unfold L_T; rw [← Real.log_exp (Real.exp (θ₀⁻¹))]; exact Real.log_le_log (Real.exp_pos _) h1
      unfold L_2; rw [← Real.log_exp (θ₀⁻¹)]; exact Real.log_le_log (Real.exp_pos _) h2
    have hβ0_le : beta0 T ≤ θ₀ := by
      unfold beta0
      rw [show -(30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL2_pos.le, Real.rpow_natCast]
      have h1 : θ₀⁻¹ ≤ (L_2 T) ^ 30 := hL2_ge_inv.trans (le_self_pow₀ (by linarith only [hL2_100]) (by omega))
      simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hθ₀_pos) h1
    exact β_j_le_theta0_of_le_K hθ_pos hθ_le hL2_pos hβ0_le hℓ1 hℓK
  have hW_c_big : K_W ≤ c_bfh ℓ T := by
    have hβ_le_KW : β_j ℓ T ≤ K_W ^ (-(90 : ℝ)) := hβℓ_le_θ₀.trans (min_le_right _ _)
    unfold c_bfh
    calc K_W = (K_W ^ (-(90 : ℝ))) ^ (-(1 / 90 : ℝ)) := by
          rw [← Real.rpow_mul (by linarith only [hKW_ge1])]; norm_num
      _ ≤ (β_j ℓ T) ^ (-(1 / 90 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (β_j_pos ℓ hL2_pos) hβ_le_KW (by norm_num)
  -- Apply `seam_a_params_verify`
  obtain ⟨hW_lb, hW_ub, hJ_ge10, hM_ge1, hw₀_pos, hw₀_le, hμ_pos, hμ_le_W,
    hTℓ_le_sqrtx, hq_ge1, hslack, h2qβ, hF_shift, hsmall, hcross, hWF⟩ :=
    seam_a_params_verify hc hB hC0 hT_gt1 hL2_26 hL3_200 hL3_6 hL2_31 hT1_e6
      hδ_lb hδ_ub hV0 hVB hℓ1 hℓj (hβℓ_le_θ₀.trans hθ₀_le) hC1_L2 hL2_z hδ_ell_8 hW_c_big hu_ge2 hu_eq1
  -- Index `ℓ = m + 1`
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hm_le : (m : ℝ) ≤ 10 ^ 5 * L_3 T := by simpa [Nat.add_sub_cancel] using hℓm1_le
  have hcm_1e5 : (10 ^ 5 : ℝ) ≤ c_bfh (m + 1) T :=
    (by norm_num : (10 ^ 5 : ℝ) ≤ 10 ^ 7).trans ((by
      have h1 : (1 : ℝ) ≤ (1 + |Real.log (1 / c)| + 16 * (B + C0 + 10)) ^ 2 :=
        one_le_pow₀ (by linarith only [hB, hC0, abs_nonneg (Real.log (1 / c))])
      nlinarith only [h1] : (10 ^ 7 : ℝ) ≤ 10 ^ 7 * (1 + |Real.log (1 / c)| + 16 * (B + C0 + 10)) ^ 2).trans hc_ge_Kc)
  have hu_ge2' : 2 ≤ m + 1 → u ∈ Set.Icc (L_ell' V (m + 1) T) (U_ell' V (m + 1) T) := fun hm2 => by
    have h := hu_ge2 hm2
    refine ⟨h.1, h.2.trans ?_⟩
    unfold L_ell U_ell'; linarith only [hcm_1e5]
  have hu_1 : m + 1 = 1 → |u| ≤ (B + C0 + 2) * L_2 T := fun hm1 => by
    have h := hu_eq1 hm1
    unfold L_ell at h
    have hc1_pos : 0 < c_bfh 1 T := by rw [hm1] at hcm_1e5; linarith only [hcm_1e5]
    rw [abs_le]; constructor
    · nlinarith only [h.1, hB, hL2_pos]
    · nlinarith only [h.2, hVB, hc1_pos, hC0, hL2_100]
  -- Variance & `|lam|` bounds
  have hσ_lb : (1 / 16 : ℝ) * L_2 T ≤ sigma_sq_ell_j (m + 1) j T δ :=
    (sigma_sq_block1_lower hc hℓ1 hℓj hT_gt1 (le_trans (by norm_num) hL2_26) hL2_31 hL3_sm hδ_lb hδ_ub).2
  have hσ_sq_pos : 0 < sigma_sq_ell_j (m + 1) j T δ := by linarith only [hσ_lb, hL2_pos]
  set σ : ℝ := Real.sqrt (sigma_sq_ell_j (m + 1) j T δ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_sq_pos
  set lam : ℝ := u / sigma_sq_ell_j (m + 1) j T δ
  have hu_abs : |u| ≤ (B + C0 + 10) * L_2 T := by
    by_cases hm0 : m = 0
    · exact (hu_1 (by omega)).trans (by nlinarith only [hL2_pos])
    · have hmem := hu_ge2' (by omega)
      have hcm_le_L2 : c_bfh (m + 1) T ≤ L_2 T := by
        have h1 := c_bfh_anti hℓ1 hL2_pos
        have h2 : c_bfh 1 T ≤ L_2 T := by
          unfold c_bfh; rw [β_j_one]; unfold beta0; rw [← Real.rpow_mul hL2_pos.le]
          calc (L_2 T) ^ (-(30 : ℝ) * -(1 / 90 : ℝ)) ≤ (L_2 T) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_100]) (by norm_num)
            _ = L_2 T := Real.rpow_one _
        exact h1.trans h2
      unfold L_ell' U_ell' at hmem
      rw [abs_le]; constructor <;> nlinarith only [hmem.1, hmem.2, hV0, hVB, hcm_le_L2, hB, hC0, hL2_pos]
  have hlam_le : |lam| ≤ 16 * (B + C0 + 10) := by
    dsimp only [lam]; rw [abs_div, abs_of_pos hσ_sq_pos, div_le_iff₀ hσ_sq_pos]
    have h1 := mul_le_mul_of_nonneg_left hσ_lb (show 0 ≤ 16 * (B + C0 + 10) by linarith only [hB, hC0])
    linarith only [hu_abs, h1]
  -- Parameters for `prod_Fpow_mul_blockBumps_eq_ratPoly`
  set C₁ : ℝ := C1_seamA c B C0
  set μ : ℝ := w₀ / (2 * C₁ * (z_bfh (m + 1) T) ^ 2)
  set q : ℕ := ⌊μ * w₀ / 2⌋₊
  set v_F : ℕ → ℂ := fun p => v_x x δ p - v_x (T_j j T) δ p
  set w_F : ℕ → ℂ := fun p => w_x x δ p - w_x (T_j j T) δ p
  set Δ : Fin (m + 1) → ℝ := fun i => Δ_blk C1' (i.1 + 1) T
  set X : Fin (m + 1) → ℝ := fun i => X_blk C1' (i.1 + 1) T
  set B_blk : Fin (m + 1) → ℕ := fun i => ⌊T_j (i.1 + 1) T⌋₊
  set B_F : ℕ := ⌊T_j (m + 1) T⌋₊
  have hB_ge1 : ∀ i : Fin (m + 1), 1 ≤ B_blk i := fun i =>
    Nat.le_floor (by push_cast; linarith only [hT1_ge2, T_j_mono (by omega : 1 ≤ i.1 + 1) hT_gt1.le hL2_pos])
  have hBF_ge1 : 1 ≤ B_F := Nat.le_floor (by push_cast; linarith only [hT1_ge2, T_j_mono hℓ1 hT_gt1.le hL2_pos])
  set N_prod : ℕ := ∏ i : Fin (m + 1), (B_blk i) ^ (2 * (bfhBumpPoly (Δ i) (X i)).natDegree)
  have hN_ge1 : 1 ≤ N_prod := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (hB_ge1 i)
  set X_rat : ℕ := B_F ^ (2 * q) * N_prod
  have hXrat_ge1 : 1 ≤ X_rat := Nat.mul_pos (Nat.one_le_pow _ _ hBF_ge1) hN_ge1
  set M : ℕ := max B_F X_rat
  have hBF_le_M : B_F ≤ M := le_max_left _ _
  have hXrat_le_M : X_rat ≤ M := le_max_right _ _
  have hBM : ∀ i : Fin (m + 1), B_blk i ≤ M := fun i =>
    (Nat.floor_mono (T_j_mono (by have := i.isLt; omega : i.1 + 1 ≤ m + 1) hT_gt1.le hL2_pos)).trans hBF_le_M
  have hS_subB : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo (B_blk i) :=
    fun i => S_block_subset_primesUpTo (by omega) T
  have hSiM : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo M := fun i _ hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS_subB i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS_subB i hp)).2⟩
  have hSF_subB : primeSet (T_j (m + 1) T) ⊆ primesUpTo B_F := fun p hp =>
    mem_primesUpTo.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2, primeSet_prime _ p hp⟩
  have hSFM : primeSet (T_j (m + 1) T) ⊆ primesUpTo M := fun _ hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hSF_subB hp)).1.trans hBF_le_M, (mem_primesUpTo.mp (hSF_subB hp)).2⟩
  have hdisj : ∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → Disjoint (S_block (i₁.1 + 1) T) (S_block (i₂.1 + 1) T) :=
    fun i₁ i₂ hne => S_block_pairwise_disjoint hT_gt1.le hL2_pos (by omega) (by omega)
      (fun h => hne (Fin.ext (by omega)))
  have hN_le := block_N_prod_le (C1' := C1') (m := m) hT_gt1.le hL2_pos
  have hlen := seam_a_length_budget hT_gt1 hL2_100 hL2_31 (Nat.floor_le (T_j_pos _ hT_pos).le) h2qβ hN_le hδ_ell_8
  -- Steinhaus block sums & tilted collapse for BOTH `μ_s = +μ` and `μ_s = -μ`
  let Ŷ : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
    steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSiM i) (v_x (T_j j T) δ) (w_x (T_j j T) δ)
  let F_hat : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
    steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSiM i) v_F w_F
  have hZ_tilted : ∀ μ_s : ℝ, |μ_s| = μ →
      Real.exp (-μ * w₀ + 2) * (Real.exp (-lam * u) *
        (∫ ω : SteinhausSpace M, Real.exp (lam * (∑ i : Fin (m + 1), Ŷ i ω) +
          μ_s * (∑ i : Fin (m + 1), F_hat i ω)) ∂(steinhausMeasure M))) ≤
        Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W) := fun μ_s hμs =>
    seam_a_Z_all_tilted_le hc hB hC0 hℓj hT_gt1 hL2_26 hL2_31 hT1_e6 hL3_sm hδ_lb
      (hβℓ_le_θ₀.trans hθ₀_le) hTℓ_le_sqrtx hσ_sq_pos hlam_le rfl hμs hslack hSiM
      (fun p hp => by rw [hμs]; exact hsmall p hp)
  have hcollapse_sign : ∀ (τ μ_s : ℝ), |μ_s| = μ →
      let I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
      let a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
      let Eb : Fin (m + 1) → ℤ → ℝ := fun i n =>
        ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat i ω) *
          (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
      let Ed : Fin (m + 1) → ℤ → ℝ := fun i n =>
        ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat i ω) *
          blockDerivEnv (Δ i) (X i) (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
      let w_blk : Fin (m + 1) → ℝ := fun i =>
        ∑ p ∈ S_block (i.1 + 1) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖
      (Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          Eb 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W)) ∧
      (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          (w_blk 0 * (Ed 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
            ∑ r : Fin m, w_blk r.succ * (Eb 0 n₀ * (Ed r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb k.succ (n_tail k))))) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W)) := fun τ μ_s hμs => by
    have hcol := multiscale_sigma_grid_collapse (M := M) (m := m) (j := j) (τ := τ) (μ_s := μ_s)
      hc hB hC0 hℓj hT_gt1 (le_trans (by norm_num) hL2_26) hL3_6 hL2_31 hT1_e6 hL3_sm hδ_lb hδ_ub
      (hβℓ_le_θ₀.trans (hθ₀_le.trans (by norm_num))) hm_le hV0 hVB (fun hm => hu_ge2' (by omega))
      (fun hm0 => hu_1 (by omega)) hC1_L2 hc_ge_Kc hL2_z hSiM v_F w_F
      (fun p hp => by rw [hμs]; exact hsmall p hp)
      (fun i => by
        rw [hμs]
        have hlam_eq : |u| / sigma_sq_ell_j (m + 1) j T δ = |lam| := by dsimp only [lam]; rw [abs_div, abs_of_pos hσ_sq_pos]
        rw [hlam_eq]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_le (by norm_num : (0 : ℝ) ≤ 4)) hμ_pos.le)
          (Finset.sum_nonneg fun _ _ => by positivity)).trans (hcross i))
      (fun i => by rw [← sq_abs μ_s, hμs]; exact hWF i)
    have hZt := hZ_tilted μ_s hμs
    have hCB_nn : 0 ≤ C_B * σ⁻¹ := by positivity
    refine ⟨(mul_le_mul_of_nonneg_left hcol.1 (Real.exp_pos _).le).trans ?_,
      (mul_le_mul_of_nonneg_left hcol.2 (Real.exp_pos _).le).trans ?_⟩
    · calc Real.exp (-μ * w₀ + 2) * (C_B * σ⁻¹ * Real.exp (-lam * u) * _)
          = (C_B * σ⁻¹) * (Real.exp (-μ * w₀ + 2) * (Real.exp (-lam * u) * _)) := by ring
        _ ≤ (C_B * σ⁻¹) * (Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W)) :=
            mul_le_mul_of_nonneg_left hZt hCB_nn
        _ = _ := by ring
    · calc Real.exp (-μ * w₀ + 2) * (C_B * σ⁻¹ * Real.exp (-lam * u) * _)
          = (C_B * σ⁻¹) * (Real.exp (-μ * w₀ + 2) * (Real.exp (-lam * u) * _)) := by ring
        _ ≤ (C_B * σ⁻¹) * (Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W)) :=
            mul_le_mul_of_nonneg_left hZt hCB_nn
        _ = _ := by ring
  -- Per-grid-point `c_H` bridge, `ratDiag` bound & `ratShift` bound
  have hTℓ_le_x : T_j (m + 1) T ≤ x := by
    have hTℓ_ge2 : 2 ≤ T_j (m + 1) T := hT1_ge2.trans (T_j_mono hℓ1 hT_gt1.le hL2_pos)
    have hsq := pow_le_pow_left₀ (by linarith only [hTℓ_ge2]) hTℓ_le_sqrtx 2
    rw [Real.sq_sqrt (Real.rpow_nonneg hT_pos.le _)] at hsq
    nlinarith only [hTℓ_ge2, hsq]
  have hS_diff_cont : Continuous (fun t => S_ell_x (m + 1) x T δ t - S_ell_j (m + 1) j T δ t) := by
    have heq : S_ell_x (m + 1) x T δ = primeBlockSum (primeSet (T_j (m + 1) T)) (v_x x δ) (w_x x δ) :=
      funext fun t => S_ell_x_eq_primeBlockSum (T_j_pos _ hT_pos).le hTℓ_le_x t
    rw [heq]; exact (continuous_primeBlockSum hBF_ge1 hSF_subB _ _).sub (continuous_S_ell_j (m + 1) j T δ)
  let F_fn : ℝ → ℝ := fun t => (S_ell_x (m + 1) x T δ t - S_ell_j (m + 1) j T δ t) ^ (2 * q)
  have hF_nn : ∀ t, 0 ≤ F_fn t := fun t => by dsimp only [F_fn]; rw [mul_comm 2 q, pow_mul]; positivity
  have hF_cont : Continuous F_fn := hS_diff_cont.pow (2 * q)
  have hpt_bridge := fun (τ : ℝ) (n_tail : Fin m → ℤ) (n₀ : ℤ) =>
    seam_a_grid_point_bridge (M := M) hc hB hC0 hℓj hT_gt1 hL2_26 hL3_200 hL3_6 hL2_31 hT1_ge2
      hδ_lb hC1_L2 hcm_1e5 hTℓ_le_x hw₀_pos hμ_pos hq_ge1 rfl hBF_le_M hXrat_le_M hlen.1
      hF_shift hsmall hSiM τ n_tail n₀
  -- Finish BOTH `P_cont` (unconditional) and `P_disc` (under `RiemannHypothesis`) via Markov!
  set E_ev : Set ℝ := G_ell_j V T δ (m + 1) j u ∩ {t | w₀ < S_ell_x (m + 1) x T δ t - S_ell_j (m + 1) j T δ t}
  let g_fn : ℝ → ℝ := fun t => if t ∈ G_ell_j V T δ (m + 1) j u then F_fn t else 0
  have hg_nn : ∀ t, 0 ≤ g_fn t := fun t => by dsimp only [g_fn]; split_ifs <;> [exact hF_nn t; exact le_rfl]
  have hg_ge : ∀ t ∈ E_ev, w₀ ^ (2 * q) ≤ g_fn t := fun t ht => by
    dsimp only [g_fn]; rw [ite_eq_left ht.1]
    exact pow_le_pow_left₀ hw₀_pos.le ht.2.le (2 * q)
  have hmeas_E : MeasurableSet {t ∈ Set.Icc T (2 * T) | t ∈ E_ev} :=
    measurableSet_Icc.inter ((measurableSet_G_ell_j V T δ (m + 1) j u).inter
      ((isOpen_lt continuous_const hS_diff_cont).measurableSet))
  have hg_int : IntegrableOn g_fn (Set.Icc T (2 * T)) volume := by
    refine (hF_cont.integrableOn_Icc).mono'
      ((hF_cont.measurable.ite (measurableSet_G_ell_j V T δ (m + 1) j u) measurable_const).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (hg_nn t)]; dsimp only [g_fn]; split_ifs <;> [exact le_rfl; exact hF_nn t]
  have hw₀_pow_pos : 0 < w₀ ^ (2 * q) := pow_pos hw₀_pos (2 * q)
  have hT_exp_nn : 0 ≤ C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
      Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W) := by positivity
  constructor
  · refine (markov_cont hT_pos (fun t _ => hg_nn t) hg_int hmeas_E hw₀_pow_pos (fun t _ ht => hg_ge t ht)).trans ?_
    obtain ⟨τ, _, hphase⟩ := exists_good_phase_G_ell_j_cont (C1' := C1') hℓj hT_gt1.le hL2_100 hT1_ge2
      (by dsimp only [C1']; linarith only [hB, hC0]) hcm_1e5 (fun hm => hu_ge2' (by omega)) F_fn hF_nn hF_cont hg_int
    dsimp only at hphase
    set I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
    set a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
    let Eb_p : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, Real.exp (μ * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    let Eb_m : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, Real.exp ((-μ) * F_hat i ω) * (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    have hterm : ∀ n_tail ∈ Fintype.piFinset I_tail, ∀ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        E_cont T (fun t => F_fn t *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) / w₀ ^ (2 * q) ≤
        2 * Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) := fun n_tail _ n₀ _ => by
      obtain ⟨c_H, hdet_sq, hdiag_le, _⟩ := hpt_bridge τ n_tail n₀
      change ratDiag X_rat X_rat c_H / w₀ ^ (2 * q) ≤
        Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) at hdiag_le
      rw [show (fun t => F_fn t *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) =
          fun t => ‖ratPoly X_rat X_rat c_H t‖ ^ 2 from funext hdet_sq]
      unfold E_cont
      rw [show (1 / T) * ∫ t in Set.Icc T (2 * T), ‖ratPoly X_rat X_rat c_H t‖ ^ 2 =
          (1 / T) * ∫ t in T..(2 * T), ‖ratPoly X_rat X_rat c_H t‖ ^ 2 by
        rw [intervalIntegral.integral_of_le (by linarith only [hT_pos]),
          MeasureTheory.integral_Icc_eq_integral_Ioc]]
      have hmv := (abs_le.mp (rational_mv_mvt hXrat_ge1 hXrat_ge1 hT_pos c_H)).2
      have hrat_le : 26 * ((X_rat : ℝ) * (X_rat : ℝ) / T) ≤ 1 := by
        have h1 : (X_rat : ℝ) * (X_rat : ℝ) / T ≤ ((L_T T) ^ 5)⁻¹ := by
          rw [div_le_iff₀ hT_pos, inv_mul_eq_div, div_eq_mul_inv, mul_comm]; exact hlen.1
        have hLT5 : (26 : ℝ) ≤ (L_T T) ^ 5 := by
          have hLT100 : (100 : ℝ) ≤ L_T T := hL2_100.trans ((le_self_pow₀ (by linarith only [hL2_100]) (by decide)).trans hL2_31)
          exact (by linarith only [hLT100] : (26 : ℝ) ≤ L_T T).trans (le_self_pow₀ (by linarith only [hLT100]) (by decide))
        have h4 : 26 * ((L_T T) ^ 5)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (pow_pos hLT_pos 5)]; exact hLT5
        have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 26)
        linarith only [h3, h4]
      have hle2 : (1 / T) * ∫ t in T..(2 * T), ‖ratPoly X_rat X_rat c_H t‖ ^ 2 ≤ 2 * ratDiag X_rat X_rat c_H := by
        nlinarith only [hmv, hrat_le, ratDiag_nonneg X_rat X_rat c_H]
      have hdiv := div_le_div_of_nonneg_right hle2 hw₀_pow_pos.le
      rw [mul_div_assoc 2] at hdiv
      exact hdiv.trans (by linarith only [mul_le_mul_of_nonneg_left hdiag_le (by norm_num : (0 : ℝ) ≤ 2)])
    have hsum := Finset.sum_le_sum fun n_tail hnt => Finset.sum_le_sum fun n₀ hn₀ => hterm n_tail hnt n₀ hn₀
    have hdiv_phase : E_cont T g_fn / w₀ ^ (2 * q) ≤
        4 * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          E_cont T (fun t => F_fn t *
            ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
              ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
                (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) / w₀ ^ (2 * q) := by
      have h1 := div_le_div_of_nonneg_right hphase hw₀_pow_pos.le
      refine h1.trans_eq ?_
      rw [mul_div_assoc, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
    have hcol_p : Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W) :=
      (hcollapse_sign τ μ (abs_of_pos hμ_pos)).1
    have hcol_m : Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W) :=
      (hcollapse_sign τ (-μ) (by rw [abs_neg, abs_of_pos hμ_pos])).1
    have hsplit_sum : ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          2 * Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
            Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) =
        2 * (Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
              Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
            Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
              Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hsplit_sum] at hsum
    have hsum_le : ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          E_cont T (fun t => F_fn t *
            ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
              ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
                (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) / w₀ ^ (2 * q) ≤
        4 * (C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W)) := by
      linarith only [hsum, hcol_p, hcol_m]
    have hfin := hdiv_phase.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
    refine hfin.trans ?_; dsimp only [C_final]; nlinarith only [hT_exp_nn]
  · intro hRH
    refine (markov_disc T hg_nn hw₀_pow_pos hg_ge).trans ?_
    obtain ⟨τ, _, hphase⟩ := exists_good_phase_G_ell_j_disc (C1' := C1') hℓj hT_gt1.le hL2_100 hT1_ge2
      (by dsimp only [C1']; linarith only [hB, hC0]) hcm_1e5 (fun hm => hu_ge2' (by omega)) F_fn hF_nn
    dsimp only at hphase
    set I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
    set a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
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
    have hN_ge := hLG_E0.1 T ((le_max_left T_LG T_N).trans ((le_max_left _ 10).trans hTmin_le))
    have hN_pos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) :=
      lt_of_lt_of_le (mul_pos (div_pos hT_pos (mul_pos (by norm_num) Real.pi_pos)) hLT_pos) hN_ge
    have hT_piN : T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ)) ≤ 8 / L_T T := by
      rw [div_le_div_iff₀ (mul_pos Real.pi_pos hN_pos) hLT_pos]
      have h1 := mul_le_mul_of_nonneg_left hN_ge (by positivity : 0 ≤ 8 * Real.pi)
      have heq : 8 * Real.pi * (T / (8 * Real.pi) * Real.log T) = T * L_T T := by unfold L_T; field_simp [Real.pi_ne_zero]
      linarith only [h1, heq]
    have herr_le1 : C_LG * ((X_rat : ℝ) * (X_rat : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * (X_rat : ℝ) * (X_rat : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) ≤ 1 := by
      have hLT1 : 1 ≤ L_T T := le_trans (by linarith only [hL2_100])
        ((le_self_pow₀ (by linarith only [hL2_100]) (by decide)).trans hL2_31)
      have hX12_T : (X_rat : ℝ) * (X_rat : ℝ) ≤ T := hlen.1.trans (div_le_self hT_pos.le (one_le_pow₀ hLT1))
      have hlog_le : Real.log (2 * (X_rat : ℝ) * (X_rat : ℝ) * T) ≤ Real.log (2 * T ^ 3) := by
        refine Real.log_le_log (by positivity) ?_
        have h1 : (X_rat : ℝ) * (X_rat : ℝ) ≤ T ^ 2 := hX12_T.trans (le_self_pow₀ hT_gt1.le (by decide))
        nlinarith only [h1, hT_pos, show 2 * (X_rat : ℝ) * (X_rat : ℝ) * T = 2 * ((X_rat : ℝ) * (X_rat : ℝ)) * T by ring,
          show 2 * T ^ 3 = 2 * T ^ 2 * T by ring]
      have h2X_ge1 : (1 : ℝ) ≤ 2 * (X_rat : ℝ) * (X_rat : ℝ) * T := by
        have h1 : (1 : ℝ) ≤ (X_rat : ℝ) * (X_rat : ℝ) := by exact_mod_cast Nat.mul_pos hXrat_ge1 hXrat_ge1
        nlinarith only [h1, hT_gt1]
      have hrpow_le := Real.rpow_le_rpow (Real.log_nonneg h2X_ge1) hlog_le (by norm_num : (0 : ℝ) ≤ 5 / 2)
      have hnum_le := mul_le_mul hlen.2 hrpow_le (Real.rpow_nonneg (Real.log_nonneg h2X_ge1) _) (div_nonneg hT_pos.le (pow_nonneg hLT_pos.le 5))
      have hdiv_eq : (T / (L_T T) ^ 5) * (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (T * Real.log T) =
          (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (L_T T) ^ 6 := by unfold L_T; field_simp [hT_pos.ne', hLT_pos.ne']
      calc C_LG * ((X_rat : ℝ) * (X_rat : ℝ) ^ ((3 : ℝ) / 2) *
              (Real.log (2 * (X_rat : ℝ) * (X_rat : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T))
          ≤ C_LG * (((T / (L_T T) ^ 5) * (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2)) / (T * Real.log T)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le (mul_nonneg hT_pos.le hLT_pos.le)) hCLG_pos.le
        _ = C_LG * ((Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (L_T T) ^ 6) := by rw [hdiv_eq]
        _ ≤ 1 := hMVT_bd
    have hterm : ∀ n_tail ∈ Fintype.piFinset I_tail, ∀ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        E_disc T (fun t => F_fn t *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) / w₀ ^ (2 * q) ≤
        40003 * Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
        2 * (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) *
          ((w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k)))) +
           (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k))))))) := fun n_tail _ n₀ _ => by
      obtain ⟨c_H, hdet_sq, hdiag_le, hsh_le⟩ := hpt_bridge τ n_tail n₀
      change ratDiag X_rat X_rat c_H / w₀ ^ (2 * q) ≤
        Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) at hdiag_le
      change (8 / L_T T) * |ratShift X_rat X_rat c_H| / w₀ ^ (2 * q) ≤
        40001 * Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
        2 * (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) *
          ((w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k)))) +
           (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
              ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k))))))) at hsh_le
      rw [show (fun t => F_fn t *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) =
          fun t => ‖ratPoly X_rat X_rat c_H t‖ ^ 2 from funext hdet_sq]
      change ratZeroAvg X_rat X_rat T c_H / w₀ ^ (2 * q) ≤ _
      have hlg := (abs_le.mp (hLG_E0.2 hRH X_rat X_rat T c_H hXrat_ge1 hXrat_ge1
        ((le_max_left T_LG T_N).trans ((le_max_left _ 10).trans hTmin_le)))).2
      have hdiag_nn : 0 ≤ ratDiag X_rat X_rat c_H := ratDiag_nonneg X_rat X_rat c_H
      have hsh_abs : -(T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X_rat X_rat c_H ≤
          (8 / L_T T) * |ratShift X_rat X_rat c_H| := by
        have h1 : -(T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X_rat X_rat c_H ≤
            (T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * |ratShift X_rat X_rat c_H| := by
          have := neg_le_abs (ratShift X_rat X_rat c_H)
          nlinarith only [this, show (0 : ℝ) ≤ T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ)) by positivity]
        exact h1.trans (mul_le_mul_of_nonneg_right hT_piN (abs_nonneg _))
      have herr_diag : C_LG * ((X_rat : ℝ) * (X_rat : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X_rat : ℝ) * (X_rat : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) * ratDiag X_rat X_rat c_H ≤
          ratDiag X_rat X_rat c_H := by nlinarith only [herr_le1, hdiag_nn]
      have havg_le : ratZeroAvg X_rat X_rat T c_H ≤ 2 * ratDiag X_rat X_rat c_H + (8 / L_T T) * |ratShift X_rat X_rat c_H| := by
        linarith only [hlg, hsh_abs, herr_diag]
      have hdiv := div_le_div_of_nonneg_right havg_le hw₀_pow_pos.le
      rw [add_div, mul_div_assoc] at hdiv
      linarith only [hdiv, hdiag_le, hsh_le]
    have hdiv_phase : E_disc T g_fn / w₀ ^ (2 * q) ≤
        4 * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          E_disc T (fun t => F_fn t *
            ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
              ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
                (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) / w₀ ^ (2 * q) := by
      have h1 := div_le_div_of_nonneg_right hphase hw₀_pow_pos.le
      refine h1.trans_eq ?_
      rw [mul_div_assoc, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun _ _ => Finset.sum_div _ _ _
    have hsum := Finset.sum_le_sum fun n_tail hnt => Finset.sum_le_sum fun n₀ hn₀ => hterm n_tail hnt n₀ hn₀
    have hcol_p1 : Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W) :=
      (hcollapse_sign τ μ (abs_of_pos hμ_pos)).1
    have hcol_p2 : Real.exp (-μ * w₀ + 2) * ((16 / L_T T) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          (w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
            ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k))))) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W) :=
      (hcollapse_sign τ μ (abs_of_pos hμ_pos)).2
    have hcol_m1 : Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W) :=
      (hcollapse_sign τ (-μ) (by rw [abs_neg, abs_of_pos hμ_pos])).1
    have hcol_m2 : Real.exp (-μ * w₀ + 2) * ((16 / L_T T) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
            ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k))))) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W) :=
      (hcollapse_sign τ (-μ) (by rw [abs_neg, abs_of_pos hμ_pos])).2
    have hsplit_sum : ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          (40003 * Real.exp (-μ * w₀ + 2) * (Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
            Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
          2 * (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) *
            ((w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
                ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k)))) +
             (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
                ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k)))))))) =
        40003 * (Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
              Eb_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k) +
            Real.exp (-μ * w₀ + 2) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
              Eb_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
        2 * (Real.exp (-μ * w₀ + 2) * ((16 / L_T T) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
              (w_blk 0 * (Ed_p 0 n₀ * ∏ k : Fin m, Eb_p k.succ (n_tail k)) +
                ∑ r : Fin m, w_blk r.succ * (Eb_p 0 n₀ * (Ed_p r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_p k.succ (n_tail k))))) +
            Real.exp (-μ * w₀ + 2) * ((16 / L_T T) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
              (w_blk 0 * (Ed_m 0 n₀ * ∏ k : Fin m, Eb_m k.succ (n_tail k)) +
                ∑ r : Fin m, w_blk r.succ * (Eb_m 0 n₀ * (Ed_m r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb_m k.succ (n_tail k)))))) := by
      simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hsplit_sum] at hsum
    have hsum_le : ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          E_disc T (fun t => F_fn t *
            ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
              ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
                (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) / w₀ ^ (2 * q) ≤
        80010 * (C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3 + 2) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)) - 10 * W)) := by
      linarith only [hsum, hcol_p1, hcol_p2, hcol_m1, hcol_m2]
    have hfin := hdiv_phase.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
    refine hfin.trans ?_; dsimp only [C_final]; nlinarith only [hT_exp_nn]

/-- Standalone continuous Proposition 3.3 / Seam (a) (`S01` Prop. 2.3, unconditional). -/
theorem f141_prop33_seam_a_cont {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        let J := ⌊Real.log W⌋₊
        let x := T ^ ((J : ℝ) / W)
        let M_val := min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T))
        let w₀ := W * M_val / (4 * (J : ℝ))
        P_cont T (G_ell_j V T δ ℓ j u ∩ {t | w₀ < S_ell_x ℓ x T δ t - S_ell_j ℓ j T δ t}) ≤
          C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W) := by
  obtain ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, hboth⟩ := f141_prop33_seam_a_both hc hB hC0
  exact ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    (hboth h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12).1⟩

/-- Standalone discrete Proposition 3.3 / Seam (a) (`S01` Prop. 2.3, under `RiemannHypothesis`). -/
theorem f141_prop33_seam_a_disc {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        let J := ⌊Real.log W⌋₊
        let x := T ^ ((J : ℝ) / W)
        let M_val := min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T))
        let w₀ := W * M_val / (4 * (J : ℝ))
        P_disc T (G_ell_j V T δ ℓ j u ∩ {t | w₀ < S_ell_x ℓ x T δ t - S_ell_j ℓ j T δ t}) ≤
          C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W)) := by
  obtain ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, hboth⟩ := f141_prop33_seam_a_both hc hB hC0
  exact ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, fun hRH {_ _ _ _ _ _ _} h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    (hboth h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12).2 hRH⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `f141_prop33_seam_a_both` at `c = 1, B = 60, C0 = 100`. -/
example :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ := by
  obtain ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, _⟩ :=
    f141_prop33_seam_a_both (c := 1) (B := 60) (C0 := 100) one_pos (by norm_num) (by norm_num)
  exact ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀⟩

end MicroWindow.SeamAB
