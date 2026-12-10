/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.Prop32GridBridge
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Concrete Proposition 3.2 on `G_ℓ^{(j)}(u)` (`Prop32OnGellj`)

100% pure-Mathlib proof of **Proposition 3.2** (`S01` Prop. 2.2) on the locked multi-scale
event `G_ell_j V T δ ℓ j u` for BOTH continuous `E_cont`/`P_cont` (unconditional) and discrete
`E_disc`/`P_disc` (under `RiemannHypothesis`) across the full uniform range
`c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T) ^ 13` (`this-series`, Wave 2A-2).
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

/-- **Master Proposition 3.2 (`S01` Prop. 2.2) — Continuous (Unconditional) & Discrete (RH):**
On the locked multi-scale event `G_ell_j V T δ ℓ j u` across the full uniform range
`c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T) ^ 13`, `0 < V ≤ B * L_2 T`, `1 ≤ ℓ ≤ j ≤ K_bfh θ T`,
for any homogeneous `S_Q`-smooth Dirichlet polynomial `Q` on primes `p > T_j ℓ T` with length
`1 ≤ X_Q ≤ T^{a_ell (100 * (B + C0 + 10)) ℓ T}`:
both `E_cont` (unconditional) and `E_disc` (under `RiemannHypothesis`) satisfy
`E_*[1_{G_ℓ^{(j)}(u)} ‖Q‖²] ≤ C * (∑ ‖q_n‖²) * σ⁻¹ * exp(-u² / (2 σ²))`. -/
theorem prop32_G_ell_j_both {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q : ℕ → ℂ},
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (U_ell' V ℓ T)) →
        (ℓ = 1 → |u| ≤ (B + C0 + 2) * L_2 T) →
        1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ (a_ell (100 * (B + C0 + 10)) ℓ T) →
        (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
        (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactors ⊆ S_Q) →
        (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀) →
        (E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
            ‖∑ n ∈ Finset.Icc 1 X_Q, q n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
          C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
            (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) ∧
        (RiemannHypothesis →
          E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
            ‖∑ n ∈ Finset.Icc 1 X_Q, q n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
          C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
            (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) := by
  obtain ⟨C_LG, T_min, hCLG_pos, hTmin10, hN_lb, hLG_E0⟩ := rational_lg_mvt_E0
  obtain ⟨θ₀, T₀, hθ₀_pos, hθ₀_le, hT₀_ge, hthresh⟩ :=
    exists_T0_multiscale hc hB hC0 hCLG_pos hTmin10
  set C1' : ℝ := 100 * (B + C0 + 10)
  set C_B : ℝ := 10 ^ 6 * Real.exp (200 * (B + C0 + 10))
  have hCB_pos : 0 < C_B := mul_pos (by norm_num) (Real.exp_pos _)
  set C_final : ℝ := 4 * 50000 * C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3)
  refine ⟨C_final, θ₀, T₀, mul_pos (mul_pos (by norm_num) hCB_pos) (Real.exp_pos _),
    hθ₀_pos, hθ₀_le, (le_max_right T_min _).trans hT₀_ge, ?_⟩
  intro θ T δ V u ℓ j X_Q q₀ S_Q q hθ_pos hθ_le hT_ge hδ_lb hδ_ub hV0 hVB hℓ1 hℓj hjK
    hu_mem hu_1 hXQ1 hXQ_le hSQ_p hsuppQ hhomQ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  have hTmin_le : T_min ≤ T := (le_max_left _ _).trans hT₀_ge |>.trans hT_ge
  obtain ⟨hT_gt1, hL3_200, _, hL2_26, hL3_6, hL2_31, hT1_e6, hL3_sm,
    hβ_le_θ₀, hm_le, hC1_L2, hcm, hL2_z, hMVT_bd, _, _⟩ :=
    hthresh hθ_pos hθ_le hT_ge hℓ1 (hℓj.trans hjK)
  have hT_pos : 0 < T := by linarith only [hT_gt1]
  have hL2_1000 : (1000 : ℝ) ≤ L_2 T := le_trans (by norm_num) hL2_26
  have hL2_20 : (10 ^ 20 : ℝ) ≤ L_2 T := le_trans (pow_le_pow_right₀ (by norm_num) (by decide)) hL2_26
  have hL2_pos : 0 < L_2 T := by linarith only [hL2_1000]
  have hLT_pos : 0 < L_T T := Real.log_pos hT_gt1
  have hβm_le1 : β_j (m + 1) T ≤ 1 := hβ_le_θ₀.trans (by linarith only [hθ₀_le])
  have hT1_ge2 : 2 ≤ T_j 1 T := le_trans (by linarith [Real.add_one_le_exp (6 : ℝ)]) hT1_e6
  have hT_ge_e1 : Real.exp 1 ≤ T := by
    have h1 : 1 ≤ L_T T := by
      have : (1 : ℝ) ≤ (L_2 T) ^ 31 := one_le_pow₀ (by linarith only [hL2_1000])
      linarith only [this, hL2_31]
    rw [← Real.exp_log hT_pos]; exact Real.exp_le_exp.mpr h1
  have hσ_lo := sigma_sq_block1_lower hc hℓ1 hℓj hT_gt1 hL2_1000 hL2_31 hL3_sm hδ_lb hδ_ub
  have hσ_sq_pos : 0 < sigma_sq_ell_j (m + 1) j T δ := by linarith only [hσ_lo.2, hL2_pos]
  set σ : ℝ := Real.sqrt (sigma_sq_ell_j (m + 1) j T δ)
  set lam : ℝ := u / sigma_sq_ell_j (m + 1) j T δ
  have hu_le : |u| ≤ (B + C0 + 10) * L_2 T := by
    by_cases hm0 : m = 0
    · subst hm0; linarith only [hu_1 rfl, hL2_pos]
    · have hu := hu_mem (by omega); unfold L_ell' U_ell' at hu
      have hc1 : c_bfh (m + 1) T ≤ L_2 T := by
        have h1 := c_bfh_anti (by omega : 1 ≤ m + 1) hL2_pos; rw [c_bfh_one hL2_pos] at h1
        exact h1.trans (show (L_2 T) ^ (1 / 3 : ℝ) ≤ L_2 T by
          conv_rhs => rw [← Real.rpow_one (L_2 T)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_1000]) (by norm_num))
      exact abs_le.mpr ⟨by nlinarith only [hu.1, hV0, hc1, hB, hC0, hL2_pos],
        by nlinarith only [hu.2, hVB, hc1, hB, hC0, hL2_pos]⟩
  have hlam_le : |lam| ≤ 16 * (B + C0 + 10) := by
    dsimp only [lam]; rw [abs_div, abs_of_pos hσ_sq_pos, div_le_iff₀ hσ_sq_pos]
    nlinarith only [hu_le, hσ_lo.2, hB, hC0]
  -- Block setup & rational polynomial parameters
  let Δ : Fin (m + 1) → ℝ := fun i => Δ_blk C1' (i.1 + 1) T
  let X : Fin (m + 1) → ℝ := fun i => X_blk C1' (i.1 + 1) T
  let B_blk : Fin (m + 1) → ℕ := fun i => ⌊T_j (i.1 + 1) T⌋₊
  have hB_ge1 : ∀ i : Fin (m + 1), 1 ≤ B_blk i := fun i =>
    Nat.le_floor (by push_cast; have := T_j_mono (by omega : 1 ≤ i.1 + 1) hT_gt1.le hL2_pos; linarith only [hT1_ge2, this])
  let N_prod : ℕ := ∏ i : Fin (m + 1), (B_blk i) ^ (2 * (bfhBumpPoly (Δ i) (X i)).natDegree)
  have hN_ge1 : 1 ≤ N_prod := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (hB_ge1 i)
  let X₁ : ℕ := X_Q * N_prod
  let X₂ : ℕ := N_prod
  have hX₁_ge1 : 1 ≤ X₁ := Nat.mul_pos hXQ1 hN_ge1
  have hN_le : (N_prod : ℝ) ≤ T ^ ((1 / 2 : ℝ) * δ_ell C1' (m + 1) T) :=
    block_N_prod_le (C1' := C1') hT_gt1.le hL2_pos
  have hlen := ratPoly_length_budget hT_ge_e1 hL2_pos hXQ_le hN_le
  set M : ℕ := max X₁ (max X₂ (max X_Q (max ⌊T_j (m + 1) T⌋₊ (S_Q.sup id))))
  have hXQM : X_Q ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hmaxM : max X₁ X₂ ≤ M := max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hBM : ∀ i : Fin (m + 1), B_blk i ≤ M := fun i => by
    have hi := i.isLt
    have h1 : B_blk i ≤ ⌊T_j (m + 1) T⌋₊ := Nat.floor_mono (T_j_mono (by omega) hT_gt1.le hL2_pos)
    exact h1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hS_subB : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo (B_blk i) := fun i p hp => by
    have hpS := S_block_subset_primeSet (by omega) T hp
    exact mem_primesUpTo.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2, (Finset.mem_filter.mp hpS).2⟩
  have hSiM : ∀ i : Fin (m + 1), S_block (i.1 + 1) T ⊆ primesUpTo M := fun i p hp =>
    mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp (hS_subB i hp)).1.trans (hBM i), (mem_primesUpTo.mp (hS_subB i hp)).2⟩
  have hdisjQ : ∀ i : Fin (m + 1), Disjoint S_Q (S_block (i.1 + 1) T) := fun i => by
    rw [Finset.disjoint_left]; intro p hpQ hpS
    have hgt : T_j (m + 1) T < (p : ℝ) := (hSQ_p p hpQ).2
    have hle : (p : ℝ) ≤ T_j (m + 1) T :=
      (le_trans (by exact_mod_cast (mem_primesUpTo.mp (hS_subB i hpS)).1)
        (Nat.floor_le (T_j_pos _ hT_pos).le)).trans (T_j_mono (by omega : i.1 + 1 ≤ m + 1) hT_gt1.le hL2_pos)
    linarith only [hgt, hle]
  have hdisjS : Pairwise fun i₁ i₂ : Fin (m + 1) => Disjoint (S_block (i₁.1 + 1) T) (S_block (i₂.1 + 1) T) :=
    fun i₁ i₂ hne => S_block_pairwise_disjoint hT_gt1.le hL2_pos (by omega) (by omega)
      (by intro h; exact hne (Fin.ext (by omega)))
  set E_Q : ℝ := ∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2
  have hEQ_nn : 0 ≤ E_Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Q_fn : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 X_Q, q n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
  have hQ_cont : Continuous Q_fn := (continuous_dirichletPoly_sum X_Q q).norm.pow 2
  have hQ_nn : ∀ t, 0 ≤ Q_fn t := fun _ => sq_nonneg _
  have hcm_1e5 : 10 ^ 5 ≤ c_bfh (m + 1) T := by
    have h1 : (1 : ℝ) ≤ (1 + |Real.log (1 / c)| + 16 * (B + C0 + 10)) ^ 2 :=
      one_le_pow₀ (by linarith only [hB, hC0, abs_nonneg (Real.log (1 / c))])
    nlinarith only [hcm, h1]
  let Ŷ : Fin (m + 1) → SteinhausSpace M → ℝ := fun i =>
    steinhausPrimeBlockSum M (S_block (i.1 + 1) T) (hSiM i) (v_x (T_j j T) δ) (w_x (T_j j T) δ)
  have hZ_mgf : Real.exp (-lam * u) *
      (∫ ω : SteinhausSpace M, Real.exp (lam * ∑ i : Fin (m + 1), Ŷ i ω) ∂(steinhausMeasure M)) ≤
      Real.exp (300 * (16 * (B + C0 + 10)) ^ 3) * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ))) := by
    have h1 := steinhaus_Z_all_mu0_le (u := u) hc hℓj hT_gt1 hL2_1000 hL2_31 hT1_ge2 hL3_sm hδ_lb hσ_sq_pos hSiM
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
    have hp := pow_le_pow_left₀ (abs_nonneg lam) hlam_le 3
    linarith only [hp]
  have hgrid_collapse : ∀ τ : ℝ,
      let I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
      let a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
      let Eb : Fin (m + 1) → ℤ → ℝ := fun i n =>
        ∫ ω : SteinhausSpace M, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
      let Ed : Fin (m + 1) → ℤ → ℝ := fun i n =>
        ∫ ω : SteinhausSpace M, blockDerivEnv (Δ i) (X i) (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
      let w_blk : Fin (m + 1) → ℝ := fun i =>
        ∑ p ∈ S_block (i.1 + 1) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖
      (∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          Eb 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)))) ∧
      ((16 / L_T T) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          (w_blk 0 * (Ed 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
            ∑ r : Fin m, w_blk r.succ * (Eb 0 n₀ * (Ed r.succ (n_tail r) * ∏ k ∈ Finset.univ.erase r, Eb k.succ (n_tail k)))) ≤
        C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)))) := fun τ => by
    have hcol := multiscale_sigma_grid_collapse (M := M) (m := m) (j := j) (τ := τ) (μ_s := 0)
      hc hB hC0 hℓj hT_gt1 hL2_20 hL3_6 hL2_31 hT1_e6 hL3_sm hδ_lb hδ_ub hβm_le1
      (by simpa [Nat.add_sub_cancel] using hm_le) hV0 hVB (fun hm => hu_mem (by omega))
      (fun hm0 => hu_1 (by omega)) hC1_L2 hcm hL2_z hSiM (fun _ => 0) (fun _ => 0)
      (fun _ _ => by simp) (fun i => by simp [abs_zero]; positivity)
      (fun i => by simp; positivity)
    simp only [zero_mul, Real.exp_zero, one_mul, add_zero] at hcol
    have hCB_nn : 0 ≤ C_B * σ⁻¹ := mul_nonneg hCB_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    refine ⟨hcol.1.trans ?_, hcol.2.trans ?_⟩
    · calc C_B * σ⁻¹ * Real.exp (-lam * u) * _
          = (C_B * σ⁻¹) * (Real.exp (-lam * u) * _) := by ring
        _ ≤ (C_B * σ⁻¹) * (Real.exp (300 * (16 * (B + C0 + 10)) ^ 3) * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)))) :=
            mul_le_mul_of_nonneg_left hZ_mgf hCB_nn
        _ = _ := by ring
    · calc C_B * σ⁻¹ * Real.exp (-lam * u) * _
          = (C_B * σ⁻¹) * (Real.exp (-lam * u) * _) := by ring
        _ ≤ (C_B * σ⁻¹) * (Real.exp (300 * (16 * (B + C0 + 10)) ^ 3) * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)))) :=
            mul_le_mul_of_nonneg_left hZ_mgf hCB_nn
        _ = _ := by ring
  have hQ_int : IntegrableOn (fun t => if t ∈ G_ell_j V T δ (m + 1) j u then Q_fn t else 0) (Set.Icc T (2 * T)) volume := by
    refine (hQ_cont.integrableOn_Icc).mono'
      ((hQ_cont.measurable.ite (measurableSet_G_ell_j V T δ (m + 1) j u) measurable_const).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    have hnn : 0 ≤ (if t ∈ G_ell_j V T δ (m + 1) j u then Q_fn t else 0) := by split_ifs <;> [exact hQ_nn t; exact le_rfl]
    rw [Real.norm_of_nonneg hnn]; split_ifs <;> [exact le_rfl; exact hQ_nn t]
  have hpt := fun τ n_tail n₀ => prop32_grid_point_bridge hc hB hC0 hℓj hT_gt1 hL3_200 hL2_1000
    hL3_6 hL2_31 hT1_ge2 hβm_le1 hδ_lb hC1_L2 hcm_1e5 hXQ1 hsuppQ hhomQ hXQM hB_ge1 hBM hS_subB hSiM
    hdisjQ hdisjS hmaxM τ n_tail n₀
  refine ⟨?_, fun hRH => ?_⟩
  · obtain ⟨τ, _, hphase⟩ := exists_good_phase_G_ell_j_cont (C1' := C1') hℓj hT_gt1.le (by linarith only [hL2_1000])
      hT1_ge2 (by dsimp only [C1']; linarith only [hB, hC0]) hcm_1e5
      (fun hm => hu_mem (by omega)) Q_fn hQ_nn hQ_cont hQ_int
    dsimp only at hphase
    set I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
    set a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
    let Eb : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    have hterm : ∀ n_tail ∈ Fintype.piFinset I_tail, ∀ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        E_cont T (fun t => Q_fn t *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) ≤
        2 * E_Q * (Eb 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) := fun n_tail _ n₀ _ => by
      obtain ⟨c_H, hdet_sq, hdiag_eq, _⟩ := hpt τ n_tail n₀
      rw [show (fun t => Q_fn t *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) =
          fun t => ‖ratPoly X₁ X₂ c_H t‖ ^ 2 from funext hdet_sq]
      unfold E_cont
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith only [hT_pos])]
      have hmv := (abs_le.mp (rational_mv_mvt hX₁_ge1 hN_ge1 hT_pos c_H)).2
      have hrat_le : 26 * ((X₁ : ℝ) * (X₂ : ℝ) / T) ≤ 1 := by
        have h1 : (X₁ : ℝ) * (X₂ : ℝ) / T ≤ ((L_T T) ^ 5)⁻¹ := by
          rw [div_le_iff₀ hT_pos, inv_mul_eq_div]; exact hlen.1
        have h2 : (26 : ℝ) ≤ (L_T T) ^ 5 := by
          have h31 : L_2 T ≤ (L_2 T) ^ 31 := le_self_pow₀ (by linarith only [hL2_1000]) (by decide)
          have hLT26 : (26 : ℝ) ≤ L_T T := by linarith only [hL2_1000, h31, hL2_31]
          exact hLT26.trans (le_self_pow₀ (by linarith only [hLT26]) (by decide))
        have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 26)
        have h4 : 26 * ((L_T T) ^ 5)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (pow_pos hLT_pos 5)]; exact h2
        linarith only [h3, h4]
      have hle2 : (1 / T) * ∫ t in T..(2 * T), ‖ratPoly X₁ X₂ c_H t‖ ^ 2 ≤ 2 * ratDiag X₁ X₂ c_H := by
        nlinarith only [hmv, hrat_le, ratDiag_nonneg X₁ X₂ c_H]
      rw [hdiag_eq] at hle2; linarith only [hle2]
    have hsum := Finset.sum_le_sum fun n_tail hnt => Finset.sum_le_sum fun n₀ hn₀ => hterm n_tail hnt n₀ hn₀
    simp_rw [← Finset.mul_sum] at hsum
    have hcol1 := (hgrid_collapse τ).1
    have hres := hphase.trans (mul_le_mul_of_nonneg_left (hsum.trans
      (mul_le_mul_of_nonneg_left hcol1 (mul_nonneg (by norm_num) hEQ_nn))) (by norm_num))
    have hnn : 0 ≤ E_Q * C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3) * σ⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hEQ_nn hCB_pos.le) (Real.exp_pos _).le)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))) (Real.exp_pos _).le
    have hfinal_le : 4 * (2 * E_Q * (C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ))))) ≤
        C_final * E_Q * σ⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ))) := by
      dsimp only [C_final]; nlinarith only [hnn]
    exact hres.trans hfinal_le
  · obtain ⟨τ, _, hphase⟩ := exists_good_phase_G_ell_j_disc (C1' := C1') hℓj hT_gt1.le (by linarith only [hL2_1000])
      hT1_ge2 (by dsimp only [C1']; linarith only [hB, hC0]) hcm_1e5
      (fun hm => hu_mem (by omega)) Q_fn hQ_nn
    dsimp only at hphase
    set I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
    set a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
    let Eb : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, (bfhBumpSq (Δ i) (X i)).eval (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    let Ed : Fin (m + 1) → ℤ → ℝ := fun i n =>
      ∫ ω : SteinhausSpace M, blockDerivEnv (Δ i) (X i) (Ŷ i ω - gridPoint (Δ i) τ n) ∂(steinhausMeasure M)
    let w_blk : Fin (m + 1) → ℝ := fun i =>
      ∑ p ∈ S_block (i.1 + 1) T, (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v_x (T_j j T) δ p‖
    have hN_ge := hN_lb T hTmin_le
    have hlogT_pos : 0 < Real.log T := hLT_pos
    have hN_pos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) :=
      lt_of_lt_of_le (mul_pos (div_pos hT_pos (mul_pos (by norm_num) Real.pi_pos)) hlogT_pos) hN_ge
    have hT_piN : T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ)) ≤ 8 / L_T T := by
      rw [div_le_div_iff₀ (mul_pos Real.pi_pos hN_pos) hLT_pos]
      have h1 := mul_le_mul_of_nonneg_left hN_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) Real.pi_pos.le)
      have heq : 8 * Real.pi * (T / (8 * Real.pi) * Real.log T) = T * L_T T := by
        unfold L_T; field_simp [Real.pi_ne_zero]
      linarith only [h1, heq]
    have hscal := prop32_shift_scalars_le hT_gt1 hL2_26 hL2_31 hX₁_ge1 hN_ge1 hlen.1
    have herr_le1 : C_LG * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) ≤ 1 := by
      have hX12_T : (X₁ : ℝ) * (X₂ : ℝ) ≤ T := hlen.1.trans (div_le_self hT_pos.le (one_le_pow₀ (by
        have : (1 : ℝ) ≤ (L_2 T) ^ 31 := one_le_pow₀ (by linarith only [hL2_1000]); linarith only [this, hL2_31])))
      have hX12_pos : (0 : ℝ) < (X₁ : ℝ) * (X₂ : ℝ) := mul_pos (Nat.cast_pos.mpr hX₁_ge1) (Nat.cast_pos.mpr hN_ge1)
      have hX12_ge1 : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast Nat.mul_pos hX₁_ge1 hN_ge1
      have hlog_le : Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T) ≤ Real.log (2 * T ^ 3) := by
        refine Real.log_le_log (by linarith only [mul_pos hX12_pos hT_pos]) ?_
        have hT2 : T ≤ T ^ 2 := le_self_pow₀ hT_gt1.le (by decide)
        have h1 : (X₁ : ℝ) * (X₂ : ℝ) ≤ T ^ 2 := hX12_T.trans hT2
        nlinarith only [h1, hT_pos, show 2 * (X₁ : ℝ) * (X₂ : ℝ) * T = 2 * ((X₁ : ℝ) * (X₂ : ℝ)) * T by ring,
          show 2 * T ^ 3 = 2 * T ^ 2 * T by ring]
      have hrpow_le : (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) ≤
          (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) :=
        Real.rpow_le_rpow (Real.log_nonneg (by nlinarith only [hX12_ge1, hT_gt1])) hlog_le (by norm_num)
      have hnum_le := mul_le_mul hlen.2 hrpow_le (Real.rpow_nonneg (Real.log_nonneg (by
          nlinarith only [hX12_ge1, hT_gt1])) _) (div_nonneg hT_pos.le (pow_nonneg hLT_pos.le 5))
      have hdiv_eq : (T / (L_T T) ^ 5) * (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (T * Real.log T) =
          (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (L_T T) ^ 6 := by
        unfold L_T; field_simp [hT_pos.ne', hLT_pos.ne']
      calc C_LG * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
              (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T))
          ≤ C_LG * (((T / (L_T T) ^ 5) * (Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2)) / (T * Real.log T)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le (mul_nonneg hT_pos.le hlogT_pos.le)) hCLG_pos.le
        _ = C_LG * ((Real.log (2 * T ^ 3)) ^ ((5 : ℝ) / 2) / (L_T T) ^ 6) := by rw [hdiv_eq]
        _ ≤ 1 := hMVT_bd
    have hterm : ∀ n_tail ∈ Fintype.piFinset I_tail, ∀ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        E_disc T (fun t => Q_fn t *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) ≤
        40002 * E_Q * (Eb 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
        E_Q * ((16 / L_T T) * (w_blk 0 * (Ed 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
          ∑ r : Fin m, w_blk r.succ * (Eb 0 n₀ * (Ed r.succ (n_tail r) *
            ∏ k ∈ Finset.univ.erase r, Eb k.succ (n_tail k))))) := fun n_tail _ n₀ _ => by
      obtain ⟨c_H, hdet_sq, hdiag_eq, hsh⟩ := hpt τ n_tail n₀
      change ratDiag X₁ X₂ c_H = E_Q * (Eb 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) at hdiag_eq
      change |ratShift X₁ X₂ c_H| ≤
        (1280 * Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ)) +
          2 * Real.sqrt ((⌊(L_T T) ^ ((3 : ℝ) / 2)⌋₊ : ℕ) : ℝ) *
            Real.log (max 2 ((⌊(L_T T) ^ ((3 : ℝ) / 2)⌋₊ : ℕ) : ℝ))) * ratDiag X₁ X₂ c_H +
        E_Q * (w_blk 0 * (Ed 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
          ∑ r : Fin m, w_blk r.succ * (Eb 0 n₀ * (Ed r.succ (n_tail r) *
            ∏ k ∈ Finset.univ.erase r, Eb k.succ (n_tail k)))) at hsh
      rw [show (fun t => Q_fn t *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) =
          fun t => ‖ratPoly X₁ X₂ c_H t‖ ^ 2 from funext hdet_sq]
      change ratZeroAvg X₁ X₂ T c_H ≤ _
      have hlg := (abs_le.mp (hLG_E0 hRH X₁ X₂ T c_H hX₁_ge1 hN_ge1 hTmin_le)).2
      have hdiag_nn : 0 ≤ ratDiag X₁ X₂ c_H := ratDiag_nonneg X₁ X₂ c_H
      have hsh_abs : -(T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X₁ X₂ c_H ≤
          (8 / L_T T) * |ratShift X₁ X₂ c_H| := by
        have h1 : -(T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X₁ X₂ c_H ≤
            (T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * |ratShift X₁ X₂ c_H| := by
          have := neg_le_abs (ratShift X₁ X₂ c_H)
          nlinarith only [this, div_nonneg hT_pos.le (mul_nonneg Real.pi_pos.le hN_pos.le)]
        exact h1.trans (mul_le_mul_of_nonneg_right hT_piN (abs_nonneg _))
      have hsh_bd := mul_le_mul_of_nonneg_left hsh (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hLT_pos.le)
      rw [mul_add, ← mul_assoc] at hsh_bd
      have hpart1 : (8 / L_T T) * (1280 * Real.log (2 * ((max X₁ X₂ : ℕ) : ℝ)) +
          2 * Real.sqrt ((⌊(L_T T) ^ ((3 : ℝ) / 2)⌋₊ : ℕ) : ℝ) *
            Real.log (max 2 ((⌊(L_T T) ^ ((3 : ℝ) / 2)⌋₊ : ℕ) : ℝ))) * ratDiag X₁ X₂ c_H ≤
          40000 * ratDiag X₁ X₂ c_H := mul_le_mul_of_nonneg_right hscal hdiag_nn
      set D_term : ℝ := w_blk 0 * (Ed 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
        ∑ r : Fin m, w_blk r.succ * (Eb 0 n₀ * (Ed r.succ (n_tail r) *
          ∏ k ∈ Finset.univ.erase r, Eb k.succ (n_tail k)))
      have hD_nn : 0 ≤ D_term := by
        refine add_nonneg (mul_nonneg ?_ (mul_nonneg (MeasureTheory.integral_nonneg fun _ => blockDerivEnv_nonneg _ _ _)
            (Finset.prod_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _)))
          (Finset.sum_nonneg fun r _ => mul_nonneg ?_ (mul_nonneg (MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _)
            (mul_nonneg (MeasureTheory.integral_nonneg fun _ => blockDerivEnv_nonneg _ _ _)
              (Finset.prod_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => bfhBumpSq_nonneg _ _ _))))
        · exact Finset.sum_nonneg fun p hp => mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (primeSet_prime _ p (S_block_subset_primeSet le_rfl T hp)).one_le)) (Real.sqrt_nonneg _)) (norm_nonneg _)
        · exact Finset.sum_nonneg fun p hp => mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (primeSet_prime _ p (S_block_subset_primeSet (by omega) T hp)).one_le)) (Real.sqrt_nonneg _)) (norm_nonneg _)
      have hpart2 : (8 / L_T T) * (E_Q * D_term) ≤ E_Q * ((16 / L_T T) * D_term) := by
        have h1 : (8 / L_T T) * (E_Q * D_term) ≤ (16 / L_T T) * (E_Q * D_term) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 16) hLT_pos.le)
            (mul_nonneg hEQ_nn hD_nn)
        linarith only [h1, show (16 / L_T T) * (E_Q * D_term) = E_Q * ((16 / L_T T) * D_term) by ring]
      have herr_diag : C_LG * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) * ratDiag X₁ X₂ c_H ≤
          ratDiag X₁ X₂ c_H := by nlinarith only [herr_le1, hdiag_nn]
      rw [hdiag_eq] at herr_diag hpart1 hlg hsh_bd
      linarith only [hlg, hsh_abs, hsh_bd, hpart1, hpart2, herr_diag]
    have hsum := Finset.sum_le_sum fun n_tail hnt => Finset.sum_le_sum fun n₀ hn₀ => hterm n_tail hnt n₀ hn₀
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hcol := hgrid_collapse τ
    have hcomb : 40002 * E_Q * (∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          Eb 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
        E_Q * ((16 / L_T T) * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          (w_blk 0 * (Ed 0 n₀ * ∏ k : Fin m, Eb k.succ (n_tail k)) +
            ∑ r : Fin m, w_blk r.succ * (Eb 0 n₀ * (Ed r.succ (n_tail r) *
              ∏ k ∈ Finset.univ.erase r, Eb k.succ (n_tail k))))) ≤
        40003 * E_Q * (C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ)))) := by
      have h1 := mul_le_mul_of_nonneg_left hcol.1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40002) hEQ_nn)
      have h2 := mul_le_mul_of_nonneg_left hcol.2 hEQ_nn
      linarith only [h1, h2]
    have hres := hphase.trans (mul_le_mul_of_nonneg_left (hsum.trans hcomb) (by norm_num))
    have hnn : 0 ≤ E_Q * C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3) * σ⁻¹ *
        Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hEQ_nn hCB_pos.le) (Real.exp_pos _).le)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))) (Real.exp_pos _).le
    have hfinal_le : 4 * (40003 * E_Q * (C_B * Real.exp (300 * (16 * (B + C0 + 10)) ^ 3) * σ⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ))))) ≤
        C_final * E_Q * σ⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j (m + 1) j T δ))) := by
      dsimp only [C_final]; nlinarith only [hnn]
    exact hres.trans hfinal_le

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `prop32_G_ell_j_both` at `c = 1, B = 60, C0 = 100`. -/
example :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ := by
  obtain ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, _⟩ :=
    prop32_G_ell_j_both (c := 1) (B := 60) (C0 := 100) one_pos (by norm_num) (by norm_num)
  exact ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀⟩

end MicroWindow.SeamAB
