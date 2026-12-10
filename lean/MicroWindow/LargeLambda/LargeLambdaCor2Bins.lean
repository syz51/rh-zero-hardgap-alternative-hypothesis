/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.LargeLambdaCor2Env
import Mathlib.Tactic

/-!
# companion Large-Λ — Single-Bin Localization Bounds for Pillar A2 (`LargeLambdaCor2Bins`)

100% pure-Mathlib (`Bucket B = 0`) single-bin Gaussian bounds for `primeBlockSum S₀ (cor2V T δ) (cor2W T δ)`
via `multiblock_grid_loc_cont` and `multiblock_grid_loc_disc_RH` at `ℓ = 1`, `Q ≡ 1`:
- `cor2_single_bin_cont`: unconditional continuous bound on `{t | Y(t) ∈ [u₀, u₀ + 1]}`.
- `cor2_single_bin_disc_RH`: RH discrete zero bound on `{t | Y(t) ∈ [u₀, u₀ + 1]}`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT
open MicroWindow.Localization
open MicroWindow.SeamC
open HardGapBarrier1.HadamardBFH

namespace MicroWindow.LargeLambda

noncomputable section

/-- **Single-Bin Continuous Bound (`cor2_single_bin_cont`):**
For `0 ≤ u₀ ≤ 10 L_δ + 1`, `P_cont T {t | Y(t) ∈ [u₀, u₀ + 1]} ≤ 108 * (e^{4e8} L_δ^{-1/2} exp(-u₀² / L_δ) + exp(-2 L_2 T))`. -/
theorem cor2_single_bin_cont {T δ u₀ : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2)
    (hLδ_big : (10 ^ 6 : ℝ) ≤ L_delta δ)
    (hu₀_nn : 0 ≤ u₀) (hu₀_hi : u₀ ≤ 10 * L_delta δ + 1) :
    P_cont T {t | primeBlockSum (primeIoc (10 ^ 8 : ℝ) (x_big T)) (cor2V T δ) (cor2W T δ) t ∈
        Set.Icc u₀ (u₀ + 1)} ≤
      108 * (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) +
        Real.exp (-2 * L_2 T)) := by
  obtain ⟨hT_pos, _, hL2_pos, _, hL2_huge, _, _, _, _, _, hx2, _⟩ := large_lambda_tower_L3 hT
  have ht_self : T ∈ Set.Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  obtain ⟨_, _, _, _, _, hLδ_le, _⟩ := large_lambda_Z_and_err_le hT hδ_lb hδ_ub ht_self
  obtain ⟨_, hBmax, hvar_lo, hvar_hi, _, _⟩ := cor2_coeff_bounds hT hδ_lb hδ_ub hLδ_big
  obtain ⟨_, _, hN2_le, _, _, _⟩ := cor2_length_and_shift_bounds hT hδ_lb hδ_ub
  obtain ⟨henv_act, _⟩ := cor2_env_bound hT hδ_lb hδ_ub hLδ_big hu₀_nn hu₀_hi
  let B₀ := ⌊x_big T⌋₊
  have hB0 : 1 ≤ B₀ := Nat.le_floor (by push_cast; linarith only [hx2])
  let Δ : Fin 1 → ℝ := fun _ => cor2Delta T
  let X : Fin 1 → ℝ := fun _ => cor2X T
  let a : Fin 1 → ℝ := fun _ => cor2A T
  let U_max : Fin 1 → ℝ := fun _ => cor2Umax T
  let S : Fin 1 → Finset ℕ := fun _ => cor2S0 T
  let B : Fin 1 → ℕ := fun _ => B₀
  let N_prod := ∏ i : Fin 1, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree
  let M := max B₀ N_prod
  have hLδ_pos : 0 < L_delta δ := by linarith
  have hΔ_ge10 : ∀ i : Fin 1, 10 ≤ Δ i := fun _ => by
    dsimp only [Δ]; unfold cor2Delta; have : (5 : ℝ) ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt (by norm_num) hL2_pos.le]; linarith only [hL2_huge]
    linarith
  have hX_ge1 : ∀ i : Fin 1, 1 ≤ X i := fun _ => by
    dsimp only [X]; unfold cor2X; have h1 := hΔ_ge10 0; have : (1 : ℝ) ≤ (cor2Delta T) ^ 8 := one_le_pow₀ (by linarith); nlinarith only [this, hL2_huge]
  have hsumΔ : ∑ i : Fin 1, 6 * (Δ i) ^ (-3 : ℤ) ≤ 1 / 2 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h1 := hΔ_ge10 0
    rw [zpow_neg]; norm_cast
    have h3 : (1000 : ℝ) ≤ (Δ 0) ^ 3 := by have := pow_le_pow_left₀ (by norm_num) h1 3; norm_num at this; linarith
    have hinv : ((Δ 0) ^ 3)⁻¹ ≤ (1 / 1000 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) h3
    linarith
  let E : Set ℝ := {t | primeBlockSum (S 0) (cor2V T δ) (cor2W T δ) t ∈ Set.Icc u₀ (u₀ + 1)}
  have hY_cont : Continuous (primeBlockSum (S 0) (cor2V T δ) (cor2W T δ)) := by
    unfold primeBlockSum
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) →
        Continuous (fun t : ℝ => ∑ p ∈ s, (cor2V T δ p * ((p : ℂ) ^ (-(t : ℂ) * Complex.I)) +
          cor2W T δ p * (((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)))) := fun s hs => by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons p u _ ih =>
        simp_rw [Finset.sum_cons]
        have hp1 := hs p (Finset.mem_cons_self p u)
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
        have hp20 : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (by omega : p ≠ 0)
        exact ((continuous_const.mul (Continuous.const_cpow (Complex.continuous_ofReal.neg.mul continuous_const) (Or.inl hp0))).add
          (continuous_const.mul (Continuous.const_cpow (Complex.continuous_ofReal.neg.mul continuous_const) (Or.inl hp20)))).add
          (ih fun q hq => hs q (Finset.mem_cons_of_mem hq))
    exact Complex.continuous_re.comp (hgen (S 0) fun p hp => (primeIoc_prime _ _ p hp).one_le)
  have hE_meas : MeasurableSet E := measurableSet_Icc.preimage hY_cont.measurable
  have hS_sub : ∀ i : Fin 1, S i ⊆ primesUpTo (B i) := fun _ p hp =>
    mem_primesUpTo.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2, primeIoc_prime _ _ p hp⟩
  let σ₀ := (1 / 4 : ℝ) * Real.sqrt (L_delta δ)
  let σ := Real.sqrt ((1 / 2 : ℝ) * L_delta δ + 3000)
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hσ_sq : σ ^ 2 = (1 / 2 : ℝ) * L_delta δ + 3000 := Real.sq_sqrt (by positivity)
  have hlam : |u₀ / σ ^ 2| * (1 / 500 : ℝ) ≤ 1 := by
    have h1 : |u₀ / σ ^ 2| ≤ 21 := by
      rw [hσ_sq, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; linarith only [hu₀_hi, hLδ_big]
    linarith only [h1]
  have hcov : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ E,
      (∀ i : Fin 1, gridCovered (Δ i) τ (primeBlockSum (S i) (cor2V T δ) (cor2W T δ) t)) →
      ∃ n ∈ Fintype.piFinset (fun _ : Fin 1 => blkGridBox (Δ 0) (12 * L_2 T)),
        (∑ i : Fin 1, gridPoint (Δ i) τ (n i) ∈ Set.Icc (u₀ - 2) (u₀ + 2)) ∧
        ∀ i : Fin 1, primeBlockSum (S i) (cor2V T δ) (cor2W T δ) t - gridPoint (Δ i) τ (n i) ∈ Set.Icc 0 (Δ i)⁻¹ := by
    intro τ hτ t ht hc
    have hy_abs : |primeBlockSum (S 0) (cor2V T δ) (cor2W T δ) t| ≤ 12 * L_2 T := by
      rw [abs_le]; constructor <;> linarith only [ht.1, ht.2, hu₀_nn, hu₀_hi, hLδ_le, hL2_huge]
    obtain ⟨n₀, hn₀_box, hn₀_in⟩ := blkGridBox_mem_of_gridCovered (hΔ_ge10 0) hτ hy_abs (hc 0)
    refine ⟨fun _ => n₀, Fintype.mem_piFinset.mpr fun _ => hn₀_box, ?_, fun i => by fin_cases i; exact hn₀_in⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hinv1 : (Δ 0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hΔ_ge10 0])
    exact ⟨by linarith [ht.1, hn₀_in.2, hinv1], by linarith [ht.2, hn₀_in.1]⟩
  have hloc := multiblock_grid_loc_cont (ℓ := 1) (M := M) (X_Q := 1) le_rfl le_rfl qOne ∅ qOne_supp
    B (fun _ => hB0) (fun _ => le_max_left _ _) S hS_sub (fun _ => Finset.disjoint_empty_left _)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => cor2V T δ) (fun _ => cor2W T δ) Δ X a U_max hΔ_ge10 hX_ge1 (fun _ => by dsimp only [a]; unfold cor2A; positivity) hsumΔ
    (B_max := 1 / 500) (σ₀ := σ₀) (σ := σ) (by norm_num) hσ₀_pos hσ_pos
    (fun _ => hBmax) hvar_lo (by simpa [hσ_sq] using hvar_hi) hlam
    (fun _ => blkGridBox (Δ 0) (12 * L_2 T))
    (fun τ hτ i n hn => by
      have := blkGridBox_gridPoint_abs_le (hΔ_ge10 0) hτ (by positivity : 0 ≤ 12 * L_2 T) hn
      dsimp only [Δ, U_max] at this ⊢; unfold cor2Umax; linarith only [this])
    E hE_meas hcov (by simp only [one_mul, max_self]; exact le_max_right _ _) hT_pos
  simp_rw [qOne_eval_norm_sq] at hloc
  have hE_eq : E_cont T (fun t => if t ∈ E then (1 : ℝ) else 0) = P_cont T E := by
    convert E_cont_ind_eq_P_cont hT_pos hE_meas
  rw [hE_eq, qOne_steinhaus_second_moment M, mul_one] at hloc
  have hfac : 4 * (1 + 26 * (((1 * N_prod : ℕ) : ℝ) * (N_prod : ℝ) / T)) ≤ 108 := by
    have hN_eq : N_prod = (B₀ ^ 2) ^ (bfhBumpPoly (Δ 0) (X 0)).natDegree := by
      dsimp only [N_prod, B]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
    rw [one_mul, hN_eq]; linarith only [hN2_le]
  have henv_nn : 0 ≤ multiblockEnv (le_rfl : 1 ≤ 1) S (fun _ => cor2V T δ) (fun _ => cor2W T δ) Δ U_max
      (fun i => 1 + 5 * Real.exp (-(Δ i) ^ 2 / 2))
      (fun i => blkBumpEps (S i) (cor2V T δ) (cor2W T δ) (Δ i) (X i) (a i) (U_max i))
      (fun _ => blkGridBox (Δ 0) (12 * L_2 T)) (1 / 500) σ₀ σ u₀ :=
    multiblockEnv_nonneg le_rfl _ _ _ _ _ _ _ (fun _ => by positivity)
      (fun i => blkBumpEps_nonneg _ _ _ (by linarith [hΔ_ge10 i]) _ _ _) _ hσ₀_pos _ _
  exact hloc.trans ((mul_le_mul_of_nonneg_right hfac henv_nn).trans (mul_le_mul_of_nonneg_left henv_act (by norm_num)))

/-- **Single-Bin Discrete RH Bound (`cor2_single_bin_disc_RH`):**
Under `RiemannHypothesis`, `∃ C_bin T_bin > 0` such that for `T ≥ T_bin`, `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`,
`10^6 ≤ L_δ`, `0 ≤ u₀ ≤ 10 L_δ + 1`:
`P_disc T {t | Y(t) ∈ [u₀, u₀ + 1]} ≤ C_bin * (e^{4e8} L_δ^{-1/2} exp(-u₀² / L_δ) + exp(-2 L_2 T))`. -/
theorem cor2_single_bin_disc_RH :
    ∃ C_bin T_bin : ℝ, 0 < C_bin ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_bin ∧
      (RiemannHypothesis → ∀ {T δ u₀ : ℝ}, T_bin ≤ T →
        (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 → (10 ^ 6 : ℝ) ≤ L_delta δ →
        0 ≤ u₀ → u₀ ≤ 10 * L_delta δ + 1 →
        P_disc T {t | primeBlockSum (primeIoc (10 ^ 8 : ℝ) (x_big T)) (cor2V T δ) (cor2W T δ) t ∈
            Set.Icc u₀ (u₀ + 1)} ≤
          C_bin * (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) +
            Real.exp (-2 * L_2 T))) := by
  obtain ⟨C_LG, T_min, hCLG, _, _, hdisc⟩ := multiblock_grid_loc_disc_RH
  refine ⟨4 * (1 + C_LG + 20000) + 4, max (Real.exp (Real.exp (Real.exp 200))) T_min, by positivity, le_max_left _ _,
    fun hRH {T δ u₀} hT hδ_lb hδ_ub hLδ_big hu₀_nn hu₀_hi => ?_⟩
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := (le_max_left _ _).trans hT
  have hTmin : T_min ≤ T := (le_max_right _ _).trans hT
  obtain ⟨_, hLT_pos, hL2_pos, _, hL2_huge, _, _, _, _, _, hx2, _⟩ := large_lambda_tower_L3 hT200
  have ht_self : T ∈ Set.Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  obtain ⟨_, _, _, _, _, hLδ_le, _⟩ := large_lambda_Z_and_err_le hT200 hδ_lb hδ_ub ht_self
  obtain ⟨hv_le, hBmax, hvar_lo, hvar_hi, _, _⟩ := cor2_coeff_bounds hT200 hδ_lb hδ_ub hLδ_big
  obtain ⟨_, _, _, hLG_err, hP0_sum, hderiv_le⟩ := cor2_length_and_shift_bounds hT200 hδ_lb hδ_ub
  obtain ⟨henv_act, henv_der⟩ := cor2_env_bound hT200 hδ_lb hδ_ub hLδ_big hu₀_nn hu₀_hi
  let B₀ := ⌊x_big T⌋₊
  have hB0 : 1 ≤ B₀ := Nat.le_floor (by push_cast; linarith only [hx2])
  let Δ : Fin 1 → ℝ := fun _ => cor2Delta T
  let X : Fin 1 → ℝ := fun _ => cor2X T
  let a : Fin 1 → ℝ := fun _ => cor2A T
  let U_max : Fin 1 → ℝ := fun _ => cor2Umax T
  let S : Fin 1 → Finset ℕ := fun _ => cor2S0 T
  let B : Fin 1 → ℕ := fun _ => B₀
  let N_prod := ∏ i : Fin 1, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree
  let M := max B₀ N_prod
  let P₀ := cor2P0 T
  have hLδ_pos : 0 < L_delta δ := by linarith
  have hΔ_ge10 : ∀ i : Fin 1, 10 ≤ Δ i := fun _ => by
    dsimp only [Δ]; unfold cor2Delta; have : (5 : ℝ) ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt (by norm_num) hL2_pos.le]; linarith only [hL2_huge]
    linarith
  have hX_ge1 : ∀ i : Fin 1, 1 ≤ X i := fun _ => by
    dsimp only [X]; unfold cor2X; have h1 := hΔ_ge10 0; have : (1 : ℝ) ≤ (cor2Delta T) ^ 8 := one_le_pow₀ (by linarith); nlinarith only [this, hL2_huge]
  have hsumΔ : ∑ i : Fin 1, 6 * (Δ i) ^ (-3 : ℤ) ≤ 1 / 2 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have h1 := hΔ_ge10 0; rw [zpow_neg]; norm_cast
    have h3 : (1000 : ℝ) ≤ (Δ 0) ^ 3 := by have := pow_le_pow_left₀ (by norm_num) h1 3; norm_num at this; linarith
    have hinv : ((Δ 0) ^ 3)⁻¹ ≤ (1 / 1000 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) h3
    linarith
  have hstep : ∀ i : Fin 1, ∀ p ∈ S i, P₀ < p → 2 * ‖cor2V T δ p‖ ≤ (1 / 2 : ℝ) * (Δ i) ^ (-4 : ℤ) := by
    intro _ p hp hP0
    have h1 := hv_le p hp
    have hp_gt : 2304 * (Δ 0) ^ 8 < (p : ℝ) := by
      have hfl := Nat.lt_floor_add_one (2304 * (Δ 0) ^ 8)
      have hP0R : (P₀ : ℝ) < (p : ℝ) := by exact_mod_cast hP0
      have hP0_eq : (P₀ : ℝ) = (⌊2304 * (Δ 0) ^ 8⌋₊ : ℝ) + 1 := by dsimp only [P₀, Δ]; unfold cor2P0; push_cast; rfl
      linarith only [hfl, hP0R, hP0_eq]
    have hsq : 48 * (Δ 0) ^ 4 ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg p)]
      have : (48 * (Δ 0) ^ 4) ^ 2 = 2304 * (Δ 0) ^ 8 := by ring
      linarith only [this, hp_gt]
    have hΔ0_pos : 0 < Δ 0 := by linarith only [hΔ_ge10 0]
    have hinv : 24 / Real.sqrt (p : ℝ) ≤ (1 / 2 : ℝ) * (Δ 0) ^ (-4 : ℤ) := by
      rw [zpow_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith [hsq, show (0 : ℝ) < 48 * (Δ 0) ^ 4 by positivity])
        (by norm_cast; positivity)]
      norm_cast; linarith only [hsq]
    have h2 : 2 * ‖cor2V T δ p‖ ≤ 24 / Real.sqrt (p : ℝ) := by
      have h24 : 2 * (12 / Real.sqrt (p : ℝ)) = 24 / Real.sqrt (p : ℝ) := by ring
      linarith only [h1, h24]
    exact h2.trans hinv
  let E : Set ℝ := {t | primeBlockSum (S 0) (cor2V T δ) (cor2W T δ) t ∈ Set.Icc u₀ (u₀ + 1)}
  let σ₀ := (1 / 4 : ℝ) * Real.sqrt (L_delta δ)
  let σ := Real.sqrt ((1 / 2 : ℝ) * L_delta δ + 3000)
  have hσ₀_pos : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hσ_sq : σ ^ 2 = (1 / 2 : ℝ) * L_delta δ + 3000 := Real.sq_sqrt (by positivity)
  have hlam : |u₀ / σ ^ 2| * (1 / 500 : ℝ) ≤ 1 := by
    have h1 : |u₀ / σ ^ 2| ≤ 21 := by
      rw [hσ_sq, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; linarith only [hu₀_hi, hLδ_big]
    linarith only [h1]
  have hcov : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ E,
      (∀ i : Fin 1, gridCovered (Δ i) τ (primeBlockSum (S i) (cor2V T δ) (cor2W T δ) t)) →
      ∃ n ∈ Fintype.piFinset (fun _ : Fin 1 => blkGridBox (Δ 0) (12 * L_2 T)),
        (∑ i : Fin 1, gridPoint (Δ i) τ (n i) ∈ Set.Icc (u₀ - 2) (u₀ + 2)) ∧
        ∀ i : Fin 1, primeBlockSum (S i) (cor2V T δ) (cor2W T δ) t - gridPoint (Δ i) τ (n i) ∈ Set.Icc 0 (Δ i)⁻¹ := by
    intro τ hτ t ht hc
    have hy_abs : |primeBlockSum (S 0) (cor2V T δ) (cor2W T δ) t| ≤ 12 * L_2 T := by
      rw [abs_le]; constructor <;> linarith only [ht.1, ht.2, hu₀_nn, hu₀_hi, hLδ_le, hL2_huge]
    obtain ⟨n₀, hn₀_box, hn₀_in⟩ := blkGridBox_mem_of_gridCovered (hΔ_ge10 0) hτ hy_abs (hc 0)
    refine ⟨fun _ => n₀, Fintype.mem_piFinset.mpr fun _ => hn₀_box, ?_, fun i => by fin_cases i; exact hn₀_in⟩
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hinv1 : (Δ 0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hΔ_ge10 0])
    exact ⟨by linarith [ht.1, hn₀_in.2, hinv1], by linarith [ht.2, hn₀_in.1]⟩
  have hloc := hdisc hRH (ℓ := 1) (M := M) (X_Q := 1) (q₀ := 0) (P₀ := P₀) le_rfl le_rfl qOne ∅ qOne_supp qOne_homog
    B (fun _ => hB0) (fun _ => le_max_left _ _) S (fun _ p hp => mem_primesUpTo.mpr
      ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2, primeIoc_prime _ _ p hp⟩)
    (fun _ => Finset.disjoint_empty_left _) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => cor2V T δ) (fun _ => cor2W T δ) Δ X a U_max hΔ_ge10 hX_ge1 (fun _ => by dsimp only [a]; unfold cor2A; positivity) hsumΔ
    (B_max := 1 / 500) (σ₀ := σ₀) (σ := σ) (by norm_num) hσ₀_pos hσ_pos
    (fun _ => hBmax) hvar_lo (by simpa [hσ_sq] using hvar_hi) hlam hstep
    (fun _ => blkGridBox (Δ 0) (12 * L_2 T))
    (fun τ hτ i n hn => by
      have := blkGridBox_gridPoint_abs_le (hΔ_ge10 0) hτ (by positivity : 0 ≤ 12 * L_2 T) hn
      dsimp only [Δ, U_max] at this ⊢; unfold cor2Umax; linarith only [this])
    E hcov (by simp only [one_mul, max_self]; exact le_max_right _ _) hTmin
  simp_rw [qOne_eval_norm_sq] at hloc
  have hE_eq : E_disc T (fun t => if t ∈ E then (1 : ℝ) else 0) = P_disc T E := by
    convert E_disc_ind_eq_P_disc T E
  rw [hE_eq, qOne_steinhaus_second_moment M, mul_one, mul_one] at hloc
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.prod_singleton,
    one_mul, max_self] at hloc
  have hlogT_pos : 0 < Real.log T := hLT_pos
  have hα_le : 4 * (1 + C_LG * ((↑((B₀ ^ 2) ^ (bfhBumpPoly (Δ 0) (X 0)).natDegree) : ℝ) *
        (↑((B₀ ^ 2) ^ (bfhBumpPoly (Δ 0) (X 0)).natDegree) : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * (↑((B₀ ^ 2) ^ (bfhBumpPoly (Δ 0) (X 0)).natDegree) : ℝ) *
          (↑((B₀ ^ 2) ^ (bfhBumpPoly (Δ 0) (X 0)).natDegree) : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) +
      (8 / Real.log T) * (1280 * Real.log (2 * (↑((B₀ ^ 2) ^ (bfhBumpPoly (Δ 0) (X 0)).natDegree) : ℝ)) +
        ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ))) ≤ 4 * (1 + C_LG + 20000) := by
    nlinarith only [hCLG, hLG_err, hP0_sum]
  have henv_nn : 0 ≤ multiblockEnv (le_rfl : 1 ≤ 1) S (fun _ => cor2V T δ) (fun _ => cor2W T δ) Δ U_max
      (fun i => 1 + 5 * Real.exp (-(Δ i) ^ 2 / 2))
      (fun i => blkBumpEps (S i) (cor2V T δ) (cor2W T δ) (Δ i) (X i) (a i) (U_max i))
      (fun _ => blkGridBox (Δ 0) (12 * L_2 T)) (1 / 500) σ₀ σ u₀ :=
    multiblockEnv_nonneg le_rfl _ _ _ _ _ _ _ (fun _ => by positivity)
      (fun i => blkBumpEps_nonneg _ _ _ (by linarith [hΔ_ge10 i]) _ _ _) _ hσ₀_pos _ _
  have hpart1 : 4 * (1 + C_LG * _ + _) * _ ≤ 4 * (1 + C_LG + 20000) *
      (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) + Real.exp (-2 * L_2 T)) :=
    (mul_le_mul_of_nonneg_right hα_le henv_nn).trans (mul_le_mul_of_nonneg_left henv_act (by positivity))
  have hder_sum_nn : 0 ≤ ∑ p ∈ (S 0).filter (fun p => P₀ < p),
      (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖cor2V T δ p‖ :=
    Finset.sum_nonneg fun p hp => mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (primeIoc_prime _ _ p (Finset.mem_filter.mp hp).1).one_le)) (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hΔ12_ge1 : (1 : ℝ) ≤ 800 * (Δ 0) ^ 12 := by
    have := one_le_pow₀ (n := 12) (by linarith [hΔ_ge10 0] : (1 : ℝ) ≤ Δ 0); linarith only [this]
  have hpart2 : 4 * (8 / Real.log T) *
      ((∑ p ∈ (S 0).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖cor2V T δ p‖) *
        multiblockEnv (le_rfl : 1 ≤ 1) S (fun _ => cor2V T δ) (fun _ => cor2W T δ) Δ U_max
          (Function.update (fun i => 1 + 5 * Real.exp (-(Δ i) ^ 2 / 2)) 0 (800 * (Δ 0) ^ 12))
          (Function.update (fun i => blkBumpEps (S i) (cor2V T δ) (cor2W T δ) (Δ i) (X i) (a i) (U_max i)) 0
            (blkDerivEps (S 0) (cor2V T δ) (cor2W T δ) (Δ 0) (X 0) (a 0) (U_max 0)))
          (fun _ => blkGridBox (Δ 0) (12 * L_2 T)) (1 / 500) σ₀ σ u₀) ≤
      4 * (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) + Real.exp (-2 * L_2 T)) := by
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henv_der hder_sum_nn)
      (by positivity : 0 ≤ 4 * (8 / Real.log T))
    refine hmul.trans ?_
    have hrew : 4 * (8 / Real.log T) *
        ((∑ p ∈ (S 0).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖cor2V T δ p‖) *
          (800 * (Δ 0) ^ 12 * (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ)) +
            Real.exp (-2 * L_2 T))) ≤
        4 * ((8 / Real.log T) * (∑ p ∈ (S 0).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖cor2V T δ p‖) *
            (800 * (Δ 0) ^ 12)) *
          (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) + Real.exp (-2 * L_2 T)) := by
      have h_le : Real.exp (-2 * L_2 T) ≤ 800 * (Δ 0) ^ 12 * Real.exp (-2 * L_2 T) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hΔ12_ge1
      have hA : 0 ≤ 4 * (8 / Real.log T) * (∑ p ∈ (S 0).filter (fun p => P₀ < p),
          (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖cor2V T δ p‖) := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left (add_le_add
        (le_refl (800 * (Δ 0) ^ 12 * (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ))))
        h_le) hA
      linarith only [hmul2]
    refine hrew.trans ?_
    have hnn : 0 ≤ Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) +
        Real.exp (-2 * L_2 T) := by positivity
    nlinarith only [hderiv_le, hnn]
  have hcomb : P_disc T E ≤ (4 * (1 + C_LG + 20000) + 4) *
      (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) + Real.exp (-2 * L_2 T)) := by
    calc P_disc T E ≤ _ := hloc
      _ ≤ 4 * (1 + C_LG + 20000) * (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) + Real.exp (-2 * L_2 T)) +
          4 * (Real.exp (4 * 10 ^ 8) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ) + Real.exp (-2 * L_2 T)) :=
            add_le_add hpart1 hpart2
      _ = _ := by ring
  exact hcomb

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `cor2_single_bin_disc_RH` yields explicit positive `C_bin, T_bin`. -/
example : ∃ C_bin T_bin : ℝ, 0 < C_bin ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_bin := by
  obtain ⟨C_bin, T_bin, hC, hT, _⟩ := cor2_single_bin_disc_RH
  exact ⟨C_bin, T_bin, hC, hT⟩

end MicroWindow.LargeLambda
