/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHProp51Env
import Mathlib.Tactic

/-!
# companion Pillar B — Single-Bin Multi-Block BFH Prop. 5.1 Helpers (`BFHProp51Bin`)
100% pure-Mathlib (`Bucket B = 0`) single-bin continuous and discrete RH localization bounds:
`steinhausDirichletPoly_second_moment_eq`, `bfh_prop51_single_bin_cont`, `bfh_prop51_single_bin_disc_RH`.
-/
set_option autoImplicit false
open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT MicroWindow.Localization
open MicroWindow.SeamC HardGapBarrier1.HadamardBFH
namespace MicroWindow.LargeLambda
noncomputable section

/-! ## 1. Exact Steinhaus Second Moment & Grid Helpers -/

/-- Exact Steinhaus `L²` isometry: `E_r[‖Q̂‖²] = ∑_{1 ≤ n ≤ X_Q} ‖q(n)‖²` for `1 ≤ X_Q ≤ M`. -/
lemma steinhausDirichletPoly_second_moment_eq {M X_Q : ℕ} (hXQ : 1 ≤ X_Q) (hXQM : X_Q ≤ M)
    (q : ℕ → ℂ) :
    ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M) =
      ∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2 := by
  unfold steinhausDirichletPoly
  rw [steinhaus_second_moment (show max X_Q 1 ≤ M by omega) (dirichletToRatCoeff q)]
  unfold ratDiag
  refine (Finset.sum_nbij (fun n : ℕ => (n, 1)) ?_ ?_ ?_ ?_).symm
  · intro n hn
    exact mem_ratSet.mpr ⟨Finset.mem_Icc.mp hn, ⟨le_rfl, le_rfl⟩, Nat.coprime_one_right n⟩
  · intro a _ b _ hab; exact (Prod.mk.inj hab).1
  · intro r hr
    have hr' := mem_ratSet.mp (Finset.mem_coe.mp hr)
    exact ⟨r.1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr hr'.1),
      Prod.ext rfl (le_antisymm hr'.2.1.2 hr'.2.1.1).symm⟩
  · intro n _; simp [dirichletToRatCoeff]

private lemma bfh_sum_inv_delta_le_one {θ T : ℝ} (hθ : 0 < θ) (hθ_sm : θ ≤ Real.exp (-90 * 10000))
    (hθ_gt : beta0 T ≤ θ) (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓK : ℓ ≤ K_bfh θ T) :
    ∑ i : Fin ℓ, (bfhDelta T ℓ i)⁻¹ ≤ 1 := by
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin ℓ))]
  have h0 : (bfhDelta T ℓ ⟨0, by omega⟩)⁻¹ ≤ 1 / 2 := by
    unfold bfhDelta; simp only [↓reduceIte]
    have hsq : 1 ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt zero_le_one hL2_pos.le]; linarith only [hL2_huge]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith only [hsq]
  have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (bfhDelta T ℓ i)⁻¹ ≤ 1 / 2 := by
    have hterm : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
        (bfhDelta T ℓ i)⁻¹ ≤ (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) := fun i hi => by
      have hi0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hb_pos := beta_j_pos (j := i.1 + 1) hT200
      unfold bfhDelta; simp only [hi0, ↓reduceIte]
      have hinv : (c_bfh (i.1 + 1) T)⁻¹ = (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) := by
        unfold c_bfh; rw [← Real.rpow_neg hb_pos.le]; norm_num
      rw [mul_inv, hinv]
      have : 0 ≤ (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) := Real.rpow_nonneg hb_pos.le _
      linarith only [this]
    have hmap : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 ℓ, (beta_j k T) ^ (1 / 90 : ℝ) := by
      have h1 : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) =
          ∑ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ)).image (fun i : Fin ℓ => i.1 + 1), (beta_j k T) ^ (1 / 90 : ℝ) := by
        rw [Finset.sum_image]; intro a _ b _ hab; exact Fin.ext (Nat.succ.inj hab)
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => Real.rpow_nonneg (beta_j_pos hT200).le _)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩
    have hgeo := sum_beta_j_rpow_le hT200 (by norm_num : (0 : ℝ) < 1 / 90) hℓ1
    have hden := rpow_one_sub_100_101_1_90_ge
    have hb_le : (beta_j ℓ T) ^ (1 / 90 : ℝ) ≤ Real.exp (-10000) := by
      have h1 := (beta_j_le_theta hθ hθ_gt hT200 hℓK).trans hθ_sm
      have h2 := Real.rpow_le_rpow (beta_j_pos hT200).le h1 (by norm_num : (0 : ℝ) ≤ 1 / 90)
      rw [← Real.exp_mul] at h2; norm_num at h2; exact h2
    have hexp_sm : Real.exp (-10000) ≤ 1 / 24000 := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have h1 : (2 : ℝ) ^ 15 ≤ (Real.exp 1) ^ 15 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 15
      rw [← Real.exp_nat_mul] at h1
      have h2 : (24000 : ℝ) ≤ (2 : ℝ) ^ 15 := by norm_num
      have h3 : Real.exp ((15 : ℕ) * (1 : ℝ)) ≤ Real.exp 10000 := Real.exp_le_exp.mpr (by norm_num)
      exact h2.trans (h1.trans h3)
    have hdiv := div_le_div₀ (by positivity) (hb_le.trans hexp_sm) (by norm_num) hden
    exact (Finset.sum_le_sum hterm).trans ((hmap.trans hgeo).trans (hdiv.trans (by norm_num)))
  linarith only [h0, hrest]

private lemma bfh_E_cover_of_single_bin {c B_bd T δ u₀ : ℝ} {ℓ j : ℕ}
    (hΔ : ∀ i : Fin ℓ, 10 ≤ bfhDelta T ℓ i) (hinv : ∑ i : Fin ℓ, (bfhDelta T ℓ i)⁻¹ ≤ 1)
    {E₀ : Set ℝ}
    (hsum_in : ∀ t ∈ E₀, ∑ i : Fin ℓ, primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t ∈
      Set.Icc (u₀ - 1) u₀)
    (hblk_bd : ∀ t ∈ E₀, ∀ i : Fin ℓ,
      |primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t| ≤ bfhUbd T B_bd ℓ i) :
    ∀ τ ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ E₀,
      (∀ i : Fin ℓ, gridCovered (bfhDelta T ℓ i) τ
        (primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t)) →
      ∃ n ∈ Fintype.piFinset (bfhGridBox T B_bd ℓ),
        (∑ i : Fin ℓ, gridPoint (bfhDelta T ℓ i) τ (n i) ∈ Set.Icc (u₀ - 2) (u₀ + 2)) ∧
        ∀ i : Fin ℓ, primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t -
          gridPoint (bfhDelta T ℓ i) τ (n i) ∈ Set.Icc 0 (bfhDelta T ℓ i)⁻¹ := by
  intro τ hτ t ht hcov
  have hex : ∀ i : Fin ℓ, ∃ ni ∈ bfhGridBox T B_bd ℓ i,
      primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t -
        gridPoint (bfhDelta T ℓ i) τ ni ∈ Set.Icc 0 (bfhDelta T ℓ i)⁻¹ := fun i =>
    blkGridBox_mem_of_gridCovered (hΔ i) hτ (hblk_bd t ht i) (hcov i)
  choose n hn_mem hn_in using hex
  refine ⟨n, Fintype.mem_piFinset.mpr hn_mem, ?_, hn_in⟩
  have hdiff_lo : 0 ≤ ∑ i : Fin ℓ, (primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t -
      gridPoint (bfhDelta T ℓ i) τ (n i)) := Finset.sum_nonneg fun i _ => (hn_in i).1
  have hdiff_hi : ∑ i : Fin ℓ, (primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t -
      gridPoint (bfhDelta T ℓ i) τ (n i)) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => (hn_in i).2).trans hinv
  rw [Finset.sum_sub_distrib] at hdiff_lo hdiff_hi
  obtain ⟨hlo, hhi⟩ := hsum_in t ht
  exact ⟨by linarith only [hlo, hdiff_hi], by linarith only [hhi, hdiff_lo]⟩

private lemma bfh_disjQ_of_gt_Tl {c B_bd T : ℝ} {ℓ j : ℕ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (S_Q : Finset ℕ) (hSQ : ∀ p ∈ S_Q, ⌊T_j ℓ T⌋₊ < p) :
    ∀ i : Fin ℓ, Disjoint S_Q (bfhBlockS c B_bd T j ℓ i) := fun i => by
  rw [Finset.disjoint_left]
  intro p hpQ hpS
  have hle : p ≤ bfhBlockB T ℓ i := (mem_primesUpTo.mp (bfhBlockS_subset_primesUpTo i hpS)).1
  have hBi_le : bfhBlockB T ℓ i ≤ ⌊T_j ℓ T⌋₊ := Nat.floor_mono (T_j_mono (by have := i.2; omega) hT)
  have hgt := hSQ p hpQ
  omega

private lemma bfh_lg_err_le_one {T : ℝ} {X_Q N_prod : ℕ}
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hXQ1 : 1 ≤ X_Q) (hN1 : 1 ≤ N_prod)
    (hXQ_le : (X_Q : ℝ) ≤ T ^ (1 / 4 : ℝ)) (hN_le : (N_prod : ℝ) ≤ T ^ (1 / 100 : ℝ)) :
    let X₁ := X_Q * N_prod; let X₂ := N_prod
    ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
      (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) ≤ 1 := by
  intro X₁ X₂
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hlogT_pos : 0 < Real.log T := hLT_pos
  have hlogT_big : (10 ^ 5 : ℝ) ≤ Real.log T := by
    have h1 : Real.exp 20 ≤ Real.log T := by
      have h := Real.exp_le_exp.mpr (by linarith only [hL2_huge] : (20 : ℝ) ≤ L_2 T)
      unfold L_2 at h; rwa [Real.exp_log hlogT_pos] at h
    have h2 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
      have := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1) 20
      rwa [← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * 1 = 20 by norm_num] at this
    exact (by norm_num : (10 ^ 5 : ℝ) ≤ (2 : ℝ) ^ 20).trans (h2.trans h1)
  have hT_ge2 : (2 : ℝ) ≤ T := by
    have h1 : Real.exp 1 ≤ T := by
      have := Real.exp_le_exp.mpr (by linarith only [hlogT_big] : (1 : ℝ) ≤ Real.log T)
      rwa [Real.exp_log hT_pos] at this
    linarith [Real.exp_one_gt_d9, h1]
  have hT_ge1 : (1 : ℝ) ≤ T := by linarith only [hT_ge2]
  have hX1_le : (X₁ : ℝ) ≤ T ^ (26 / 100 : ℝ) := by
    have : (X₁ : ℝ) = (X_Q : ℝ) * (N_prod : ℝ) := by dsimp only [X₁]; push_cast; rfl
    rw [this]
    calc (X_Q : ℝ) * (N_prod : ℝ) ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 100 : ℝ) :=
          mul_le_mul hXQ_le hN_le (Nat.cast_nonneg _) (Real.rpow_nonneg hT_pos.le _)
      _ = T ^ (26 / 100 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
  have hX2_32 : (X₂ : ℝ) ^ ((3 : ℝ) / 2) ≤ T ^ (3 / 200 : ℝ) := by
    calc (X₂ : ℝ) ^ ((3 : ℝ) / 2) ≤ (T ^ (1 / 100 : ℝ)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le (by norm_num)
      _ = T ^ (3 / 200 : ℝ) := by rw [← Real.rpow_mul hT_pos.le]; norm_num
  have hprod_le : (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) ≤ T ^ (1 / 2 : ℝ) := by
    calc _ ≤ T ^ (26 / 100 : ℝ) * T ^ (3 / 200 : ℝ) :=
          mul_le_mul hX1_le hX2_32 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hT_pos.le _)
      _ = T ^ (55 / 200 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
      _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
  have hX1_ge1 : (1 : ℝ) ≤ X₁ := by exact_mod_cast Nat.mul_pos hXQ1 hN1
  have hX2_ge1 : (1 : ℝ) ≤ X₂ := by exact_mod_cast hN1
  have harg_ge1 : 1 ≤ 2 * (X₁ : ℝ) * (X₂ : ℝ) * T := by
    have h12 : 1 ≤ (X₁ : ℝ) * (X₂ : ℝ) := one_le_mul_of_one_le_of_one_le hX1_ge1 hX2_ge1
    nlinarith only [h12, hT_ge2]
  have hlog_le : Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T) ≤ 4 * Real.log T := by
    have hX1T : (X₁ : ℝ) ≤ T := hX1_le.trans (by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (26 / 100 : ℝ) ≤ 1))
    have hX2T : (X₂ : ℝ) ≤ T := hN_le.trans (by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (1 / 100 : ℝ) ≤ 1))
    have h1 : 2 * (X₁ : ℝ) * (X₂ : ℝ) * T ≤ T ^ 4 := by
      have h12 : 2 * (X₁ : ℝ) ≤ T * T := mul_le_mul hT_ge2 hX1T (Nat.cast_nonneg _) hT_pos.le
      have h123 : 2 * (X₁ : ℝ) * (X₂ : ℝ) ≤ T * T * T := mul_le_mul h12 hX2T (Nat.cast_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_right h123 hT_pos.le).trans_eq (by ring)
    calc Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T) ≤ Real.log (T ^ 4) := Real.log_le_log (by linarith only [harg_ge1]) h1
      _ = 4 * Real.log T := by rw [Real.log_pow]; push_cast; ring
  have hlog52 : (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) ≤ T ^ (1 / 2 : ℝ) * Real.log T := by
    have h1 : (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) ≤ (4 * Real.log T) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow (Real.log_nonneg harg_ge1) hlog_le (by norm_num)
    have h2 : (4 * Real.log T) ^ ((5 : ℝ) / 2) ≤ (4 * Real.log T) ^ 3 := by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogT_big] : (1 : ℝ) ≤ 4 * Real.log T) (by norm_num : (5 : ℝ) / 2 ≤ 3)
    have h3 : 64 * (Real.log T) ^ 2 ≤ T ^ (1 / 2 : ℝ) := by
      have h1' : ((1 / 6 : ℝ) * Real.log T) ^ 3 / 6 ≤ Real.exp ((1 / 6 : ℝ) * Real.log T) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 6 : ℝ) * Real.log T) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, Nat.factorial,
          Nat.cast_one, div_one, zero_add, pow_one] at hsum
        have hsq : 0 ≤ ((1 / 6 : ℝ) * Real.log T) ^ 2 / 2 := by positivity
        norm_num at hsum; linarith only [hsum, hlogT_pos, hsq]
      have hpow : (Real.exp ((1 / 6 : ℝ) * Real.log T)) ^ 3 = T ^ (1 / 2 : ℝ) := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hT_pos]; congr 1; push_cast; ring
      have hcube : (Real.log T) ^ 3 / 1296 ≤ Real.exp ((1 / 6 : ℝ) * Real.log T) := by
        linarith only [h1', show ((1 / 6 : ℝ) * Real.log T) ^ 3 / 6 = (Real.log T) ^ 3 / 1296 by ring]
      have hlin : Real.exp ((1 / 6 : ℝ) * Real.log T) ≤ (Real.exp ((1 / 6 : ℝ) * Real.log T)) ^ 3 := by
        simpa using pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (by norm_num : 1 ≤ 3)
      have h64 : 64 * (Real.log T) ^ 2 ≤ (Real.log T) ^ 3 / 1296 := by
        have h105 : (100000 : ℝ) ≤ Real.log T := (by norm_num : (100000 : ℝ) ≤ (10 : ℝ) ^ 5).trans hlogT_big
        have h2_nn : 0 ≤ (Real.log T) ^ 2 := sq_nonneg _
        have h3eq : (Real.log T) ^ 3 = Real.log T * (Real.log T) ^ 2 := by ring
        nlinarith only [h105, h2_nn, h3eq]
      linarith only [h64, hcube, hlin, hpow]
    exact h1.trans (h2.trans (by rw [show (4 * Real.log T) ^ 3 = (64 * (Real.log T) ^ 2) * Real.log T by ring]; exact mul_le_mul_of_nonneg_right h3 hlogT_pos.le))
  rw [div_le_one (mul_pos hT_pos hlogT_pos)]
  calc _ ≤ T ^ (1 / 2 : ℝ) * (T ^ (1 / 2 : ℝ) * Real.log T) :=
        mul_le_mul hprod_le hlog52 (Real.rpow_nonneg (Real.log_nonneg harg_ge1) _) (Real.rpow_nonneg hT_pos.le _)
    _ = (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) * Real.log T := by ring
    _ = T * Real.log T := by rw [← Real.rpow_add hT_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

/-! ## 2. Single-Bin Master Bounds (Continuous & Discrete RH) -/

/-- Single shifted bin continuous Prop. 5.1 bound via `multiblock_grid_loc_cont` + `bfh_multiblockEnv_unified_le`. -/
lemma bfh_prop51_single_bin_cont {c B_bd θ T δ u₀ : ℝ} (hc : 0 < c) (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_sm : θ ≤ Real.exp (-90 * 10000)) (hθ_gt : beta0 T ≤ θ)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (hδ_ub : δ ≤ 1 / 2)
    {ℓ j X_Q : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    (hXQ1 : 1 ≤ X_Q) (hXQ_le : (X_Q : ℝ) ≤ T ^ (1 / 4 : ℝ))
    (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (hSQ : ∀ p ∈ S_Q, ⌊T_j ℓ T⌋₊ < p)
    (hPcut_le : bfhPcut c B_bd j T ≤ T_j 1 T)
    (hlog_gap : (3 / 4 : ℝ) * L_delta δ ≤
      Real.log (min (1 / (4 * δ)) (Real.log (T_j 1 T) / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T))) -
        Real.log (Real.log (bfhPcut c B_bd j T)))
    (hparams : ∀ i : Fin ℓ, 10 ≤ bfhDelta T ℓ i ∧ 1 ≤ bfhX c T B_bd ℓ i ∧ 0 ≤ bfhA T ℓ i)
    (hsumΔ : ∑ i : Fin ℓ, 6 * (bfhDelta T ℓ i) ^ (-3 : ℤ) ≤ 1 / 2)
    (hN_prod : (∏ i : Fin ℓ, ((bfhBlockB T ℓ i) ^ 2) ^ (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree : ℝ) ≤
      T ^ (1 / 100 : ℝ))
    (hu₀ : |u₀| ≤ (B_bd + 40) * L_2 T)
    (hε0 : ((bfhGridBox T B_bd ℓ ⟨0, by omega⟩).card : ℝ) *
      blkBumpEps (bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩) (bfhV T δ j) (bfhW T δ j)
        (bfhDelta T ℓ ⟨0, by omega⟩) (bfhX c T B_bd ℓ ⟨0, by omega⟩)
        (bfhA T ℓ ⟨0, by omega⟩) (bfhUmax T B_bd ℓ ⟨0, by omega⟩) ≤ Real.exp (-10000 * L_2 T))
    (hεrest : ∀ i : Fin ℓ, i.1 ≠ 0 →
      ((bfhGridBox T B_bd ℓ i).card : ℝ) *
        Real.exp (|u₀ / bfhSigmaSq c T δ ℓ| * bfhUmax T B_bd ℓ i) *
        blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
          (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i) ≤
        Real.exp (-(c_bfh (i.1 + 1) T) ^ 2))
    {E₀ : Set ℝ} (hE₀_meas : MeasurableSet E₀)
    (hsum_in : ∀ t ∈ E₀, ∑ i : Fin ℓ, primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t ∈
      Set.Icc (u₀ - 1) u₀)
    (hblk_bd : ∀ t ∈ E₀, ∀ i : Fin ℓ,
      |primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t| ≤ bfhUbd T B_bd ℓ i) :
    let B_max := 1 / (10000 * (B_bd + 100))
    let C_prod := Real.exp (12000 * (4 * (B_bd + 40) + 6))
    let C_env := 4 * blkConstBE B_max * Real.exp (12 * (B_bd + 40) + 1) * C_prod
    let C_z := 64 * (B_bd + 40) ^ 3 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) +
      8 * (B_bd + 40) ^ 2 * bfhVarConst c
    E_cont T (fun t => if t ∈ E₀ then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
      216 * C_env * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
        ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2)) +
          Real.exp (-5000 * L_2 T)) := by
  intro B_max C_prod C_env C_z
  obtain ⟨hT_pos, hLT_pos, hL2_pos, hL3_ge200, _, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hLδ_lo, _, _⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hLδ_ge : (1 / 2 : ℝ) * L_2 T ≤ L_delta δ := by
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le]
  have hLδ_pos : 0 < L_delta δ := by linarith only [hLδ_ge, hL2_pos]
  have hsig_pos : 0 < bfhSigmaSq c T δ ℓ := by
    unfold bfhSigmaSq; have := bfhVarConst_pos c; nlinarith [sq_nonneg (z_bfh ℓ T), hLδ_pos]
  set N_prod := ∏ i : Fin ℓ, ((bfhBlockB T ℓ i) ^ 2) ^ (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree
  set M := max (max X_Q (X_Q * N_prod)) (max N_prod (⌊T_j ℓ T⌋₊ + 1))
  have hXQM : X_Q ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hB1 : ∀ i : Fin ℓ, 1 ≤ bfhBlockB T ℓ i := fun i => by
    unfold bfhBlockB
    exact Nat.le_floor (by norm_cast; linarith [(T_j_ge_exp6 hT200 (by omega : 1 ≤ i.1 + 1)).1, Real.add_one_le_exp (6 : ℝ)])
  have hBM : ∀ i : Fin ℓ, bfhBlockB T ℓ i ≤ M := fun i => by
    have h1 : bfhBlockB T ℓ i ≤ ⌊T_j ℓ T⌋₊ := Nat.floor_mono (T_j_mono (by have := i.2; omega) hT200)
    exact (by omega : bfhBlockB T ℓ i ≤ ⌊T_j ℓ T⌋₊ + 1).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨_, hbdd, hM3⟩ := bfh_coeff_and_small_bounds hc (by linarith only [hB60]) hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK hPcut_le
  have hvar0 := bfh_variance_block1_lower hc (by linarith only [hB60]) hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hℓ1 hℓj hjK hlog_gap
  have hvar_tot := bfh_total_variance_upper (B_bd := B_bd) hc hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK
  have hσ₀_pos : 0 < Real.sqrt ((1 / 16 : ℝ) * L_delta δ) := Real.sqrt_pos.mpr (by positivity)
  have hσ_pos : 0 < Real.sqrt (bfhSigmaSq c T δ ℓ) := Real.sqrt_pos.mpr hsig_pos
  have hlam_Bmax : |u₀ / (Real.sqrt (bfhSigmaSq c T δ ℓ)) ^ 2| * B_max ≤ 1 := by
    rw [Real.sq_sqrt hsig_pos.le, abs_div, abs_of_pos hsig_pos]
    have hsig_ge : (1 / 4 : ℝ) * L_2 T ≤ bfhSigmaSq c T δ ℓ := by
      unfold bfhSigmaSq; have := bfhVarConst_pos c; nlinarith [sq_nonneg (z_bfh ℓ T), hLδ_ge]
    have hlam4 : |u₀| / bfhSigmaSq c T δ ℓ ≤ 4 * (B_bd + 40) := by
      rw [div_le_iff₀ hsig_pos]; nlinarith only [hu₀, hsig_ge, hB60]
    calc |u₀| / bfhSigmaSq c T δ ℓ * B_max ≤ 4 * (B_bd + 40) * B_max :=
          mul_le_mul_of_nonneg_right hlam4 (by dsimp only [B_max]; positivity)
      _ ≤ 1 := by dsimp only [B_max]; rw [mul_one_div, div_le_one (by positivity)]; linarith only [hB60]
  have hU_all : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ∀ i : Fin ℓ, ∀ n ∈ bfhGridBox T B_bd ℓ i,
      |gridPoint (bfhDelta T ℓ i) τ n| ≤ bfhUmax T B_bd ℓ i := fun τ hτ i n hn => by
    have hUbd_nn : 0 ≤ bfhUbd T B_bd ℓ i := by
      unfold bfhUbd; split_ifs
      · positivity
      · have := (c_bfh_pos_and_anti (i := i.1 + 1) le_rfl hT200).1; positivity
    exact blkGridBox_gridPoint_abs_le (hparams i).1 hτ hUbd_nn hn
  have hinv := bfh_sum_inv_delta_le_one hθ hθ_sm hθ_gt hT200 hℓ1 (hℓj.trans hjK)
  have hloc := multiblock_grid_loc_cont (M := M) hℓ1 hXQ1 q S_Q hsuppQ
    (bfhBlockB T ℓ) hB1 hBM (bfhBlockS c B_bd T j ℓ) bfhBlockS_subset_primesUpTo
    (bfh_disjQ_of_gt_Tl hT200 S_Q hSQ) (bfhBlockS_pairwise_disjoint hT200)
    (fun _ => bfhV T δ j) (fun _ => bfhW T δ j)
    (bfhDelta T ℓ) (bfhX c T B_bd ℓ) (bfhA T ℓ) (bfhUmax T B_bd ℓ)
    (fun i => (hparams i).1) (fun i => (hparams i).2.1) (fun i => (hparams i).2.2) hsumΔ
    (by positivity) hσ₀_pos hσ_pos hbdd
    (by rw [Real.sq_sqrt (by positivity)]; exact hvar0) (by rw [Real.sq_sqrt hsig_pos.le]; exact hvar_tot)
    hlam_Bmax (bfhGridBox T B_bd ℓ) hU_all E₀ hE₀_meas
    (bfh_E_cover_of_single_bin (fun i => (hparams i).1) hinv hsum_in hblk_bd)
    (max_le ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))) hT_pos
  rw [steinhausDirichletPoly_second_moment_eq hXQ1 hXQM q] at hloc
  have hN_cast : (N_prod : ℝ) ≤ T ^ (1 / 100 : ℝ) := by simpa [N_prod] using hN_prod
  have hX1X2_le : ((X_Q * N_prod : ℕ) : ℝ) * (N_prod : ℝ) / T ≤ 1 := by
    have hT_ge1 : (1 : ℝ) ≤ T := by
      have hlog_nn : 0 ≤ Real.log T := hLT_pos.le
      have := Real.exp_le_exp.mpr hlog_nn; rwa [Real.exp_zero, Real.exp_log hT_pos] at this
    rw [div_le_one hT_pos]; push_cast
    calc (X_Q : ℝ) * (N_prod : ℝ) * (N_prod : ℝ)
        ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 100 : ℝ) * T ^ (1 / 100 : ℝ) := by gcongr
      _ = T ^ (27 / 100 : ℝ) := by rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; norm_num
      _ ≤ T := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (27 / 100 : ℝ) ≤ 1)
  have hfac_le : 4 * (1 + 26 * (((X_Q * N_prod : ℕ) : ℝ) * (N_prod : ℝ) / T)) ≤ 108 := by linarith only [hX1X2_le]
  have henv := bfh_multiblockEnv_unified_le (K_0 := 2) (K_m := 1) hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi
    hℓ1 hℓj hjK hu₀ (by norm_num) le_rfl ⟨0, by omega⟩ hM3
    (fun i => 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2))
    (fun i => blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
      (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i))
    (fun _ => by positivity) (fun _ => by unfold blkBumpEps; positivity)
    (by
      have hΔ0 := (hparams ⟨0, by omega⟩).1
      have h3 : Real.exp (-(bfhDelta T ℓ ⟨0, by omega⟩) ^ 2 / 2) ≤ Real.exp (-50) :=
        Real.exp_le_exp.mpr (by nlinarith only [hΔ0])
      have h4 : Real.exp (-50) ≤ 1 / 5 := by
        rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (50 : ℝ)])
      linarith only [h3, h4])
    hε0 (fun i hi0 => by simp [Fin.ext_iff, hi0]) hεrest
  dsimp only at henv
  have hQ_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have henv_nn : 0 ≤ multiblockEnv hℓ1 (bfhBlockS c B_bd T j ℓ) (fun _ => bfhV T δ j) (fun _ => bfhW T δ j)
      (bfhDelta T ℓ) (bfhUmax T B_bd ℓ)
      (fun i => 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2))
      (fun i => blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
        (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i))
      (bfhGridBox T B_bd ℓ) B_max (Real.sqrt ((1 / 16 : ℝ) * L_delta δ)) (Real.sqrt (bfhSigmaSq c T δ ℓ)) u₀ :=
    multiblockEnv_nonneg hℓ1 _ _ _ _ _ _ _ (fun _ => by positivity) (fun _ => by unfold blkBumpEps; positivity) _ hσ₀_pos _ _
  calc _ ≤ (108 * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2)) *
          (2 * 1 * C_env * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2)) +
            Real.exp (-5000 * L_2 T))) :=
        hloc.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac_le hQ_nn) henv henv_nn (by positivity))
    _ = 216 * C_env * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2)) +
            Real.exp (-5000 * L_2 T)) := by ring

/-- Single shifted bin discrete RH Prop. 5.1 bound via `multiblock_grid_loc_disc_RH` + `bfh_multiblockEnv_unified_le`. -/
lemma bfh_prop51_single_bin_disc_RH (hRH : RiemannHypothesis)
    {C_LG T_min : ℝ} (hCLG : 0 < C_LG)
    (hloc_fn : ∀ {ℓ M X_Q q₀ P₀ : ℕ} (hℓ : 1 ≤ ℓ) (_hXQ : 1 ≤ X_Q)
      (q : ℕ → ℂ) (S_Q : Finset ℕ)
      (_hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
      (_hhomQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
      (B : Fin ℓ → ℕ) (_hB : ∀ i, 1 ≤ B i) (_hBM : ∀ i, B i ≤ M)
      (S : Fin ℓ → Finset ℕ) (_hS : ∀ i, S i ⊆ primesUpTo (B i))
      (_hdisjQ : ∀ i : Fin ℓ, Disjoint S_Q (S i))
      (_hdisjS : Pairwise fun i j => Disjoint (S i) (S j))
      (v w : Fin ℓ → ℕ → ℂ) (Δ X a U_max : Fin ℓ → ℝ)
      (_hΔ : ∀ i, 10 ≤ Δ i) (_hX : ∀ i, 1 ≤ X i) (_ha : ∀ i, 0 ≤ a i)
      (_hsumΔ : ∑ i : Fin ℓ, 6 * (Δ i) ^ (-3 : ℤ) ≤ 1 / 2)
      {B_max σ₀ σ u₀ : ℝ} (_hBmax : 0 < B_max) (_hσ₀ : 0 < σ₀) (_hσ : 0 < σ)
      (_hbdd : ∀ i, ∀ p ∈ S i, ‖v i p‖ + ‖w i p‖ ≤ B_max)
      (_hvar0 : σ₀ ^ 2 ≤ (1 / 2 : ℝ) * ∑ p ∈ S ⟨0, by omega⟩, (‖v ⟨0, by omega⟩ p‖ ^ 2 + ‖w ⟨0, by omega⟩ p‖ ^ 2))
      (_hvar_tot : (1 / 2 : ℝ) * ∑ i : Fin ℓ, ∑ p ∈ S i, (‖v i p‖ ^ 2 + ‖w i p‖ ^ 2) ≤ σ ^ 2)
      (_hlam : |u₀ / σ ^ 2| * B_max ≤ 1)
      (_hstep : ∀ i, ∀ p ∈ S i, P₀ < p → 2 * ‖v i p‖ ≤ (1 / 2 : ℝ) * (Δ i) ^ (-4 : ℤ))
      (I_blk : Fin ℓ → Finset ℤ)
      (_hU : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ∀ i, ∀ n ∈ I_blk i, |gridPoint (Δ i) τ n| ≤ U_max i)
      (E : Set ℝ)
      (_hE_cover : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ∀ t ∈ E,
        (∀ i : Fin ℓ, gridCovered (Δ i) τ (primeBlockSum (S i) (v i) (w i) t)) →
        ∃ n ∈ Fintype.piFinset I_blk,
          (∑ i : Fin ℓ, gridPoint (Δ i) τ (n i) ∈ Set.Icc (u₀ - 2) (u₀ + 2)) ∧
          ∀ i : Fin ℓ, primeBlockSum (S i) (v i) (w i) t - gridPoint (Δ i) τ (n i) ∈ Set.Icc 0 (Δ i)⁻¹)
      (_hM_big : max (X_Q * ∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree)
          (∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree) ≤ M)
      {T : ℝ} (_hT : T_min ≤ T),
      let N_prod := ∏ i : Fin ℓ, ((B i) ^ 2) ^ (bfhBumpPoly (Δ i) (X i)).natDegree
      let X₁ := X_Q * N_prod; let X₂ := N_prod
      let E_Q := ∫ ω : SteinhausSpace M, ‖steinhausDirichletPoly M X_Q q ω‖ ^ 2 ∂(steinhausMeasure M)
      let c_act : Fin ℓ → ℝ := fun i => 1 + 5 * Real.exp (-(Δ i) ^ 2 / 2)
      let ε_act : Fin ℓ → ℝ := fun i => blkBumpEps (S i) (v i) (w i) (Δ i) (X i) (a i) (U_max i)
      let ε_der : Fin ℓ → ℝ := fun i => blkDerivEps (S i) (v i) (w i) (Δ i) (X i) (a i) (U_max i)
      E_disc T (fun t => if t ∈ E then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
        4 * (1 + C_LG * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
              (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) +
            (8 / Real.log T) * (1280 * Real.log (2 * (max X₁ X₂ : ℝ)) +
              ∑ p ∈ primesUpTo P₀, Real.log (p : ℝ) / Real.sqrt (p : ℝ))) *
          E_Q * multiblockEnv hℓ S v w Δ U_max c_act ε_act I_blk B_max σ₀ σ u₀ +
        4 * (8 / Real.log T) * E_Q * ∑ m : Fin ℓ,
          (∑ p ∈ (S m).filter (fun p => P₀ < p), (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖v m p‖) *
          multiblockEnv hℓ S v w Δ U_max (Function.update c_act m (800 * (Δ m) ^ 12))
            (Function.update ε_act m (ε_der m)) I_blk B_max σ₀ σ u₀)
    {c B_bd θ T δ u₀ : ℝ} (hc : 0 < c) (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_sm : θ ≤ Real.exp (-90 * 10000)) (hθ_gt : beta0 T ≤ θ)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T) (hT_min : T_min ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (hδ_ub : δ ≤ 1 / 2)
    {ℓ j X_Q q₀ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    (hXQ1 : 1 ≤ X_Q) (hXQ_le : (X_Q : ℝ) ≤ T ^ (1 / 4 : ℝ))
    (q : ℕ → ℂ) (S_Q : Finset ℕ)
    (hsuppQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ S_Q)
    (hhomQ : ∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀)
    (hSQ : ∀ p ∈ S_Q, ⌊T_j ℓ T⌋₊ < p)
    (hPcut_le : bfhPcut c B_bd j T ≤ T_j 1 T)
    (hlog_gap : (3 / 4 : ℝ) * L_delta δ ≤
      Real.log (min (1 / (4 * δ)) (Real.log (T_j 1 T) / (100 + 8 * |Real.log (1 / c)| + 240 * L_3 T))) -
        Real.log (Real.log (bfhPcut c B_bd j T)))
    (hparams : ∀ i : Fin ℓ, 10 ≤ bfhDelta T ℓ i ∧ 1 ≤ bfhX c T B_bd ℓ i ∧ 0 ≤ bfhA T ℓ i)
    (hsumΔ : ∑ i : Fin ℓ, 6 * (bfhDelta T ℓ i) ^ (-3 : ℤ) ≤ 1 / 2)
    (hN_prod : (∏ i : Fin ℓ, ((bfhBlockB T ℓ i) ^ 2) ^ (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree : ℝ) ≤
      T ^ (1 / 100 : ℝ))
    (hstep : ∀ i : Fin ℓ, ∀ p ∈ bfhBlockS c B_bd T j ℓ i, bfhP0 c T < p →
      2 * ‖bfhV T δ j p‖ ≤ (1 / 2 : ℝ) * (bfhDelta T ℓ i) ^ (-4 : ℤ))
    (hP0_sum : let N_prod := ∏ i : Fin ℓ, ((bfhBlockB T ℓ i) ^ 2) ^ (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree
      (8 / Real.log T) * (1280 * Real.log (2 * (max (X_Q * N_prod) N_prod : ℝ)) +
        ∑ p ∈ primesUpTo (bfhP0 c T), Real.log (p : ℝ) / Real.sqrt (p : ℝ)) ≤ 20000)
    (hderiv_sum : (8 / Real.log T) * ∑ m : Fin ℓ,
      (∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
        (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖) *
      (800 * (bfhDelta T ℓ m) ^ 12) ≤ 1)
    (hu₀ : |u₀| ≤ (B_bd + 40) * L_2 T)
    (hε0_b : ((bfhGridBox T B_bd ℓ ⟨0, by omega⟩).card : ℝ) *
      blkBumpEps (bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩) (bfhV T δ j) (bfhW T δ j)
        (bfhDelta T ℓ ⟨0, by omega⟩) (bfhX c T B_bd ℓ ⟨0, by omega⟩)
        (bfhA T ℓ ⟨0, by omega⟩) (bfhUmax T B_bd ℓ ⟨0, by omega⟩) ≤ Real.exp (-10000 * L_2 T))
    (hε0_d : ((bfhGridBox T B_bd ℓ ⟨0, by omega⟩).card : ℝ) *
      blkDerivEps (bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩) (bfhV T δ j) (bfhW T δ j)
        (bfhDelta T ℓ ⟨0, by omega⟩) (bfhX c T B_bd ℓ ⟨0, by omega⟩)
        (bfhA T ℓ ⟨0, by omega⟩) (bfhUmax T B_bd ℓ ⟨0, by omega⟩) ≤ Real.exp (-10000 * L_2 T))
    (hεrest : ∀ i : Fin ℓ, i.1 ≠ 0 →
      ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|u₀ / bfhSigmaSq c T δ ℓ| * bfhUmax T B_bd ℓ i) *
        blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
          (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i) ≤ Real.exp (-(c_bfh (i.1 + 1) T) ^ 2) ∧
      ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|u₀ / bfhSigmaSq c T δ ℓ| * bfhUmax T B_bd ℓ i) *
        blkDerivEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
          (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i) ≤ Real.exp (-(c_bfh (i.1 + 1) T) ^ 2))
    {E₀ : Set ℝ}
    (hsum_in : ∀ t ∈ E₀, ∑ i : Fin ℓ, primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t ∈
      Set.Icc (u₀ - 1) u₀)
    (hblk_bd : ∀ t ∈ E₀, ∀ i : Fin ℓ,
      |primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t| ≤ bfhUbd T B_bd ℓ i) :
    let B_max := 1 / (10000 * (B_bd + 100))
    let C_prod := Real.exp (12000 * (4 * (B_bd + 40) + 6))
    let C_env := 4 * blkConstBE B_max * Real.exp (12 * (B_bd + 40) + 1) * C_prod
    let C_z := 64 * (B_bd + 40) ^ 3 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) +
      8 * (B_bd + 40) ^ 2 * bfhVarConst c
    E_disc T (fun t => if t ∈ E₀ then ‖∑ n ∈ Finset.Icc 1 X_Q, q n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I))‖ ^ 2 else 0) ≤
      (8 * (20002 + C_LG)) * C_env * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
        ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2)) +
          Real.exp (-5000 * L_2 T)) := by
  have _ := hRH
  intro B_max C_prod C_env C_z
  obtain ⟨_, hLT_pos, hL2_pos, hL3_ge200, _, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hLδ_lo, _, _⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hLδ_ge : (1 / 2 : ℝ) * L_2 T ≤ L_delta δ := by
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le]
  have hLδ_pos : 0 < L_delta δ := by linarith only [hLδ_ge, hL2_pos]
  have hsig_pos : 0 < bfhSigmaSq c T δ ℓ := by
    unfold bfhSigmaSq; have hvc := bfhVarConst_pos c; have hz2 := sq_nonneg (z_bfh ℓ T); nlinarith only [hvc, hz2, hLδ_pos]
  set N_prod := ∏ i : Fin ℓ, ((bfhBlockB T ℓ i) ^ 2) ^ (bfhBumpPoly (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i)).natDegree
  set M := max (max X_Q (X_Q * N_prod)) (max N_prod (⌊T_j ℓ T⌋₊ + 1))
  have hXQM : X_Q ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hB1 : ∀ i : Fin ℓ, 1 ≤ bfhBlockB T ℓ i := fun i => by
    unfold bfhBlockB
    have h1 := (T_j_ge_exp6 hT200 (by omega : 1 ≤ i.1 + 1)).1
    have h2 := Real.add_one_le_exp (6 : ℝ)
    exact Nat.le_floor (by norm_cast; linarith only [h1, h2])
  have hN1 : 1 ≤ N_prod := Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ (Nat.one_le_pow 2 _ (hB1 i))
  have hBM : ∀ i : Fin ℓ, bfhBlockB T ℓ i ≤ M := fun i => by
    have h1 : bfhBlockB T ℓ i ≤ ⌊T_j ℓ T⌋₊ := Nat.floor_mono (T_j_mono (by have := i.2; omega) hT200)
    exact (by omega : bfhBlockB T ℓ i ≤ ⌊T_j ℓ T⌋₊ + 1).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨_, hbdd, hM3⟩ := bfh_coeff_and_small_bounds hc (by linarith only [hB60]) hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK hPcut_le
  have hvar0 := bfh_variance_block1_lower hc (by linarith only [hB60]) hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hℓ1 hℓj hjK hlog_gap
  have hvar_tot := bfh_total_variance_upper (B_bd := B_bd) hc hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hδ_ub hℓ1 hℓj hjK
  have hσ₀_pos : 0 < Real.sqrt ((1 / 16 : ℝ) * L_delta δ) := Real.sqrt_pos.mpr (by positivity)
  have hσ_pos : 0 < Real.sqrt (bfhSigmaSq c T δ ℓ) := Real.sqrt_pos.mpr hsig_pos
  have hlam_Bmax : |u₀ / (Real.sqrt (bfhSigmaSq c T δ ℓ)) ^ 2| * B_max ≤ 1 := by
    rw [Real.sq_sqrt hsig_pos.le, abs_div, abs_of_pos hsig_pos]
    have hsig_ge : (1 / 4 : ℝ) * L_2 T ≤ bfhSigmaSq c T δ ℓ := by
      unfold bfhSigmaSq; have hvc := bfhVarConst_pos c; have hz2 := sq_nonneg (z_bfh ℓ T); nlinarith only [hvc, hz2, hLδ_ge]
    have hlam4 : |u₀| / bfhSigmaSq c T δ ℓ ≤ 4 * (B_bd + 40) := by
      rw [div_le_iff₀ hsig_pos]; nlinarith only [hu₀, hsig_ge, hB60]
    calc |u₀| / bfhSigmaSq c T δ ℓ * B_max ≤ 4 * (B_bd + 40) * B_max :=
          mul_le_mul_of_nonneg_right hlam4 (by dsimp only [B_max]; positivity)
      _ ≤ 1 := by dsimp only [B_max]; rw [mul_one_div, div_le_one (by positivity)]; linarith only [hB60]
  have hU_all : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ∀ i : Fin ℓ, ∀ n ∈ bfhGridBox T B_bd ℓ i,
      |gridPoint (bfhDelta T ℓ i) τ n| ≤ bfhUmax T B_bd ℓ i := fun τ hτ i n hn => by
    have hUbd_nn : 0 ≤ bfhUbd T B_bd ℓ i := by
      unfold bfhUbd; split_ifs
      · positivity
      · have := (c_bfh_pos_and_anti (i := i.1 + 1) le_rfl hT200).1; positivity
    exact blkGridBox_gridPoint_abs_le (hparams i).1 hτ hUbd_nn hn
  have hinv := bfh_sum_inv_delta_le_one hθ hθ_sm hθ_gt hT200 hℓ1 (hℓj.trans hjK)
  have hloc := hloc_fn (M := M) (P₀ := bfhP0 c T) hℓ1 hXQ1 q S_Q hsuppQ hhomQ
    (bfhBlockB T ℓ) hB1 hBM (bfhBlockS c B_bd T j ℓ) bfhBlockS_subset_primesUpTo
    (bfh_disjQ_of_gt_Tl hT200 S_Q hSQ) (bfhBlockS_pairwise_disjoint hT200)
    (fun _ => bfhV T δ j) (fun _ => bfhW T δ j)
    (bfhDelta T ℓ) (bfhX c T B_bd ℓ) (bfhA T ℓ) (bfhUmax T B_bd ℓ)
    (fun i => (hparams i).1) (fun i => (hparams i).2.1) (fun i => (hparams i).2.2) hsumΔ
    (by positivity) hσ₀_pos hσ_pos hbdd
    (by rw [Real.sq_sqrt (by positivity)]; exact hvar0) (by rw [Real.sq_sqrt hsig_pos.le]; exact hvar_tot)
    hlam_Bmax hstep (bfhGridBox T B_bd ℓ) hU_all E₀
    (bfh_E_cover_of_single_bin (fun i => (hparams i).1) hinv hsum_in hblk_bd)
    (max_le ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _))) hT_min
  rw [steinhausDirichletPoly_second_moment_eq hXQ1 hXQM q] at hloc
  have hN_cast : (N_prod : ℝ) ≤ T ^ (1 / 100 : ℝ) := by simpa [N_prod] using hN_prod
  set G_val : ℝ := (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2)) +
      Real.exp (-5000 * L_2 T)
  have hG_nn : 0 ≤ G_val := by dsimp only [G_val]; positivity
  have hCenv_nn : 0 ≤ C_env := by dsimp only [C_env, C_prod]; have := blkConstBE_nonneg B_max; positivity
  have hQ_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc0_le2 : 1 + 5 * Real.exp (-(bfhDelta T ℓ ⟨0, by omega⟩) ^ 2 / 2) ≤ 2 := by
    have hΔ0 := (hparams ⟨0, by omega⟩).1
    have h3 : Real.exp (-(bfhDelta T ℓ ⟨0, by omega⟩) ^ 2 / 2) ≤ Real.exp (-50) := Real.exp_le_exp.mpr (by nlinarith only [hΔ0])
    have h4 : Real.exp (-50) ≤ 1 / 5 := by
      rw [Real.exp_neg, ← one_div]; have h50 := Real.add_one_le_exp (50 : ℝ)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h50])
    linarith only [h3, h4]
  have henv_main := bfh_multiblockEnv_unified_le (K_0 := 2) (K_m := 1) hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi
    hℓ1 hℓj hjK hu₀ (by norm_num) le_rfl ⟨0, by omega⟩ hM3
    (fun i => 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2))
    (fun i => blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
      (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i))
    (fun _ => by positivity) (fun _ => by unfold blkBumpEps; positivity)
    hc0_le2 hε0_b (fun i hi0 => by simp [Fin.ext_iff, hi0]) (fun i hi0 => (hεrest i hi0).1)
  dsimp only at henv_main
  have hlg_le1 := bfh_lg_err_le_one hT200 hXQ1 hN1 hXQ_le hN_cast
  have hmain_fac : 4 * (1 + C_LG * (((X_Q * N_prod : ℕ) : ℝ) * (N_prod : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * ((X_Q * N_prod : ℕ) : ℝ) * (N_prod : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) +
      (8 / Real.log T) * (1280 * Real.log (2 * (max (X_Q * N_prod) N_prod : ℝ)) +
        ∑ p ∈ primesUpTo (bfhP0 c T), Real.log (p : ℝ) / Real.sqrt (p : ℝ))) ≤ 4 * (20001 + C_LG) := by
    have := mul_le_mul_of_nonneg_left hlg_le1 hCLG.le
    dsimp only at hP0_sum; linarith only [this, hP0_sum]
  have henv_main_nn : 0 ≤ multiblockEnv hℓ1 (bfhBlockS c B_bd T j ℓ) (fun _ => bfhV T δ j) (fun _ => bfhW T δ j)
      (bfhDelta T ℓ) (bfhUmax T B_bd ℓ)
      (fun i => 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2))
      (fun i => blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
        (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i))
      (bfhGridBox T B_bd ℓ) B_max (Real.sqrt ((1 / 16 : ℝ) * L_delta δ)) (Real.sqrt (bfhSigmaSq c T δ ℓ)) u₀ :=
    multiblockEnv_nonneg hℓ1 _ _ _ _ _ _ _ (fun _ => by positivity) (fun _ => by unfold blkBumpEps; positivity) _ hσ₀_pos _ _
  have hpart1 : 4 * (1 + C_LG * (((X_Q * N_prod : ℕ) : ℝ) * (N_prod : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * ((X_Q * N_prod : ℕ) : ℝ) * (N_prod : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) +
      (8 / Real.log T) * (1280 * Real.log (2 * (max (X_Q * N_prod) N_prod : ℝ)) +
        ∑ p ∈ primesUpTo (bfhP0 c T), Real.log (p : ℝ) / Real.sqrt (p : ℝ))) *
      (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
      multiblockEnv hℓ1 (bfhBlockS c B_bd T j ℓ) (fun _ => bfhV T δ j) (fun _ => bfhW T δ j)
        (bfhDelta T ℓ) (bfhUmax T B_bd ℓ)
        (fun i => 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2))
        (fun i => blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
          (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i))
        (bfhGridBox T B_bd ℓ) B_max (Real.sqrt ((1 / 16 : ℝ) * L_delta δ)) (Real.sqrt (bfhSigmaSq c T δ ℓ)) u₀ ≤
      (8 * (20001 + C_LG)) * C_env * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) * G_val := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hmain_fac hQ_nn) henv_main henv_main_nn (by positivity)
    linarith only [h1, show 4 * (20001 + C_LG) * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) * (2 * 1 * C_env * G_val) =
      8 * (20001 + C_LG) * C_env * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) * G_val by ring]
  have hder_env : ∀ m : Fin ℓ,
      multiblockEnv hℓ1 (bfhBlockS c B_bd T j ℓ) (fun _ => bfhV T δ j) (fun _ => bfhW T δ j)
        (bfhDelta T ℓ) (bfhUmax T B_bd ℓ)
        (Function.update (fun i => 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2)) m (800 * (bfhDelta T ℓ m) ^ 12))
        (Function.update (fun i => blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
          (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i)) m
          (blkDerivEps (bfhBlockS c B_bd T j ℓ m) (bfhV T δ j) (bfhW T δ j)
            (bfhDelta T ℓ m) (bfhX c T B_bd ℓ m) (bfhA T ℓ m) (bfhUmax T B_bd ℓ m)))
        (bfhGridBox T B_bd ℓ) B_max (Real.sqrt ((1 / 16 : ℝ) * L_delta δ)) (Real.sqrt (bfhSigmaSq c T δ ℓ)) u₀ ≤
      (800 * (bfhDelta T ℓ m) ^ 12) * (2 * C_env * G_val) := fun m => by
    have hKm1 : 1 ≤ 800 * (bfhDelta T ℓ m) ^ 12 := by
      have : (1 : ℝ) ≤ (bfhDelta T ℓ m) ^ 12 := one_le_pow₀ (by linarith only [(hparams m).1])
      linarith only [this]
    have hupd_c_nn : ∀ i : Fin ℓ, 0 ≤ Function.update (fun i => 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2)) m
        (800 * (bfhDelta T ℓ m) ^ 12) i := fun i => by
      by_cases him : i = m
      · subst him; simp only [Function.update_self]; linarith only [hKm1]
      · simp only [Function.update_of_ne him]; positivity
    have hupd_ε_nn : ∀ i : Fin ℓ, 0 ≤ Function.update (fun i => blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
        (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i)) m
        (blkDerivEps (bfhBlockS c B_bd T j ℓ m) (bfhV T δ j) (bfhW T δ j)
          (bfhDelta T ℓ m) (bfhX c T B_bd ℓ m) (bfhA T ℓ m) (bfhUmax T B_bd ℓ m)) i := fun i => by
      by_cases him : i = m
      · subst him; simp only [Function.update_self]; unfold blkDerivEps; positivity
      · simp only [Function.update_of_ne him]; unfold blkBumpEps; positivity
    by_cases hm0 : m = ⟨0, by omega⟩
    · have h1 := bfh_multiblockEnv_unified_le (K_0 := 800 * (bfhDelta T ℓ m) ^ 12) (K_m := 1)
        hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hℓ1 hℓj hjK hu₀ hKm1 le_rfl m hM3 _ _ hupd_c_nn hupd_ε_nn
        (by rw [← hm0, Function.update_self])
        (by rw [← hm0, Function.update_self]; subst hm0; exact hε0_d)
        (fun i hi0 => by
          have him : i ≠ m := fun h => hi0 (by rw [h, hm0])
          simp only [Function.update_of_ne him, him, ↓reduceIte]; exact le_rfl)
        (fun i hi0 => by
          have him : i ≠ m := fun h => hi0 (by rw [h, hm0])
          simp only [Function.update_of_ne him]; exact (hεrest i hi0).1)
      dsimp only at h1
      have h2 : 800 * (bfhDelta T ℓ m) ^ 12 * 1 * C_env * G_val ≤ 800 * (bfhDelta T ℓ m) ^ 12 * (2 * C_env * G_val) := by
        have : 0 ≤ 800 * (bfhDelta T ℓ m) ^ 12 * (C_env * G_val) := mul_nonneg (by linarith only [hKm1]) (mul_nonneg hCenv_nn hG_nn)
        linarith only [this]
      exact h1.trans h2
    · have h1 := bfh_multiblockEnv_unified_le (K_0 := 2) (K_m := 800 * (bfhDelta T ℓ m) ^ 12)
        hc hB60 hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hℓ1 hℓj hjK hu₀ (by norm_num) hKm1 m hM3 _ _ hupd_c_nn hupd_ε_nn
        (by simp only [Function.update_of_ne (Ne.symm hm0)]; exact hc0_le2)
        (by simp only [Function.update_of_ne (Ne.symm hm0)]; exact hε0_b)
        (fun i _ => by
          by_cases him : i = m
          · subst him; simp only [Function.update_self, ↓reduceIte]; exact le_rfl
          · simp only [Function.update_of_ne him, him, ↓reduceIte]; exact le_rfl)
        (fun i hi0 => by
          by_cases him : i = m
          · subst him; simp only [Function.update_self]; exact (hεrest i hi0).2
          · simp only [Function.update_of_ne him]; exact (hεrest i hi0).1)
      dsimp only at h1
      exact h1.trans_eq (by ring)
  have hpart2 : 4 * (8 / Real.log T) * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) * ∑ m : Fin ℓ,
      (∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
        (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖) *
      multiblockEnv hℓ1 (bfhBlockS c B_bd T j ℓ) (fun _ => bfhV T δ j) (fun _ => bfhW T δ j)
        (bfhDelta T ℓ) (bfhUmax T B_bd ℓ)
        (Function.update (fun i => 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2)) m (800 * (bfhDelta T ℓ m) ^ 12))
        (Function.update (fun i => blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
          (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i)) m
          (blkDerivEps (bfhBlockS c B_bd T j ℓ m) (bfhV T δ j) (bfhW T δ j)
            (bfhDelta T ℓ m) (bfhX c T B_bd ℓ m) (bfhA T ℓ m) (bfhUmax T B_bd ℓ m)))
        (bfhGridBox T B_bd ℓ) B_max (Real.sqrt ((1 / 16 : ℝ) * L_delta δ)) (Real.sqrt (bfhSigmaSq c T δ ℓ)) u₀ ≤
      8 * C_env * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) * G_val := by
    have hlogT_pos : 0 < Real.log T := hLT_pos
    have hsum_le : ∑ m : Fin ℓ,
        (∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
          (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖) *
        multiblockEnv hℓ1 (bfhBlockS c B_bd T j ℓ) (fun _ => bfhV T δ j) (fun _ => bfhW T δ j)
          (bfhDelta T ℓ) (bfhUmax T B_bd ℓ)
          (Function.update (fun i => 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2)) m (800 * (bfhDelta T ℓ m) ^ 12))
          (Function.update (fun i => blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
            (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i)) m
            (blkDerivEps (bfhBlockS c B_bd T j ℓ m) (bfhV T δ j) (bfhW T δ j)
              (bfhDelta T ℓ m) (bfhX c T B_bd ℓ m) (bfhA T ℓ m) (bfhUmax T B_bd ℓ m)))
          (bfhGridBox T B_bd ℓ) B_max (Real.sqrt ((1 / 16 : ℝ) * L_delta δ)) (Real.sqrt (bfhSigmaSq c T δ ℓ)) u₀ ≤
        (∑ m : Fin ℓ, (∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
            (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖) * (800 * (bfhDelta T ℓ m) ^ 12)) *
          (2 * C_env * G_val) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hder_env m) (Finset.sum_nonneg fun p hp => ?_)
      have hpr := (mem_primesUpTo.mp (bfhBlockS_subset_primesUpTo m (Finset.mem_filter.mp hp).1)).2
      have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      positivity
    calc _ ≤ 4 * (8 / Real.log T) * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
          ((∑ m : Fin ℓ, (∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
            (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖) * (800 * (bfhDelta T ℓ m) ^ 12)) *
            (2 * C_env * G_val)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((8 / Real.log T) * ∑ m : Fin ℓ, (∑ p ∈ (bfhBlockS c B_bd T j ℓ m).filter (fun p => bfhP0 c T < p),
            (Real.log (p : ℝ) / Real.sqrt (p : ℝ)) * ‖bfhV T δ j p‖) * (800 * (bfhDelta T ℓ m) ^ 12)) *
          (8 * C_env * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) * G_val) := by ring
      _ ≤ 1 * (8 * C_env * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) * G_val) :=
          mul_le_mul_of_nonneg_right hderiv_sum (by positivity)
      _ = 8 * C_env * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) * G_val := one_mul _
  have hpart1' : 4 * (1 + C_LG * (((X_Q * N_prod : ℕ) : ℝ) * (N_prod : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * ((X_Q * N_prod : ℕ) : ℝ) * (N_prod : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) +
      (8 / Real.log T) * (1280 * Real.log (2 * (max ((X_Q * N_prod : ℕ) : ℝ) (N_prod : ℝ))) +
        ∑ p ∈ primesUpTo (bfhP0 c T), Real.log (p : ℝ) / Real.sqrt (p : ℝ))) *
      (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
      multiblockEnv hℓ1 (bfhBlockS c B_bd T j ℓ) (fun _ => bfhV T δ j) (fun _ => bfhW T δ j)
        (bfhDelta T ℓ) (bfhUmax T B_bd ℓ)
        (fun i => 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2))
        (fun i => blkBumpEps (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j)
          (bfhDelta T ℓ i) (bfhX c T B_bd ℓ i) (bfhA T ℓ i) (bfhUmax T B_bd ℓ i))
        (bfhGridBox T B_bd ℓ) B_max (Real.sqrt ((1 / 16 : ℝ) * L_delta δ)) (Real.sqrt (bfhSigmaSq c T δ ℓ)) u₀ ≤
      (8 * (20001 + C_LG)) * C_env * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) * G_val := by
    simpa [Nat.cast_mul] using hpart1
  exact (hloc.trans (add_le_add hpart1' hpart2)).trans_eq (by ring)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `steinhausDirichletPoly_second_moment_eq` evaluates `qOne` to `1`. -/
example : ∫ ω : SteinhausSpace 2, ‖steinhausDirichletPoly 2 1 qOne ω‖ ^ 2 ∂(steinhausMeasure 2) = 1 := by
  rw [steinhausDirichletPoly_second_moment_eq le_rfl (by norm_num) qOne]; simp [qOne]

end MicroWindow.LargeLambda
