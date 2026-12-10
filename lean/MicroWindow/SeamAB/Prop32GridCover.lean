/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.GlobalTiltAssembly
import MicroWindow.Localization.GridCoverHoeffding
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Constrained Sigma-Grid Cover & Phase Averaging on `G_ℓ^{(j)}(u)`

100% pure-Mathlib grid cover and phase-averaging reduction on `G_ell_j V T δ (m + 1) j u`
(`this-series`, Wave 2A-2):
1. `tailGrid Δ_k τ R_k` & `block1Grid Δ₀ τ a_win`: finite integer grids with exact
   cardinality bounds `≤ 3 * (R_k + 2) * Δ_k` and `≤ 3 * Δ₀`.
2. `Y_block_tail_abs_le_on_G_ell_j`: on `G_ell_j V T δ (m + 1) j u` (with `u ∈ [L_ℓ', U_ℓ']`
   when `m ≥ 1`), every tail block satisfies `|Y_block (k + 2) j T δ t| ≤ 10 * c_bfh (k + 2) T`.
3. `pointwise_bump_cover_on_G_ell_j`: whenever `t ∈ G_ell_j` is `gridCovered` at every block,
   `1 ≤ ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid ..., ∏ i, P_i(Y_i(t) - u_i)`.
4. `exists_good_phase_G_ell_j_cont` & `exists_good_phase_G_ell_j_disc`:
   phase-averaging reduction for BOTH `E_cont T` and `E_disc T` (`≤ 4 ∑∑ E_*[...]`).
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

/-! ## 1. Constrained Tail & Block-1 Integer Grids -/

/-- Finite integer grid covering all `n : ℤ` with `|gridPoint Δ_k τ n| ≤ R_k + 1`. -/
def tailGrid (Δ_k τ R_k : ℝ) : Finset ℤ :=
  (Finset.Icc (⌊-(R_k + 1) / gridStep Δ_k⌋ - 2) (⌈(R_k + 1) / gridStep Δ_k⌉ + 2)).filter
    fun n => |gridPoint Δ_k τ n| ≤ R_k + 1

/-- Finite integer grid covering all `n₀ : ℤ` with `gridPoint Δ₀ τ n₀ ∈ [a_win - 2, a_win]`. -/
def block1Grid (Δ₀ τ a_win : ℝ) : Finset ℤ :=
  (Finset.Icc (⌊(a_win - 2) / gridStep Δ₀⌋ - 2) (⌈a_win / gridStep Δ₀⌉ + 2)).filter
    fun n => gridPoint Δ₀ τ n ∈ Set.Icc (a_win - 2) a_win

lemma gridStep_ge_inv {Δ : ℝ} (hΔ : 0 < Δ) : Δ⁻¹ ≤ gridStep Δ := by
  unfold gridStep
  have h1 : 0 ≤ 6 * Δ ^ (-4 : ℤ) := mul_nonneg (by norm_num) (zpow_nonneg hΔ.le _)
  linarith

lemma inv_gridStep_le {Δ : ℝ} (hΔ : 0 < Δ) : 1 / gridStep Δ ≤ Δ := by
  have hs := gridStep_pos hΔ
  rw [div_le_iff₀ hs]
  have h1 := mul_le_mul_of_nonneg_left (gridStep_ge_inv hΔ) hΔ.le
  rw [mul_inv_cancel₀ hΔ.ne'] at h1
  linarith

lemma mem_tailGrid_of_abs_le {Δ_k τ R_k : ℝ} (hΔ : 0 < Δ_k) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {n : ℤ} (hn : |gridPoint Δ_k τ n| ≤ R_k + 1) :
    n ∈ tailGrid Δ_k τ R_k := by
  have hs : 0 < gridStep Δ_k := gridStep_pos hΔ
  have h1 := abs_le.mp hn
  unfold gridPoint at h1
  have hlo : -(R_k + 1) / gridStep Δ_k ≤ (n : ℝ) + τ := (div_le_iff₀ hs).mpr h1.1
  have hhi : (n : ℝ) + τ ≤ (R_k + 1) / gridStep Δ_k := (le_div_iff₀ hs).mpr h1.2
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hn⟩
  · have hlt : (⌊-(R_k + 1) / gridStep Δ_k⌋ : ℝ) - 2 ≤ (n : ℝ) := by
      linarith [Int.floor_le (-(R_k + 1) / gridStep Δ_k)]
    exact_mod_cast hlt
  · have hlt : (n : ℝ) ≤ (⌈(R_k + 1) / gridStep Δ_k⌉ : ℝ) + 2 := by
      linarith [Int.le_ceil ((R_k + 1) / gridStep Δ_k)]
    exact_mod_cast hlt

lemma mem_block1Grid_of_mem_Icc {Δ₀ τ a_win : ℝ} (hΔ : 0 < Δ₀) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {n : ℤ} (hn : gridPoint Δ₀ τ n ∈ Set.Icc (a_win - 2) a_win) :
    n ∈ block1Grid Δ₀ τ a_win := by
  have hs : 0 < gridStep Δ₀ := gridStep_pos hΔ
  unfold gridPoint at hn
  have hlo : (a_win - 2) / gridStep Δ₀ ≤ (n : ℝ) + τ := (div_le_iff₀ hs).mpr hn.1
  have hhi : (n : ℝ) + τ ≤ a_win / gridStep Δ₀ := (le_div_iff₀ hs).mpr hn.2
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hn⟩
  · have hlt : (⌊(a_win - 2) / gridStep Δ₀⌋ : ℝ) - 2 ≤ (n : ℝ) := by
      linarith [Int.floor_le ((a_win - 2) / gridStep Δ₀)]
    exact_mod_cast hlt
  · have hlt : (n : ℝ) ≤ (⌈a_win / gridStep Δ₀⌉ : ℝ) + 2 := by
      linarith [Int.le_ceil (a_win / gridStep Δ₀)]
    exact_mod_cast hlt

private lemma card_int_Icc_cast_le {a b : ℤ} (hab : a ≤ b) :
    ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
  have hc : ((Finset.Icc a b).card : ℤ) = b + 1 - a := by
    rw [Int.card_Icc]; exact Int.toNat_of_nonneg (by omega)
  have hR : (((Finset.Icc a b).card : ℤ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := congrArg Int.cast hc
  push_cast at hR; linarith

lemma tailGrid_card_le {Δ_k τ R_k : ℝ} (hΔ : 10 ≤ Δ_k) (hR : 0 ≤ R_k) :
    ((tailGrid Δ_k τ R_k).card : ℝ) ≤ 3 * (R_k + 2) * Δ_k := by
  have hΔp : 0 < Δ_k := by linarith
  have hs : 0 < gridStep Δ_k := gridStep_pos hΔp
  have hinv_le := inv_gridStep_le hΔp
  set a : ℤ := ⌊-(R_k + 1) / gridStep Δ_k⌋ - 2
  set b : ℤ := ⌈(R_k + 1) / gridStep Δ_k⌉ + 2
  have hsub : ((tailGrid Δ_k τ R_k).card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hab : a ≤ b := by
    have h1 : (a : ℝ) ≤ (b : ℝ) := by
      dsimp only [a, b]; push_cast
      have hpos : 0 ≤ (R_k + 1) / gridStep Δ_k := by positivity
      have hneg : -(R_k + 1) / gridStep Δ_k ≤ (R_k + 1) / gridStep Δ_k :=
        div_le_div_of_nonneg_right (by linarith) hs.le
      linarith [Int.floor_le (-(R_k + 1) / gridStep Δ_k), Int.le_ceil ((R_k + 1) / gridStep Δ_k)]
    exact_mod_cast h1
  rw [card_int_Icc_cast_le hab] at hsub
  have hfl_gt : -(R_k + 1) / gridStep Δ_k - 1 < (⌊-(R_k + 1) / gridStep Δ_k⌋ : ℝ) := Int.sub_one_lt_floor _
  have hcl_lt : (⌈(R_k + 1) / gridStep Δ_k⌉ : ℝ) < (R_k + 1) / gridStep Δ_k + 1 := Int.ceil_lt_add_one _
  have hdiv_le : (R_k + 1) / gridStep Δ_k ≤ (R_k + 1) * Δ_k := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_le (by linarith)
  have hneg_div : -(R_k + 1) / gridStep Δ_k = -((R_k + 1) / gridStep Δ_k) := by ring
  dsimp only [a, b] at hsub; push_cast at hsub
  nlinarith

lemma block1Grid_card_le {Δ₀ τ a_win : ℝ} (hΔ : 10 ≤ Δ₀) :
    ((block1Grid Δ₀ τ a_win).card : ℝ) ≤ 3 * Δ₀ := by
  have hΔp : 0 < Δ₀ := by linarith
  have hs : 0 < gridStep Δ₀ := gridStep_pos hΔp
  have hinv_le := inv_gridStep_le hΔp
  set a : ℤ := ⌊(a_win - 2) / gridStep Δ₀⌋ - 2
  set b : ℤ := ⌈a_win / gridStep Δ₀⌉ + 2
  have hsub : ((block1Grid Δ₀ τ a_win).card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hab : a ≤ b := by
    have h1 : (a : ℝ) ≤ (b : ℝ) := by
      dsimp only [a, b]; push_cast
      have hle : (a_win - 2) / gridStep Δ₀ ≤ a_win / gridStep Δ₀ :=
        div_le_div_of_nonneg_right (by linarith) hs.le
      linarith [Int.floor_le ((a_win - 2) / gridStep Δ₀), Int.le_ceil (a_win / gridStep Δ₀)]
    exact_mod_cast h1
  rw [card_int_Icc_cast_le hab] at hsub
  have hfl_gt : (a_win - 2) / gridStep Δ₀ - 1 < (⌊(a_win - 2) / gridStep Δ₀⌋ : ℝ) := Int.sub_one_lt_floor _
  have hcl_lt : (⌈a_win / gridStep Δ₀⌉ : ℝ) < a_win / gridStep Δ₀ + 1 := Int.ceil_lt_add_one _
  have hdiff : a_win / gridStep Δ₀ - (a_win - 2) / gridStep Δ₀ = 2 * (1 / gridStep Δ₀) := by ring
  dsimp only [a, b] at hsub; push_cast at hsub
  linarith

/-! ## 2. Tail-Block Bounds & Pointwise Bump Cover on `G_ell_j` -/

/-- Sum of `(c_bfh i T)⁻¹` over `1 ≤ i ≤ ℓ` is `≤ 1 / 2` once `c_bfh ℓ T ≥ 10^5`. -/
lemma sum_inv_c_bfh_le_half {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {T : ℝ} (hL2 : 0 < L_2 T) (hcℓ : 10 ^ 5 ≤ c_bfh ℓ T) :
    ∑ i ∈ Finset.Icc 1 ℓ, (c_bfh i T)⁻¹ ≤ 1 / 2 := by
  have hrew : ∀ i ∈ Finset.Icc 1 ℓ, (c_bfh i T)⁻¹ = (β_j i T) ^ (1 / 90 : ℝ) := fun i _ => by
    unfold c_bfh; rw [Real.rpow_neg (β_j_pos i hL2).le, inv_inv]
  rw [Finset.sum_congr rfl hrew]
  have hgeom := sum_β_j_rpow_le (α := 1 / 90) (by norm_num) hℓ hL2
  have hrat := r_rpow_ratio_le (α := 1 / 90) (by norm_num)
  have hβ_eq : (β_j ℓ T) ^ (1 / 90 : ℝ) = (c_bfh ℓ T)⁻¹ := by
    unfold c_bfh; rw [Real.rpow_neg (β_j_pos ℓ hL2).le, inv_inv]
  have hnn : 0 ≤ (β_j ℓ T) ^ (1 / 90 : ℝ) := Real.rpow_nonneg (β_j_pos ℓ hL2).le _
  have h1 := hgeom.trans (mul_le_mul_of_nonneg_right hrat hnn)
  rw [hβ_eq] at h1
  have hc_inv : (c_bfh ℓ T)⁻¹ ≤ (10 ^ 5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hcℓ
  have h2 : 20000 * (c_bfh ℓ T)⁻¹ ≤ 20000 * (10 ^ 5 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hc_inv (by norm_num)
  norm_num at h2; linarith

/-- Sum of `6 * Δ_i^{-3}` over `i : Fin (m + 1)` is `≤ 1 / 2`. -/
lemma sum_six_Δ_neg3_le_half {C1' T : ℝ} {m : ℕ} (hL2 : 100 ≤ L_2 T) (hC1' : 10 ≤ C1')
    (hc : 1000 ≤ c_bfh (m + 1) T) :
    ∑ i : Fin (m + 1), 6 * (Δ_blk C1' (i.1 + 1) T) ^ (-3 : ℤ) ≤ 1 / 2 := by
  have hrew : ∑ i : Fin (m + 1), 6 * (Δ_blk C1' (i.1 + 1) T) ^ (-3 : ℤ) =
      ∑ i ∈ Finset.Icc 1 (m + 1), 6 * (Δ_blk C1' i T) ^ (-3 : ℤ) := by
    refine Finset.sum_bij (fun i _ => i.1 + 1) ?_ ?_ ?_ ?_
    · intro i _; have hi := i.isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext (by omega)
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hrew]
  exact sum_grid_gap_le_half (by omega) (by linarith) (by nlinarith) hc

/-- On `G_ell_j V T δ (m + 1) j u` (with `u ∈ [L_ℓ', U_ℓ']` when `m ≥ 1`), every tail block
`k : Fin m` (block `i = k.1 + 2`) satisfies `|Y_block (k.1 + 2) (T_j j T) T δ t| ≤ 10 * c_bfh (k.1 + 2) T`. -/
lemma Y_block_tail_abs_le_on_G_ell_j {V T δ u : ℝ} {m j : ℕ} (hmj : m + 1 ≤ j)
    (hT : 1 ≤ T) (hL2 : 0 < L_2 T) (hT1 : 2 ≤ T_j 1 T) (hc : 1 ≤ c_bfh (m + 1) T)
    (hu_mem : 1 ≤ m → u ∈ Set.Icc (L_ell' V (m + 1) T) (U_ell' V (m + 1) T))
    {t : ℝ} (ht : t ∈ G_ell_j V T δ (m + 1) j u) (k : Fin m) :
    |Y_block (k.1 + 2) (T_j j T) T δ t| ≤ 10 * c_bfh (k.1 + 2) T := by
  have hYeq : Y_block (k.1 + 2) (T_j j T) T δ t = S_ell_j (k.1 + 2) j T δ t - S_ell_j (k.1 + 1) j T δ t := by
    have hk := k.isLt
    have h1 := S_ell_j_sub_prev_eq_Y_block (i := k.1 + 2) (j := j) (δ := δ) (by omega) (by omega) hT hL2 hT1 t
    rw [show k.1 + 2 - 1 = k.1 + 1 by omega] at h1; exact h1.symm
  rw [hYeq]
  have hk := k.isLt
  have hprev := ht.1 (k.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  unfold L_ell U_ell at hprev
  have hpred : c_bfh (k.1 + 1) T ≤ 2 * c_bfh (k.1 + 2) T := by
    have h := c_bfh_prev_le_two (i := k.1 + 1) (by omega) hL2
    simpa [Nat.add_assoc] using h
  have hck_ge1 : 1 ≤ c_bfh (k.1 + 2) T := hc.trans (c_bfh_anti (by omega : k.1 + 2 ≤ m + 1) hL2)
  by_cases hlast : k.1 + 2 = m + 1
  · have hm1 : 1 ≤ m := by omega
    have hu := hu_mem hm1
    unfold L_ell' U_ell' at hu
    have hS := ht.2
    rw [← hlast] at hS hu
    exact abs_le.mpr ⟨by linarith [hS.1, hu.1, hprev.2, hpred, hck_ge1],
      by linarith [hS.2, hu.2, hprev.1, hpred, hck_ge1]⟩
  · have hcurr := ht.1 (k.1 + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    unfold L_ell U_ell at hcurr
    exact abs_le.mpr ⟨by linarith [hcurr.1, hprev.2, hpred, hck_ge1],
      by linarith [hcurr.2, hprev.1, hpred, hck_ge1]⟩

/-- **Pointwise Bump-Cover Inequality on `G_ell_j`:**
For any `t ∈ G_ell_j V T δ (m + 1) j u` that is `gridCovered` at every block `i : Fin (m + 1)`
with scalar phase `τ ∈ [0, 1]`,
`1 ≤ ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail), ∏ i, P_i(Y_i(t) - u_i)`. -/
theorem pointwise_bump_cover_on_G_ell_j {V T δ u C1' : ℝ} {m j : ℕ} (hmj : m + 1 ≤ j)
    (hT : 1 ≤ T) (hL2 : 100 ≤ L_2 T) (hT1 : 2 ≤ T_j 1 T)
    (hC1' : 10 ≤ C1') (hc : 10 ^ 5 ≤ c_bfh (m + 1) T)
    (hu_mem : 1 ≤ m → u ∈ Set.Icc (L_ell' V (m + 1) T) (U_ell' V (m + 1) T))
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {t : ℝ} (ht : t ∈ G_ell_j V T δ (m + 1) j u)
    (hcov : ∀ i : Fin (m + 1), gridCovered (Δ_blk C1' (i.1 + 1) T) τ (Y_block (i.1 + 1) (T_j j T) T δ t)) :
    let Δ : Fin (m + 1) → ℝ := fun i => Δ_blk C1' (i.1 + 1) T
    let X : Fin (m + 1) → ℝ := fun i => X_blk C1' (i.1 + 1) T
    let I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
    let a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
    (1 : ℝ) ≤ ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
      (bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
      ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
        (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)) := by
  intro Δ X I_tail a_win
  have hL2p : 0 < L_2 T := by linarith
  have hΔ_ge10 : ∀ i : Fin (m + 1), 10 ≤ Δ i := fun i => by
    dsimp only [Δ, Δ_blk]; split_ifs with h1
    · nlinarith
    · have hi := i.isLt; exact (by norm_num : (10 : ℝ) ≤ 10 ^ 5).trans (hc.trans (c_bfh_anti (by omega : i.1 + 1 ≤ m + 1) hL2p))
  have hX_ge1 : ∀ i : Fin (m + 1), 1 ≤ X i := fun i => by
    dsimp only [X, X_blk]; split_ifs with h1
    · have : (1 : ℝ) ≤ (C1' * L_2 T) ^ 10 := one_le_pow₀ (by nlinarith)
      linarith
    · have hi := i.isLt; have hci : 10 ^ 5 ≤ c_bfh (i.1 + 1) T := hc.trans (c_bfh_anti (by omega : i.1 + 1 ≤ m + 1) hL2p)
      have h1' : (1 : ℝ) ≤ (c_bfh (i.1 + 1) T) ^ 9 := one_le_pow₀ (by linarith)
      have h2' : (1 : ℝ) ≤ 1 + (z_bfh (i.1 + 1) T) ^ 2 := by linarith [sq_nonneg (z_bfh (i.1 + 1) T)]
      nlinarith
  choose n_all hn_all using hcov
  let nt : Fin m → ℤ := fun k => n_all k.succ
  let n0 : ℤ := n_all 0
  have hn0 : Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n0 ∈ Set.Icc 0 (Δ 0)⁻¹ := hn_all 0
  have hnk : ∀ k : Fin m,
      Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (nt k) ∈ Set.Icc 0 (Δ k.succ)⁻¹ :=
    fun k => hn_all k.succ
  have hnt_mem : nt ∈ Fintype.piFinset I_tail := by
    rw [Fintype.mem_piFinset]
    intro k
    have hY := Y_block_tail_abs_le_on_G_ell_j hmj hT hL2p hT1 (by linarith) hu_mem ht k
    have hdiff := hnk k
    have hΔk := hΔ_ge10 k.succ
    have hinv_le1 : (Δ k.succ)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; linarith
    have habs : |gridPoint (Δ k.succ) τ (nt k)| ≤ 10 * c_bfh (k.1 + 2) T + 1 := by
      have h1 := abs_le.mp hY
      exact abs_le.mpr ⟨by linarith [h1.1, hdiff.2, hinv_le1], by linarith [h1.2, hdiff.1]⟩
    exact mem_tailGrid_of_abs_le (by linarith) hτ0 hτ1 habs
  have hn0_mem : n0 ∈ block1Grid (Δ 0) τ (a_win nt) := by
    have hS_sum : S_ell_j (m + 1) j T δ t = Y_block 1 (T_j j T) T δ t + ∑ k : Fin m, Y_block (k.1 + 2) (T_j j T) T δ t := by
      rw [S_ell_j_eq_sum_Y_block (by omega) hmj hT hL2p hT1 t]
      have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_bij (fun i hi => (⟨i - 2, by rw [Finset.mem_Icc] at hi; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_Icc] at hi₁ hi₂
        have := congrArg Fin.val heq; dsimp only at this; omega
      · intro k _; have hk := k.isLt
        exact ⟨k.1 + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · intro i hi; rw [Finset.mem_Icc] at hi; congr 1; dsimp only; omega
    have hsum_inv : (Δ 0)⁻¹ + ∑ k : Fin m, (Δ k.succ)⁻¹ ≤ 1 := by
      have h0 : (Δ 0)⁻¹ ≤ 1 / 10 := by rw [one_div]; exact inv_anti₀ (by norm_num) (hΔ_ge10 0)
      have htail_le : ∑ k : Fin m, (Δ k.succ)⁻¹ ≤ ∑ i ∈ Finset.Icc 1 (m + 1), (c_bfh i T)⁻¹ := by
        have hrew : ∑ k : Fin m, (Δ k.succ)⁻¹ = ∑ i ∈ Finset.Icc 2 (m + 1), (c_bfh i T)⁻¹ := by
          refine Finset.sum_bij (fun k _ => k.1 + 2) ?_ ?_ ?_ ?_
          · intro k _; have hk := k.isLt; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro k₁ _ k₂ _ heq; exact Fin.ext (by omega)
          · intro i hi; rw [Finset.mem_Icc] at hi
            exact ⟨⟨i - 2, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
          · intro k _; dsimp only [Δ, Δ_blk]; simp
        rw [hrew]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
          fun i _ _ => inv_nonneg.mpr (c_bfh_pos i hL2p).le
      linarith [sum_inv_c_bfh_le_half (ℓ := m + 1) (by omega) hL2p hc]
    have h0_lo : Y_block 1 (T_j j T) T δ t - (Δ 0)⁻¹ ≤ gridPoint (Δ 0) τ n0 := by linarith [hn0.2]
    have h0_hi : gridPoint (Δ 0) τ n0 ≤ Y_block 1 (T_j j T) T δ t := by linarith [hn0.1]
    have ht_lo : ∑ k : Fin m, Y_block (k.1 + 2) (T_j j T) T δ t - ∑ k : Fin m, (Δ k.succ)⁻¹ ≤
        ∑ k : Fin m, gridPoint (Δ k.succ) τ (nt k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun k _ => by linarith [(hnk k).2]
    have ht_hi : ∑ k : Fin m, gridPoint (Δ k.succ) τ (nt k) ≤ ∑ k : Fin m, Y_block (k.1 + 2) (T_j j T) T δ t :=
      Finset.sum_le_sum fun k _ => by linarith [(hnk k).1]
    have hin : gridPoint (Δ 0) τ n0 ∈ Set.Icc (a_win nt - 2) (a_win nt) := by
      dsimp only [a_win]
      exact ⟨by linarith [ht.2.1, hS_sum, hsum_inv, h0_lo, ht_lo],
        by linarith [ht.2.2, hS_sum, h0_hi, ht_hi]⟩
    exact mem_block1Grid_of_mem_Icc (by linarith [hΔ_ge10 0]) hτ0 hτ1 hin
  have h1_le_term : (1 : ℝ) ≤ (bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n0) *
      ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
        (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (nt k)) := by
    have h0 : (1 : ℝ) ≤ (bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n0) :=
      bfhBumpSq_ge_one_on_support (hΔ_ge10 0) (hX_ge1 0) hn0
    have ht1 : (1 : ℝ) ≤ ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
        (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (nt k)) := by
      rw [← Finset.prod_const_one]
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun k _ =>
        bfhBumpSq_ge_one_on_support (hΔ_ge10 k.succ) (hX_ge1 k.succ) (hnk k)
    nlinarith
  have hinner_ge := Finset.single_le_sum (f := fun n₀ =>
      (bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
      ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
        (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (nt k)))
    (fun _ _ => mul_nonneg (bfhBumpSq_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => bfhBumpSq_nonneg _ _ _))
    hn0_mem
  have houter_ge := Finset.single_le_sum (f := fun n_tail =>
      ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        (bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
        ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
          (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))
    (fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (bfhBumpSq_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => bfhBumpSq_nonneg _ _ _))
    hnt_mem
  exact h1_le_term.trans (hinner_ge.trans houter_ge)

/-! ## 3. Phase-Averaging Existence for `E_cont` and `E_disc` on `G_ell_j` -/

private lemma continuous_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a r ha ih =>
    have hrew : (fun t => ∏ i ∈ insert a r, f i t) = fun t => f a t * ∏ i ∈ r, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a r)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Icc {ι : Type*} {a b : ℝ} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Icc a b)) :
    IntegrableOn (fun t => ∑ i ∈ s, f i t) (Set.Icc a b) ∧
    ∫ t in Set.Icc a b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in Set.Icc a b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x r hx ih =>
    have hfx := hf x (Finset.mem_insert_self x r)
    have ihr := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hrew : (fun t => ∑ i ∈ insert x r, f i t) = fun t => f x t + ∑ i ∈ r, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [hrew]
    exact ⟨hfx.add ihr.1, by rw [MeasureTheory.integral_add hfx ihr.1, ihr.2, Finset.sum_insert hx]⟩

private lemma G_ell_j_gridCovered_intervalIntegrable {T : ℝ} {m : ℕ} (hT : 1 ≤ T)
    (Δ : Fin (m + 1) → ℝ) (Y : Fin (m + 1) → ℝ → ℝ) (hY_cont : ∀ i, Continuous (Y i))
    (G_fn : ℝ → ℝ) (hG_int : IntegrableOn G_fn (Set.Icc T (2 * T))) (τ : ℝ) :
    IntervalIntegrable (fun t => if ∀ i : Fin (m + 1), gridCovered (Δ i) τ (Y i t)
      then G_fn t else 0) volume T (2 * T) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
  have hmeas_one : ∀ i : Fin (m + 1), MeasurableSet {t : ℝ | gridCovered (Δ i) τ (Y i t)} := fun i => by
    have heq : {t : ℝ | gridCovered (Δ i) τ (Y i t)} =
        ⋃ n : ℤ, {t : ℝ | Y i t - gridPoint (Δ i) τ n ∈ Set.Icc 0 (Δ i)⁻¹} := by
      ext t; simp [gridCovered]
    rw [heq]
    exact MeasurableSet.iUnion fun n => measurableSet_Icc.preimage ((hY_cont i).sub continuous_const).measurable
  have hmeas : MeasurableSet {t : ℝ | ∀ i : Fin (m + 1), gridCovered (Δ i) τ (Y i t)} := by
    have heq : {t : ℝ | ∀ i : Fin (m + 1), gridCovered (Δ i) τ (Y i t)} =
        ⋂ i : Fin (m + 1), {t : ℝ | gridCovered (Δ i) τ (Y i t)} := by ext t; simp
    rw [heq]; exact MeasurableSet.iInter hmeas_one
  exact (hG_int.indicator hmeas).congr (Filter.Eventually.of_forall fun t => by simp [Set.indicator])

private lemma G_ell_j_term_integrableOn {T : ℝ} {m : ℕ}
    (Δ X : Fin (m + 1) → ℝ) (Y : Fin (m + 1) → ℝ → ℝ) (hY_cont : ∀ i, Continuous (Y i))
    (F_wt : ℝ → ℝ) (hF_cont : Continuous F_wt) (τ : ℝ) (n_tail : Fin m → ℤ) (n₀ : ℤ) :
    IntegrableOn (fun t => F_wt t *
      ((bfhBumpSq (Δ 0) (X 0)).eval (Y 0 t - gridPoint (Δ 0) τ n₀) *
        ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval (Y k.succ t - gridPoint (Δ k.succ) τ (n_tail k))))
      (Set.Icc T (2 * T)) :=
  (hF_cont.mul ((((bfhBumpSq (Δ 0) (X 0)).continuous.comp ((hY_cont 0).sub continuous_const))).mul
    (continuous_prod_finset Finset.univ _ fun k _ => (bfhBumpSq (Δ k.succ) (X k.succ)).continuous.comp
      ((hY_cont k.succ).sub continuous_const)))).continuousOn.integrableOn_compact isCompact_Icc

private lemma E_cont_le_four_mul_double_sum {T : ℝ} {ι : Type*} (hT : 0 < T)
    (G_fn G_cov : ℝ → ℝ) (S_out : Finset ι) (S_in : ι → Finset ℤ) (term : ι → ℤ → ℝ → ℝ)
    (hcov_int : IntegrableOn G_cov (Set.Icc T (2 * T)))
    (hterm_int : ∀ a ∈ S_out, ∀ b ∈ S_in a, IntegrableOn (term a b) (Set.Icc T (2 * T)))
    (hphase : ∫ t in T..(2 * T), G_fn t ≤ 4 * ∫ t in T..(2 * T), G_cov t)
    (hpt : ∀ t, G_cov t ≤ ∑ a ∈ S_out, ∑ b ∈ S_in a, term a b t) :
    E_cont T G_fn ≤ 4 * ∑ a ∈ S_out, ∑ b ∈ S_in a, E_cont T (term a b) := by
  have hIcc_eq_Ioc : ∀ f : ℝ → ℝ, ∫ t in Set.Icc T (2 * T), f t = ∫ t in T..(2 * T), f t := fun f => by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hinner : ∀ a ∈ S_out,
      IntegrableOn (fun t => ∑ b ∈ S_in a, term a b t) (Set.Icc T (2 * T)) ∧
      ∫ t in Set.Icc T (2 * T), (∑ b ∈ S_in a, term a b t) =
        ∑ b ∈ S_in a, ∫ t in Set.Icc T (2 * T), term a b t :=
    fun a ha => integral_finset_sum_Icc (S_in a) (term a) (fun b hb => hterm_int a ha b hb)
  have houter := integral_finset_sum_Icc S_out (fun a t => ∑ b ∈ S_in a, term a b t) (fun a ha => (hinner a ha).1)
  have hRHS_eq : ∫ t in Set.Icc T (2 * T), (∑ a ∈ S_out, ∑ b ∈ S_in a, term a b t) =
      ∑ a ∈ S_out, ∑ b ∈ S_in a, ∫ t in Set.Icc T (2 * T), term a b t := by
    rw [houter.2]; exact Finset.sum_congr rfl fun a ha => (hinner a ha).2
  have hmono := MeasureTheory.integral_mono hcov_int houter.1 hpt
  rw [hRHS_eq] at hmono
  unfold E_cont
  rw [hIcc_eq_Ioc G_fn]
  have h1 : (1 / T) * ∫ t in T..(2 * T), G_fn t ≤
      (1 / T) * (4 * ∑ a ∈ S_out, ∑ b ∈ S_in a, ∫ t in Set.Icc T (2 * T), term a b t) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← hIcc_eq_Ioc G_cov] at hphase
    exact hphase.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))
  refine h1.trans_eq ?_
  rw [mul_left_comm (1 / T) 4, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _

/-- **Continuous Phase-Averaging Reduction on `G_ell_j`:**
For any nonnegative continuous weight `F_wt` on `[T, 2T]`, there exists a phase `τ ∈ [0, 1)`
such that `E_cont T (1_{G_ell_j} * F_wt) ≤ 4 * ∑_{n_tail} ∑_{n₀} E_cont T (F_wt * ∏ P_i)`. -/
theorem exists_good_phase_G_ell_j_cont {V T δ u C1' : ℝ} {m j : ℕ} (hmj : m + 1 ≤ j)
    (hT : 1 ≤ T) (hL2 : 100 ≤ L_2 T) (hT1 : 2 ≤ T_j 1 T)
    (hC1' : 10 ≤ C1') (hc : 10 ^ 5 ≤ c_bfh (m + 1) T)
    (hu_mem : 1 ≤ m → u ∈ Set.Icc (L_ell' V (m + 1) T) (U_ell' V (m + 1) T))
    (F_wt : ℝ → ℝ) (hF_nn : ∀ t, 0 ≤ F_wt t) (hF_cont : Continuous F_wt)
    (hG_int : IntegrableOn (fun t => if t ∈ G_ell_j V T δ (m + 1) j u then F_wt t else 0) (Set.Icc T (2 * T))) :
    let Δ : Fin (m + 1) → ℝ := fun i => Δ_blk C1' (i.1 + 1) T
    let X : Fin (m + 1) → ℝ := fun i => X_blk C1' (i.1 + 1) T
    ∃ τ : ℝ, τ ∈ Set.Ico 0 1 ∧
      let I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
      let a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
      E_cont T (fun t => if t ∈ G_ell_j V T δ (m + 1) j u then F_wt t else 0) ≤
        4 * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          E_cont T (fun t => F_wt t *
            ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) := by
  intro Δ X
  have hL2p : 0 < L_2 T := by linarith
  have hΔ_ge10 : ∀ i : Fin (m + 1), 10 ≤ Δ i := fun i => by
    dsimp only [Δ, Δ_blk]; split_ifs with h1
    · nlinarith
    · have hi := i.isLt; exact (by norm_num : (10 : ℝ) ≤ 10 ^ 5).trans (hc.trans (c_bfh_anti (by omega : i.1 + 1 ≤ m + 1) hL2p))
  have hsum_Δ3 := sum_six_Δ_neg3_le_half (m := m) hL2 hC1' (by linarith)
  let G_fn : ℝ → ℝ := fun t => if t ∈ G_ell_j V T δ (m + 1) j u then F_wt t else 0
  have hG_int_Ioc : IntervalIntegrable G_fn volume T (2 * T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hG_int
  let Yfn : Fin (m + 1) → ℝ → ℝ := fun i t => Y_block (i.1 + 1) (T_j j T) T δ t
  have hY_cont : ∀ i : Fin (m + 1), Continuous (Yfn i) := fun i => by
    dsimp only [Yfn]; unfold Y_block
    have hTi : 2 ≤ T_j (i.1 + 1) T := hT1.trans (T_j_mono (by omega : 1 ≤ i.1 + 1) hT hL2p)
    exact continuous_primeBlockSum (B := ⌊T_j (i.1 + 1) T⌋₊)
      (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ T_j (i.1 + 1) T by push_cast; linarith))
      (S_block_subset_primesUpTo (by omega) T) _ _
  have hcov_int : ∀ τ : ℝ,
      IntervalIntegrable (fun t => if ∀ i : Fin (m + 1), gridCovered (Δ i) τ (Yfn i t)
        then G_fn t else 0) volume T (2 * T) :=
    fun τ => G_ell_j_gridCovered_intervalIntegrable hT Δ Yfn hY_cont G_fn hG_int τ
  obtain ⟨τ, hτ, hphase⟩ := phase_averaging_grid_cover_integral (T := T) (U := 2 * T) (by linarith)
    G_fn (fun t => by dsimp only [G_fn]; split_ifs <;> [exact hF_nn t; exact le_rfl]) hG_int_Ioc
    (Nat.succ_pos m) Δ (fun i => by linarith [hΔ_ge10 i]) hsum_Δ3 Yfn hcov_int
  refine ⟨τ, hτ, ?_⟩
  dsimp only
  refine E_cont_le_four_mul_double_sum (by linarith : 0 < T) G_fn
    (fun t => if ∀ i : Fin (m + 1), gridCovered (Δ i) τ (Yfn i t) then G_fn t else 0)
    (Fintype.piFinset fun k : Fin m => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T))
    (fun n_tail => block1Grid (Δ 0) τ (u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)))
    (fun n_tail n₀ t => F_wt t *
      ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
      ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
        (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k))))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp (hcov_int τ))
    (fun n_tail _ n₀ _ => G_ell_j_term_integrableOn Δ X Yfn hY_cont F_wt hF_cont τ n_tail n₀)
    hphase (fun t => ?_)
  split_ifs with hcov
  · dsimp only [G_fn]; split_ifs with htG
    · have h1 := pointwise_bump_cover_on_G_ell_j hmj hT hL2 hT1 hC1' hc hu_mem τ hτ.1 hτ.2.le htG hcov
      have hmul := mul_le_mul_of_nonneg_left h1 (hF_nn t)
      rw [mul_one, Finset.mul_sum] at hmul
      refine hmul.trans_eq (Finset.sum_congr rfl fun n_tail _ => Finset.mul_sum _ _ _)
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hF_nn t) (mul_nonneg (bfhBumpSq_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => bfhBumpSq_nonneg _ _ _))
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (hF_nn t) (mul_nonneg (bfhBumpSq_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => bfhBumpSq_nonneg _ _ _))

/-- **Discrete Phase-Averaging Reduction on `G_ell_j`:**
For any nonnegative weight `F_wt`, there exists `τ ∈ [0, 1)` such that
`E_disc T (1_{G_ell_j} * F_wt) ≤ 4 * ∑_{n_tail} ∑_{n₀} E_disc T (F_wt * ∏ P_i)`. -/
theorem exists_good_phase_G_ell_j_disc {V T δ u C1' : ℝ} {m j : ℕ} (hmj : m + 1 ≤ j)
    (hT : 1 ≤ T) (hL2 : 100 ≤ L_2 T) (hT1 : 2 ≤ T_j 1 T)
    (hC1' : 10 ≤ C1') (hc : 10 ^ 5 ≤ c_bfh (m + 1) T)
    (hu_mem : 1 ≤ m → u ∈ Set.Icc (L_ell' V (m + 1) T) (U_ell' V (m + 1) T))
    (F_wt : ℝ → ℝ) (hF_nn : ∀ t, 0 ≤ F_wt t) :
    let Δ : Fin (m + 1) → ℝ := fun i => Δ_blk C1' (i.1 + 1) T
    let X : Fin (m + 1) → ℝ := fun i => X_blk C1' (i.1 + 1) T
    ∃ τ : ℝ, τ ∈ Set.Ico 0 1 ∧
      let I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
      let a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
      E_disc T (fun t => if t ∈ G_ell_j V T δ (m + 1) j u then F_wt t else 0) ≤
        4 * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
          E_disc T (fun t => F_wt t *
            ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ t - gridPoint (Δ 0) τ n₀) *
            ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
              (Y_block (k.1 + 2) (T_j j T) T δ t - gridPoint (Δ k.succ) τ (n_tail k)))) := by
  intro Δ X
  have hL2p : 0 < L_2 T := by linarith
  have hΔ_ge10 : ∀ i : Fin (m + 1), 10 ≤ Δ i := fun i => by
    dsimp only [Δ, Δ_blk]; split_ifs with h1
    · nlinarith
    · have hi := i.isLt; exact (by norm_num : (10 : ℝ) ≤ 10 ^ 5).trans (hc.trans (c_bfh_anti (by omega : i.1 + 1 ≤ m + 1) hL2p))
  have hsum_Δ3 := sum_six_Δ_neg3_le_half (m := m) hL2 hC1' (by linarith)
  set Zs := (Zeta23.zerosIn_finite T (2 * T)).toFinset
  let wt : ℂ → ℝ := fun ρ =>
    (Zeta23.zeroMult ρ : ℝ) * (if ρ.im ∈ G_ell_j V T δ (m + 1) j u then F_wt ρ.im else 0)
  have hwt_nn : ∀ ρ ∈ Zs, 0 ≤ wt ρ := fun ρ _ =>
    mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> [exact hF_nn _; exact le_rfl])
  obtain ⟨τ, hτ, hphase⟩ := phase_averaging_grid_cover_sum Zs wt hwt_nn (Nat.succ_pos m) Δ
    (fun i => by linarith [hΔ_ge10 i]) hsum_Δ3 (fun i ρ => Y_block (i.1 + 1) (T_j j T) T δ ρ.im)
  refine ⟨τ, hτ, ?_⟩
  set I_tail : Fin m → Finset ℤ := fun k => tailGrid (Δ k.succ) τ (10 * c_bfh (k.1 + 2) T)
  set a_win : (Fin m → ℤ) → ℝ := fun n_tail => u - ∑ k : Fin m, gridPoint (Δ k.succ) τ (n_tail k)
  unfold E_disc
  have hN_nn : (0 : ℝ) ≤ (Zeta23.Ncount T (2 * T) : ℝ) := Nat.cast_nonneg _
  have hpt : ∑ ρ ∈ Zs, (if ∀ i : Fin (m + 1), gridCovered (Δ i) τ (Y_block (i.1 + 1) (T_j j T) T δ ρ.im)
        then wt ρ else 0) ≤
      ∑ ρ ∈ Zs, ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        (Zeta23.zeroMult ρ : ℝ) * (F_wt ρ.im *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ ρ.im - gridPoint (Δ 0) τ n₀) *
          ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
            (Y_block (k.1 + 2) (T_j j T) T δ ρ.im - gridPoint (Δ k.succ) τ (n_tail k)))) := by
    refine Finset.sum_le_sum fun ρ _ => ?_
    split_ifs with hcov
    · dsimp only [wt]; split_ifs with htG
      · have h1 := pointwise_bump_cover_on_G_ell_j hmj hT hL2 hT1 hC1' hc hu_mem τ hτ.1 hτ.2.le htG hcov
        have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg (Zeta23.zeroMult ρ)) (hF_nn ρ.im))
        rw [mul_one, Finset.mul_sum] at hmul
        refine hmul.trans_eq (Finset.sum_congr rfl fun n_tail _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₀ _ => by ring
      · rw [mul_zero]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hF_nn _)
            (mul_nonneg (bfhBumpSq_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => bfhBumpSq_nonneg _ _ _)))
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hF_nn _)
          (mul_nonneg (bfhBumpSq_nonneg _ _ _) (Finset.prod_nonneg fun _ _ => bfhBumpSq_nonneg _ _ _)))
  have hswap : ∑ ρ ∈ Zs, ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        (Zeta23.zeroMult ρ : ℝ) * (F_wt ρ.im *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ ρ.im - gridPoint (Δ 0) τ n₀) *
          ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
            (Y_block (k.1 + 2) (T_j j T) T δ ρ.im - gridPoint (Δ k.succ) τ (n_tail k)))) =
      ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        ∑ ρ ∈ Zs, (Zeta23.zeroMult ρ : ℝ) * (F_wt ρ.im *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ ρ.im - gridPoint (Δ 0) τ n₀) *
          ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
            (Y_block (k.1 + 2) (T_j j T) T δ ρ.im - gridPoint (Δ k.succ) τ (n_tail k)))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n_tail _ => Finset.sum_comm
  have hsum_le : ∑ ρ ∈ Zs, wt ρ ≤
      4 * ∑ n_tail ∈ Fintype.piFinset I_tail, ∑ n₀ ∈ block1Grid (Δ 0) τ (a_win n_tail),
        ∑ ρ ∈ Zs, (Zeta23.zeroMult ρ : ℝ) * (F_wt ρ.im *
          ((bfhBumpSq (Δ 0) (X 0)).eval (Y_block 1 (T_j j T) T δ ρ.im - gridPoint (Δ 0) τ n₀) *
          ∏ k : Fin m, (bfhBumpSq (Δ k.succ) (X k.succ)).eval
            (Y_block (k.1 + 2) (T_j j T) T δ ρ.im - gridPoint (Δ k.succ) τ (n_tail k)))) :=
    hphase.trans (mul_le_mul_of_nonneg_left (hpt.trans_eq hswap) (by norm_num))
  have hdiv := div_le_div_of_nonneg_right hsum_le hN_nn
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun n_tail _ => Finset.sum_div _ _ _

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `tailGrid_card_le` and `block1Grid_card_le` at `Δ = 10, τ = 0, R = 1, a = 0`. -/
example :
    ((tailGrid 10 0 1).card : ℝ) ≤ 3 * (1 + 2) * 10 ∧
    ((block1Grid 10 0 0).card : ℝ) ≤ 3 * 10 :=
  ⟨tailGrid_card_le le_rfl (by norm_num), block1Grid_card_le le_rfl⟩

end MicroWindow.SeamAB
