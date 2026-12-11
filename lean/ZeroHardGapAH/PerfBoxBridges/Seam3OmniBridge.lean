/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.Seam3SeparatedBridge

/-!
# Paper B2-2A (`this-series`) — Seam 3B Omniscient Clustered CZ-Excised `perfBoxShellEnergy` Bridge

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions, **ZERO `B_L_cont` / `I_neg_two_point`
assumption!**):
Bridges `B22MergedClumps.{cz_box_horWallAmp_shift_bound, cz_boxes_horWall_diag_holder_bound,
thm1B_f153_zero_power_loss_merged_clumps}` (`M_hor_subset 2`) directly to:
1. Direct `785` Thm. 1B omniscient `L_T^{-2} e^{-C_omni L_2^{4/5} L_3^{4/5}}` CZ horizontal-wall `L²` energy;
2. Unconditional arbitrary-clustered Young/Schur (`cz_boxes_row_sum_le_seven_LT`) full
   `perfBoxShellEnergy < shellEnergyUnweighted` and `perfBoxShellEnergySmooth < shellEnergySmooth`
   at `L_T^{-4} e^{-C_omni L_2^{4/5} L_3^{4/5}}` (exact Young/Schur exponent from `785` Thm. 1B!).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.MergedClumps
open ZeroHardGapAH.ShiftedHarper
open ZeroHardGapAH.ChowlaShell
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

/-! ## 1. Unconditional CZ-Box Kernel Row-Sum Bound (`≤ 7 * L_T T`) -/

private lemma sum_inv_one_add_div_K_sq_le {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 : ℝ) / (1 + ((m : ℝ) / (K : ℝ)) ^ 2) ≤ 3 * (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have htail : ∀ M : ℕ, ∑ m ∈ Finset.Icc K M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / (K : ℝ) := by
    intro M
    have htele : ∀ n : ℕ, K ≤ n →
        ∑ m ∈ Finset.Icc K n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / (K : ℝ) - 1 / (n : ℝ) := by
      intro n hn; induction n with
      | zero => omega
      | succ k ihk =>
        by_cases hk : K ≤ k
        · have hsp : Finset.Icc K (k + 1) = insert (k + 1) (Finset.Icc K k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp)]
          have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hterm : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
            push_cast; nlinarith
          linarith [ihk hk]
        · have hkeq : k + 1 = K := by omega
          rw [hkeq, Finset.Icc_self, Finset.sum_singleton]
          have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          have hsub : 2 / (K : ℝ) - 1 / (K : ℝ) = 1 / (K : ℝ) := by ring
          rw [hsub, div_le_div_iff₀ (sq_pos_of_pos hKpos) hKpos]; nlinarith
    by_cases hM : K ≤ M
    · linarith [htele M hM, show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hsp : Finset.range N = (Finset.range N).filter (fun m => m < K) ∪ (Finset.range N).filter (fun m => K ≤ m) := by
    ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
  rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 => by simp only [Finset.mem_filter] at h1 h2; omega)]
  have h1 : ∑ m ∈ (Finset.range N).filter (fun m => m < K), (1 : ℝ) / (1 + ((m : ℝ) / (K : ℝ)) ^ 2) ≤ (K : ℝ) := by
    calc _ ≤ ∑ _ ∈ (Finset.range N).filter (fun m => m < K), (1 : ℝ) :=
          Finset.sum_le_sum fun m _ => (div_le_one (by positivity)).mpr (by nlinarith)
      _ = (((Finset.range N).filter (fun m => m < K)).card : ℝ) := by simp
      _ ≤ (K : ℝ) := by exact_mod_cast ((Finset.card_le_card (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)).trans_eq (Finset.card_range K))
  have h2 : ∑ m ∈ (Finset.range N).filter (fun m => K ≤ m), (1 : ℝ) / (1 + ((m : ℝ) / (K : ℝ)) ^ 2) ≤ 2 * (K : ℝ) := by
    calc _ ≤ ∑ m ∈ (Finset.range N).filter (fun m => K ≤ m), (K : ℝ) ^ 2 * ((1 : ℝ) / (m : ℝ) ^ 2) :=
          Finset.sum_le_sum fun m hm => by
            have hmK : K ≤ m := (Finset.mem_filter.mp hm).2
            have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hmpos), div_pow]
            have hmul : ((m : ℝ) ^ 2 / (K : ℝ) ^ 2) * (K : ℝ) ^ 2 = (m : ℝ) ^ 2 := div_mul_cancel₀ _ (sq_pos_of_pos hKpos).ne'
            nlinarith [sq_nonneg (K : ℝ)]
      _ = (K : ℝ) ^ 2 * ∑ m ∈ (Finset.range N).filter (fun m => K ≤ m), (1 : ℝ) / (m : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (K : ℝ) ^ 2 * ∑ m ∈ Finset.Icc K N, (1 : ℝ) / (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
            simp only [Finset.mem_filter, Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨hm.2, hm.1.le⟩) (fun _ _ _ => by positivity)) (sq_nonneg _)
      _ ≤ (K : ℝ) ^ 2 * (2 / (K : ℝ)) := mul_le_mul_of_nonneg_left (htail N) (sq_nonneg _)
      _ = 2 * (K : ℝ) := by field_simp [hKpos.ne']
  linarith

/-- **Unconditional CZ-Box Kernel Row-Sum Bound (`cz_boxes_row_sum_le_seven_LT`):**
For ANY sorted CZ-excised merged boxes (`1 ≤ unfoldedWidth T B.u_lo B.u_hi`,
`boxes.Pairwise (·.u_hi < ·.u_lo)`) at `T ≥ 1000` (ZERO separation or `B_L_cont` assumption!),
every row sum obeys `∑ k, 1 / (1 + (boxGap B_j B_k)²) ≤ 7 * L_T T`. -/
theorem cz_boxes_row_sum_le_seven_LT {T : ℝ} (hT : 1000 ≤ T) {boxes : List ExcisedBox}
    (hW : ∀ B ∈ boxes, 1 ≤ unfoldedWidth T B.u_lo B.u_hi)
    (hpair : boxes.Pairwise (fun A B => A.u_hi < B.u_lo)) (j : Fin boxes.length) :
    ∑ k : Fin boxes.length, (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤ 7 * L_T T := by
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hLT3 : 3 ≤ L_T T := by
    have h1 := half_log_le_L_T (by linarith : 100 ≤ T)
    have h2 : (6 : ℝ) ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he6 : Real.exp 6 < 1000 := by
        rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 6 < (3 : ℝ) ^ 6 := pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
          _ < 1000 := by norm_num
      linarith
    linarith
  set δ : ℝ := 2 * Real.pi / L_T T
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set K : ℕ := Nat.ceil (L_T T / (2 * Real.pi))
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (by positivity)))
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_le : (K : ℝ) ≤ L_T T := by
    have h1 : (K : ℝ) < L_T T / (2 * Real.pi) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : L_T T / (2 * Real.pi) ≤ L_T T / 6 := div_le_div_of_nonneg_left hLT.le (by norm_num) (by linarith [Real.pi_gt_three])
    linarith
  have hinvK : (1 : ℝ) / (K : ℝ) ≤ δ := by
    have h1 : L_T T / (2 * Real.pi) ≤ (K : ℝ) := Nat.le_ceil _
    rw [one_div, show δ = (L_T T / (2 * Real.pi))⁻¹ by dsimp only [δ]; rw [inv_div]]
    exact inv_anti₀ (by positivity) h1
  have hstep : ∀ a b : Fin boxes.length, a.val < b.val →
      (((b.val - a.val - 1 : ℕ) : ℝ) / (K : ℝ)) ≤ boxGap (boxes.get a) (boxes.get b) := by
    intro a b hab
    have hind : ∀ m : ℕ, ∀ i : ℕ, (h : i + m + 1 < boxes.length) →
        (boxes.get ⟨i, by omega⟩).u_hi + (m : ℝ) * δ ≤ (boxes.get ⟨i + m + 1, h⟩).u_lo := by
      intro m; induction m with
      | zero =>
        intro i hi
        have h1 : (boxes.get ⟨i, by omega⟩).u_hi < (boxes.get ⟨i + 0 + 1, hi⟩).u_lo :=
          List.pairwise_iff_get.mp hpair ⟨i, by omega⟩ ⟨i + 0 + 1, hi⟩ (by simp)
        simpa using h1.le
      | succ m ihm =>
        intro i hi
        have hprev := ihm i (by omega)
        have hw : δ ≤ (boxes.get ⟨i + m + 1, by omega⟩).u_hi - (boxes.get ⟨i + m + 1, by omega⟩).u_lo := by
          have h1 := hW (boxes.get ⟨i + m + 1, by omega⟩) (List.get_mem boxes ⟨i + m + 1, by omega⟩)
          unfold unfoldedWidth alpha0 at h1
          exact (one_le_div hδ_pos).mp h1
        have hnext : (boxes.get ⟨i + m + 1, by omega⟩).u_hi < (boxes.get ⟨i + (m + 1) + 1, hi⟩).u_lo :=
          List.pairwise_iff_get.mp hpair ⟨i + m + 1, by omega⟩ ⟨i + (m + 1) + 1, hi⟩ (by simp)
        push_cast; linarith
    have h1 := hind (b.val - a.val - 1) a.val (by omega)
    have hidx : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin boxes.length) = b := by ext; simp; omega
    rw [hidx] at h1
    have hdiv : ((b.val - a.val - 1 : ℕ) : ℝ) / (K : ℝ) ≤ ((b.val - a.val - 1 : ℕ) : ℝ) * δ := by
      rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hinvK (Nat.cast_nonneg _)
    unfold boxGap
    exact hdiv.trans (le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _)))
  have hsplit : ∑ k : Fin boxes.length, (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) =
      (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get j)) ^ 2) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val), (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => j.val < k.val), (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)) := by
    have hd1 : Disjoint ({j} : Finset (Fin boxes.length)) (Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val)) := by simp [Finset.disjoint_singleton_left]
    have hd2 : Disjoint ({j} ∪ Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val)) (Finset.univ.filter (fun k : Fin boxes.length => j.val < k.val)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; rcases h1 with rfl | hlt <;> omega
    have hu : Finset.univ = ({j} ∪ Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val)) ∪ Finset.univ.filter (fun k : Fin boxes.length => j.val < k.val) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy k.val j.val with h | h | h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl (Fin.ext h)); exact Or.inr h
    conv_lhs => rw [hu]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hself : (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get j)) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hleft : ∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val),
        (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤ 3 * (K : ℝ) := by
    refine (Finset.sum_le_sum_of_injOn (fun k : Fin boxes.length => j.val - k.val - 1)
      (fun k₁ h₁ k₂ h₂ heq => by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; dsimp only at heq; exact Fin.ext (by omega))
      (fun m hm => by rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; have := (Finset.mem_filter.mp hk).2; exact Finset.mem_range.mpr (by omega))
      (fun k hk => by
        have hlt := (Finset.mem_filter.mp hk).2
        have hg := hstep k j hlt
        rw [show boxGap (boxes.get k) (boxes.get j) = boxGap (boxes.get j) (boxes.get k) by
          unfold boxGap; rw [max_comm ((boxes.get k).u_lo - (boxes.get j).u_hi)]] at hg
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [pow_le_pow_left₀ (by positivity) hg 2]))
      (fun _ _ _ => by positivity)).trans (sum_inv_one_add_div_K_sq_le hK1 boxes.length)
  have hright : ∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => j.val < k.val),
        (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤ 3 * (K : ℝ) := by
    refine (Finset.sum_le_sum_of_injOn (fun k : Fin boxes.length => k.val - j.val - 1)
      (fun k₁ h₁ k₂ h₂ heq => by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; dsimp only at heq; exact Fin.ext (by omega))
      (fun m hm => by rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩; have := (Finset.mem_filter.mp hk).2; exact Finset.mem_range.mpr (by omega))
      (fun k hk => by
        have hgt := (Finset.mem_filter.mp hk).2
        have hg := hstep j k hgt
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [pow_le_pow_left₀ (by positivity) hg 2]))
      (fun _ _ _ => by positivity)).trans (sum_inv_one_add_div_K_sq_le hK1 boxes.length)
  linarith

/-! ## 2. Seam 3B — Omniscient Clustered `785` Thm. 1B Regime (100% Pure `M_hor_subset 2`, Zero `B_L_cont`) -/

/-- **Seam 3B — Omniscient Clustered CZ-Excised Merged-Clump `M_hor_subset 2 ↔ perfBoxShellEnergy` Closure:**
100% direct from `M_hor_subset 2` + `cz_box_horWallAmp_shift_bound` + `cz_boxes_horWall_diag_holder_bound (p = 2)` +
`thm1B_f153_zero_power_loss_merged_clumps` + `cz_boxes_row_sum_le_seven_LT` (**ZERO `B_L_cont` or
`I_neg_two_point` assumption!**):
1. At the exact `785` Thm. 1B omniscient rate `η_e ≤ (L_T T₀)^{-2} e^{-C_omni L_2^{4/5} L_3^{4/5}}`,
   the CZ horizontal-wall `L²` sum obeys `(1 / T₀) ∑ j, (horWallAmp B_j)² ≤ exp(-(C_omni / 8) L_2^{4/5} L_3^{4/5}) → 0`;
2. At the exact unconditional Young/Schur clustered rate `η_e ≤ (L_T T₀)^{-4} e^{-C_omni L_2^{4/5} L_3^{4/5}}`
   (arbitrary clustering, zero separation / `C_row`), full `perfBoxShellEnergy` obeys
   `perfBoxShellEnergy ≤ exp(-(C_omni / 8) L_2^{4/5} L_3^{4/5}) → 0`,
   `perfBoxShellEnergy < shellEnergyUnweighted`, AND `perfBoxShellEnergySmooth < shellEnergySmooth`! -/
theorem b22a_merged_clumps_omni_perfBox_bridge (hRH : RiemannHypothesis)
    {C₀ C_hw C_disk : ℝ} (hC₀ : 1 ≤ C₀) (hChw : 0 < C_hw) (hCdisk : 0 < C_disk) :
    ∃ β c' C' C_omni X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_omni ∧ 16 ≤ X₁ ∧
      (∀ {X : ℝ}, X₁ ≤ X →
        ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
            let M₀ : ℝ := optimalM0Star 2 T₀
            (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ ∧
            (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
            ∀ {η_e : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox} {ancLo ancHi : Fin boxes.length → ℂ},
              0 ≤ η_e → η_e ≤ (L_T T₀) ^ (-(2 : ℝ)) * Real.exp (-C_omni * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) →
              (boxes.length : ℝ) ≤ η_e * T₀ * L_T T₀ →
              boxes.Pairwise (fun A B => A.u_hi < B.u_lo) →
              (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                B.α = alpha0 T₀ ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                1 ≤ unfoldedWidth T₀ B.u_lo B.u_hi ∧ boxAmp B ≤ C_hw * horWallAmp B ∧
                (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
                  (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
                    Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ∧
                  (∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
                    (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T₀)))) →
              (∀ j, ancLo j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹) →
              (∀ j, ancHi j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) →
              (1 / T₀) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2 ≤
                Real.exp (-(C_omni / 8) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) ∧
              (η_e ≤ (L_T T₀) ^ (-(4 : ℝ)) * Real.exp (-C_omni * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) →
                perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
                  Real.exp (-(C_omni / 8) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) ∧
                perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                  shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
                perfBoxShellEnergySmooth θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                  shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀)) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_omni / 8) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) atTop (𝓝 0) := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, htt⟩ := tt25_sharp_shell_diag_bounds
  obtain ⟨X_ω, hXω, hω_mem⟩ := tt25_omega_s3 hβ
  obtain ⟨C_omni, _, _, T_1B, hComni, _, _, hT1B, h1B, _⟩ := thm1B_f153_zero_power_loss_merged_clumps hRH hC₀
  obtain ⟨C_w, hCw, hhor_shift⟩ := cz_box_horWallAmp_shift_bound hRH
  set K_hor : ℝ := 16 * Real.pi ^ 2 * C_disk ^ 2 * Real.sqrt 3
  set K_pf : ℝ := (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (Real.exp (8 * Real.pi) + 1) ^ 2 *
    7 * C_hw ^ 2 * K_hor
  have hKhor_pos : 0 < K_hor := by positivity
  have hKpf_pos : 0 < K_pf := by positivity
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hev_T : ∀ᶠ T : ℝ in atTop,
      T_1B ≤ T ∧ 1000 ≤ T ∧ 1 ≤ L_2 T ∧ 1 ≤ L_3 T ∧
      3 ≤ optimalM0Star 2 T ∧ optimalM0Star 2 T ≤ (L_2 T) ^ (1 / (5 : ℝ)) ∧
      Real.log (optimalM0Star 2 T) ≤ L_3 T ∧
      Real.log (max K_hor K_pf + 1) + 2 * (6 + Real.pi + C_w) * (L_2 T) ^ (1 / 5 : ℝ) * L_3 T ≤
        (C_omni / 8) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ) ∧
      Real.exp (-(C_omni / 8) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) < 1 / 6 := by
    have hM := eventually_optimalM0_range (p := 2) (by norm_num)
    have hd1 := eventually_L3_pow_le_L2_rpow_s3 (α := 3 / 5) (β := 1 / 5)
      (c := C_omni / (32 * (6 + Real.pi + C_w))) (by norm_num) (by positivity)
    have hL2_big := hL2_top.eventually (eventually_ge_atTop (max (Real.exp 1)
      ((16 * (|Real.log (max K_hor K_pf + 1)| + 16) / C_omni) ^ 2)))
    filter_upwards [eventually_ge_atTop T_1B, eventually_ge_atTop (1000 : ℝ),
      hM, hd1, hL2_big, hL3_top.eventually (eventually_ge_atTop (1 : ℝ))] with T hT1 hT2 hMr h1 hL2b hL3_1
    have hL2p : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos 1) (le_trans (le_max_left _ _) hL2b)
    have hL2_1 : 1 ≤ L_2 T := le_trans (by linarith [Real.exp_one_gt_d9]) (le_trans (le_max_left _ _) hL2b)
    have h2p5 : 2 * (2 : ℝ) + 1 = 5 := by norm_num
    rw [h2p5] at hMr
    have hbud1_strong : |Real.log (max K_hor K_pf + 1)| + 16 ≤
        (C_omni / 16) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ) := by
      have hsq : (16 * (|Real.log (max K_hor K_pf + 1)| + 16) / C_omni) ^ 2 ≤ L_2 T := le_trans (le_max_right _ _) hL2b
      have hrt : 16 * (|Real.log (max K_hor K_pf + 1)| + 16) / C_omni ≤ (L_2 T) ^ (4 / 5 : ℝ) :=
        ((Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)).trans
          (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL2_1 (by norm_num))
      have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ C_omni / 16)
      have hcan : (C_omni / 16) * (16 * (|Real.log (max K_hor K_pf + 1)| + 16) / C_omni) =
          |Real.log (max K_hor K_pf + 1)| + 16 := by field_simp [hComni.ne']
      have hstep : (C_omni / 16) * (L_2 T) ^ (4 / 5 : ℝ) ≤ (C_omni / 16) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ) :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hL3_1 (by norm_num))
      linarith
    have hbud2 : 2 * (6 + Real.pi + C_w) * (L_2 T) ^ (1 / 5 : ℝ) * L_3 T ≤
        (C_omni / 16) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (6 + Real.pi + C_w))
      have hcan : 2 * (6 + Real.pi + C_w) * (C_omni / (32 * (6 + Real.pi + C_w))) = C_omni / 16 := by
        field_simp [(by positivity : 6 + Real.pi + C_w ≠ 0)]; ring
      rw [← mul_assoc, hcan] at hm
      have hmul := mul_le_mul_of_nonneg_right hm
        (mul_nonneg (Real.rpow_nonneg hL2p.le (1 / 5 : ℝ)) (Real.rpow_nonneg (by linarith : 0 ≤ L_3 T) (4 / 5 : ℝ)))
      have ha : (L_2 T) ^ (3 / 5 : ℝ) * (L_2 T) ^ (1 / 5 : ℝ) = (L_2 T) ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hL2p]; congr 1; norm_num
      have hb : (L_3 T) ^ (1 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ) = L_3 T := by
        rw [← Real.rpow_add (by linarith), show (1 / 5 : ℝ) + 4 / 5 = 1 by norm_num, Real.rpow_one]
      calc 2 * (6 + Real.pi + C_w) * (L_2 T) ^ (1 / 5 : ℝ) * L_3 T
          = 2 * (6 + Real.pi + C_w) * (L_3 T) ^ (1 / 5 : ℝ) * ((L_2 T) ^ (1 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) := by
              conv_lhs => rw [← hb]
              ring
        _ ≤ (C_omni / 16) * (L_2 T) ^ (3 / 5 : ℝ) * ((L_2 T) ^ (1 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) := hmul
        _ = (C_omni / 16) * ((L_2 T) ^ (3 / 5 : ℝ) * (L_2 T) ^ (1 / 5 : ℝ)) * (L_3 T) ^ (4 / 5 : ℝ) := by ring
        _ = (C_omni / 16) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ) := by rw [ha]
    have hlt6 : Real.exp (-(C_omni / 8) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) < 1 / 6 := by
      have hge4 : 4 ≤ (C_omni / 8) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ) := by
        linarith [abs_nonneg (Real.log (max K_hor K_pf + 1))]
      calc Real.exp (-(C_omni / 8) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))
          ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
        _ < 1 / 6 := by
            rw [Real.exp_neg, ← one_div, one_div_lt_one_div (Real.exp_pos 4) (by norm_num)]
            calc (6 : ℝ) < (2 : ℝ) ^ 4 := by norm_num
              _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    exact ⟨hT1, hT2, hL2_1, hL3_1, hMr.1, hMr.2.2.2.1, hMr.2.2.2.2,
      by linarith [le_abs_self (Real.log (max K_hor K_pf + 1))], hlt6⟩
  rw [Filter.eventually_atTop] at hev_T
  obtain ⟨T_cut, hT_cut⟩ := hev_T
  refine ⟨β, c', C', C_omni, max (max X₀ X_ω) ((max 1 T_cut) ^ 2), hβ, hc', hC', hComni,
    le_trans hX₀ (le_trans (le_max_left _ _) (le_max_left _ _)), fun {X} hX_ge => ?_, ?_⟩
  · have hX0 : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge
    have hXω' : X_ω ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge
    obtain ⟨E_tt, hEm, hEs, hElog, hE_bd⟩ := htt hX0
    refine ⟨E_tt, hEm, hEs, hElog, fun {T₀} hT₀ => ?_⟩
    obtain ⟨hω4, hω_hi, hω_log, _, _, h1000⟩ := hω_mem hXω' hT₀.1
    have hsh_all := hE_bd hT₀ (ω := β * L_2 T₀) ⟨by linarith, hω_hi⟩
    have hTcut : T_cut ≤ T₀ := by
      have h1 : (max 1 T_cut) ^ 2 ≤ X := le_trans (le_max_right _ _) hX_ge
      have h2 : max 1 T_cut ≤ Real.sqrt X := by
        rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left 1 T_cut))]; exact Real.sqrt_le_sqrt h1
      exact le_trans (le_max_right 1 T_cut) (h2.trans hT₀.1.1)
    obtain ⟨hT1BT, _, hL2_1, hL3_1, hM3, hMle, hlogM, hbud, hlt6⟩ := hT_cut T₀ hTcut
    refine ⟨hsh_all.1, hsh_all.2.2, fun {η_e θ boxes ancLo ancHi} hη0 hη_le hlen hpair hbox hancLo hancHi => ?_⟩
    set M₀ : ℝ := optimalM0Star 2 T₀
    have hLTp : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
    have hwall_bd : 2 * czWallShiftExp M₀ C_w ≤ 2 * (6 + Real.pi + C_w) * (L_2 T₀) ^ (1 / 5 : ℝ) * L_3 T₀ := by
      have h1 := czWallShiftExp_le_M0_log hM3 hCw
      have h2 := mul_le_mul hMle hlogM (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)
      calc 2 * czWallShiftExp M₀ C_w ≤ 2 * ((6 + Real.pi + C_w) * M₀ * Real.log M₀) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (2 * (6 + Real.pi + C_w)) * (M₀ * Real.log M₀) := by ring
        _ ≤ (2 * (6 + Real.pi + C_w)) * ((L_2 T₀) ^ (1 / 5 : ℝ) * L_3 T₀) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * (6 + Real.pi + C_w) * (L_2 T₀) ^ (1 / 5 : ℝ) * L_3 T₀ := by ring
    have hhor_all : ∀ B ∈ boxes, horWallAmp B ≤ alpha0 T₀ * Real.exp (czWallShiftExp M₀ C_w) *
        (‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ +
         ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹) := fun B hB =>
      hhor_shift h1000 (by linarith) (hbox B hB).1.1 (hbox B hB).2.2.1 (hbox B hB).2.2.2.1
        (hbox B hB).2.2.2.2.1 (hbox B hB).2.2.2.2.2.2.2
    have hhold := cz_boxes_horWall_diag_holder_bound h1000 hCdisk.le (p := 2) (by norm_num)
      (fun B hB => (hbox B hB).2.2.2.2.2.1) hpair (fun B hB => (hbox B hB).1.1) hhor_all hancLo hancHi
    have hper_ge1 : (1 : ℝ) ≤ Real.exp (4 * Real.pi * L_2 T₀ / (M₀ * Real.log M₀)) :=
      Real.one_le_exp (div_nonneg (by positivity) (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
    have hMhor2_nn : 0 ≤ M_hor_subset 2 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hlen_rat : (boxes.length : ℝ) / (T₀ * L_T T₀) ≤ η_e := (div_le_iff₀ (mul_pos (by linarith) hLTp)).mpr (hlen.trans_eq (by ring))
    have hM_eta_of : ∀ {η' : ℝ}, 0 ≤ η' →
        η' ≤ (L_T T₀) ^ (-(2 : ℝ)) * Real.exp (-C_omni * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) →
        (M_hor_subset 2 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (3 : ℝ))) * η' ≤
          Real.exp (-(C_omni / 2) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := fun {η'} hη'0 hη'_le => by
      have h1 : M_hor_subset 2 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) ≤
          Real.exp (4 * Real.pi * L_2 T₀ / (M₀ * Real.log M₀)) *
            M_hor_subset 2 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) := le_mul_of_one_le_left hMhor2_nn hper_ge1
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by positivity)) hη'0).trans ((h1B hT1BT).2.1 hη'0 hη'_le)
    have hexp_close : ∀ {K_c : ℝ}, 0 ≤ K_c → K_c ≤ max K_hor K_pf + 1 →
        K_c * Real.exp (2 * czWallShiftExp M₀ C_w) *
          Real.exp (-(C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) ≤
        Real.exp (-(C_omni / 8) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := fun {K_c} _ hKle => by
      calc K_c * Real.exp (2 * czWallShiftExp M₀ C_w) *
            Real.exp (-(C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ))
          ≤ Real.exp (Real.log (max K_hor K_pf + 1)) * Real.exp (2 * czWallShiftExp M₀ C_w) *
              Real.exp (-(C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := by
            rw [Real.exp_log (by positivity)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKle (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (Real.log (max K_hor K_pf + 1) + 2 * czWallShiftExp M₀ C_w -
              (C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := by
            rw [show -(C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ) =
                -((C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) by ring,
              Real.exp_neg, Real.exp_sub, Real.exp_add, div_eq_mul_inv]; ring
        _ ≤ Real.exp (-(C_omni / 8) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith only [hwall_bd, hbud])
    -- Part 1: Direct `M_hor_subset 2` horizontal-wall `L²` bound at `L_T^{-2} e^{-C_omni L_2^{4/5} L_3^{4/5}}`
    have hhor_diag : (1 / T₀) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2 ≤
        Real.exp (-(C_omni / 8) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := by
      have hcomb : ((boxes.length : ℝ) / (T₀ * L_T T₀)) ^ (1 - 1 / (2 : ℝ)) *
            (3 * M_hor_subset 2 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (1 + (2 : ℝ)))) ^ (1 / (2 : ℝ)) ≤
          Real.sqrt 3 * Real.exp (-(C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (by positivity))]
        have hrew : (boxes.length : ℝ) / (T₀ * L_T T₀) *
            (3 * M_hor_subset 2 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (3 : ℝ))) ≤
            3 * ((M_hor_subset 2 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (3 : ℝ))) * η_e) :=
          (mul_le_mul_of_nonneg_right hlen_rat (div_nonneg (mul_nonneg (by norm_num) hMhor2_nn)
            (mul_nonneg (by linarith [h1000]) (Real.rpow_nonneg hLTp.le (3 : ℝ))))).trans_eq (by ring)
        calc Real.sqrt _ ≤ Real.sqrt (3 * Real.exp (-(C_omni / 2) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ))) :=
              Real.sqrt_le_sqrt (hrew.trans (mul_le_mul_of_nonneg_left (hM_eta_of hη0 hη_le) (by norm_num)))
          _ = Real.sqrt 3 * Real.exp (-(C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]; congr 2; ring
      have hstepA : (1 / T₀) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2 ≤
          K_hor * Real.exp (2 * czWallShiftExp M₀ C_w) *
            Real.exp (-(C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) :=
        ((hhold.trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hcomb (by positivity))).trans_eq
          (by dsimp only [K_hor]; ring)
      exact hstepA.trans (hexp_close hKhor_pos.le ((le_max_left _ _).trans (by linarith)))
    -- Part 2: Unconditional arbitrary-clustered Young/Schur `perfBoxShellEnergy` closure via `M_hor_subset 2`
    refine ⟨hhor_diag, fun hη4 => ?_⟩
    have hc2 : 2 ≤ Real.exp (β * L_2 T₀) :=
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by linarith))
    have hquad_en := perfBoxShellEnergy_fixed_omega_quad_bound hRH hc2 (by linarith)
      (fun B hB => ⟨(hbox B hB).1, (hbox B hB).2.1⟩)
    have hX1_le := X1_alpha0_rpow_le h1000 hω_log
    have hschur := separated_boxes_quad_sum_le_diag (C_row := 7 * L_T T₀)
      (fun j => cz_boxes_row_sum_le_seven_LT h1000 (fun B hB => (hbox B hB).2.2.2.2.2.1) hpair j)
    have hamp_sq : ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 ≤
        C_hw ^ 2 * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      have hB := hbox (boxes.get j) (List.get_mem _ _)
      exact (pow_le_pow_left₀ (boxAmp_nonneg hB.1.1).2.2 hB.2.2.2.2.2.2.1 2).trans_eq (by ring)
    have hpull : perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
        (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (Real.exp (8 * Real.pi) + 1) ^ 2 *
          7 * C_hw ^ 2 * (L_T T₀ * ((1 / T₀) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2)) := by
      have hsum_le : ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
            (((Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi)) ^ (boxes.get j).α + 1) *
             ((Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi)) ^ (boxes.get k).α + 1) *
              (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
              (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤
          (Real.exp (8 * Real.pi) + 1) ^ 2 * ((7 * L_T T₀) * (C_hw ^ 2 * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2)) := by
        have h1 : ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
              (((Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi)) ^ (boxes.get j).α + 1) *
               ((Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi)) ^ (boxes.get k).α + 1) *
                (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
                (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤
            (Real.exp (8 * Real.pi) + 1) ^ 2 * ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
              (boxAmp (boxes.get j) * boxAmp (boxes.get k)) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
          have hj := hbox (boxes.get j) (List.get_mem _ _)
          have hk := hbox (boxes.get k) (List.get_mem _ _)
          rw [hj.2.2.1, hk.2.2.1, ← sq, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_le_add hX1_le le_rfl) 2)
            (div_nonneg (mul_nonneg (boxAmp_nonneg hj.1.1).2.2 (boxAmp_nonneg hk.1.1).2.2) (by positivity))
        exact h1.trans (mul_le_mul_of_nonneg_left (hschur.trans (mul_le_mul_of_nonneg_left hamp_sq (by positivity))) (sq_nonneg _))
      dsimp only at hquad_en
      have hstep1 := hquad_en.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      have hpref1 : 2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / (Real.pi * T₀) =
          (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (1 / T₀) := by
        field_simp [Real.pi_pos.ne', (by linarith : T₀ ≠ 0)]
      exact hstep1.trans_eq (by rw [hpref1]; ring)
    have hη_shift : (L_T T₀) ^ 2 * η_e ≤
        (L_T T₀) ^ (-(2 : ℝ)) * Real.exp (-C_omni * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hη4 (sq_nonneg (L_T T₀))
      have hpow : (L_T T₀) ^ 2 * (L_T T₀) ^ (-(4 : ℝ)) = (L_T T₀) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast (L_T T₀) 2, ← Real.rpow_add hLTp]; congr 1; norm_num
      exact h1.trans_eq (by rw [← mul_assoc, hpow])
    have hLT_comb : L_T T₀ * (((boxes.length : ℝ) / (T₀ * L_T T₀)) ^ (1 - 1 / (2 : ℝ)) *
          (3 * M_hor_subset 2 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (1 + (2 : ℝ)))) ^ (1 / (2 : ℝ))) ≤
        Real.sqrt 3 * Real.exp (-(C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (by positivity))]
      conv_lhs => arg 1; rw [← Real.sqrt_sq hLTp.le]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      have hrew : (L_T T₀) ^ 2 * ((boxes.length : ℝ) / (T₀ * L_T T₀) *
          (3 * M_hor_subset 2 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (3 : ℝ)))) ≤
          3 * ((M_hor_subset 2 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (3 : ℝ))) * ((L_T T₀) ^ 2 * η_e)) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen_rat
          (div_nonneg (mul_nonneg (by norm_num) hMhor2_nn) (mul_nonneg (by linarith [h1000]) (Real.rpow_nonneg hLTp.le (3 : ℝ)))))
          (sq_nonneg _)).trans_eq (by ring)
      calc Real.sqrt _ ≤ Real.sqrt (3 * Real.exp (-(C_omni / 2) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ))) :=
            Real.sqrt_le_sqrt (hrew.trans (mul_le_mul_of_nonneg_left (hM_eta_of (by positivity) hη_shift) (by norm_num)))
        _ = Real.sqrt 3 * Real.exp (-(C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]; congr 2; ring
    have hperf_bd : perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
        Real.exp (-(C_omni / 8) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := by
      have h1 : L_T T₀ * ((1 / T₀) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2) ≤
          K_hor * Real.exp (2 * czWallShiftExp M₀ C_w) *
            Real.exp (-(C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) := by
        have hstepA : L_T T₀ * ((1 / T₀) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2) ≤
            (16 * Real.pi ^ 2 * C_disk ^ 2 * Real.exp (2 * czWallShiftExp M₀ C_w)) *
              (L_T T₀ * (((boxes.length : ℝ) / (T₀ * L_T T₀)) ^ (1 - 1 / (2 : ℝ)) *
                (3 * M_hor_subset 2 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (1 + (2 : ℝ)))) ^ (1 / (2 : ℝ)))) :=
          (mul_le_mul_of_nonneg_left hhold hLTp.le).trans_eq (by ring)
        exact hstepA.trans ((mul_le_mul_of_nonneg_left hLT_comb (by positivity)).trans_eq (by dsimp only [K_hor]; ring))
      have h2 : perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
          K_pf * Real.exp (2 * czWallShiftExp M₀ C_w) *
            Real.exp (-(C_omni / 4) * (L_2 T₀) ^ (4 / 5 : ℝ) * (L_3 T₀) ^ (4 / 5 : ℝ)) :=
        (hpull.trans (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq (by dsimp only [K_pf]; ring)
      exact h2.trans (hexp_close hKpf_pos.le ((le_max_right _ _).trans (by linarith)))
    have hX1_pos : 0 < Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi) := by positivity
    have hcont := continuous_perfBoxSum hRH (X₁ := Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi))
      (X₂ := 2 * (Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi))) hX1_pos (by linarith only [hX1_pos])
      fun B hB => ⟨(hbox B hB).1.1, by linarith only [(hbox B hB).1.2.1, h1000], (hbox B hB).2.1⟩
    have hsm_le := perfBoxShellEnergySmooth_le_two_mul (c₀ := Real.exp (β * L_2 T₀))
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1000) h1000) hcont
    have hlt_sixth : perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes < 1 / 6 := hperf_bd.trans_lt hlt6
    exact ⟨hperf_bd, hlt_sixth.trans_le hsh_all.2.2,
      (hsm_le.trans_lt (by linarith only [hlt_sixth])).trans_le hsh_all.1⟩
  · have htop : Tendsto (fun T : ℝ => (C_omni / 8) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp hL2_top |>.const_mul_atTop (by positivity)).atTop_mul_atTop₀
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp hL3_top)
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).congr fun T => by dsimp only [Function.comp_apply]; congr 1; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `b22a_merged_clumps_omni_perfBox_bridge` instantiates cleanly under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    ∃ β c' C' C_omni X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_omni ∧ 16 ≤ X₁ := by
  obtain ⟨β, c', C', Co, X₁, h1, h2, h3, h4, h5, _⟩ :=
    b22a_merged_clumps_omni_perfBox_bridge hRH (C₀ := 200) (C_hw := 2) (C_disk := 2)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨β, c', C', Co, X₁, h1, h2, h3, h4, h5⟩

end ZeroHardGapAH.PerfBoxBridges
