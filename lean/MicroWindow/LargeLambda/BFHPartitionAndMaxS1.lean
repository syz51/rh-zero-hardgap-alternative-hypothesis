/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHSec4Defs
import Mathlib.Tactic

/-!
# companion Pillar B — Range-2 Event Partition & `max |S_1^{(m)}|` Tail (`BFHPartitionAndMaxS1`)
100% pure-Mathlib (`Bucket B = 0`) foundation for BFH Range-2: lock-step `(4.3)`–`(4.5)`
relations, `bfh_range2_set_partition`, and `bfh_max_S1_tail_{cont,disc}`.
-/
set_option autoImplicit false
open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.SeamC HardGapBarrier1.HadamardBFH
namespace MicroWindow.LargeLambda
noncomputable section

/-! ## 1. Lock-Step Envelope Relations & Range-2 Set Partition -/

lemma c_bfh_prev_le_two_mul {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {T : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    c_bfh (ℓ - 1) T ≤ 2 * c_bfh ℓ T := by
  have hb_pos := beta_j_pos (j := ℓ - 1) hT
  have hstep : beta_j ℓ T = (101 / 100 : ℝ) * beta_j (ℓ - 1) T := by
    have h := beta_j_succ (j := ℓ - 1) (by omega) T
    rwa [show ℓ - 1 + 1 = ℓ by omega] at h
  have hc_eq : c_bfh ℓ T = (101 / 100 : ℝ) ^ (-(1 / 90 : ℝ)) * c_bfh (ℓ - 1) T := by
    unfold c_bfh; rw [hstep, Real.mul_rpow (by norm_num) hb_pos.le]
  have hpow_le : (101 / 100 : ℝ) ^ (1 / 90 : ℝ) ≤ 2 := by
    calc (101 / 100 : ℝ) ^ (1 / 90 : ℝ) ≤ (101 / 100 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 101 / 100 := Real.rpow_one _
      _ ≤ 2 := by norm_num
  have hinv_ge : (1 / 2 : ℝ) ≤ (101 / 100 : ℝ) ^ (-(1 / 90 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
  have hc_nn : 0 ≤ c_bfh (ℓ - 1) T := (c_bfh_pos_and_anti (i := ℓ - 1) le_rfl hT).1.le
  rw [hc_eq]; nlinarith only [hinv_ge, hc_nn]

/-- On `G_{ℓ-1} ∩ A_ℓ` (`2 ≤ ℓ ≤ K`), every `j ∈ Icc ℓ K` satisfies `S_ℓ^{(j)} ∈ [L_ℓ', U_ℓ']`. -/
lemma G_ell_inter_A_ell_mem_Icc_prime {V T δ θ : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    {ℓ j : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    {t : ℝ} (htG : t ∈ G_ell V T δ θ (ℓ - 1)) (htA : t ∈ A_ell V T δ θ ℓ) :
    S_ell_j ℓ j T δ t ∈ Set.Icc (L_ell' V ℓ T) (U_ell' V ℓ T) := by
  have hprev := htG (ℓ - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) j (Finset.mem_Icc.mpr ⟨by omega, hjK⟩)
  have hinc := abs_le.mp (htA j (Finset.mem_Icc.mpr ⟨hℓj, hjK⟩))
  have hc2 := c_bfh_prev_le_two_mul hℓ2 hT
  have hc_pos := (c_bfh_pos_and_anti (i := ℓ) le_rfl hT).1
  unfold L_ell U_ell at hprev
  unfold L_ell' U_ell'
  exact ⟨by linarith only [hprev.1, hinc.1, hc2, hc_pos], by linarith only [hprev.2, hinc.2, hc2, hc_pos]⟩

/-- BFH `(4.3)` corollary: `G_{ℓ-1} ∩ {S_ℓ^{(j)} < L_ℓ'} ⊆ G_{ℓ-1} ∩ A_ℓ^c` (`2 ≤ ℓ ≤ j ≤ K`). -/
lemma G_ell_inter_lt_L_ell'_subset_Ac {V T δ θ : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    {ℓ j : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T) :
    G_ell V T δ θ (ℓ - 1) ∩ {t | S_ell_j ℓ j T δ t < L_ell' V ℓ T} ⊆
      G_ell V T δ θ (ℓ - 1) ∩ (A_ell V T δ θ ℓ)ᶜ := by
  intro t ⟨htG, htLt⟩
  refine ⟨htG, fun htA => ?_⟩
  have hmem := G_ell_inter_A_ell_mem_Icc_prime hT hℓ2 hℓj hjK htG htA
  have hlt : S_ell_j ℓ j T δ t < L_ell' V ℓ T := htLt
  linarith only [hlt, hmem.1]

/-- **BFH Range-2 Set Partition (`bfh_range2_set_partition`):**
Covers `{t | V < W_delta δ t}` by:
1. Extreme `|S_1^{(m)}| > C_0 L_2 T` (`bfh_max_S1_tail_*`),
2. `{V < W_δ} ∩ G_K` (BFH Lem. 6.5),
3. `⋃_{ℓ=2}^K (G_{ℓ-1} ∩ A_ℓ^c)` (BFH Lem. 6.1),
4. Upper barrier `{∃ j, S_1^{(j)} > U_1} ∪ ⋃_{ℓ=2}^K (G_{ℓ-1} ∩ A_ℓ ∩ {∃ j ≥ ℓ, S_ℓ^{(j)} > U_ℓ})` (BFH Lem. 6.2),
5. Lower-barrier integer unit bins `{V < W_δ} ∩ G_ℓ^{(j)}(k)` matching `this-series` Prop. 3.4. -/
theorem bfh_range2_set_partition {V T δ θ C_0 : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    {t | V < W_delta δ t} ⊆
      {t | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|} ∪
      ({t | V < W_delta δ t} ∩ G_ell V T δ θ (K_bfh θ T)) ∪
      (⋃ ℓ ∈ Finset.Icc 2 (K_bfh θ T), G_ell V T δ θ (ℓ - 1) ∩ (A_ell V T δ θ ℓ)ᶜ) ∪
      {t | ∃ j ∈ Finset.Icc 1 (K_bfh θ T), U_ell V 1 T < S_ell_j 1 j T δ t} ∪
      (⋃ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
        G_ell V T δ θ (ℓ - 1) ∩ A_ell V T δ θ ℓ ∩
          {t | ∃ j ∈ Finset.Icc ℓ (K_bfh θ T), U_ell V ℓ T < S_ell_j ℓ j T δ t}) ∪
      (⋃ j ∈ Finset.Icc 1 (K_bfh θ T),
        ⋃ k ∈ Finset.Icc (⌊-C_0 * L_2 T⌋ + 1) (⌈L_ell V 1 T⌉),
          {t | V < W_delta δ t} ∩ G_ell_j V T δ 1 j (k : ℝ)) ∪
      (⋃ ℓ ∈ Finset.Icc 2 (K_bfh θ T), ⋃ j ∈ Finset.Icc ℓ (K_bfh θ T),
        ⋃ k ∈ Finset.Icc (⌊L_ell' V ℓ T⌋ + 1) (⌈L_ell V ℓ T⌉),
          {t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j (k : ℝ)) := by
  intro t htW
  by_cases hS1 : ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS1)))))
  push Not at hS1
  by_cases hGK : t ∈ G_ell V T δ θ (K_bfh θ T)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨htW, hGK⟩)))))
  -- Not in `G_K`: pick the smallest failing scale `ℓ ∈ [1, K]`
  have hfail_ex : ∃ m : ℕ, m ∈ Finset.Icc 1 (K_bfh θ T) ∧
      ∃ j ∈ Finset.Icc m (K_bfh θ T), S_ell_j m j T δ t ∉ Set.Icc (L_ell V m T) (U_ell V m T) := by
    have hnot : ¬ (∀ m ∈ Finset.Icc 1 (K_bfh θ T), ∀ j ∈ Finset.Icc m (K_bfh θ T),
        S_ell_j m j T δ t ∈ Set.Icc (L_ell V m T) (U_ell V m T)) := hGK
    push Not at hnot; exact hnot
  classical
  have hℓ_spec := Nat.find_spec hfail_ex
  have hℓ_min := fun k (hk : k < Nat.find hfail_ex) => Nat.find_min hfail_ex hk
  generalize hℓ_def : Nat.find hfail_ex = ℓ at hℓ_spec hℓ_min
  have hℓ_mem : ℓ ∈ Finset.Icc 1 (K_bfh θ T) := hℓ_spec.1
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem).1
  have hℓK : ℓ ≤ K_bfh θ T := (Finset.mem_Icc.mp hℓ_mem).2
  have hG_prev : t ∈ G_ell V T δ θ (ℓ - 1) := by
    intro m hm j hj
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_lt : m < ℓ := by have := (Finset.mem_Icc.mp hm).2; omega
    have hnot := hℓ_min m hm_lt
    push Not at hnot
    exact hnot (Finset.mem_Icc.mpr ⟨hm1, hm_lt.le.trans hℓK⟩) j hj
  obtain ⟨j, hj_mem, hj_out⟩ := hℓ_spec.2
  have hℓj : ℓ ≤ j := (Finset.mem_Icc.mp hj_mem).1
  have hjK : j ≤ K_bfh θ T := (Finset.mem_Icc.mp hj_mem).2
  by_cases hℓ_eq1 : ℓ = 1
  · subst hℓ_eq1
    by_cases hhi : U_ell V 1 T < S_ell_j 1 j T δ t
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj_mem, hhi⟩)))
    · push Not at hhi
      have hlo : S_ell_j 1 j T δ t < L_ell V 1 T := by
        by_contra hge; push Not at hge; exact hj_out ⟨hge, hhi⟩
      have habs := abs_le.mp (hS1 j hj_mem)
      set k : ℤ := ⌊S_ell_j 1 j T δ t⌋ + 1
      have hk_lo : ⌊-C_0 * L_2 T⌋ + 1 ≤ k := by
        have h1 : ⌊-C_0 * L_2 T⌋ ≤ ⌊S_ell_j 1 j T δ t⌋ := Int.floor_mono (by linarith only [habs.1])
        omega
      have hk_hi : k ≤ ⌈L_ell V 1 T⌉ := by
        have h1 : (⌊S_ell_j 1 j T δ t⌋ : ℝ) < (⌈L_ell V 1 T⌉ : ℝ) :=
          lt_of_le_of_lt (Int.floor_le _) (lt_of_lt_of_le hlo (Int.le_ceil _))
        have h2 : ⌊S_ell_j 1 j T δ t⌋ < ⌈L_ell V 1 T⌉ := Int.cast_lt.mp h1
        omega
      have hbin : S_ell_j 1 j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ) := by
        have h1 := Int.floor_le (S_ell_j 1 j T δ t)
        have h2 := Int.lt_floor_add_one (S_ell_j 1 j T δ t)
        have hkR : (k : ℝ) = (⌊S_ell_j 1 j T δ t⌋ : ℝ) + 1 := by dsimp only [k]; push_cast; rfl
        exact ⟨by linarith only [h1, hkR], by linarith only [h2, hkR]⟩
      have hGj : t ∈ G_ell_j V T δ 1 j (k : ℝ) := by
        refine ⟨fun i hi => ?_, hbin⟩
        have := Finset.mem_Icc.mp hi; omega
      refine Or.inl (Or.inr ?_)
      exact Set.mem_biUnion hj_mem (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩) ⟨htW, hGj⟩)
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hℓ_mem2 : ℓ ∈ Finset.Icc 2 (K_bfh θ T) := Finset.mem_Icc.mpr ⟨hℓ2, hℓK⟩
    by_cases htA : t ∈ A_ell V T δ θ ℓ
    · by_cases hhi : U_ell V ℓ T < S_ell_j ℓ j T δ t
      · refine Or.inl (Or.inl (Or.inr ?_))
        exact Set.mem_biUnion hℓ_mem2 ⟨⟨hG_prev, htA⟩, ⟨j, hj_mem, hhi⟩⟩
      · push Not at hhi
        have hlo : S_ell_j ℓ j T δ t < L_ell V ℓ T := by
          by_contra hge; push Not at hge; exact hj_out ⟨hge, hhi⟩
        have hprime := G_ell_inter_A_ell_mem_Icc_prime hT hℓ2 hℓj hjK hG_prev htA
        set k : ℤ := ⌊S_ell_j ℓ j T δ t⌋ + 1
        have hk_lo : ⌊L_ell' V ℓ T⌋ + 1 ≤ k := by
          have h1 : ⌊L_ell' V ℓ T⌋ ≤ ⌊S_ell_j ℓ j T δ t⌋ := Int.floor_mono hprime.1
          omega
        have hk_hi : k ≤ ⌈L_ell V ℓ T⌉ := by
          have h1 : (⌊S_ell_j ℓ j T δ t⌋ : ℝ) < (⌈L_ell V ℓ T⌉ : ℝ) :=
            lt_of_le_of_lt (Int.floor_le _) (lt_of_lt_of_le hlo (Int.le_ceil _))
          have h2 : ⌊S_ell_j ℓ j T δ t⌋ < ⌈L_ell V ℓ T⌉ := Int.cast_lt.mp h1
          omega
        have hbin : S_ell_j ℓ j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ) := by
          have h1 := Int.floor_le (S_ell_j ℓ j T δ t)
          have h2 := Int.lt_floor_add_one (S_ell_j ℓ j T δ t)
          have hkR : (k : ℝ) = (⌊S_ell_j ℓ j T δ t⌋ : ℝ) + 1 := by dsimp only [k]; push_cast; rfl
          exact ⟨by linarith only [h1, hkR], by linarith only [h2, hkR]⟩
        have hGj : t ∈ G_ell_j V T δ ℓ j (k : ℝ) :=
          ⟨fun i hi => hG_prev i hi j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).2.trans (by omega), hjK⟩), hbin⟩
        refine Or.inr ?_
        exact Set.mem_biUnion hℓ_mem2 (Set.mem_biUnion hj_mem (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩) ⟨htW, hGj⟩))
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
      exact Set.mem_biUnion hℓ_mem2 ⟨hG_prev, htA⟩

/-! ## 2. High-Moment Variance & Length Bounds for `S_1^{(m)}` -/

/-- Explicit variance constant for `S_1^{(m)}` (`m ∈ Icc 1 K`). -/
def bfhMaxS1Ac (c : ℝ) : ℝ :=
  2 + |Real.log (1 / c)| + (90 + 80 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + 320) * 901 +
    2 * (14 + |Real.log (1 / c)|) ^ 2 + 1800

private lemma S1_var_and_len_bounds {c θ B T δ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ_gt : beta0 T ≤ θ) (hB : 1 ≤ B)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hT_B : 8 * (B + 4) ≤ (L_2 T) ^ 29)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (hδ_ub : δ ≤ 1 / 2)
    {m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K_bfh θ T) :
    (1 ≤ ⌊(B + 4) * L_2 T⌋₊) ∧ (1 ≤ ⌊T_j 1 T⌋₊) ∧ (2 ≤ ⌊T_j 1 T⌋₊ ^ ⌊(B + 4) * L_2 T⌋₊) ∧
    ((⌊T_j 1 T⌋₊ ^ (2 * ⌊(B + 4) * L_2 T⌋₊) : ℕ) : ℝ) ≤ T ^ (1 / 4 : ℝ) ∧
    ((⌊T_j 1 T⌋₊ ^ (2 * ⌊(B + 4) * L_2 T⌋₊) : ℕ) : ℝ) *
      (Real.log (((⌊T_j 1 T⌋₊ ^ (2 * ⌊(B + 4) * L_2 T⌋₊) : ℕ) : ℝ) * T)) ^ 2 ≤ T ∧
    ((∑ p ∈ primeSet (T_j 1 T), ‖c_prime (T_j m T) δ p‖ ^ 2 / (p : ℝ)) +
      ∑ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))), ‖c_primeSq (T_j m T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ≤
      bfhMaxS1Ac c * L_2 T := by
  set q := ⌊(B + 4) * L_2 T⌋₊
  set B_p := ⌊T_j 1 T⌋₊
  obtain ⟨hT_pos, hLT_pos, hL2_pos, hL3_200, hL2_huge, _, hL2_31, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  obtain ⟨_, hLδ_hi, hδ_pos⟩ := bfh_L_delta_bounds hc hT hδ_lo hδ_hi
  have hT1_ge := T_j_ge_exp6 hT (j := 1) le_rfl
  have hq1 : 1 ≤ q := Nat.le_floor (by push_cast; nlinarith only [hB, hL2_huge])
  have hBp2 : 2 ≤ B_p := Nat.le_floor (by push_cast; linarith [hT1_ge.1, Real.add_one_le_exp (6 : ℝ)])
  have hBp1 : 1 ≤ B_p := by omega
  have hBpq2 : 2 ≤ B_p ^ q := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ B_p ^ 1 := pow_le_pow_left₀ (by norm_num) hBp2 1
      _ ≤ B_p ^ q := Nat.pow_le_pow_right hBp1 hq1
  have hT1_pos : 0 < T_j 1 T := by linarith [hT1_ge.1, Real.exp_pos 6]
  have hBp_pow_le : ((B_p ^ (2 * q) : ℕ) : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
    have hBp_le : (B_p : ℝ) ≤ T_j 1 T := Nat.floor_le hT1_pos.le
    have h1 : ((B_p ^ (2 * q) : ℕ) : ℝ) ≤ (T_j 1 T) ^ (2 * q) := by
      push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg B_p) hBp_le (2 * q)
    have hlogT1 : Real.log (T_j 1 T) = beta0 T * L_T T := by
      unfold T_j beta_j L_T; rw [Real.log_rpow hT_pos]; simp
    have hq_le : (q : ℝ) ≤ (B + 4) * L_2 T := Nat.floor_le (by positivity)
    have hexp_le : (2 * q : ℝ) * Real.log (T_j 1 T) ≤ Real.log T / 4 := by
      rw [hlogT1]
      have hmul : (2 * q : ℝ) * (beta0 T * L_T T) ≤ (2 * (B + 4) * L_2 T) * (beta0 T * L_T T) :=
        mul_le_mul_of_nonneg_right (by linarith only [hq_le]) (mul_nonneg (beta0_pos_and_le hT).1.le hLT_pos.le)
      have hsimp : (2 * (B + 4) * L_2 T) * (beta0 T * L_T T) = ((2 * (B + 4)) / (L_2 T) ^ 29) * L_T T := by
        unfold beta0
        rw [Real.rpow_neg hL2_pos.le, show (L_2 T) ^ (30 : ℝ) = (L_2 T) ^ (30 : ℕ) from Real.rpow_natCast _ 30]
        field_simp [hL2_pos.ne']
      have hrat : (2 * (B + 4)) / (L_2 T) ^ 29 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hT_B]
      have hfin := hmul.trans (hsimp.le.trans (mul_le_mul_of_nonneg_right hrat hLT_pos.le))
      change (2 * q : ℝ) * (beta0 T * L_T T) ≤ L_T T / 4
      linarith only [hfin]
    have hpow_eq : (T_j 1 T) ^ (2 * q) = Real.exp ((2 * q : ℝ) * Real.log (T_j 1 T)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hT1_pos, mul_comm]; push_cast; rfl
    have hT_eq : T ^ (1 / 4 : ℝ) = Real.exp (Real.log T / 4) := by
      rw [Real.rpow_def_of_pos hT_pos]; ring_nf
    rw [hT_eq]; exact h1.trans (hpow_eq.le.trans (Real.exp_le_exp.mpr hexp_le))
  have hlen : ((B_p ^ (2 * q) : ℕ) : ℝ) * (Real.log (((B_p ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ T := by
    have hT1 : (1 : ℝ) ≤ T := by
      have := Real.add_one_le_exp (Real.exp (Real.exp 200)); have := Real.exp_pos (Real.exp 200); linarith
    have hBpq_ge1 : (1 : ℝ) ≤ ((B_p ^ (2 * q) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow (2 * q) B_p hBp1
    have hprod_le : ((B_p ^ (2 * q) : ℕ) : ℝ) * T ≤ T ^ 2 := by
      have hleT : ((B_p ^ (2 * q) : ℕ) : ℝ) ≤ T :=
        hBp_pow_le.trans ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (Real.rpow_one T).le)
      nlinarith only [hleT, hT_pos]
    have hlog_le : Real.log (((B_p ^ (2 * q) : ℕ) : ℝ) * T) ≤ 2 * Real.log T := by
      calc Real.log (((B_p ^ (2 * q) : ℕ) : ℝ) * T) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) hprod_le
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    have hlog_nn : 0 ≤ Real.log (((B_p ^ (2 * q) : ℕ) : ℝ) * T) :=
      Real.log_nonneg (by nlinarith only [hBpq_ge1, hT1])
    have hsq_le : (Real.log (((B_p ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ T ^ (3 / 4 : ℝ) := by
      have h1 : (Real.log (((B_p ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ (2 * Real.log T) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      have h2 : (2 * Real.log T) ^ 2 ≤ T ^ (3 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos]
        have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hLT_pos.le (by norm_num : (0 : ℝ) ≤ 3 / 4)) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hsum
        have h3 : (Real.log T * (3 / 4 : ℝ)) ^ 3 / 6 ≤ Real.exp (Real.log T * (3 / 4 : ℝ)) := by
          have hnn : 0 ≤ Real.log T * (3 / 4 : ℝ) := mul_nonneg hLT_pos.le (by norm_num)
          have h1 : 0 ≤ (Real.log T * (3 / 4 : ℝ)) ^ 2 / 2 := by positivity
          unfold L_T at hsum; norm_num [Nat.factorial] at hsum; linarith only [hsum, hnn, h1]
        have hLT_ge : (1000 : ℝ) ≤ Real.log T := by
          have h1' : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 31)
          rw [show L_T T = Real.log T from rfl] at hL2_31; linarith only [hL2_huge, h1', hL2_31]
        have hsq : (2 * Real.log T) ^ 2 ≤ (Real.log T * (3 / 4 : ℝ)) ^ 3 / 6 := by
          have h1 : (Real.log T) ^ 2 * 1000 ≤ (Real.log T) ^ 3 := by nlinarith only [hLT_ge, sq_nonneg (Real.log T)]
          have h2 : (Real.log T * (3 / 4 : ℝ)) ^ 3 / 6 = (9 / 128 : ℝ) * (Real.log T) ^ 3 := by ring
          nlinarith only [h1, h2]
        exact hsq.trans h3
      exact h1.trans h2
    calc ((B_p ^ (2 * q) : ℕ) : ℝ) * (Real.log (((B_p ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2
        ≤ T ^ (1 / 4 : ℝ) * T ^ (3 / 4 : ℝ) := mul_le_mul hBp_pow_le hsq_le (sq_nonneg _) (by positivity)
      _ = T := by rw [← Real.rpow_add hT_pos]; norm_num
  -- Variance bound on `T_1`: `(L_3 T)^2 ≤ L_2 T` since `L_2 T = exp(L_3 T) ≥ (L_3 T)^3 / 6`
  have hL3sq_le : (L_3 T) ^ 2 ≤ L_2 T := by
    have heq : L_2 T = Real.exp (L_3 T) := (Real.exp_log hL2_pos).symm
    have hsum := Real.sum_le_exp_of_nonneg (by linarith only [hL3_200] : 0 ≤ L_3 T) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum; rw [heq]; nlinarith only [hsum, hL3_200]
  have hz1_le : (z_bfh 1 T) ^ 2 ≤ 900 * L_2 T := by
    have hz := z_bfh_bounds hθ hθ1 hθ_gt hT (ℓ := 1) le_rfl (by unfold K_bfh; omega)
    have h1 : (z_bfh 1 T) ^ 2 ≤ (30 * L_3 T) ^ 2 := pow_le_pow_left₀ hz.1.le hz.2.2.1 2
    nlinarith only [h1, hL3sq_le]
  have hP_var := bfh_variance_upper hc hθ hθ1 hθ_gt hT hδ_lo hδ_ub (ℓ := 1) (j := m) le_rfl hm1 hmK
  have hZ_m := bfh_Z_lam_le hc hθ hθ1 hθ_gt hT hδ_lo hm1 hmK
  have hzm_le : z_bfh m T ≤ 30 * L_3 T := (z_bfh_bounds hθ hθ1 hθ_gt hT hm1 hmK).2.2.1
  have hQ_var : ∑ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))), ‖c_primeSq (T_j m T) δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤
      (2 * (14 + |Real.log (1 / c)|) ^ 2 + 1800) * L_2 T := by
    have hTm_pos : 0 < T_j m T := lt_of_lt_of_le (Real.exp_pos 6) (T_j_ge_exp6 hT hm1).1
    have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j m T)) :=
      Z_lam_nonneg (mul_pos hδ_pos (lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT hm1).2.2))
    set Kq := 11 + Z_lam (δ * Real.log (T_j m T))
    have hKq_le : Kq ≤ (14 + |Real.log (1 / c)|) + 30 * L_3 T := by dsimp only [Kq]; linarith only [hZ_m, hzm_le]
    have hKq_sq : Kq ^ 2 ≤ 2 * (14 + |Real.log (1 / c)|) ^ 2 + 1800 * L_2 T := by
      have h1 : Kq ^ 2 ≤ ((14 + |Real.log (1 / c)|) + 30 * L_3 T) ^ 2 :=
        pow_le_pow_left₀ (by dsimp only [Kq]; linarith only [hZ_nn]) hKq_le 2
      have h2 : ((14 + |Real.log (1 / c)|) + 30 * L_3 T) ^ 2 ≤ 2 * (14 + |Real.log (1 / c)|) ^ 2 + 1800 * (L_3 T) ^ 2 := by
        nlinarith [sq_nonneg ((14 + |Real.log (1 / c)|) - 30 * L_3 T)]
      nlinarith only [h1, h2, hL3sq_le]
    have hsum_inv2 : ∑ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))), (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
      have hsub : primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))) ⊆ Finset.Ioc 1 ⌊min (T_j 1 T) (Real.sqrt (T_j m T))⌋₊ := fun p hp =>
        Finset.mem_Ioc.mpr ⟨(primeSet_prime _ p hp).one_lt, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        ((sum_inv_sq_Ioc_le 1 ⌊min (T_j 1 T) (Real.sqrt (T_j m T))⌋₊ le_rfl).trans (by norm_num))
    have hterm : ∀ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))), ‖c_primeSq (T_j m T) δ p‖ ≤ Kq := fun p hp => by
      have hpr := primeSet_prime _ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hp_min : (p : ℝ) ≤ min (T_j 1 T) (Real.sqrt (T_j m T)) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
          (Nat.floor_le (le_min hT1_pos.le (Real.sqrt_nonneg _)))
      have hpsq : (p : ℝ) ≤ Real.sqrt (T_j m T) := hp_min.trans (min_le_right _ _)
      have hp2x : (p : ℝ) ^ 2 ≤ T_j m T := by
        have := pow_le_pow_left₀ hp_pos.le hpsq 2; rwa [Real.sq_sqrt hTm_pos.le] at this
      unfold c_primeSq
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _)]
      have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith)
      have hb := abs_b_delta_prime_sq_le hpr hp2x hδ_pos
      have hLx : 0 < Real.log (T_j m T) := lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT hm1).2.2
      have hu_le : 2 * Real.log (p : ℝ) / Real.log (T_j m T) ≤ 1 := by
        rw [div_le_one hLx, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
        exact Real.log_le_log (pow_pos hp_pos 2) hp2x
      have h2u : (2 * Real.log (p : ℝ) / Real.log (T_j m T)) * (1 - 2 * Real.log (p : ℝ) / Real.log (T_j m T)) ≤ 1 := by
        nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log (T_j m T) - 1 / 2)]
      have hb_le : |b_delta (p ^ 2) (T_j m T) δ| ≤ Kq := by dsimp only [Kq]; nlinarith only [hb, hu_le, h2u, hZ_nn]
      exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans hb_le
    calc ∑ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))), ‖c_primeSq (T_j m T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)
        ≤ ∑ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))), Kq ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun p hp => by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hterm p hp) 2) (sq_nonneg _)
      _ = Kq ^ 2 * ∑ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))), (1 : ℝ) / ((p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ Kq ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum_inv2 (sq_nonneg _)
      _ ≤ (2 * (14 + |Real.log (1 / c)|) ^ 2 + 1800) * L_2 T := by
          have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
          nlinarith only [hKq_sq, h1, sq_nonneg (14 + |Real.log (1 / c)|)]
  have hvar_tot : (∑ p ∈ primeSet (T_j 1 T), ‖c_prime (T_j m T) δ p‖ ^ 2 / (p : ℝ)) +
      ∑ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))), ‖c_primeSq (T_j m T) δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤
      bfhMaxS1Ac c * L_2 T := by
    have h1 : (1 : ℝ) ≤ L_2 T := by linarith only [hL2_huge]
    have hLδ' : L_delta δ ≤ (1 + |Real.log (1 / c)|) * L_2 T := by
      nlinarith only [hLδ_hi, h1, abs_nonneg (Real.log (1 / c))]
    have h1z : 1 + (z_bfh 1 T) ^ 2 ≤ 901 * L_2 T := by linarith only [hz1_le, h1]
    have hC1_nn : 0 ≤ 90 + 80 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + 320 := by positivity
    have hP' : ∑ p ∈ primeSet (T_j 1 T), ‖c_prime (T_j m T) δ p‖ ^ 2 / (p : ℝ) ≤
        (1 + |Real.log (1 / c)| + (90 + 80 * (14 + 2 * |Real.log (1 / c)|) ^ 2 + 320) * 901) * L_2 T := by
      have hmul := mul_le_mul_of_nonneg_left h1z hC1_nn
      linarith only [hP_var, hLδ', hmul]
    have hsum := add_le_add hP' hQ_var
    refine hsum.trans ?_
    unfold bfhMaxS1Ac; linarith only [hL2_pos]
  exact ⟨hq1, hBp1, hBpq2, hBp_pow_le, hlen, hvar_tot⟩

private lemma max_S1_ratio_kill {B A_c C_0 C_m L2 : ℝ} {q : ℕ}
    (hB : 1 ≤ B) (hAc : 1 ≤ A_c) (hL2 : (10 ^ 26 : ℝ) ≤ L2) (_hCm : 0 < C_m)
    (hC0 : C_0 = Real.sqrt (Real.exp 3 * 4 * (B + 4) * A_c) + 1)
    (hq_eq : q = ⌊(B + 4) * L2⌋₊)
    (hkill : 4000 * L2 * C_m ≤ Real.exp L2) :
    4000 * L2 * (C_m * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (A_c * L2) ^ q / (C_0 * L2) ^ (2 * q)) ≤
      Real.exp (-2 * (B + 3) * L2) := by
  have hq_le : (q : ℝ) ≤ (B + 4) * L2 := by rw [hq_eq]; exact Nat.floor_le (by positivity)
  have hq_ge : (B + 4) * L2 - 1 ≤ (q : ℝ) := by
    have := Nat.lt_floor_add_one ((B + 4) * L2); rw [← hq_eq] at this; linarith
  have hfact : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
  have hC0_pos : 0 < C_0 := by rw [hC0]; positivity
  have hC0_sq : Real.exp 3 * 4 * (B + 4) * A_c ≤ C_0 ^ 2 := by
    rw [hC0]
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ Real.exp 3 * 4 * (B + 4) * A_c)
    nlinarith [Real.sqrt_nonneg (Real.exp 3 * 4 * (B + 4) * A_c), hsq]
  have hratio_base : (4 * (B + 4) * A_c) / C_0 ^ 2 ≤ Real.exp (-3) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (pow_pos hC0_pos 2) (Real.exp_pos 3)]
    linarith only [hC0_sq]
  have hpow_le : (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (A_c * L2) ^ q / (C_0 * L2) ^ (2 * q) ≤ Real.exp (-3 * (q : ℝ)) := by
    have hnum_le : (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (A_c * L2) ^ q ≤
        (4 * (B + 4) * A_c * L2 ^ 2) ^ q := by
      have h1 : (Nat.factorial q : ℝ) ≤ ((B + 4) * L2) ^ q := hfact.trans (pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le q)
      calc (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (A_c * L2) ^ q
          ≤ (4 : ℝ) ^ q * ((B + 4) * L2) ^ q * (A_c * L2) ^ q := by gcongr
        _ = (4 * (B + 4) * A_c * L2 ^ 2) ^ q := by rw [← mul_pow, ← mul_pow]; congr 1; ring
    have hden_eq : (C_0 * L2) ^ (2 * q) = (C_0 ^ 2 * L2 ^ 2) ^ q := by rw [pow_mul, mul_pow]
    rw [hden_eq]
    calc (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (A_c * L2) ^ q / (C_0 ^ 2 * L2 ^ 2) ^ q
        ≤ (4 * (B + 4) * A_c * L2 ^ 2) ^ q / (C_0 ^ 2 * L2 ^ 2) ^ q := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = ((4 * (B + 4) * A_c * L2 ^ 2) / (C_0 ^ 2 * L2 ^ 2)) ^ q := (div_pow _ _ _).symm
      _ = ((4 * (B + 4) * A_c) / C_0 ^ 2) ^ q := by
            congr 1; rw [mul_div_mul_right _ _ (pow_ne_zero 2 (by linarith : L2 ≠ 0))]
      _ ≤ (Real.exp (-3)) ^ q := pow_le_pow_left₀ (by positivity) hratio_base q
      _ = Real.exp (-3 * (q : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_le : -3 * (q : ℝ) ≤ -2 * (B + 3) * L2 - L2 := by nlinarith only [hq_ge, hB, hL2]
  calc 4000 * L2 * (C_m * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (A_c * L2) ^ q / (C_0 * L2) ^ (2 * q))
      = (4000 * L2 * C_m) * ((4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (A_c * L2) ^ q / (C_0 * L2) ^ (2 * q)) := by ring
    _ ≤ Real.exp L2 * Real.exp (-3 * (q : ℝ)) := mul_le_mul hkill hpow_le (by positivity) (Real.exp_pos _).le
    _ = Real.exp (L2 + -3 * (q : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-2 * (B + 3) * L2) := Real.exp_le_exp.mpr (by linarith only [hexp_le])

/-! ## 3. Continuous & Discrete RH Tails for `max_{1 ≤ m ≤ K} |S_1^{(m)}|` -/

private lemma S1_eq_re_sum {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (m : ℕ) (δ t : ℝ) :
    S_ell_j 1 m T δ t =
      ((∑ p ∈ primeSet (T_j 1 T), c_prime (T_j m T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
        (∑ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))),
          c_primeSq (T_j m T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))).re := by
  have hT1_nn : 0 ≤ T_j 1 T := le_trans (Real.exp_pos 6).le (T_j_ge_exp6 hT (j := 1) le_rfl).1
  unfold S_ell_j S_ell_x S_sub P_sub Q_sq_sub
  rw [primeIoc_zero_eq_primeSet hT1_nn, min_eq_left (Real.sqrt_nonneg _),
    primeIoc_zero_eq_primeSet (le_min hT1_nn (Real.sqrt_nonneg _))]

private lemma continuous_S1 {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) (m : ℕ) (δ : ℝ) :
    Continuous (fun t : ℝ => S_ell_j 1 m T δ t) := by
  have hterm : ∀ (a : ℂ) (n : ℕ), 1 ≤ n →
      Continuous (fun t : ℝ => a * (n : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := fun a n hn =>
    continuous_const.mul (Continuous.const_cpow
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg)
      (Or.inl (by exact_mod_cast (by omega : n ≠ 0))))
  have heq : (fun t : ℝ => S_ell_j 1 m T δ t) = fun t : ℝ =>
      ((∑ p ∈ primeSet (T_j 1 T), c_prime (T_j m T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
        (∑ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))),
          c_primeSq (T_j m T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))).re := by
    ext t; exact S1_eq_re_sum hT m δ t
  have hsum_cont : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℂ), (∀ p ∈ s, Continuous (f p)) →
      Continuous (fun t : ℝ => ∑ p ∈ s, f p t) := fun s f hf => by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons p u _ ih =>
      simp_rw [Finset.sum_cons]
      exact (hf p (Finset.mem_cons_self p u)).add (ih fun q hq => hf q (Finset.mem_cons_of_mem hq))
  rw [heq]
  exact Complex.continuous_re.comp ((hsum_cont _ _ fun p hp =>
    hterm _ p (primeSet_prime _ p hp).one_le).add
    (hsum_cont _ _ fun p hp => hterm _ (p ^ 2) (Nat.one_le_pow 2 p (primeSet_prime _ p hp).one_le)))

/-- **BFH `max |S_1^{(m)}|` Tail (Continuous, `bfh_max_S1_tail_cont`):**
For any `c > 0`, `0 < θ ≤ 1 / 10`, `B ≥ 1`, there exist `C_0 > 0` and `T_0 ≥ exp(exp(exp 200))`
such that `P_cont T {t | ∃ m ∈ Icc 1 K, C_0 L_2 T < |S_1^{(m)}(t)|} ≤ exp(-2 (B + 3) L_2 T)`. -/
theorem bfh_max_S1_tail_cont {c θ B : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hB : 1 ≤ B) :
    ∃ C_0 T_0 : ℝ, 0 < C_0 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_0 ∧
      ∀ {T δ : ℝ}, T_0 ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
        P_cont T {t | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|} ≤
          Real.exp (-2 * (B + 3) * L_2 T) := by
  obtain ⟨C_mv, hCmv, hmom⟩ := bfh_lemma25_cont_moment
  have hAc_ge1 : 1 ≤ bfhMaxS1Ac c := by
    unfold bfhMaxS1Ac; have : 0 ≤ |Real.log (1 / c)| := abs_nonneg _
    nlinarith [sq_nonneg (14 + 2 * |Real.log (1 / c)|), sq_nonneg (14 + |Real.log (1 / c)|)]
  set C_0 : ℝ := Real.sqrt (Real.exp 3 * 4 * (B + 4) * bfhMaxS1Ac c) + 1
  set C_m : ℝ := 2 * (1 + C_mv)
  set L_req : ℝ := max (1 / θ) (max (8 * (B + 4)) (max (8000 * C_m) 100))
  set T_0 : ℝ := max (Real.exp (Real.exp (Real.exp 200))) (Real.exp (Real.exp L_req))
  refine ⟨C_0, T_0, by dsimp only [C_0]; positivity, le_max_left _ _, fun {T δ} hT hδ_lo hδ_hi hδ_ub => ?_⟩
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := (le_max_left _ _).trans hT
  have hTL : Real.exp (Real.exp L_req) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hL2_ge : L_req ≤ L_2 T := by
    have h1 : Real.exp L_req ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp L_req)]; exact Real.log_le_log (Real.exp_pos _) hTL
    unfold L_2; rw [← Real.log_exp L_req]; exact Real.log_le_log (Real.exp_pos _) h1
  have hθ_gt : beta0 T ≤ θ := by
    have h1 : 1 / θ ≤ L_2 T := (le_max_left _ _).trans hL2_ge
    have h2 : L_2 T ≤ (L_2 T) ^ (30 : ℝ) := by
      have hnat : L_2 T ≤ (L_2 T) ^ (30 : ℕ) := by
        simpa using pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 30)
      simpa [Real.rpow_natCast] using hnat
    unfold beta0; rw [Real.rpow_neg hL2_pos.le, ← one_div]
    refine (div_le_iff₀ (Real.rpow_pos_of_pos hL2_pos _)).mpr ?_
    have h3 : 1 ≤ θ * L_2 T := by have := (div_le_iff₀ hθ).mp h1; linarith only [this]
    exact h3.trans (mul_le_mul_of_nonneg_left h2 hθ.le)
  have hT_B : 8 * (B + 4) ≤ (L_2 T) ^ 29 := by
    have h1 : 8 * (B + 4) ≤ L_2 T := ((le_max_left _ _).trans (le_max_right _ _)).trans hL2_ge
    have h2 : L_2 T ≤ (L_2 T) ^ 29 := by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num : 1 ≤ 29)
    linarith only [h1, h2]
  have hkill : 4000 * L_2 T * C_m ≤ Real.exp (L_2 T) := by
    have h1 : 8000 * C_m ≤ L_2 T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL2_ge
    have hsum := Real.sum_le_exp_of_nonneg hL2_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum; nlinarith only [h1, hsum, hL2_pos]
  set q := ⌊(B + 4) * L_2 T⌋₊
  set B_p := ⌊T_j 1 T⌋₊
  have hC0_pos : 0 < C_0 := by dsimp only [C_0]; positivity
  have hsingle : ∀ m ∈ Finset.Icc 1 (K_bfh θ T),
      P_cont T {t | C_0 * L_2 T < |S_ell_j 1 m T δ t|} ≤
        C_m * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (bfhMaxS1Ac c * L_2 T) ^ q / (C_0 * L_2 T) ^ (2 * q) := by
    intro m hm
    obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm
    obtain ⟨_, hBp1, _, hBp_pow, _, hvar_tot⟩ :=
      S1_var_and_len_bounds hc hθ hθ1 hθ_gt hB hT200 hT_B hδ_lo hδ_hi hδ_ub hm1 hmK
    have hT1 : (1 : ℝ) ≤ T := by have := Real.add_one_le_exp (Real.exp (Real.exp 200)); have := Real.exp_pos (Real.exp 200); linarith
    have hBT : ((B_p ^ (2 * q) : ℕ) : ℝ) ≤ T :=
      hBp_pow.trans ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (Real.rpow_one T).le)
    have hP₁_le : ∀ p ∈ primeSet (T_j 1 T), p ≤ B_p := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hP₂_le : ∀ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))), p ≤ B_p := fun p hp =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans (Nat.floor_mono (min_le_left _ _))
    have hm25 := hmom (fun p hp => primeSet_prime _ p hp) (fun p hp => primeSet_prime _ p hp)
      hBp1 hP₁_le hP₂_le (c_prime (T_j m T) δ) (c_primeSq (T_j m T) δ) hT_pos hBT
    have hm25' : E_cont T (fun t : ℝ => |S_ell_j 1 m T δ t| ^ (2 * q)) ≤
        C_m * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (bfhMaxS1Ac c * L_2 T) ^ q := by
      have hrew : (fun t : ℝ => |S_ell_j 1 m T δ t| ^ (2 * q)) =
          fun t : ℝ => |((∑ p ∈ primeSet (T_j 1 T), c_prime (T_j m T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
            (∑ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))),
              c_primeSq (T_j m T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))).re| ^ (2 * q) := by
        ext t; rw [S1_eq_re_sum hT200 m δ t]
      rw [hrew]
      refine hm25.trans ?_
      have hpow_v := pow_le_pow_left₀ (add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)) hvar_tot q
      dsimp only [C_m]
      exact mul_le_mul_of_nonneg_left hpow_v (by positivity)
    set Em : Set ℝ := {t | C_0 * L_2 T < |S_ell_j 1 m T δ t|}
    have hEm_meas : MeasurableSet Em := measurableSet_Ioi.preimage (continuous_S1 hT200 m δ).abs.measurable
    have hcont_pow : Continuous (fun t : ℝ => |S_ell_j 1 m T δ t| ^ (2 * q)) :=
      ((continuous_S1 hT200 m δ).abs).pow (2 * q)
    have hmarkov : (C_0 * L_2 T) ^ (2 * q) * P_cont T Em ≤ E_cont T (fun t => |S_ell_j 1 m T δ t| ^ (2 * q)) := by
      unfold P_cont E_cont
      rw [← mul_assoc, mul_comm ((C_0 * L_2 T) ^ (2 * q)) (1 / T), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hind_le : ∀ t ∈ Set.Icc T (2 * T),
          Set.indicator Em (fun _ => (C_0 * L_2 T) ^ (2 * q)) t ≤ |S_ell_j 1 m T δ t| ^ (2 * q) := fun t _ => by
        by_cases ht : t ∈ Em
        · rw [Set.indicator_of_mem ht]
          exact pow_le_pow_left₀ (by positivity) ht.le (2 * q)
        · rw [Set.indicator_of_notMem ht]; positivity
      have hint1 : IntegrableOn (Set.indicator Em (fun _ => (C_0 * L_2 T) ^ (2 * q))) (Set.Icc T (2 * T)) volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator hEm_meas
      have hint2 : IntegrableOn (fun t : ℝ => |S_ell_j 1 m T δ t| ^ (2 * q)) (Set.Icc T (2 * T)) volume :=
        hcont_pow.continuousOn.integrableOn_Icc
      have hle := setIntegral_mono_on hint1 hint2 measurableSet_Icc hind_le
      rw [setIntegral_indicator hEm_meas, setIntegral_const, smul_eq_mul, Measure.real] at hle
      have hinter : Set.Icc T (2 * T) ∩ Em = {t ∈ Set.Icc T (2 * T) | t ∈ Em} := rfl
      rw [hinter] at hle; linarith only [hle]
    rw [le_div_iff₀ (pow_pos (mul_pos hC0_pos hL2_pos) (2 * q)), mul_comm]
    exact hmarkov.trans hm25'
  have hunion : P_cont T {t | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|} ≤
      ∑ m ∈ Finset.Icc 1 (K_bfh θ T), P_cont T {t | C_0 * L_2 T < |S_ell_j 1 m T δ t|} := by
    unfold P_cont; rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : {t ∈ Set.Icc T (2 * T) | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|} ⊆
        ⋃ m ∈ Finset.Icc 1 (K_bfh θ T), {t ∈ Set.Icc T (2 * T) | C_0 * L_2 T < |S_ell_j 1 m T δ t|} := by
      rintro t ⟨ht, m, hm, hgt⟩; exact Set.mem_biUnion hm ⟨ht, hgt⟩
    have hfin : ∀ m ∈ Finset.Icc 1 (K_bfh θ T),
        volume {t ∈ Set.Icc T (2 * T) | C_0 * L_2 T < |S_ell_j 1 m T δ t|} ≠ ⊤ := fun m _ =>
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun _ h => h.1)
    have hvol := (measure_mono (μ := volume) hsub).trans (measure_biUnion_finset_le _ _)
    have htoReal := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun m hm => (hfin m hm).lt_top).ne hvol
    rwa [ENNReal.toReal_sum hfin] at htoReal
  have hK_le : ((Finset.Icc 1 (K_bfh θ T)).card : ℝ) ≤ 4000 * L_2 T := by
    have hcard : (Finset.Icc 1 (K_bfh θ T)).card = K_bfh θ T := by simp [Nat.card_Icc]
    rw [hcard]
    have hK := K_bfh_le_4000_L3 hθ (by linarith) hT200
    have hL3_le : L_3 T ≤ L_2 T := by
      change Real.log (L_2 T) ≤ L_2 T; linarith [Real.log_le_sub_one_of_pos hL2_pos]
    linarith only [hK, hL3_le]
  calc P_cont T {t | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|}
      ≤ ∑ m ∈ Finset.Icc 1 (K_bfh θ T), P_cont T {t | C_0 * L_2 T < |S_ell_j 1 m T δ t|} := hunion
    _ ≤ ∑ _m ∈ Finset.Icc 1 (K_bfh θ T),
          (C_m * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (bfhMaxS1Ac c * L_2 T) ^ q / (C_0 * L_2 T) ^ (2 * q)) :=
        Finset.sum_le_sum hsingle
    _ = ((Finset.Icc 1 (K_bfh θ T)).card : ℝ) *
          (C_m * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (bfhMaxS1Ac c * L_2 T) ^ q / (C_0 * L_2 T) ^ (2 * q)) := by simp
    _ ≤ 4000 * L_2 T *
          (C_m * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (bfhMaxS1Ac c * L_2 T) ^ q / (C_0 * L_2 T) ^ (2 * q)) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ ≤ Real.exp (-2 * (B + 3) * L_2 T) :=
        max_S1_ratio_kill hB hAc_ge1 hL2_huge (by positivity) rfl rfl hkill

/-- **BFH `max |S_1^{(m)}|` Tail (Discrete RH, `bfh_max_S1_tail_disc`):**
Under `RiemannHypothesis`, for any `c > 0`, `0 < θ ≤ 1 / 10`, `B ≥ 1`, there exist `C_0 > 0`
and `T_0 ≥ exp(exp(exp 200))` such that
`P_disc T {t | ∃ m ∈ Icc 1 K, C_0 L_2 T < |S_1^{(m)}(t)|} ≤ exp(-2 (B + 3) L_2 T)`. -/
theorem bfh_max_S1_tail_disc {c θ B : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hB : 1 ≤ B) :
    ∃ C_0 T_0 : ℝ, 0 < C_0 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_0 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_0 ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
        P_disc T {t | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|} ≤
          Real.exp (-2 * (B + 3) * L_2 T)) := by
  obtain ⟨C_d, T_d, hCd, _, hmom⟩ := bfh_lemma25_disc_moment
  have hAc_ge1 : 1 ≤ bfhMaxS1Ac c := by
    unfold bfhMaxS1Ac; have : 0 ≤ |Real.log (1 / c)| := abs_nonneg _
    nlinarith [sq_nonneg (14 + 2 * |Real.log (1 / c)|), sq_nonneg (14 + |Real.log (1 / c)|)]
  set C_0 : ℝ := Real.sqrt (Real.exp 3 * 4 * (B + 4) * bfhMaxS1Ac c) + 1
  set L_req : ℝ := max (1 / θ) (max (8 * (B + 4)) (max (8000 * C_d) 100))
  set T_0 : ℝ := max (Real.exp (Real.exp (Real.exp 200))) (max T_d (Real.exp (Real.exp L_req)))
  refine ⟨C_0, T_0, by dsimp only [C_0]; positivity, le_max_left _ _, fun hRH {T δ} hT hδ_lo hδ_hi hδ_ub => ?_⟩
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := (le_max_left _ _).trans hT
  have hTd : T_d ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTL : Real.exp (Real.exp L_req) ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hL2_ge : L_req ≤ L_2 T := by
    have h1 : Real.exp L_req ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp L_req)]; exact Real.log_le_log (Real.exp_pos _) hTL
    unfold L_2; rw [← Real.log_exp L_req]; exact Real.log_le_log (Real.exp_pos _) h1
  have hθ_gt : beta0 T ≤ θ := by
    have h1 : 1 / θ ≤ L_2 T := (le_max_left _ _).trans hL2_ge
    have h2 : L_2 T ≤ (L_2 T) ^ (30 : ℝ) := by
      have hnat : L_2 T ≤ (L_2 T) ^ (30 : ℕ) := by
        simpa using pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 30)
      simpa [Real.rpow_natCast] using hnat
    unfold beta0; rw [Real.rpow_neg hL2_pos.le, ← one_div]
    refine (div_le_iff₀ (Real.rpow_pos_of_pos hL2_pos _)).mpr ?_
    have h3 : 1 ≤ θ * L_2 T := by have := (div_le_iff₀ hθ).mp h1; linarith only [this]
    exact h3.trans (mul_le_mul_of_nonneg_left h2 hθ.le)
  have hT_B : 8 * (B + 4) ≤ (L_2 T) ^ 29 := by
    have h1 : 8 * (B + 4) ≤ L_2 T := ((le_max_left _ _).trans (le_max_right _ _)).trans hL2_ge
    have h2 : L_2 T ≤ (L_2 T) ^ 29 := by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num : 1 ≤ 29)
    linarith only [h1, h2]
  have hkill : 4000 * L_2 T * C_d ≤ Real.exp (L_2 T) := by
    have h1 : 8000 * C_d ≤ L_2 T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL2_ge
    have hsum := Real.sum_le_exp_of_nonneg hL2_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum; nlinarith only [h1, hsum, hL2_pos]
  set q := ⌊(B + 4) * L_2 T⌋₊
  set B_p := ⌊T_j 1 T⌋₊
  have hC0_pos : 0 < C_0 := by dsimp only [C_0]; positivity
  have hsingle : ∀ m ∈ Finset.Icc 1 (K_bfh θ T),
      P_disc T {t | C_0 * L_2 T < |S_ell_j 1 m T δ t|} ≤
        C_d * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (bfhMaxS1Ac c * L_2 T) ^ q / (C_0 * L_2 T) ^ (2 * q) := by
    intro m hm
    obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm
    obtain ⟨_, hBp1, hBpq2, _, hlen, hvar_tot⟩ :=
      S1_var_and_len_bounds hc hθ hθ1 hθ_gt hB hT200 hT_B hδ_lo hδ_hi hδ_ub hm1 hmK
    have hP₁_le : ∀ p ∈ primeSet (T_j 1 T), p ≤ B_p := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hP₂_le : ∀ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))), p ≤ B_p := fun p hp =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans (Nat.floor_mono (min_le_left _ _))
    have hm25 := hmom hRH (fun p hp => primeSet_prime _ p hp) (fun p hp => primeSet_prime _ p hp)
      hBp1 hP₁_le hP₂_le (c_prime (T_j m T) δ) (c_primeSq (T_j m T) δ) hTd hBpq2 hlen
    have hm25' : E_disc T (fun t : ℝ => |S_ell_j 1 m T δ t| ^ (2 * q)) ≤
        C_d * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (bfhMaxS1Ac c * L_2 T) ^ q := by
      have hrew : (fun t : ℝ => |S_ell_j 1 m T δ t| ^ (2 * q)) =
          fun t : ℝ => |((∑ p ∈ primeSet (T_j 1 T), c_prime (T_j m T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) +
            (∑ p ∈ primeSet (min (T_j 1 T) (Real.sqrt (T_j m T))),
              c_primeSq (T_j m T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))).re| ^ (2 * q) := by
        ext t; rw [S1_eq_re_sum hT200 m δ t]
      rw [hrew]
      refine hm25.trans ?_
      have hpow_v := pow_le_pow_left₀ (add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)) hvar_tot q
      exact mul_le_mul_of_nonneg_left hpow_v (by positivity)
    have hmarkov : (C_0 * L_2 T) ^ (2 * q) * P_disc T {t | C_0 * L_2 T < |S_ell_j 1 m T δ t|} ≤
        E_disc T (fun t => |S_ell_j 1 m T δ t| ^ (2 * q)) := by
      unfold P_disc E_disc
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun ρ _ => ?_
      split_ifs with hgt
      · have hgt' : C_0 * L_2 T < |S_ell_j 1 m T δ ρ.im| := hgt
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgt'.le (2 * q)) (Nat.cast_nonneg _)
      · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg _) _)
    rw [le_div_iff₀ (pow_pos (mul_pos hC0_pos hL2_pos) (2 * q)), mul_comm]
    exact hmarkov.trans hm25'
  have hunion : P_disc T {t | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|} ≤
      ∑ m ∈ Finset.Icc 1 (K_bfh θ T), P_disc T {t | C_0 * L_2 T < |S_ell_j 1 m T δ t|} := by
    unfold P_disc; rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    set Zset := (Zeta23.zerosIn_finite T (2 * T)).toFinset
    calc ∑ ρ ∈ Zset.filter (fun ρ => ρ.im ∈ {t | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|}),
            (Zeta23.zeroMult ρ : ℝ)
        = ∑ ρ ∈ Zset, if ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ ρ.im| then
            (Zeta23.zeroMult ρ : ℝ) else 0 := by rw [Finset.sum_filter]; rfl
      _ ≤ ∑ ρ ∈ Zset, ∑ m ∈ Finset.Icc 1 (K_bfh θ T),
            if C_0 * L_2 T < |S_ell_j 1 m T δ ρ.im| then (Zeta23.zeroMult ρ : ℝ) else 0 := by
          refine Finset.sum_le_sum fun ρ _ => ?_; split_ifs with hex
          · obtain ⟨m₀, hm₀, hgt⟩ := hex
            exact (by simp [hgt] : (Zeta23.zeroMult ρ : ℝ) = if C_0 * L_2 T < |S_ell_j 1 m₀ T δ ρ.im| then (Zeta23.zeroMult ρ : ℝ) else 0).trans_le
              (Finset.single_le_sum (f := fun m => if C_0 * L_2 T < |S_ell_j 1 m T δ ρ.im| then (Zeta23.zeroMult ρ : ℝ) else 0)
                (fun _ _ => by split_ifs <;> positivity) hm₀)
          · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      _ = ∑ m ∈ Finset.Icc 1 (K_bfh θ T), ∑ ρ ∈ Zset,
            if C_0 * L_2 T < |S_ell_j 1 m T δ ρ.im| then (Zeta23.zeroMult ρ : ℝ) else 0 := Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc 1 (K_bfh θ T),
            ∑ ρ ∈ Zset.filter (fun ρ => ρ.im ∈ {t | C_0 * L_2 T < |S_ell_j 1 m T δ t|}), (Zeta23.zeroMult ρ : ℝ) :=
          Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm
  have hK_le : ((Finset.Icc 1 (K_bfh θ T)).card : ℝ) ≤ 4000 * L_2 T := by
    rw [show (Finset.Icc 1 (K_bfh θ T)).card = K_bfh θ T by simp [Nat.card_Icc]]
    have hK := K_bfh_le_4000_L3 hθ (by linarith) hT200
    have hL3_le : L_3 T ≤ L_2 T := by change Real.log (L_2 T) ≤ L_2 T; linarith [Real.log_le_sub_one_of_pos hL2_pos]
    linarith only [hK, hL3_le]
  calc P_disc T {t | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|}
      ≤ ∑ m ∈ Finset.Icc 1 (K_bfh θ T), P_disc T {t | C_0 * L_2 T < |S_ell_j 1 m T δ t|} := hunion
    _ ≤ ((Finset.Icc 1 (K_bfh θ T)).card : ℝ) * (C_d * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (bfhMaxS1Ac c * L_2 T) ^ q / (C_0 * L_2 T) ^ (2 * q)) :=
        (Finset.sum_le_sum hsingle).trans_eq (by simp)
    _ ≤ 4000 * L_2 T * (C_d * (4 : ℝ) ^ q * (Nat.factorial q : ℝ) * (bfhMaxS1Ac c * L_2 T) ^ q / (C_0 * L_2 T) ^ (2 * q)) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ ≤ Real.exp (-2 * (B + 3) * L_2 T) := max_S1_ratio_kill hB hAc_ge1 hL2_huge hCd rfl rfl hkill

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_max_S1_tail_cont` at `c = 1, θ = 1/10, B = 60` yields explicit `C_0, T_0`. -/
example : ∃ C_0 T_0 : ℝ, 0 < C_0 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_0 := by
  obtain ⟨C_0, T_0, hC, hT, _⟩ := bfh_max_S1_tail_cont (c := 1) (θ := 1 / 10) (B := 60)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨C_0, T_0, hC, hT⟩

end MicroWindow.LargeLambda
