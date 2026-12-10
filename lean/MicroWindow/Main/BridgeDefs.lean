/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.Main
import MicroWindow.SeamAB.Main
import MicroWindow.Core
import Mathlib.Tactic

/-!
# companion Wave 2B-2 — Lock-Step Event Bridge, Tight Partition & Prop. 3.4 Sum (`BridgeDefs`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) bridge connecting the
lock-step BFH `(4.3)`–`(4.5)` definitions in `F141LargeLambda` and `F141SeamAB`:
1. Exact definitional/extensional equalities between `LargeLambda.*` and `SeamAB.*` scales,
   sums `S_ell_j`, and events `G_ell_j` for `1 ≤ ℓ ≤ j` and `T ≥ exp(exp(exp 200))`.
2. Transported Proposition 3.4 / Seam (b) (`prop34_on_LargeLambda_G_ell_j`) stated directly on
   `LargeLambda.G_ell_j` with `(L_delta δ) ^ (-(1/2 : ℝ))`.
3. Fixed-`W` tight Range-2 set partition (`bfh_range2_set_partition_tight`) covering
   `{t | V < W_delta δ t}` with `W = c_ℓ + m` independent of `V`, guaranteeing exact Prop. 3.4
   `u`-interval membership (`u ∈ [L_ℓ', L_ℓ]` for `ℓ ≥ 2` and `u ∈ [-C_0 L_2, L_1 + 1]` for `ℓ = 1`).
4. Uniform deterministic Prop. 3.4 double-sum bound (`prop34_double_sum_bound`), shared by both
   pointwise Corollary 2 and integrated Theorem 1 Range-2 assembly.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.Core
open MicroWindow.SeamC
open MicroWindow.LargeLambda

namespace MicroWindow.Main

noncomputable section

/-! ## 1. Lock-Step Definitional & Extensional Bridge (`LargeLambda` ↔ `SeamAB`) -/

lemma r_bfh_bridge : LargeLambda.r_bfh = SeamAB.r_bfh := rfl

lemma beta_j_bridge (j : ℕ) (T : ℝ) : LargeLambda.beta_j j T = SeamAB.β_j j T := rfl

lemma K_bfh_bridge (θ T : ℝ) : LargeLambda.K_bfh θ T = SeamAB.K_bfh θ T := rfl

lemma c_bfh_bridge (ℓ : ℕ) (T : ℝ) : LargeLambda.c_bfh ℓ T = SeamAB.c_bfh ℓ T := rfl

lemma z_bfh_bridge (ℓ : ℕ) (T : ℝ) : LargeLambda.z_bfh ℓ T = SeamAB.z_bfh ℓ T := rfl

lemma L_ell_bridge (V : ℝ) (ℓ : ℕ) (T : ℝ) : LargeLambda.L_ell V ℓ T = SeamAB.L_ell V ℓ T := rfl

lemma U_ell_bridge (V : ℝ) (ℓ : ℕ) (T : ℝ) : LargeLambda.U_ell V ℓ T = SeamAB.U_ell V ℓ T := rfl

lemma L_ell'_bridge (V : ℝ) (ℓ : ℕ) (T : ℝ) : LargeLambda.L_ell' V ℓ T = SeamAB.L_ell' V ℓ T := rfl

lemma U_ell'_bridge (V : ℝ) (ℓ : ℕ) (T : ℝ) : LargeLambda.U_ell' V ℓ T = SeamAB.U_ell' V ℓ T := rfl

lemma T_j_bridge {j : ℕ} (hj : 1 ≤ j) (T : ℝ) : LargeLambda.T_j j T = SeamAB.T_j j T := by
  have hj0 : j ≠ 0 := by omega
  unfold LargeLambda.T_j SeamAB.T_j
  simp [hj0, beta_j_bridge]

lemma S_ell_j_bridge {ℓ j : ℕ} (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j) {T δ t : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    LargeLambda.S_ell_j ℓ j T δ t = SeamAB.S_ell_j ℓ j T δ t := by
  have hj : 1 ≤ j := hℓ.trans hℓj
  have hTℓ_nn : 0 ≤ LargeLambda.T_j ℓ T :=
    lt_of_lt_of_le (Real.exp_pos 6) (LargeLambda.T_j_ge_exp6 hT hℓ).1 |>.le
  have hT_mono : LargeLambda.T_j ℓ T ≤ LargeLambda.T_j j T := LargeLambda.T_j_mono hℓj hT
  unfold LargeLambda.S_ell_j LargeLambda.S_ell_x LargeLambda.S_sub LargeLambda.P_sub LargeLambda.Q_sq_sub
  unfold SeamAB.S_ell_j SeamAB.S_ell_x SeamAB.S_sub SeamAB.P_sub SeamAB.Q_sq_sub
  rw [← T_j_bridge hℓ T, ← T_j_bridge hj T]
  rw [LargeLambda.primeIoc_zero_eq_primeSet hTℓ_nn,
    min_eq_left hT_mono,
    min_eq_left (Real.sqrt_nonneg (LargeLambda.T_j j T)),
    LargeLambda.primeIoc_zero_eq_primeSet (le_min hTℓ_nn (Real.sqrt_nonneg _))]

lemma G_ell_j_bridge {V T δ u : ℝ} {ℓ j : ℕ} (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    LargeLambda.G_ell_j V T δ ℓ j u = SeamAB.G_ell_j V T δ ℓ j u := by
  ext t
  unfold LargeLambda.G_ell_j SeamAB.G_ell_j
  simp only [Set.mem_ofPred_eq, L_ell_bridge, U_ell_bridge]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hij : i ≤ j := (Finset.mem_Icc.mp hi).2.trans (by omega)
    rw [S_ell_j_bridge hi1 hij hT]
  · rw [S_ell_j_bridge hℓ hℓj hT]

/-- Transported **Proposition 3.4 / Seam (b)** stated directly on `LargeLambda.G_ell_j` with
`(L_delta δ) ^ (-(1/2 : ℝ))`. -/
theorem prop34_on_LargeLambda_G_ell_j {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        RiemannHypothesis →
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) → δ ≤ 1 / 2 →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ LargeLambda.K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (LargeLambda.L_ell' V ℓ T) (LargeLambda.L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (LargeLambda.L_ell V 1 T + 1)) →
        let W := V - u
        P_cont T ({t | V < W_delta δ t} ∩ LargeLambda.G_ell_j V T δ ℓ j u) ≤
          C * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C' * (LargeLambda.z_bfh ℓ T) ^ 2) ∧
        P_disc T ({t | V < W_delta δ t} ∩ LargeLambda.G_ell_j V T δ ℓ j u) ≤
          C * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C' * (LargeLambda.z_bfh ℓ T) ^ 2) := by
  obtain ⟨C, C', θ₀, T_34, hC, hC', hθ₀, hθ₁, hT34, h34⟩ :=
    SeamAB.f141_prop34_seam_b_both hc hB hC0
  set T₀ : ℝ := max T_34 (Real.exp (Real.exp (Real.exp 200)))
  refine ⟨C, C', θ₀, T₀, hC, hC', hθ₀, hθ₁, le_max_right _ _, ?_⟩
  intro θ T δ V u ℓ j hRH hθ_pos hθ_le hT hδ_lo hδ_hi hδ_ub hV0 hVB hℓ1 hℓj hjK hu2 hu1 W
  have hT34_le : T_34 ≤ T := (le_max_left _ _).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨_, _, hδ_pos⟩ := LargeLambda.bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hLδ_nn : 0 ≤ L_delta δ := Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith))
  have hsqrt_eq : (Real.sqrt (L_delta δ))⁻¹ = (L_delta δ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hLδ_nn]
  have hres := h34 hRH hθ_pos hθ_le hT34_le hδ_lo hδ_hi hV0 hVB hℓ1 hℓj
    (by rwa [← K_bfh_bridge]) (fun h => by simpa [L_ell'_bridge, L_ell_bridge] using hu2 h)
    (fun h => by simpa [L_ell_bridge] using hu1 h)
  rw [G_ell_j_bridge hℓ1 hℓj hT200, z_bfh_bridge, ← hsqrt_eq]
  exact hres

/-! ## 2. Tight Fixed-`W` Range-2 Set Partition -/

/-- **Tight Fixed-`W` Range-2 Set Partition:**
Refines `bfh_range2_set_partition` by indexing the lower-barrier unit bins from the right as
`u = L_ell V ℓ T - (m : ℝ)` (so `W = V - u = c_bfh ℓ T + m` is completely independent of `V`).
Guarantees exact Prop. 3.4 `u`-interval membership (`u ∈ [L_ℓ', L_ℓ]` for `ℓ ≥ 2`, and
`u ∈ [-C_0 L_2, L_1]` for `ℓ = 1`) for every bin. -/
theorem bfh_range2_set_partition_tight {V T δ θ C_0 : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hV_hi : V ≤ 60 * L_2 T) :
    {t | V < W_delta δ t} ⊆
      {t | ∃ m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), C_0 * L_2 T < |LargeLambda.S_ell_j 1 m T δ t|} ∪
      ({t | V < W_delta δ t} ∩ LargeLambda.G_ell V T δ θ (LargeLambda.K_bfh θ T)) ∪
      (⋃ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T),
        LargeLambda.G_ell V T δ θ (ℓ - 1) ∩ (LargeLambda.A_ell V T δ θ ℓ)ᶜ) ∪
      LargeLambda.bfhUpperEv1 V T δ θ ∪
      (⋃ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T), LargeLambda.bfhUpperEv V T δ θ ℓ) ∪
      (⋃ j ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
        ⋃ m ∈ Finset.range (⌊(60 + C_0) * L_2 T⌋₊ + 1),
          if -C_0 * L_2 T ≤ LargeLambda.L_ell V 1 T - (m : ℝ) then
            {t | V < W_delta δ t} ∩ LargeLambda.G_ell_j V T δ 1 j (LargeLambda.L_ell V 1 T - (m : ℝ))
          else ∅) ∪
      (⋃ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T),
        ⋃ j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
          ⋃ m ∈ Finset.range (⌊4 * LargeLambda.c_bfh ℓ T⌋₊ + 1),
            {t | V < W_delta δ t} ∩ LargeLambda.G_ell_j V T δ ℓ j (LargeLambda.L_ell V ℓ T - (m : ℝ))) := by
  intro t htW
  by_cases hS1 : ∃ m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
      C_0 * L_2 T < |LargeLambda.S_ell_j 1 m T δ t|
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS1)))))
  push Not at hS1
  by_cases hGK : t ∈ LargeLambda.G_ell V T δ θ (LargeLambda.K_bfh θ T)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨htW, hGK⟩)))))
  have hfail_ex : ∃ m : ℕ, m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T) ∧
      ∃ j ∈ Finset.Icc m (LargeLambda.K_bfh θ T),
        LargeLambda.S_ell_j m j T δ t ∉ Set.Icc (LargeLambda.L_ell V m T) (LargeLambda.U_ell V m T) := by
    have hnot : ¬ (∀ m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
        ∀ j ∈ Finset.Icc m (LargeLambda.K_bfh θ T),
          LargeLambda.S_ell_j m j T δ t ∈ Set.Icc (LargeLambda.L_ell V m T) (LargeLambda.U_ell V m T)) := hGK
    push Not at hnot; exact hnot
  classical
  have hℓ_spec := Nat.find_spec hfail_ex
  have hℓ_min := fun k (hk : k < Nat.find hfail_ex) => Nat.find_min hfail_ex hk
  generalize hℓ_def : Nat.find hfail_ex = ℓ at hℓ_spec hℓ_min
  have hℓ_mem : ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T) := hℓ_spec.1
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem).1
  have hℓK : ℓ ≤ LargeLambda.K_bfh θ T := (Finset.mem_Icc.mp hℓ_mem).2
  have hG_prev : t ∈ LargeLambda.G_ell V T δ θ (ℓ - 1) := by
    intro m hm j hj
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_lt : m < ℓ := by have := (Finset.mem_Icc.mp hm).2; omega
    have hnot := hℓ_min m hm_lt
    push Not at hnot
    exact hnot (Finset.mem_Icc.mpr ⟨hm1, hm_lt.le.trans hℓK⟩) j hj
  obtain ⟨j, hj_mem, hj_out⟩ := hℓ_spec.2
  have hℓj : ℓ ≤ j := (Finset.mem_Icc.mp hj_mem).1
  have hjK : j ≤ LargeLambda.K_bfh θ T := (Finset.mem_Icc.mp hj_mem).2
  by_cases hℓ_eq1 : ℓ = 1
  · subst hℓ_eq1
    by_cases hhi : LargeLambda.U_ell V 1 T < LargeLambda.S_ell_j 1 j T δ t
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj_mem, hhi⟩)))
    · push Not at hhi
      have hlo : LargeLambda.S_ell_j 1 j T δ t < LargeLambda.L_ell V 1 T := by
        by_contra hge; push Not at hge; exact hj_out ⟨hge, hhi⟩
      have habs := abs_le.mp (hS1 j hj_mem)
      set d : ℝ := LargeLambda.L_ell V 1 T - LargeLambda.S_ell_j 1 j T δ t
      have hd_pos : 0 < d := by dsimp only [d]; linarith only [hlo]
      have hc1_pos : 0 < LargeLambda.c_bfh 1 T := (LargeLambda.c_bfh_pos_and_anti (i := 1) le_rfl hT).1
      have hd_le : d ≤ (60 + C_0) * L_2 T := by
        dsimp only [d]; unfold LargeLambda.L_ell
        linarith only [hV_hi, habs.1, hc1_pos]
      set m : ℕ := ⌊d⌋₊
      have hm_le_d : (m : ℝ) ≤ d := Nat.floor_le hd_pos.le
      have hd_lt_m1 : d < (m : ℝ) + 1 := Nat.lt_floor_add_one d
      have hm_mem : m ∈ Finset.range (⌊(60 + C_0) * L_2 T⌋₊ + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hd_le))
      have hu_ge : -C_0 * L_2 T ≤ LargeLambda.L_ell V 1 T - (m : ℝ) := by
        dsimp only [d] at hm_le_d; linarith only [hm_le_d, habs.1]
      have hbin : LargeLambda.S_ell_j 1 j T δ t ∈
          Set.Icc (LargeLambda.L_ell V 1 T - (m : ℝ) - 1) (LargeLambda.L_ell V 1 T - (m : ℝ)) := by
        dsimp only [d] at hm_le_d hd_lt_m1
        exact ⟨by linarith only [hd_lt_m1], by linarith only [hm_le_d]⟩
      have hGj : t ∈ LargeLambda.G_ell_j V T δ 1 j (LargeLambda.L_ell V 1 T - (m : ℝ)) := by
        refine ⟨fun i hi => ?_, hbin⟩
        have := Finset.mem_Icc.mp hi; omega
      refine Or.inl (Or.inr ?_)
      refine Set.mem_biUnion hj_mem (Set.mem_biUnion hm_mem ?_)
      simp only [hu_ge, ↓reduceIte]
      exact ⟨htW, hGj⟩
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hℓ_mem2 : ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T) := Finset.mem_Icc.mpr ⟨hℓ2, hℓK⟩
    by_cases htA : t ∈ LargeLambda.A_ell V T δ θ ℓ
    · by_cases hhi : LargeLambda.U_ell V ℓ T < LargeLambda.S_ell_j ℓ j T δ t
      · refine Or.inl (Or.inl (Or.inr ?_))
        exact Set.mem_biUnion hℓ_mem2 ⟨⟨hG_prev, htA⟩, ⟨j, hj_mem, hhi⟩⟩
      · push Not at hhi
        have hlo : LargeLambda.S_ell_j ℓ j T δ t < LargeLambda.L_ell V ℓ T := by
          by_contra hge; push Not at hge; exact hj_out ⟨hge, hhi⟩
        have hprime := LargeLambda.G_ell_inter_A_ell_mem_Icc_prime hT hℓ2 hℓj hjK hG_prev htA
        set d : ℝ := LargeLambda.L_ell V ℓ T - LargeLambda.S_ell_j ℓ j T δ t
        have hd_pos : 0 < d := by dsimp only [d]; linarith only [hlo]
        have hd_le : d ≤ 4 * LargeLambda.c_bfh ℓ T := by
          dsimp only [d]
          have h1 := hprime.1
          unfold LargeLambda.L_ell' at h1
          unfold LargeLambda.L_ell
          linarith only [h1]
        set m : ℕ := ⌊d⌋₊
        have hm_le_d : (m : ℝ) ≤ d := Nat.floor_le hd_pos.le
        have hd_lt_m1 : d < (m : ℝ) + 1 := Nat.lt_floor_add_one d
        have hm_mem : m ∈ Finset.range (⌊4 * LargeLambda.c_bfh ℓ T⌋₊ + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hd_le))
        have hbin : LargeLambda.S_ell_j ℓ j T δ t ∈
            Set.Icc (LargeLambda.L_ell V ℓ T - (m : ℝ) - 1) (LargeLambda.L_ell V ℓ T - (m : ℝ)) := by
          dsimp only [d] at hm_le_d hd_lt_m1
          exact ⟨by linarith only [hd_lt_m1], by linarith only [hm_le_d]⟩
        have hGj : t ∈ LargeLambda.G_ell_j V T δ ℓ j (LargeLambda.L_ell V ℓ T - (m : ℝ)) :=
          ⟨fun i hi => hG_prev i hi j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).2.trans (by omega), hjK⟩), hbin⟩
        refine Or.inr ?_
        exact Set.mem_biUnion hℓ_mem2 (Set.mem_biUnion hj_mem (Set.mem_biUnion hm_mem ⟨htW, hGj⟩))
    · refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
      exact Set.mem_biUnion hℓ_mem2 ⟨hG_prev, htA⟩

/-! ## 3. Uniform Deterministic Prop. 3.4 Double-Sum Bound -/

private lemma w_div_two_log_ge_sqrt_split {c_val : ℝ} (hc : 1 < c_val) (m : ℕ) :
    Real.sqrt c_val / 8 + Real.sqrt (m : ℝ) / 8 ≤
      (c_val + (m : ℝ)) / (2 * Real.log (c_val + (m : ℝ))) := by
  set w : ℝ := c_val + (m : ℝ)
  have hw_gt1 : 1 < w := by dsimp only [w]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hw_pos : 0 < w := by linarith
  have hsw_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  have hlog_pos : 0 < Real.log w := Real.log_pos hw_gt1
  have hlog_le : Real.log w ≤ 2 * Real.sqrt w := by
    have h1 := Real.log_le_sub_one_of_pos hsw_pos
    have hsq : Real.log w = 2 * Real.log (Real.sqrt w) := by
      have : Real.log ((Real.sqrt w) ^ 2) = 2 * Real.log (Real.sqrt w) := by
        rw [Real.log_pow]; norm_num
      rwa [Real.sq_sqrt hw_pos.le] at this
    linarith only [h1, hsq]
  have hstep1 : Real.sqrt w / 4 ≤ w / (2 * Real.log w) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : Real.sqrt w * (2 * Real.log w) ≤ Real.sqrt w * (4 * Real.sqrt w) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog_le]) hsw_pos.le
    have h2 : Real.sqrt w * (4 * Real.sqrt w) = 4 * w := by
      have := Real.mul_self_sqrt hw_pos.le; linarith [show Real.sqrt w * (4 * Real.sqrt w) = 4 * (Real.sqrt w * Real.sqrt w) by ring]
    linarith only [h1, h2]
  have hsplit : Real.sqrt c_val + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt w := by
    have hsq : (Real.sqrt c_val + Real.sqrt (m : ℝ)) ^ 2 ≤ (2 * Real.sqrt w) ^ 2 := by
      have hsc : Real.sqrt c_val ^ 2 = c_val := Real.sq_sqrt (by linarith)
      have hsm : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have hsw : Real.sqrt w ^ 2 = c_val + (m : ℝ) := Real.sq_sqrt hw_pos.le
      nlinarith [sq_nonneg (Real.sqrt c_val - Real.sqrt (m : ℝ)), hsc, hsm, hsw]
    nlinarith [Real.sqrt_nonneg c_val, Real.sqrt_nonneg (m : ℝ), hsw_pos]
  linarith only [hstep1, hsplit]

private lemma sum_exp_neg_sqrt_div8_le (N : ℕ) :
    ∑ m ∈ Finset.range N, Real.exp (-Real.sqrt (m : ℝ) / 8) ≤ 196609 := by
  have hterm : ∀ m : ℕ, 1 ≤ m → Real.exp (-Real.sqrt (m : ℝ) / 8) ≤ 98304 / ((m : ℝ) ^ 2) := fun m hm => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    set x : ℝ := Real.sqrt (m : ℝ) / 8
    have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have hsum := Real.sum_le_exp_of_nonneg hx_nn 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    have hx4_le : x ^ 4 / 24 ≤ Real.exp x := by
      have h1 : 0 ≤ x ^ 2 / 2 := by positivity
      have h2 : 0 ≤ x ^ 3 / 6 := by positivity
      norm_num at hsum; linarith only [hsum, hx_nn, h1, h2]
    have hx4_eq : x ^ 4 / 24 = (m : ℝ) ^ 2 / 98304 := by
      dsimp only [x]
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      have h4 : Real.sqrt (m : ℝ) ^ 4 = (m : ℝ) ^ 2 := by
        calc Real.sqrt (m : ℝ) ^ 4 = (Real.sqrt (m : ℝ) ^ 2) ^ 2 := by ring
          _ = (m : ℝ) ^ 2 := by rw [hsq]
      rw [div_pow, h4]; ring
    rw [hx4_eq] at hx4_le
    rw [show -Real.sqrt (m : ℝ) / 8 = -x by dsimp only [x]; ring, Real.exp_neg]
    have hinv := inv_anti₀ (by positivity : 0 < (m : ℝ) ^ 2 / 98304) hx4_le
    rwa [inv_div] at hinv
  have hinv_sq : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
    have htel : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ r ihr =>
        by_cases hr : r = 0
        · subst hr; norm_num
        · have hr1 : 1 ≤ r := by omega
          have hIcc' : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc', Finset.sum_insert (by simp)]
          have hstep := ihr hr1
          have hrp : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
          have hdiff : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
            rw [sub_eq_add_neg, one_div, one_div, one_div]
            have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            rw [← sub_nonneg]
            have hident : (r : ℝ)⁻¹ + -((r : ℝ) + 1)⁻¹ - (((r : ℝ) + 1) ^ 2)⁻¹ =
                1 / ((r : ℝ) * ((r : ℝ) + 1) ^ 2) := by
              field_simp [hrp.ne', (by linarith : (r : ℝ) + 1 ≠ 0)]
              ring
            rw [hident]; positivity
          linarith only [hstep, hdiff]
    intro M
    cases M with
    | zero => simp
    | succ k =>
      exact (htel (k + 1) (by omega)).trans
        (by linarith [show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity])
  cases N with
  | zero => simp
  | succ K =>
    have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : Real.exp (-Real.sqrt ((0 : ℕ) : ℝ) / 8) = 1 := by simp
    rw [h0]
    have hrest : ∑ m ∈ Finset.Icc 1 K, Real.exp (-Real.sqrt (m : ℝ) / 8) ≤ 98304 * 2 := by
      calc ∑ m ∈ Finset.Icc 1 K, Real.exp (-Real.sqrt (m : ℝ) / 8)
          ≤ ∑ m ∈ Finset.Icc 1 K, 98304 * ((1 : ℝ) / ((m : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun m hm => by
              rw [mul_one_div]; exact hterm m (Finset.mem_Icc.mp hm).1
        _ = 98304 * ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / ((m : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ 98304 * 2 := mul_le_mul_of_nonneg_left (hinv_sq K) (by norm_num)
    linarith only [hrest]

/-- **Uniform Prop. 3.4 Double-Sum Bound (`prop34_double_sum_bound`):**
For any `C' > 0`, there exists a constant `M_34 > 0` (depending ONLY on `C'`, completely
independent of `θ, T, δ, V, κ₀`, and of the bin-count function `M : ℕ → ℕ`) such that for all
`0 < θ ≤ 1/10`, `T ≥ exp(exp(exp 200))`, `beta0 T ≤ θ`, and ANY `M : ℕ → ℕ`:
`∑ ℓ ∈ Icc 1 K, ∑ j ∈ Icc ℓ K, ∑ m ∈ range (M ℓ), exp(-(c_ℓ + m)/(2 log(c_ℓ + m)) + C' z_ℓ²) ≤ M_34`. -/
theorem prop34_double_sum_bound {C' : ℝ} (hC' : 0 < C') :
    ∃ M_34 : ℝ, 0 < M_34 ∧
      ∀ {θ T : ℝ}, 0 < θ → θ ≤ 1 / 10 → beta0 T ≤ θ →
        Real.exp (Real.exp (Real.exp 200)) ≤ T →
        ∀ M : ℕ → ℕ,
          ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
            ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
              ∑ m ∈ Finset.range (M ℓ),
                Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
                    (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                  C' * (LargeLambda.z_bfh ℓ T) ^ 2) ≤ M_34 := by
  set A : ℝ := C' + 1
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  set Z₀ : ℝ := 96 * (180 : ℝ) ^ 3 * A
  set E_sup : ℝ := Real.exp (A * (1 + Z₀ ^ 2))
  set q : ℝ := Real.exp (-(1 : ℝ) / 290880)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1mq : 0 < 1 - q := by linarith
  set M_34 : ℝ := 196609 * 102 * E_sup * (1 / (1 - q))
  have hM_pos : 0 < M_34 := by dsimp only [M_34, E_sup]; positivity
  refine ⟨M_34, hM_pos, fun {θ T} hθ hθ1 hθ_gt hT200 M => ?_⟩
  have hsup : ∀ z : ℝ, 0 ≤ z → A * (1 + z ^ 2) - Real.exp (z / 180) / 16 ≤ A * (1 + Z₀ ^ 2) := fun z hz => by
    by_cases hle : z ≤ Z₀
    · have hz2 : z ^ 2 ≤ Z₀ ^ 2 := pow_le_pow_left₀ hz hle 2
      have h1 := mul_le_mul_of_nonneg_left (show 1 + z ^ 2 ≤ 1 + Z₀ ^ 2 by linarith only [hz2]) hA_pos.le
      have h2 : 0 ≤ Real.exp (z / 180) / 16 := by positivity
      linarith only [h1, h2]
    · push Not at hle
      have hcube : (z / 180) ^ 3 / 6 ≤ Real.exp (z / 180) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ z / 180) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
        have hsq : 0 ≤ (z / 180) ^ 2 / 2 := by positivity
        norm_num at hsum; linarith only [hsum, hz, hsq]
      have hAz2 : A * z ^ 2 ≤ ((z / 180) ^ 3 / 6) / 16 := by
        have h1 : 96 * (180 : ℝ) ^ 3 * A ≤ z := by dsimp only [Z₀] at hle; linarith only [hle]
        have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg z)
        have heq : z * z ^ 2 = 96 * (180 : ℝ) ^ 3 * (((z / 180) ^ 3 / 6) / 16) := by ring
        have hpos : (0 : ℝ) < 96 * (180 : ℝ) ^ 3 := by norm_num
        nlinarith only [hmul, heq, hpos]
      have hZ2 : 0 ≤ A * Z₀ ^ 2 := by positivity
      linarith only [hAz2, hcube, hZ2]
  have hℓ_bound : ∀ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
      (∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
        ∑ m ∈ Finset.range (M ℓ),
          Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
              (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
            C' * (LargeLambda.z_bfh ℓ T) ^ 2)) ≤
        196609 * 102 * E_sup * q ^ (LargeLambda.K_bfh θ T - ℓ) := fun ℓ hℓ => by
    obtain ⟨hℓ1, hℓK⟩ := Finset.mem_Icc.mp hℓ
    have hb_pos := LargeLambda.beta_j_pos (j := ℓ) hT200
    have hz_pos := (LargeLambda.z_bfh_bounds hθ hθ1 hθ_gt hT200 hℓ1 hℓK).1
    have hc_eq : LargeLambda.c_bfh ℓ T = Real.exp (LargeLambda.z_bfh ℓ T / 90) := by
      unfold LargeLambda.c_bfh LargeLambda.z_bfh
      rw [Real.rpow_def_of_pos hb_pos, Real.log_div one_ne_zero hb_pos.ne', Real.log_one, zero_sub]
      congr 1; ring
    have hc_gt1 : 1 < LargeLambda.c_bfh ℓ T := by
      rw [hc_eq, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith only [hz_pos])
    have hsqrt_c_eq : Real.sqrt (LargeLambda.c_bfh ℓ T) = Real.exp (LargeLambda.z_bfh ℓ T / 180) := by
      rw [hc_eq, ← Real.exp_half]; congr 1; ring
    have hm_sum : ∑ m ∈ Finset.range (M ℓ),
          Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
              (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
            C' * (LargeLambda.z_bfh ℓ T) ^ 2) ≤
        196609 * Real.exp (-Real.sqrt (LargeLambda.c_bfh ℓ T) / 8 + C' * (LargeLambda.z_bfh ℓ T) ^ 2) := by
      calc ∑ m ∈ Finset.range (M ℓ),
            Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
                (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
              C' * (LargeLambda.z_bfh ℓ T) ^ 2)
          ≤ ∑ m ∈ Finset.range (M ℓ),
              Real.exp (-Real.sqrt (LargeLambda.c_bfh ℓ T) / 8 + C' * (LargeLambda.z_bfh ℓ T) ^ 2) *
                Real.exp (-Real.sqrt (m : ℝ) / 8) := Finset.sum_le_sum fun m _ => by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have h1 := w_div_two_log_ge_sqrt_split hc_gt1 m
            have hneg : -(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
                (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) =
                -((LargeLambda.c_bfh ℓ T + (m : ℝ)) /
                  (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ)))) := by ring
            linarith only [h1, hneg]
        _ = Real.exp (-Real.sqrt (LargeLambda.c_bfh ℓ T) / 8 + C' * (LargeLambda.z_bfh ℓ T) ^ 2) *
              ∑ m ∈ Finset.range (M ℓ), Real.exp (-Real.sqrt (m : ℝ) / 8) := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (-Real.sqrt (LargeLambda.c_bfh ℓ T) / 8 + C' * (LargeLambda.z_bfh ℓ T) ^ 2) * 196609 :=
            mul_le_mul_of_nonneg_left (sum_exp_neg_sqrt_div8_le (M ℓ)) (Real.exp_pos _).le
        _ = _ := by ring
    have hK_diff : (LargeLambda.K_bfh θ T : ℝ) - (ℓ : ℝ) ≤ 101 * LargeLambda.z_bfh ℓ T := by
      have hstep : LargeLambda.beta_j (LargeLambda.K_bfh θ T) T =
          (101 / 100 : ℝ) ^ (LargeLambda.K_bfh θ T - ℓ) * LargeLambda.beta_j ℓ T := by
        unfold LargeLambda.beta_j
        rw [← mul_assoc, ← pow_add, show LargeLambda.K_bfh θ T - ℓ + (ℓ - 1) = LargeLambda.K_bfh θ T - 1 by omega]
      have hpow_le : (101 / 100 : ℝ) ^ (LargeLambda.K_bfh θ T - ℓ) ≤ 1 / LargeLambda.beta_j ℓ T := by
        rw [le_div_iff₀ hb_pos, ← hstep]
        exact (LargeLambda.beta_j_K_bounds hθ hθ_gt hT200).2.trans (by linarith only [hθ1])
      have hlog := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow] at hlog
      have hlogr : (1 / 101 : ℝ) ≤ Real.log (101 / 100 : ℝ) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 101 / 100)
        norm_num at h1; exact h1
      have hnat : ((LargeLambda.K_bfh θ T - ℓ : ℕ) : ℝ) = (LargeLambda.K_bfh θ T : ℝ) - (ℓ : ℝ) :=
        Nat.cast_sub hℓK
      rw [hnat] at hlog
      have hdiff_nn : 0 ≤ (LargeLambda.K_bfh θ T : ℝ) - (ℓ : ℝ) := by
        exact_mod_cast (by omega : 0 ≤ LargeLambda.K_bfh θ T - ℓ)
      have hmul := mul_le_mul_of_nonneg_left hlogr hdiff_nn
      change ((LargeLambda.K_bfh θ T : ℝ) - (ℓ : ℝ)) * Real.log (101 / 100) ≤ LargeLambda.z_bfh ℓ T at hlog
      linarith only [hmul, hlog]
    have hcard_eq : ((Finset.Icc ℓ (LargeLambda.K_bfh θ T)).card : ℝ) =
        (LargeLambda.K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 := by
      rw [Nat.card_Icc]; have : LargeLambda.K_bfh θ T + 1 - ℓ = LargeLambda.K_bfh θ T - ℓ + 1 := by omega
      rw [this]; push_cast [Nat.cast_sub hℓK]; ring
    have hcard_le : ((Finset.Icc ℓ (LargeLambda.K_bfh θ T)).card : ℝ) ≤
        102 * Real.exp (1 + (LargeLambda.z_bfh ℓ T) ^ 2) := by
      rw [hcard_eq]
      have h1 : (LargeLambda.K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 ≤ 102 * (1 + (LargeLambda.z_bfh ℓ T) ^ 2) := by
        nlinarith [sq_nonneg (LargeLambda.z_bfh ℓ T - 1), hK_diff]
      have h2 := Real.add_one_le_exp (1 + (LargeLambda.z_bfh ℓ T) ^ 2)
      linarith only [h1, h2]
    have hsc_lb : ((LargeLambda.K_bfh θ T - ℓ : ℕ) : ℝ) / 18180 ≤ Real.sqrt (LargeLambda.c_bfh ℓ T) := by
      rw [hsqrt_c_eq]
      have h1 : ((LargeLambda.K_bfh θ T - ℓ : ℕ) : ℝ) / 18180 ≤ LargeLambda.z_bfh ℓ T / 180 := by
        rw [Nat.cast_sub hℓK]; linarith only [hK_diff]
      have h2 := Real.add_one_le_exp (LargeLambda.z_bfh ℓ T / 180)
      linarith only [h1, h2]
    have hq_pow : Real.exp (-Real.sqrt (LargeLambda.c_bfh ℓ T) / 16) ≤ q ^ (LargeLambda.K_bfh θ T - ℓ) := by
      dsimp only [q]
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      linarith only [hsc_lb]
    have hexp_sup : Real.exp (1 + (LargeLambda.z_bfh ℓ T) ^ 2) *
        Real.exp (-Real.sqrt (LargeLambda.c_bfh ℓ T) / 8 + C' * (LargeLambda.z_bfh ℓ T) ^ 2) ≤
        E_sup * q ^ (LargeLambda.K_bfh θ T - ℓ) := by
      have h1 : Real.exp (1 + (LargeLambda.z_bfh ℓ T) ^ 2) *
          Real.exp (-Real.sqrt (LargeLambda.c_bfh ℓ T) / 8 + C' * (LargeLambda.z_bfh ℓ T) ^ 2) ≤
          Real.exp (A * (1 + (LargeLambda.z_bfh ℓ T) ^ 2) - Real.sqrt (LargeLambda.c_bfh ℓ T) / 16) *
            Real.exp (-Real.sqrt (LargeLambda.c_bfh ℓ T) / 16) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        dsimp only [A]; linarith only [hC']
      refine h1.trans (mul_le_mul ?_ hq_pow (Real.exp_pos _).le (Real.exp_pos _).le)
      dsimp only [E_sup]
      refine Real.exp_le_exp.mpr ?_
      rw [hsqrt_c_eq]; exact hsup (LargeLambda.z_bfh ℓ T) hz_pos.le
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((Finset.Icc ℓ (LargeLambda.K_bfh θ T)).card : ℝ) *
          ∑ m ∈ Finset.range (M ℓ),
            Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
                (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
              C' * (LargeLambda.z_bfh ℓ T) ^ 2)
        ≤ (102 * Real.exp (1 + (LargeLambda.z_bfh ℓ T) ^ 2)) *
            (196609 * Real.exp (-Real.sqrt (LargeLambda.c_bfh ℓ T) / 8 + C' * (LargeLambda.z_bfh ℓ T) ^ 2)) :=
          mul_le_mul hcard_le hm_sum (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
      _ = 196609 * 102 * (Real.exp (1 + (LargeLambda.z_bfh ℓ T) ^ 2) *
            Real.exp (-Real.sqrt (LargeLambda.c_bfh ℓ T) / 8 + C' * (LargeLambda.z_bfh ℓ T) ^ 2)) := by ring
      _ ≤ 196609 * 102 * (E_sup * q ^ (LargeLambda.K_bfh θ T - ℓ)) :=
          mul_le_mul_of_nonneg_left hexp_sup (by positivity)
      _ = 196609 * 102 * E_sup * q ^ (LargeLambda.K_bfh θ T - ℓ) := by ring
  have hgeom : ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), q ^ (LargeLambda.K_bfh θ T - ℓ) ≤ 1 / (1 - q) := by
    set K := LargeLambda.K_bfh θ T
    have hbij : ∑ ℓ ∈ Finset.Icc 1 K, q ^ (K - ℓ) = ∑ k ∈ Finset.range K, q ^ k := by
      refine Finset.sum_nbij (fun ℓ => K - ℓ) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ℓ hℓ; rw [Finset.mem_range]
        have := Finset.mem_Icc.mp hℓ; omega
      · intro ℓ₁ h₁ ℓ₂ h₂ heq
        dsimp only at heq
        have a := Finset.mem_Icc.mp (Finset.mem_coe.mp h₁)
        have b := Finset.mem_Icc.mp (Finset.mem_coe.mp h₂)
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
        exact ⟨K - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    rw [hbij, geom_sum_eq hq_lt1.ne]
    have hnum : 1 - q ^ K ≤ 1 := by linarith [pow_nonneg hq_pos.le K]
    have hrew : (q ^ K - 1) / (q - 1) = (1 - q ^ K) / (1 - q) := by
      have hne1 : q - 1 ≠ 0 := by linarith
      have hne2 : 1 - q ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hnum h1mq.le
  calc ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
        ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
          ∑ m ∈ Finset.range (M ℓ),
            Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
                (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
              C' * (LargeLambda.z_bfh ℓ T) ^ 2)
      ≤ ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
          196609 * 102 * E_sup * q ^ (LargeLambda.K_bfh θ T - ℓ) := Finset.sum_le_sum hℓ_bound
    _ = 196609 * 102 * E_sup * ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), q ^ (LargeLambda.K_bfh θ T - ℓ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 196609 * 102 * E_sup * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom (by positivity)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: lock-step bridge on `r_bfh, K_bfh, c_bfh, z_bfh` and uniform Prop. 3.4
double-sum constant `M_34 > 0` at `C' = 1`. -/
example : LargeLambda.r_bfh = SeamAB.r_bfh ∧ ∃ M_34 : ℝ, 0 < M_34 := by
  obtain ⟨M_34, hM, _⟩ := prop34_double_sum_bound one_pos
  exact ⟨r_bfh_bridge, M_34, hM⟩

end MicroWindow.Main
