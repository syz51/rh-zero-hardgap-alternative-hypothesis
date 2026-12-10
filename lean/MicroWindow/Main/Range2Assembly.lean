/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Main.Range2Aux
import Mathlib.Tactic

/-!
# companion Wave 2B-2 — Range-2 Prop. 3.4 Summation & Fubini Integration (`Range2Assembly`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) assembly of the micro-to-
intermediate Range-2 bounds on `c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T) ^ 13`, `δ ≤ 1/2`:
1. **Pointwise Corollary 2 Range-2 (`range2_assembly_cont`, `range2_assembly_disc`):**
   combines `range2_partition_upper_bound`, `bfh_max_S1_tail_{cont,disc}`,
   `bfh_lemma65_{cont,disc}`, `bfh_lemma62_{cont,disc}`, `bfh_lemma61_{cont,disc}`,
   `prop34_on_LargeLambda_G_ell_j`, `F141MicroWindow.range2_fubini_and_endpoint_algebra.2.1`,
   and `prop34_double_sum_bound` to prove
   `P_* T {t | V < W_delta δ t} ≤ C(c, κ₀) * (L_delta δ)^(-1/2) * exp(-V² / L_delta δ)`
   for `κ₀ * L_delta δ ≤ V ≤ (1/2) * L_delta δ` with **`T₀(c)` strictly independent of `κ₀`**.
2. **Integrated Theorem 1 Range-2 (`range2_assembly_cont`, `range2_assembly_disc`):**
   integrates the exact same partition + Prop. 3.4 sum over `V ∈ [(1/8) L_δ, 60 L_2 T]` via
   `gaussian_shifted_interval_integral_le` to prove
   `∫ V in ((1/8) * L_delta δ)..(60 * L_2 T), Real.exp V * P_* T {t | V < W_delta δ t} ≤ C * δ^(-1/4)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.Core
open MicroWindow.SeamC
open MicroWindow.LargeLambda

namespace MicroWindow.Main

noncomputable section

/-! ## 1. Shared Unified Range-2 Master Engine (Cor. 2 Pointwise & Thm. 1 Integrated) -/

private lemma range2_unified_engine {c : ℝ} (hc : 0 < c)
    {P : ℝ → Set ℝ → ℝ}
    (hP_nn : ∀ T, 0 < T → ∀ E, 0 ≤ P T E)
    (hP_mono : ∀ T, 0 < T → ∀ {A B : Set ℝ}, A ⊆ B → P T A ≤ P T B)
    (hP_union : ∀ T, 0 < T → ∀ A B : Set ℝ, P T (A ∪ B) ≤ P T A + P T B)
    (hP_iUnion : ∀ {ι : Type} (s : Finset ι) (T : ℝ), 0 < T → ∀ E : ι → Set ℝ,
      P T (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P T (E i))
    (hP_empty : ∀ T, 0 < T → P T ∅ = 0)
    (hMaxS1 : ∀ {θ B : ℝ}, 0 < θ → θ ≤ 1 / 10 → 1 ≤ B →
      ∃ C_0 T_0 : ℝ, 0 < C_0 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_0 ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T_0 ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          P T {t | ∃ m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), C_0 * L_2 T < |LargeLambda.S_ell_j 1 m T δ t|} ≤
            Real.exp (-2 * (B + 3) * L_2 T)))
    (hLem65 : ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ C_65 T₀ : ℝ, 0 < C_65 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          ∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
            P T ({t | V < W_delta δ t} ∩ LargeLambda.G_ell V T δ θ (LargeLambda.K_bfh θ T)) ≤
              C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))))
    (hLem62 : ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
        (RiemannHypothesis → ∀ κ₀ : ℝ, 0 < κ₀ → ∃ C_62 : ℝ, 0 < C_62 ∧
          ∀ {T δ V : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
            κ₀ * L_delta δ ≤ V → V ≤ 60 * L_2 T →
            P T (LargeLambda.bfhUpperEv1 V T δ θ) +
              ∑ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T), P T (LargeLambda.bfhUpperEv V T δ θ ℓ) ≤
              C_62 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))))
    (hLem61 : ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ C_61 T₀ : ℝ, 0 < C_61 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          ∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
            ∑ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T),
                P T (LargeLambda.G_ell V T δ θ (ℓ - 1) ∩ (LargeLambda.A_ell V T δ θ ℓ)ᶜ) ≤
              C_61 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))))
    (hProp34 : ∀ {C0 : ℝ}, 1 ≤ C0 →
      ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
        Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
        ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
          RiemannHypothesis →
          0 < θ → θ ≤ θ₀ → T₀ ≤ T →
          c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) → δ ≤ 1 / 2 →
          0 < V → V ≤ 60 * L_2 T →
          1 ≤ ℓ → ℓ ≤ j → j ≤ LargeLambda.K_bfh θ T →
          (2 ≤ ℓ → u ∈ Set.Icc (LargeLambda.L_ell' V ℓ T) (LargeLambda.L_ell V ℓ T)) →
          (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (LargeLambda.L_ell V 1 T + 1)) →
          let W := V - u
          P T ({t | V < W_delta δ t} ∩ LargeLambda.G_ell_j V T δ ℓ j u) ≤
            C * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C' * (LargeLambda.z_bfh ℓ T) ^ 2)) :
    (∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C_cor : ℝ, 0 < C_cor ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T₀ ≤ T →
          c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
          P T {t | V < W_delta δ t} ≤
            C_cor * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ))) ∧
    (∃ C_int T₀ : ℝ, 0 < C_int ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
        ∫ V in ((1 / 8 : ℝ) * L_delta δ)..(60 * L_2 T),
          Real.exp V * P T {t | V < W_delta δ t} ≤ C_int * δ ^ (-(1 / 4 : ℝ)))) := by
  -- Step 1: Fix `C_0` from `hMaxS1` at `θ = 1/10, B = 60` (avoiding `θ`↔`C_0` circularity)
  obtain ⟨C_0_raw, T_S1, hC0_raw, hTS1_200, hS1_bd⟩ := hMaxS1 (θ := 1 / 10) (B := 60)
    (by norm_num) le_rfl (by norm_num)
  set C_0 : ℝ := max 1 C_0_raw
  have hC0_ge1 : 1 ≤ C_0 := le_max_left 1 C_0_raw
  -- Step 2: Obtain Prop. 3.4 & Lemmas 6.5, 6.2, 6.1 and lock one common `θ`
  obtain ⟨C_34, C'_34, θ_34, T_34, hC34, hC'34, hθ34, hθ34_le, hT34_200, h34_bd⟩ := hProp34 hC0_ge1
  obtain ⟨θ_65, hθ65, _, h65_all⟩ := hLem65
  obtain ⟨θ_62, hθ62, _, h62_all⟩ := hLem62
  obtain ⟨θ_61, hθ61, _, h61_all⟩ := hLem61
  set θ : ℝ := min (min θ_34 θ_65) (min θ_62 θ_61)
  have hθ_pos : 0 < θ := lt_min (lt_min hθ34 hθ65) (lt_min hθ62 hθ61)
  have hθ_34 : θ ≤ θ_34 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ_65 : θ ≤ θ_65 := (min_le_left _ _).trans (min_le_right _ _)
  have hθ_62 : θ ≤ θ_62 := (min_le_right _ _).trans (min_le_left _ _)
  have hθ_61 : θ ≤ θ_61 := (min_le_right _ _).trans (min_le_right _ _)
  have hθ_le10 : θ ≤ 1 / 10 := hθ_34.trans (hθ34_le.trans (by norm_num))
  obtain ⟨C_65, T_65, hC65, hT65_200, h65_bd⟩ := h65_all θ hθ_pos hθ_65
  obtain ⟨T_62, hT62_200, h62_bd⟩ := h62_all θ hθ_pos hθ_62
  obtain ⟨C_61, T_61, hC61, hT61_200, h61_bd⟩ := h61_all θ hθ_pos hθ_61
  obtain ⟨M_34, hM34, hM34_bd⟩ := prop34_double_sum_bound hC'34
  -- Step 3: Lock ONE `T₀` independent of `κ₀`
  set L2_req : ℝ := max (1 / θ) (|Real.log (1 / c)| + 10)
  set T₀ : ℝ := max (max (max T_S1 T_34) (max T_65 T_62)) (max T_61 (Real.exp (Real.exp L2_req)))
  have hT₀_200 : Real.exp (Real.exp (Real.exp 200)) ≤ T₀ :=
    hTS1_200.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  -- Common `T ≥ T₀` unpacking
  have hunpack : ∀ {T : ℝ}, T₀ ≤ T →
      T_S1 ≤ T ∧ T_34 ≤ T ∧ T_65 ≤ T ∧ T_62 ≤ T ∧ T_61 ≤ T ∧
      Real.exp (Real.exp (Real.exp 200)) ≤ T ∧ beta0 T ≤ θ ∧ |Real.log (1 / c)| ≤ L_2 T := by
    intro T hT
    have hTS1 : T_S1 ≤ T := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
    have hT34 : T_34 ≤ T := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hT
    have hT65 : T_65 ≤ T := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
    have hT62 : T_62 ≤ T := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hT
    have hT61 : T_61 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
    have hTL : Real.exp (Real.exp L2_req) ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
    have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hTS1_200.trans hTS1
    obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
    have hL2_req : L2_req ≤ L_2 T := by
      have h1 : Real.exp L2_req ≤ Real.log T := by
        rw [← Real.log_exp (Real.exp L2_req)]; exact Real.log_le_log (Real.exp_pos _) hTL
      unfold L_2; rw [← Real.log_exp L2_req]; exact Real.log_le_log (Real.exp_pos _) h1
    have hβ0_le : beta0 T ≤ θ := by
      have h1 : 1 / θ ≤ L_2 T := (le_max_left _ _).trans hL2_req
      have h2 : L_2 T ≤ (L_2 T) ^ (30 : ℝ) := by
        simpa [Real.rpow_natCast] using
          pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 30)
      unfold beta0; rw [Real.rpow_neg hL2_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hL2_pos _)]
      have h3 : 1 ≤ θ * L_2 T := by have := (div_le_iff₀ hθ_pos).mp h1; linarith only [this]
      exact h3.trans (mul_le_mul_of_nonneg_left h2 hθ_pos.le)
    have hLc : |Real.log (1 / c)| ≤ L_2 T := by
      have := (le_max_right (1 / θ) (|Real.log (1 / c)| + 10)).trans hL2_req; linarith only [this]
    exact ⟨hTS1, hT34, hT65, hT62, hT61, hT200, hβ0_le, hLc⟩
  -- Common `max |S_1|` bound at `θ` and `C_0`
  have hS1_at_θ : ∀ (hRH : RiemannHypothesis) {T δ : ℝ}, T₀ ≤ T →
      c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
      P T {t | ∃ m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), C_0 * L_2 T < |LargeLambda.S_ell_j 1 m T δ t|} ≤
        Real.exp (-126 * L_2 T) := by
    intro hRH T δ hT hδ_lo hδ_hi hδ_ub
    obtain ⟨hTS1, _, _, _, _, hT200, _, _⟩ := hunpack hT
    have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT200
    have hL2_pos := (large_lambda_tower_L3 hT200).2.2.1
    have hsub : {t | ∃ m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), C_0 * L_2 T < |LargeLambda.S_ell_j 1 m T δ t|} ⊆
        {t | ∃ m ∈ Finset.Icc 1 (LargeLambda.K_bfh (1 / 10) T), C_0_raw * L_2 T < |LargeLambda.S_ell_j 1 m T δ t|} := by
      intro t ⟨m, hm, hgt⟩
      have hmK : m ≤ LargeLambda.K_bfh (1 / 10) T :=
        (Finset.mem_Icc.mp hm).2.trans (LargeLambda.K_bfh_mono_theta hθ_pos hθ_le10 hT200)
      refine ⟨m, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, hmK⟩, ?_⟩
      have hC_le : C_0_raw * L_2 T ≤ C_0 * L_2 T :=
        mul_le_mul_of_nonneg_right (le_max_right 1 C_0_raw) hL2_pos.le
      linarith only [hC_le, hgt]
    have h1 := (hP_mono T hT_pos hsub).trans (hS1_bd hRH hTS1 hδ_lo hδ_hi hδ_ub)
    have heq : (-2 * ((60 : ℝ) + 3) * L_2 T) = -126 * L_2 T := by ring
    rwa [heq] at h1
  constructor
  · -- Part 1: Pointwise Corollary 2 (`T₀` independent of `κ₀`)
    refine ⟨T₀, hT₀_200, fun {κ₀} hκ₀ hκ₀_lt => ?_⟩
    -- Obtain `C_62(κ₀)` cleanly (handling the `hRH` inside cleanly via Classical.byCases!)
    by_cases hRH_ex : RiemannHypothesis
    · obtain ⟨C_62, hC62, h62_κ⟩ := h62_bd hRH_ex κ₀ hκ₀
      set C_cor : ℝ := 1 + 2 * C_65 + 2 * C_61 + 2 * C_62 + C_34 * M_34
      refine ⟨C_cor, by positivity, fun hRH {T δ V} hT hδ_lo hδ_hi hδ_ub hV_lo hV_hi => ?_⟩
      obtain ⟨_, hT34, hT65, hT62, hT61, hT200, hβ0_le, hLc⟩ := hunpack hT
      obtain ⟨_, hLδ_hi, hLδ_pos, _⟩ := range2_L_delta_sandwich hc hT200 hLc hδ_lo hδ_hi
      have hL2_1 : (1 : ℝ) ≤ L_2 T := by linarith [(large_lambda_tower_L3 hT200).2.2.2.2.1]
      have hV_pos : 0 < V := lt_of_lt_of_le (mul_pos hκ₀ hLδ_pos) hV_lo
      have hV_60 : V ≤ 60 * L_2 T := by linarith only [hV_hi, hLδ_hi, hL2_1]
      have hpart := range2_partition_upper_bound hP_mono hP_union hP_iUnion hP_empty hT200 hLδ_pos
        hC0_ge1 hC34 hV_60
        (fun j hj u hu => h34_bd hRH hθ_pos hθ_34 hT34 hδ_lo hδ_hi hδ_ub hV_pos hV_60
          le_rfl (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 (fun h => by omega) (fun _ => hu))
        (fun ℓ hℓ j hj u hu => h34_bd hRH hθ_pos hθ_34 hT34 hδ_lo hδ_hi hδ_ub hV_pos hV_60
          (by have := (Finset.mem_Icc.mp hℓ).1; omega) (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
          (fun _ => hu) (fun h => by have := (Finset.mem_Icc.mp hℓ).1; omega))
      set env : ℝ := (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)
      have h126_le : Real.exp (-126 * L_2 T) ≤ env :=
        exp_neg_126_L2_le_cor2_env hL2_1 hLδ_pos hLδ_hi hV_pos.le hV_hi
      have h3000_le : Real.exp (-3000 * L_2 T) ≤ env :=
        (Real.exp_le_exp.mpr (by linarith only [hL2_1])).trans h126_le
      have h4000_le : Real.exp (-4000 * L_2 T) ≤ env :=
        (Real.exp_le_exp.mpr (by linarith only [hL2_1])).trans h126_le
      have hb1 : P T {t | ∃ m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
            C_0 * L_2 T < |LargeLambda.S_ell_j 1 m T δ t|} ≤ env :=
        (hS1_at_θ hRH hT hδ_lo hδ_hi hδ_ub).trans h126_le
      have hb65 : P T ({t | V < W_delta δ t} ∩ LargeLambda.G_ell V T δ θ (LargeLambda.K_bfh θ T)) ≤
          2 * C_65 * env :=
        (h65_bd hRH hT65 hδ_lo hδ_hi hδ_ub hV_pos.le hV_60).trans (by nlinarith only [hC65, h4000_le])
      have hb61 : ∑ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T),
            P T (LargeLambda.G_ell V T δ θ (ℓ - 1) ∩ (LargeLambda.A_ell V T δ θ ℓ)ᶜ) ≤
          2 * C_61 * env :=
        (h61_bd hRH hT61 hδ_lo hδ_hi hδ_ub hV_pos.le hV_60).trans (by nlinarith only [hC61, h3000_le])
      have hb62 : P T (LargeLambda.bfhUpperEv1 V T δ θ) +
            ∑ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T), P T (LargeLambda.bfhUpperEv V T δ θ ℓ) ≤
          2 * C_62 * env :=
        (h62_κ hT62 hδ_lo hδ_hi hδ_ub hV_lo hV_60).trans (by nlinarith only [hC62, h3000_le])
      -- Bound the Prop. 3.4 sum via `range2_fubini_and_endpoint_algebra.2.1` + `prop34_double_sum_bound`
      have hκ_le : V / L_delta δ ≤ 1 / 2 := (div_le_iff₀ hLδ_pos).mpr hV_hi
      have hV_eq : V / L_delta δ * L_delta δ = V := div_mul_cancel₀ V hLδ_pos.ne'
      set M_bin : ℕ → ℕ := fun ℓ =>
        if ℓ = 1 then ⌊(60 + C_0) * L_2 T⌋₊ + 1 else ⌊4 * LargeLambda.c_bfh ℓ T⌋₊ + 1
      have h34_sum : ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
            ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
              ∑ m ∈ Finset.range (M_bin ℓ),
                C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
                    (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
                    (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                    C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) ≤
          C_34 * M_34 * env := by
        have hpt : ∀ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
            ∀ m ∈ Finset.range (M_bin ℓ),
              C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
                Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
                  (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
                  (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                  C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) ≤
              (C_34 * env) *
                Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
                    (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                  C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := fun ℓ _ m _ => by
          set W : ℝ := LargeLambda.c_bfh ℓ T + (m : ℝ)
          have hW_pos : 0 < W := by
            have := (LargeLambda.c_bfh_pos_and_anti (i := ℓ) le_rfl hT200).1
            dsimp only [W]; linarith [Nat.cast_nonneg (α := ℝ) m]
          have hend := (F141MicroWindow.range2_fubini_and_endpoint_algebra.2.1 (V / L_delta δ) (V - W)
            (L_delta δ) hLδ_pos hκ_le (by rw [hV_eq]; linarith only [hW_pos])).2
          rw [hV_eq, show V - (V - W) = W by ring] at hend
          have hsplit : Real.exp (-((V - W) ^ 2 / L_delta δ) - W - W / (2 * Real.log W) +
              C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) =
              Real.exp (-(V - W) ^ 2 / L_delta δ - W) *
                Real.exp (-W / (2 * Real.log W) + C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hsplit]
          have hle_exp : Real.exp (-(V - W) ^ 2 / L_delta δ - W) ≤ Real.exp (-V ^ 2 / L_delta δ) :=
            Real.exp_le_exp.mpr hend
          calc C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
                (Real.exp (-(V - W) ^ 2 / L_delta δ - W) *
                  Real.exp (-W / (2 * Real.log W) + C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2))
              ≤ C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
                  (Real.exp (-V ^ 2 / L_delta δ) *
                    Real.exp (-W / (2 * Real.log W) + C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_exp (Real.exp_pos _).le) (by positivity)
            _ = (C_34 * env) * Real.exp (-W / (2 * Real.log W) + C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := by
                dsimp only [env]; ring
        calc _ ≤ ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
              ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
                ∑ m ∈ Finset.range (M_bin ℓ),
                  (C_34 * env) *
                    Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
                        (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                      C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) :=
            Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun m hm => hpt ℓ hℓ m hm
          _ = (C_34 * env) * ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
                ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
                  ∑ m ∈ Finset.range (M_bin ℓ),
                    Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
                        (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                      C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := by
            simp_rw [← Finset.mul_sum]
          _ ≤ (C_34 * env) * M_34 :=
            mul_le_mul_of_nonneg_left (hM34_bd hθ_pos hθ_le10 hβ0_le hT200 M_bin) (by positivity)
          _ = C_34 * M_34 * env := by ring
      dsimp only [C_cor]; linarith only [hpart, hb1, hb65, hb61, hb62, h34_sum]
    · exact ⟨1, one_pos, fun hRH => absurd hRH hRH_ex⟩
  · -- Part 2: Integrated Theorem 1 Range-2 bound (`∫_{(1/8) L_δ}^{60 L_2} e^V P_*(W_δ > V) dV ≤ C_int δ^{-1/4}`)
    by_cases hRH_ex : RiemannHypothesis
    · obtain ⟨C_62_8, hC62_8, h62_8⟩ := h62_bd hRH_ex (1 / 8) (by norm_num)
      set C_int : ℝ := 1 + 4 * C_65 + 6 * (C_61 + C_62_8) + 2 * C_34 * M_34
      refine ⟨C_int, T₀, by positivity, hT₀_200, fun hRH {T δ} hT hδ_lo hδ_hi hδ_ub => ?_⟩
      obtain ⟨_, hT34, hT65, hT62, hT61, hT200, hβ0_le, hLc⟩ := hunpack hT
      have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT200
      have hL2_pos := (large_lambda_tower_L3 hT200).2.2.1
      obtain ⟨_, hLδ_hi, hLδ_pos, hδ_pos⟩ := range2_L_delta_sandwich hc hT200 hLc hδ_lo hδ_hi
      have hord : (1 / 8 : ℝ) * L_delta δ ≤ 60 * L_2 T := by linarith only [hLδ_hi, hL2_pos]
      rw [intervalIntegral.integral_of_le hord, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      set M_bin : ℕ → ℕ := fun ℓ =>
        if ℓ = 1 then ⌊(60 + C_0) * L_2 T⌋₊ + 1 else ⌊4 * LargeLambda.c_bfh ℓ T⌋₊ + 1
      let g_S1 : ℝ → ℝ := fun V => Real.exp V * Real.exp (-126 * L_2 T)
      let g_65 : ℝ → ℝ := fun V => Real.exp V * (C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)))
      let g_6162 : ℝ → ℝ := fun V => Real.exp V * ((C_61 + C_62_8) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)))
      let term34 : ℕ → ℕ → ℝ → ℝ := fun ℓ m V =>
        Real.exp V * (C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
            (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
            (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
            C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2))
      let g_34 : ℝ → ℝ := fun V =>
        ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
          ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
            ∑ m ∈ Finset.range (M_bin ℓ), term34 ℓ m V
      -- Integrability of LHS (`antitone`) and continuous RHS pieces
      have hf_anti : Antitone (fun V : ℝ => P T {t | V < W_delta δ t}) := fun V₁ V₂ hV =>
        hP_mono T hT_pos fun t ht => lt_of_le_of_lt hV ht
      have hf_nn : ∀ V : ℝ, 0 ≤ P T {t | V < W_delta δ t} := fun V => hP_nn T hT_pos _
      have hlhs_int : IntegrableOn (fun V => Real.exp V * P T {t | V < W_delta δ t})
          (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume := by
        have h1 := (intervalIntegrable_exp_mul_antitone hf_anti hf_nn ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)).1
        rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        exact h1
      have hint_fsum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
          (∀ i ∈ s, IntegrableOn (f i) (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume) →
          IntegrableOn (fun V => ∑ i ∈ s, f i V) (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume := by
        intro ι s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have h1 := hf a (Finset.mem_insert_self a s)
          have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
          have hadd : IntegrableOn (fun V => f a V + ∑ i ∈ s, f i V)
              (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume := h1.add h2
          simpa only [Finset.sum_insert ha] using hadd
      have hS1_int : IntegrableOn g_S1 (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume :=
        (Real.continuous_exp.mul continuous_const).integrableOn_Icc
      have h65_int : IntegrableOn g_65 (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume :=
        (Real.continuous_exp.mul (continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp
          ((continuous_id.pow 2).neg.div_const _))).add continuous_const))).integrableOn_Icc
      have h6162_int : IntegrableOn g_6162 (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume :=
        (Real.continuous_exp.mul (continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp
          ((continuous_id.pow 2).neg.div_const _))).add continuous_const))).integrableOn_Icc
      have hterm34_int : ∀ ℓ m, IntegrableOn (term34 ℓ m)
          (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume := fun ℓ m =>
        (Real.continuous_exp.mul (continuous_const.mul (Real.continuous_exp.comp
          (((((continuous_id.sub continuous_const).pow 2).div_const _).neg.sub continuous_const).sub
            continuous_const |>.add continuous_const)))).integrableOn_Icc
      have h34_int : IntegrableOn g_34 (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume :=
        hint_fsum _ _ fun ℓ _ => hint_fsum _ _ fun _ _ => hint_fsum _ _ fun m _ => hterm34_int ℓ m
      have h12_int : IntegrableOn (fun V => g_S1 V + g_65 V)
          (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume := hS1_int.add h65_int
      have h123_int : IntegrableOn (fun V => g_S1 V + g_65 V + g_6162 V)
          (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume := h12_int.add h6162_int
      have h1234_int : IntegrableOn (fun V => g_S1 V + g_65 V + g_6162 V + g_34 V)
          (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume := h123_int.add h34_int
      -- Pointwise upper bound on `Icc ((1/8) L_δ) (60 L_2 T)`
      have hpt : ∀ V ∈ Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
          Real.exp V * P T {t | V < W_delta δ t} ≤ g_S1 V + g_65 V + g_6162 V + g_34 V := fun V hV => by
        have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV.1
        have hpart := range2_partition_upper_bound hP_mono hP_union hP_iUnion hP_empty hT200 hLδ_pos
          hC0_ge1 hC34 hV.2
          (fun j hj u hu => h34_bd hRH hθ_pos hθ_34 hT34 hδ_lo hδ_hi hδ_ub hV_pos hV.2
            le_rfl (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 (fun h => by omega) (fun _ => hu))
          (fun ℓ hℓ j hj u hu => h34_bd hRH hθ_pos hθ_34 hT34 hδ_lo hδ_hi hδ_ub hV_pos hV.2
            (by have := (Finset.mem_Icc.mp hℓ).1; omega) (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
            (fun _ => hu) (fun h => by have := (Finset.mem_Icc.mp hℓ).1; omega))
        have hb1 := hS1_at_θ hRH hT hδ_lo hδ_hi hδ_ub
        have hb65 := h65_bd hRH hT65 hδ_lo hδ_hi hδ_ub hV_pos.le hV.2
        have hb61 := h61_bd hRH hT61 hδ_lo hδ_hi hδ_ub hV_pos.le hV.2
        have hb62 := h62_8 hT62 hδ_lo hδ_hi hδ_ub hV.1 hV.2
        have h34_eq : Real.exp V * ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
            ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
              ∑ m ∈ Finset.range (M_bin ℓ),
                C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
                    (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
                    (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                    C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) = g_34 V := by
          dsimp only [g_34, term34]; simp_rw [Finset.mul_sum]
        have hsum_le : P T {t | V < W_delta δ t} ≤
            Real.exp (-126 * L_2 T) +
            C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) +
            (C_61 + C_62_8) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)) +
            ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
              ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
                ∑ m ∈ Finset.range (M_bin ℓ),
                  C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
                    Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
                      (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
                      (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                      C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := by
          linarith only [hpart, hb1, hb65, hb61, hb62]
        have hmul2 := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos V).le
        dsimp only [g_S1, g_65, g_6162]
        linarith only [hmul2, h34_eq, mul_add (Real.exp V)]
      have hmono := MeasureTheory.setIntegral_mono_on hlhs_int h1234_int measurableSet_Icc hpt
      rw [MeasureTheory.integral_add h123_int h34_int,
        MeasureTheory.integral_add h12_int h6162_int,
        MeasureTheory.integral_add hS1_int h65_int] at hmono
      -- Integral 1: `g_S1`
      have hI1 : ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), g_S1 V ≤ δ ^ (-(1 / 4 : ℝ)) := by
        have hdom : ∀ V ∈ Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
            g_S1 V ≤ Real.exp (-66 * L_2 T) := fun V hV => by
          dsimp only [g_S1]
          calc Real.exp V * Real.exp (-126 * L_2 T)
              ≤ Real.exp (60 * L_2 T) * Real.exp (-126 * L_2 T) :=
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hV.2) (Real.exp_pos _).le
            _ = Real.exp (-66 * L_2 T) := by rw [← Real.exp_add]; ring_nf
        have hle := MeasureTheory.setIntegral_mono_on hS1_int continuous_const.integrableOn_Icc
          measurableSet_Icc hdom
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith only [hord])] at hle
        have h60 : (60 * L_2 T - (1 / 8 : ℝ) * L_delta δ) * Real.exp (-66 * L_2 T) ≤ 1 := by
          have h1 : 60 * L_2 T - (1 / 8 : ℝ) * L_delta δ ≤ Real.exp (60 * L_2 T) := by
            linarith [Real.add_one_le_exp (60 * L_2 T), hLδ_pos]
          calc _ ≤ Real.exp (60 * L_2 T) * Real.exp (-66 * L_2 T) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = Real.exp (-6 * L_2 T) := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hL2_pos])
            _ = 1 := Real.exp_zero
        have hδ_ge1 : (1 : ℝ) ≤ δ ^ (-(1 / 4 : ℝ)) := by
          rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
          exact Real.rpow_le_one hδ_pos.le (by linarith only [hδ_ub]) (by norm_num)
        exact (hle.trans h60).trans hδ_ge1
      -- Integral 2: `g_65`
      have hI2 : ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), g_65 V ≤
          4 * C_65 * δ ^ (-(1 / 4 : ℝ)) := by
        have hrew : ∀ V : ℝ, g_65 V = C_65 * (Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) := fun V => by dsimp only [g_65]; ring
        simp_rw [hrew]; rw [MeasureTheory.integral_const_mul]
        exact (mul_le_mul_of_nonneg_left
          (LargeLambda.bfh_gaussian_interval_integral_le hc hT200 hδ_lo hδ_hi hδ_ub) hC65.le).trans_eq (by ring)
      -- Integral 3: `g_6162`
      have hI3 : ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), g_6162 V ≤
          6 * (C_61 + C_62_8) * δ ^ (-(1 / 4 : ℝ)) := by
        have hmeas : Measurable (fun V : ℝ => (C_61 + C_62_8) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))) :=
          (continuous_const.mul ((continuous_const.mul (Real.continuous_exp.comp
            ((continuous_id.pow 2).neg.div_const _))).add continuous_const)).measurable
        exact LargeLambda.bfh_integrate_exp_mul_of_pointwise_3000 hc (by positivity) hT200 hδ_lo hδ_hi hδ_ub
          hmeas (fun _ _ => by positivity) (fun _ _ => le_rfl)
      -- Integral 4: `g_34` via `range2_prop34_triple_integral_le`
      have hI4 : ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), g_34 V ≤
          2 * C_34 * M_34 * δ ^ (-(1 / 4 : ℝ)) :=
        range2_prop34_triple_integral_le hδ_pos hLδ_pos hC34 M_bin
          (hM34_bd hθ_pos hθ_le10 hβ0_le hT200 M_bin)
      dsimp only [C_int]; linarith only [hmono, hI1, hI2, hI3, hI4]
    · exact ⟨1, T₀, one_pos, hT₀_200, fun hRH => absurd hRH hRH_ex⟩

/-! ## 4. Exported Range-2 Continuous & Discrete Theorems -/

/-- **Range-2 Continuous Assembly (Cor. 2 Pointwise & Thm. 1 Integrated):**
On `c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T)^13`, `δ ≤ 1/2`, under `RiemannHypothesis`:
1. Pointwise Corollary 2 (`κ₀ L_δ ≤ V ≤ (1/2) L_δ`) with `T₀(c)` strictly independent of `κ₀`.
2. Integrated Theorem 1 Range-2 bound `∫_{(1/8) L_δ}^{60 L_2} e^V P_cont(W_δ > V) dV ≤ C * δ^(-1/4)`. -/
theorem range2_assembly_cont {c : ℝ} (hc : 0 < c) :
    (∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C_cor : ℝ, 0 < C_cor ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T₀ ≤ T →
          c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
          P_cont T {t | V < W_delta δ t} ≤
            C_cor * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ))) ∧
    (∃ C_int T₀ : ℝ, 0 < C_int ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
        ∫ V in ((1 / 8 : ℝ) * L_delta δ)..(60 * L_2 T),
          Real.exp V * P_cont T {t | V < W_delta δ t} ≤ C_int * δ ^ (-(1 / 4 : ℝ)))) := by
  refine range2_unified_engine hc (fun _ hT E => P_cont_nonneg hT E)
    (fun _ hT _ _ hsub => P_cont_mono hT hsub) (fun _ hT => P_cont_union_le hT)
    (fun s _ hT E => P_cont_iUnion_finset_le s hT E) (fun _ _ => by unfold P_cont; simp)
    (fun {θ B} hθ hθ1 hB => by
      obtain ⟨C_0, T_0, hC0, hT0, hbd⟩ := LargeLambda.bfh_max_S1_tail_cont hc hθ hθ1 hB
      exact ⟨C_0, T_0, hC0, hT0, fun _ => hbd⟩)
    (by
      obtain ⟨θ₀, hθ0, hθle, hall⟩ := LargeLambda.bfh_lemma65_cont c hc
      refine ⟨θ₀, hθ0, hθle, fun θ hθ hθ' => ?_⟩
      obtain ⟨C_65, T₀, hC65, hT0, hbd⟩ := hall θ hθ hθ'
      exact ⟨C_65, T₀, hC65, hT0, fun _ {_ _} hT hlo hhi hub {_} hV0 hV60 => (hbd hT hlo hhi hub).1 hV0 hV60 |>.2⟩)
    (by
      obtain ⟨θ₀, hθ0, hθle, hall⟩ := LargeLambda.bfh_lemma62_cont c hc
      refine ⟨θ₀, hθ0, hθle, fun θ hθ hθ' => ?_⟩
      obtain ⟨T₀, _, hT0, _, hpt, _⟩ := hall θ hθ hθ'
      exact ⟨T₀, hT0, fun _ κ₀ hκ₀ => hpt κ₀ hκ₀⟩)
    (by
      obtain ⟨θ₀, hθ0, hθle, hall⟩ := LargeLambda.bfh_lemma61_cont c hc
      refine ⟨θ₀, hθ0, hθle, fun θ hθ hθ' => ?_⟩
      obtain ⟨C_61, T₀, hC61, hT0, hbd⟩ := hall θ hθ hθ'
      exact ⟨C_61, T₀, hC61, hT0, fun _ {_ _} hT hlo hhi hub {_} hV0 hV60 => ((hbd hT hlo hhi hub).1 hV0 hV60).1⟩)
    (fun {C0} hC0 => by
      obtain ⟨C, C', θ₀, T₀, hC, hC', hθ0, hθle, hT0, hbd⟩ :=
        prop34_on_LargeLambda_G_ell_j hc (by norm_num : (1 : ℝ) ≤ 60) hC0
      exact ⟨C, C', θ₀, T₀, hC, hC', hθ0, hθle, hT0, fun hRH hθ hθ' hT hlo hhi hub hV0 hV60 hℓ1 hℓj hjK hu2 hu1 =>
        (hbd hRH hθ hθ' hT hlo hhi hub hV0 hV60 hℓ1 hℓj hjK hu2 hu1).1⟩)

/-- **Range-2 Discrete RH Assembly (Cor. 2 Pointwise & Thm. 1 Integrated):**
On `c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T)^13`, `δ ≤ 1/2`, under `RiemannHypothesis`:
1. Pointwise Corollary 2 (`κ₀ L_δ ≤ V ≤ (1/2) L_δ`) with `T₀(c)` strictly independent of `κ₀`.
2. Integrated Theorem 1 Range-2 bound `∫_{(1/8) L_δ}^{60 L_2} e^V P_disc(W_δ > V) dV ≤ C * δ^(-1/4)`. -/
theorem range2_assembly_disc {c : ℝ} (hc : 0 < c) :
    (∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C_cor : ℝ, 0 < C_cor ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T₀ ≤ T →
          c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
          P_disc T {t | V < W_delta δ t} ≤
            C_cor * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ))) ∧
    (∃ C_int T₀ : ℝ, 0 < C_int ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
        ∫ V in ((1 / 8 : ℝ) * L_delta δ)..(60 * L_2 T),
          Real.exp V * P_disc T {t | V < W_delta δ t} ≤ C_int * δ ^ (-(1 / 4 : ℝ)))) := by
  refine range2_unified_engine hc (fun T _ E => P_disc_nonneg T E)
    (fun T _ _ _ hsub => P_disc_mono T hsub) (fun T _ => P_disc_union_le T)
    (fun s T _ E => P_disc_iUnion_finset_le s T E) (fun T _ => by unfold P_disc; simp)
    (fun {θ B} hθ hθ1 hB => LargeLambda.bfh_max_S1_tail_disc hc hθ hθ1 hB)
    (by
      obtain ⟨θ₀, hθ0, hθle, hall⟩ := LargeLambda.bfh_lemma65_disc c hc
      refine ⟨θ₀, hθ0, hθle, fun θ hθ hθ' => ?_⟩
      obtain ⟨C_65, T₀, hC65, hT0, hbd⟩ := hall θ hθ hθ'
      exact ⟨C_65, T₀, hC65, hT0, fun hRH {_ _} hT hlo hhi hub {_} hV0 hV60 => (hbd hRH hT hlo hhi hub).1 hV0 hV60 |>.2⟩)
    (by
      obtain ⟨θ₀, hθ0, hθle, hall⟩ := LargeLambda.bfh_lemma62_disc c hc
      refine ⟨θ₀, hθ0, hθle, fun θ hθ hθ' => ?_⟩
      obtain ⟨T₀, _, hT0, _, hbd⟩ := hall θ hθ hθ'
      exact ⟨T₀, hT0, fun hRH κ₀ hκ₀ => (hbd hRH).1 κ₀ hκ₀⟩)
    (by
      obtain ⟨θ₀, hθ0, hθle, hall⟩ := LargeLambda.bfh_lemma61_disc c hc
      refine ⟨θ₀, hθ0, hθle, fun θ hθ hθ' => ?_⟩
      obtain ⟨C_61, T₀, hC61, hT0, hbd⟩ := hall θ hθ hθ'
      exact ⟨C_61, T₀, hC61, hT0, fun hRH {_ _} hT hlo hhi hub {_} hV0 hV60 => ((hbd hRH hT hlo hhi hub).1 hV0 hV60).1⟩)
    (fun {C0} hC0 => by
      obtain ⟨C, C', θ₀, T₀, hC, hC', hθ0, hθle, hT0, hbd⟩ :=
        prop34_on_LargeLambda_G_ell_j hc (by norm_num : (1 : ℝ) ≤ 60) hC0
      exact ⟨C, C', θ₀, T₀, hC, hC', hθ0, hθle, hT0, fun hRH hθ hθ' hT hlo hhi hub hV0 hV60 hℓ1 hℓj hjK hu2 hu1 =>
        (hbd hRH hθ hθ' hT hlo hhi hub hV0 hV60 hℓ1 hℓj hjK hu2 hu1).2⟩)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Range-2 assembly yields explicit finite thresholds `T₀` and positive
integrated constants `C_int` for BOTH `P_cont` and `P_disc` at `c = 1`. -/
example :
    (∃ C_c T_c : ℝ, 0 < C_c ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_c) ∧
    (∃ C_d T_d : ℝ, 0 < C_d ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_d) := by
  obtain ⟨_, C_c, T_c, hCc, hTc, _⟩ := range2_assembly_cont (c := 1) one_pos
  obtain ⟨_, C_d, T_d, hCd, hTd, _⟩ := range2_assembly_disc (c := 1) one_pos
  exact ⟨⟨C_c, T_c, hCc, hTc⟩, ⟨C_d, T_d, hCd, hTd⟩⟩

end MicroWindow.Main
