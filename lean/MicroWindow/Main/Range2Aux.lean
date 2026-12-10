/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Main.BridgeDefs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# companion Wave 2B-2 — Range-2 Auxiliary Scale, Gaussian & Partition Bounds (`Range2Aux`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) auxiliary lemmas supporting
`Range2Assembly`:
1. `range2_L_delta_sandwich`: `(1/2) L_2 T ≤ L_delta δ ≤ 2 L_2 T` on `c / L_T T ≤ δ`,
   `δ * L_T T ≤ (L_2 T)^13`.
2. `exp_neg_126_L2_le_cor2_env`: absorbs `exp(-126 L_2 T)` (and `exp(-3000 L_2 T)`,
   `exp(-4000 L_2 T)`) into `(L_delta δ)^(-1/2) * exp(-V² / L_delta δ)` for `0 ≤ V ≤ (1/2) L_δ`.
3. `gaussian_shifted_interval_integral_le`: exact Fubini-completion Gaussian `V`-integral
   `∫_A^B e^V L_δ^(-1/2) exp(-(V - W)²/L_δ - W) dV ≤ 2 δ^(-1/4)` via
   `F141MicroWindow.range2_fubini_and_endpoint_algebra.1` and `integral_gaussian`.
4. `range2_partition_upper_bound`: unified measure upper bound converting
   `bfh_range2_set_partition_tight` + Prop. 3.4 into a single sum over `ℓ ∈ Icc 1 K`,
   `j ∈ Icc ℓ K`, `m ∈ range (M_bin ℓ)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.Core
open MicroWindow.SeamC
open MicroWindow.LargeLambda

namespace MicroWindow.Main

noncomputable section

lemma range2_L_delta_sandwich {c T δ : ℝ} (hc : 0 < c)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hL2_c : |Real.log (1 / c)| ≤ L_2 T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) :
    (1 / 2 : ℝ) * L_2 T ≤ L_delta δ ∧ L_delta δ ≤ 2 * L_2 T ∧ 0 < L_delta δ ∧ 0 < δ := by
  obtain ⟨_, _, hL2_pos, hL3_200, _, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hLδ_lo, hLδ_hi, hδ_pos⟩ := LargeLambda.bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hLδ_ge : (1 / 2 : ℝ) * L_2 T ≤ L_delta δ := by
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_200]
    linarith only [hLδ_lo, h1, hL3_le]
  exact ⟨hLδ_ge, by linarith only [hLδ_hi, hL2_c], by linarith only [hLδ_ge, hL2_pos], hδ_pos⟩

lemma exp_neg_126_L2_le_cor2_env {L2 Lδ V : ℝ}
    (hL2 : 1 ≤ L2) (hLδ_pos : 0 < Lδ) (hLδ_hi : Lδ ≤ 2 * L2)
    (hV_nn : 0 ≤ V) (hV_hi : V ≤ (1 / 2 : ℝ) * Lδ) :
    Real.exp (-126 * L2) ≤ Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Lδ) := by
  have hV2 : V ^ 2 / Lδ ≤ (1 / 2 : ℝ) * L2 := by
    rw [div_le_iff₀ hLδ_pos]
    have h1 : V ^ 2 ≤ ((1 / 2 : ℝ) * Lδ) ^ 2 := pow_le_pow_left₀ hV_nn hV_hi 2
    nlinarith only [h1, hLδ_hi, hLδ_pos]
  have hLδ_rpow : Lδ ^ (1 / 2 : ℝ) ≤ Real.exp (2 * L2) := by
    have h1 : Lδ ^ (1 / 2 : ℝ) ≤ max 1 Lδ := by
      by_cases h1' : 1 ≤ Lδ
      · exact ((Real.rpow_le_rpow_of_exponent_le h1' (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
          (Real.rpow_one Lδ).le).trans (le_max_right 1 Lδ)
      · exact (Real.rpow_le_one hLδ_pos.le (le_of_not_ge h1') (by norm_num)).trans (le_max_left 1 Lδ)
    have h2 : max 1 Lδ ≤ 2 * L2 := max_le (by linarith) hLδ_hi
    have h3 : 2 * L2 ≤ Real.exp (2 * L2) := by linarith [Real.add_one_le_exp (2 * L2)]
    exact h1.trans (h2.trans h3)
  have hinv : Real.exp (-2 * L2) ≤ Lδ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hLδ_pos.le, show -2 * L2 = -(2 * L2) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.rpow_pos_of_pos hLδ_pos _) hLδ_rpow
  have hexp : Real.exp (-(1 / 2 : ℝ) * L2) ≤ Real.exp (-V ^ 2 / Lδ) :=
    Real.exp_le_exp.mpr (by rw [neg_div]; linarith only [hV2])
  calc Real.exp (-126 * L2)
      ≤ Real.exp (-2 * L2 + -(1 / 2 : ℝ) * L2) := Real.exp_le_exp.mpr (by linarith only [hL2])
    _ = Real.exp (-2 * L2) * Real.exp (-(1 / 2 : ℝ) * L2) := Real.exp_add _ _
    _ ≤ Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / Lδ) :=
        mul_le_mul hinv hexp (Real.exp_pos _).le (Real.rpow_nonneg hLδ_pos.le _)

lemma gaussian_shifted_interval_integral_le {A B Lδ δ W : ℝ}
    (hδ : 0 < δ) (hLδ_pos : 0 < Lδ) (hLδ_eq : Lδ = L_delta δ) :
    ∫ V in Set.Icc A B,
        Real.exp V * (Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / Lδ) - W)) ≤
      2 * δ ^ (-(1 / 4 : ℝ)) := by
  have hexp_Lδ4 : Real.exp (Lδ / 4) = δ ^ (-(1 / 4 : ℝ)) := by
    rw [hLδ_eq]; unfold L_delta
    rw [show Real.log (1 / δ) / 4 = Real.log (1 / δ) * (1 / 4 : ℝ) by ring,
      ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 / δ),
      one_div, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
  have hfun_eq : ∀ V : ℝ,
      Real.exp V * (Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / Lδ) - W)) =
        (δ ^ (-(1 / 4 : ℝ)) * Lδ ^ (-(1 / 2 : ℝ))) *
          Real.exp (-(1 / Lδ) * (V - (W + Lδ / 2)) ^ 2) := fun V => by
    have halg := (F141MicroWindow.range2_fubini_and_endpoint_algebra.1 V (V - W) Lδ hLδ_pos).1
    have hVsub : V - (V - W) = W := by ring
    rw [hVsub] at halg
    rw [← hexp_Lδ4]
    calc Real.exp V * (Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / Lδ) - W))
        = Lδ ^ (-(1 / 2 : ℝ)) * (Real.exp V * Real.exp (-((V - W) ^ 2 / Lδ) - W)) := by ring
      _ = Lδ ^ (-(1 / 2 : ℝ)) * Real.exp (V + (-((V - W) ^ 2 / Lδ) - W)) := by rw [Real.exp_add]
      _ = Lδ ^ (-(1 / 2 : ℝ)) * (Real.exp (Lδ / 4) *
            Real.exp (-(1 / Lδ) * (V - (W + Lδ / 2)) ^ 2)) := by
          rw [← Real.exp_add]; congr 2
          have hshift : V - W - Lδ / 2 = V - (W + Lδ / 2) := by ring
          rw [hshift] at halg
          have h1 : V + (-((V - W) ^ 2 / Lδ) - W) = V - (V - W) ^ 2 / Lδ - W := by ring
          rw [h1, halg]; field_simp [hLδ_pos.ne']; ring
      _ = _ := by ring
  have hgauss_int : Integrable (fun V : ℝ => Real.exp (-(1 / Lδ) * (V - (W + Lδ / 2)) ^ 2)) volume := by
    simpa only [neg_mul] using
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / Lδ)).comp_sub_right (W + Lδ / 2)
  simp_rw [hfun_eq]
  rw [MeasureTheory.integral_const_mul]
  have hle_full : ∫ V in Set.Icc A B, Real.exp (-(1 / Lδ) * (V - (W + Lδ / 2)) ^ 2) ≤
      ∫ V : ℝ, Real.exp (-(1 / Lδ) * (V - (W + Lδ / 2)) ^ 2) :=
    MeasureTheory.setIntegral_le_integral hgauss_int (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hfull_eq : ∫ V : ℝ, Real.exp (-(1 / Lδ) * (V - (W + Lδ / 2)) ^ 2) =
      Real.sqrt Real.pi * Lδ ^ (1 / 2 : ℝ) := by
    rw [MeasureTheory.integral_sub_right_eq_self (fun x => Real.exp (-(1 / Lδ) * x ^ 2)) (W + Lδ / 2)]
    rw [integral_gaussian (1 / Lδ), one_div, div_inv_eq_mul,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow Lδ]
  have hmul := mul_le_mul_of_nonneg_left (hle_full.trans_eq hfull_eq)
    (mul_nonneg (Real.rpow_nonneg hδ.le (-(1 / 4 : ℝ))) (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ))))
  have hcancel : δ ^ (-(1 / 4 : ℝ)) * Lδ ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi * Lδ ^ (1 / 2 : ℝ)) =
      Real.sqrt Real.pi * δ ^ (-(1 / 4 : ℝ)) := by
    calc _ = Real.sqrt Real.pi * δ ^ (-(1 / 4 : ℝ)) * (Lδ ^ (-(1 / 2 : ℝ)) * Lδ ^ (1 / 2 : ℝ)) := by ring
      _ = Real.sqrt Real.pi * δ ^ (-(1 / 4 : ℝ)) * Lδ ^ (-(1 / 2 : ℝ) + 1 / 2) := by rw [← Real.rpow_add hLδ_pos]
      _ = Real.sqrt Real.pi * δ ^ (-(1 / 4 : ℝ)) := by norm_num
  rw [hcancel] at hmul
  have hsqpi : Real.sqrt Real.pi ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
  exact hmul.trans (mul_le_mul_of_nonneg_right hsqpi (Real.rpow_nonneg hδ.le _))

lemma range2_partition_upper_bound
    {P : ℝ → Set ℝ → ℝ}
    (hP_mono : ∀ T, 0 < T → ∀ {A B : Set ℝ}, A ⊆ B → P T A ≤ P T B)
    (hP_union : ∀ T, 0 < T → ∀ A B : Set ℝ, P T (A ∪ B) ≤ P T A + P T B)
    (hP_iUnion : ∀ {ι : Type} (s : Finset ι) (T : ℝ), 0 < T → ∀ E : ι → Set ℝ,
      P T (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P T (E i))
    (hP_empty : ∀ T, 0 < T → P T ∅ = 0)
    {T δ θ C_0 C_34 C'_34 V : ℝ}
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hLδ_pos : 0 < L_delta δ) (_hC0 : 1 ≤ C_0) (hC34 : 0 < C_34)
    (hV_hi : V ≤ 60 * L_2 T)
    (h34_1 : ∀ j ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
      ∀ u ∈ Set.Icc (-C_0 * L_2 T) (LargeLambda.L_ell V 1 T + 1),
        let W := V - u
        P T ({t | V < W_delta δ t} ∩ LargeLambda.G_ell_j V T δ 1 j u) ≤
          C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C'_34 * (LargeLambda.z_bfh 1 T) ^ 2))
    (h34_ge2 : ∀ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T),
      ∀ j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
        ∀ u ∈ Set.Icc (LargeLambda.L_ell' V ℓ T) (LargeLambda.L_ell V ℓ T),
          let W := V - u
          P T ({t | V < W_delta δ t} ∩ LargeLambda.G_ell_j V T δ ℓ j u) ≤
            C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2)) :
    let M_bin : ℕ → ℕ := fun ℓ =>
      if ℓ = 1 then ⌊(60 + C_0) * L_2 T⌋₊ + 1 else ⌊4 * LargeLambda.c_bfh ℓ T⌋₊ + 1
    P T {t | V < W_delta δ t} ≤
      P T {t | ∃ m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), C_0 * L_2 T < |LargeLambda.S_ell_j 1 m T δ t|} +
      P T ({t | V < W_delta δ t} ∩ LargeLambda.G_ell V T δ θ (LargeLambda.K_bfh θ T)) +
      (∑ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T),
        P T (LargeLambda.G_ell V T δ θ (ℓ - 1) ∩ (LargeLambda.A_ell V T δ θ ℓ)ᶜ)) +
      (P T (LargeLambda.bfhUpperEv1 V T δ θ) +
        ∑ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T), P T (LargeLambda.bfhUpperEv V T δ θ ℓ)) +
      ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
        ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
          ∑ m ∈ Finset.range (M_bin ℓ),
            C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
                (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
                (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := by
  intro M_bin
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT200
  have hpart := hP_mono T hT_pos (bfh_range2_set_partition_tight (V := V) (T := T) (δ := δ) (θ := θ)
    (C_0 := C_0) hT200 hV_hi)
  have hsub : P T {t | V < W_delta δ t} ≤
      P T {t | ∃ m ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), C_0 * L_2 T < |LargeLambda.S_ell_j 1 m T δ t|} +
      P T ({t | V < W_delta δ t} ∩ LargeLambda.G_ell V T δ θ (LargeLambda.K_bfh θ T)) +
      P T (⋃ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T),
        LargeLambda.G_ell V T δ θ (ℓ - 1) ∩ (LargeLambda.A_ell V T δ θ ℓ)ᶜ) +
      P T (LargeLambda.bfhUpperEv1 V T δ θ) +
      P T (⋃ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T), LargeLambda.bfhUpperEv V T δ θ ℓ) +
      P T (⋃ j ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
        ⋃ m ∈ Finset.range (⌊(60 + C_0) * L_2 T⌋₊ + 1),
          if -C_0 * L_2 T ≤ LargeLambda.L_ell V 1 T - (m : ℝ) then
            {t | V < W_delta δ t} ∩ LargeLambda.G_ell_j V T δ 1 j (LargeLambda.L_ell V 1 T - (m : ℝ))
          else ∅) +
      P T (⋃ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T),
        ⋃ j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
          ⋃ m ∈ Finset.range (⌊4 * LargeLambda.c_bfh ℓ T⌋₊ + 1),
            {t | V < W_delta δ t} ∩ LargeLambda.G_ell_j V T δ ℓ j (LargeLambda.L_ell V ℓ T - (m : ℝ))) := by
    refine hpart.trans ((hP_union T hT_pos _ _).trans (add_le_add ?_ le_rfl))
    refine (hP_union T hT_pos _ _).trans (add_le_add ?_ le_rfl)
    refine (hP_union T hT_pos _ _).trans (add_le_add ?_ le_rfl)
    refine (hP_union T hT_pos _ _).trans (add_le_add ?_ le_rfl)
    refine (hP_union T hT_pos _ _).trans (add_le_add ?_ le_rfl)
    exact hP_union T hT_pos _ _
  have hL61 := hP_iUnion (Finset.Icc 2 (LargeLambda.K_bfh θ T)) T hT_pos
    (fun ℓ => LargeLambda.G_ell V T δ θ (ℓ - 1) ∩ (LargeLambda.A_ell V T δ θ ℓ)ᶜ)
  have hL62 := hP_iUnion (Finset.Icc 2 (LargeLambda.K_bfh θ T)) T hT_pos
    (fun ℓ => LargeLambda.bfhUpperEv V T δ θ ℓ)
  have hbin1 : P T (⋃ j ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
        ⋃ m ∈ Finset.range (⌊(60 + C_0) * L_2 T⌋₊ + 1),
          if -C_0 * L_2 T ≤ LargeLambda.L_ell V 1 T - (m : ℝ) then
            {t | V < W_delta δ t} ∩ LargeLambda.G_ell_j V T δ 1 j (LargeLambda.L_ell V 1 T - (m : ℝ))
          else ∅) ≤
      ∑ _j ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
        ∑ m ∈ Finset.range (M_bin 1),
          C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((V - (LargeLambda.c_bfh 1 T + (m : ℝ))) ^ 2 / L_delta δ) -
              (LargeLambda.c_bfh 1 T + (m : ℝ)) -
              (LargeLambda.c_bfh 1 T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh 1 T + (m : ℝ))) +
              C'_34 * (LargeLambda.z_bfh 1 T) ^ 2) := by
    refine (hP_iUnion _ T hT_pos _).trans (Finset.sum_le_sum fun j hj => ?_)
    refine (hP_iUnion _ T hT_pos _).trans ?_
    simp only [M_bin, ↓reduceIte]
    refine Finset.sum_le_sum fun m _ => ?_
    split_ifs with hge
    · set u : ℝ := LargeLambda.L_ell V 1 T - (m : ℝ)
      have hu_mem : u ∈ Set.Icc (-C_0 * L_2 T) (LargeLambda.L_ell V 1 T + 1) :=
        ⟨hge, by dsimp only [u]; linarith [Nat.cast_nonneg (α := ℝ) m]⟩
      have hu_eq : u = V - (LargeLambda.c_bfh 1 T + (m : ℝ)) := by
        dsimp only [u]; unfold LargeLambda.L_ell; ring
      have hW_eq : V - u = LargeLambda.c_bfh 1 T + (m : ℝ) := by rw [hu_eq]; ring
      have hbd := h34_1 j hj u hu_mem
      refine hbd.trans_eq ?_
      rw [hW_eq, hu_eq]
    · rw [hP_empty T hT_pos]; positivity
  have hbin2 : P T (⋃ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T),
        ⋃ j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
          ⋃ m ∈ Finset.range (⌊4 * LargeLambda.c_bfh ℓ T⌋₊ + 1),
            {t | V < W_delta δ t} ∩ LargeLambda.G_ell_j V T δ ℓ j (LargeLambda.L_ell V ℓ T - (m : ℝ))) ≤
      ∑ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T),
        ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
          ∑ m ∈ Finset.range (M_bin ℓ),
            C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
                (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
                (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := by
    refine (hP_iUnion _ T hT_pos _).trans (Finset.sum_le_sum fun ℓ hℓ => ?_)
    have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓ_ne1 : ℓ ≠ 1 := by omega
    refine (hP_iUnion _ T hT_pos _).trans (Finset.sum_le_sum fun j hj => ?_)
    refine (hP_iUnion _ T hT_pos _).trans ?_
    simp only [M_bin, hℓ_ne1, ↓reduceIte]
    refine Finset.sum_le_sum fun m hm => ?_
    set u : ℝ := LargeLambda.L_ell V ℓ T - (m : ℝ)
    have hm_le : (m : ℝ) ≤ 4 * LargeLambda.c_bfh ℓ T := by
      have hm_nat : m ≤ ⌊4 * LargeLambda.c_bfh ℓ T⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hc_nn : 0 ≤ 4 * LargeLambda.c_bfh ℓ T :=
        mul_nonneg (by norm_num) (LargeLambda.c_bfh_pos_and_anti (i := ℓ) le_rfl hT200).1.le
      exact (Nat.cast_le.mpr hm_nat).trans (Nat.floor_le hc_nn)
    have hu_mem : u ∈ Set.Icc (LargeLambda.L_ell' V ℓ T) (LargeLambda.L_ell V ℓ T) := by
      dsimp only [u]; unfold LargeLambda.L_ell' LargeLambda.L_ell
      exact ⟨by linarith only [hm_le], by linarith [Nat.cast_nonneg (α := ℝ) m]⟩
    have hu_eq : u = V - (LargeLambda.c_bfh ℓ T + (m : ℝ)) := by
      dsimp only [u]; unfold LargeLambda.L_ell; ring
    have hW_eq : V - u = LargeLambda.c_bfh ℓ T + (m : ℝ) := by rw [hu_eq]; ring
    have hbd := h34_ge2 ℓ hℓ j hj u hu_mem
    refine hbd.trans_eq ?_
    rw [hW_eq, hu_eq]
  have hIcc_split : Finset.Icc 1 (LargeLambda.K_bfh θ T) =
      insert 1 (Finset.Icc 2 (LargeLambda.K_bfh θ T)) := by
    have hK1 : 1 ≤ LargeLambda.K_bfh θ T := by unfold LargeLambda.K_bfh; omega
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_split :
      (∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
        ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
          ∑ m ∈ Finset.range (M_bin ℓ),
            C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
                (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
                (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2)) =
      (∑ _j ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
        ∑ m ∈ Finset.range (M_bin 1),
          C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((V - (LargeLambda.c_bfh 1 T + (m : ℝ))) ^ 2 / L_delta δ) -
              (LargeLambda.c_bfh 1 T + (m : ℝ)) -
              (LargeLambda.c_bfh 1 T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh 1 T + (m : ℝ))) +
              C'_34 * (LargeLambda.z_bfh 1 T) ^ 2)) +
      (∑ ℓ ∈ Finset.Icc 2 (LargeLambda.K_bfh θ T),
        ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
          ∑ m ∈ Finset.range (M_bin ℓ),
            C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
              Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
                (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
                (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2)) := by
    conv_lhs => rw [hIcc_split, Finset.sum_insert (by simp)]
  rw [hsum_split]
  linarith only [hsub, hL61, hL62, hbin1, hbin2]

lemma range2_prop34_triple_integral_le {A B θ T δ C_34 C'_34 M_34 : ℝ}
    (hδ : 0 < δ) (hLδ_pos : 0 < L_delta δ) (hC34 : 0 < C_34)
    (M_bin : ℕ → ℕ)
    (hM34 : ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
      ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
        ∑ m ∈ Finset.range (M_bin ℓ),
          Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
              (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
            C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) ≤ M_34) :
    ∫ V in Set.Icc A B,
        (∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
          ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
            ∑ m ∈ Finset.range (M_bin ℓ),
              Real.exp V * (C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
                Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
                  (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
                  (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                  C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2))) ≤
      2 * C_34 * M_34 * δ ^ (-(1 / 4 : ℝ)) := by
  let term : ℕ → ℕ → ℝ → ℝ := fun ℓ m V =>
    Real.exp V * (C_34 * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
        (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
        (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
        C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2))
  have hterm_int : ∀ ℓ m, IntegrableOn (term ℓ m) (Set.Icc A B) volume := fun ℓ m =>
    (Real.continuous_exp.mul (continuous_const.mul (Real.continuous_exp.comp
      (((((continuous_id.sub continuous_const).pow 2).div_const _).neg.sub continuous_const).sub
        continuous_const |>.add continuous_const)))).integrableOn_Icc
  have hint_fsum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IntegrableOn (f i) (Set.Icc A B) volume) →
      IntegrableOn (fun V => ∑ i ∈ s, f i V) (Set.Icc A B) volume := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hadd : IntegrableOn (fun V => f a V + ∑ i ∈ s, f i V) (Set.Icc A B) volume := h1.add h2
      simpa only [Finset.sum_insert ha] using hadd
  have hsum_int : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IntegrableOn (f i) (Set.Icc A B) volume) →
      ∫ V in Set.Icc A B, (∑ i ∈ s, f i V) = ∑ i ∈ s, ∫ V in Set.Icc A B, f i V := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := hint_fsum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
  change ∫ V in Set.Icc A B,
    (∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
      ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
        ∑ m ∈ Finset.range (M_bin ℓ), term ℓ m V) ≤ _
  rw [hsum_int _ _ fun ℓ _ => hint_fsum _ _ fun _ _ => hint_fsum _ _ fun m _ => hterm_int ℓ m]
  have hswap : ∀ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
      ∫ V in Set.Icc A B,
        (∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T), ∑ m ∈ Finset.range (M_bin ℓ), term ℓ m V) =
      ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T), ∑ m ∈ Finset.range (M_bin ℓ),
        ∫ V in Set.Icc A B, term ℓ m V := fun ℓ _ => by
    rw [hsum_int _ _ fun _ _ => hint_fsum _ _ fun m _ => hterm_int ℓ m]
    exact Finset.sum_congr rfl fun _ _ => hsum_int _ _ fun m _ => hterm_int ℓ m
  rw [Finset.sum_congr rfl hswap]
  have hterm_le : ∀ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T), ∀ m ∈ Finset.range (M_bin ℓ),
      ∫ V in Set.Icc A B, term ℓ m V ≤
        (2 * C_34 * δ ^ (-(1 / 4 : ℝ))) *
          Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
              (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
            C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := fun ℓ _ m _ => by
    set W : ℝ := LargeLambda.c_bfh ℓ T + (m : ℝ)
    set K_wm : ℝ := C_34 * Real.exp (-W / (2 * Real.log W) + C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2)
    have hrew : ∀ V : ℝ, term ℓ m V = K_wm *
        (Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / L_delta δ) - W))) := fun V => by
      dsimp only [term, K_wm, W]
      have h1 : Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
          (LargeLambda.c_bfh ℓ T + (m : ℝ)) -
          (LargeLambda.c_bfh ℓ T + (m : ℝ)) / (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
          C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) =
          Real.exp (-((V - (LargeLambda.c_bfh ℓ T + (m : ℝ))) ^ 2 / L_delta δ) -
            (LargeLambda.c_bfh ℓ T + (m : ℝ))) *
          Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
              (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
            C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]; ring
    simp_rw [hrew]; rw [MeasureTheory.integral_const_mul]
    have hG := gaussian_shifted_interval_integral_le (A := A) (B := B) (W := W) hδ hLδ_pos rfl
    calc K_wm * ∫ V in Set.Icc A B,
            Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((V - W) ^ 2 / L_delta δ) - W))
        ≤ K_wm * (2 * δ ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hG (by dsimp only [K_wm]; positivity)
      _ = (2 * C_34 * δ ^ (-(1 / 4 : ℝ))) *
            Real.exp (-W / (2 * Real.log W) + C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := by
          dsimp only [K_wm]; ring
  calc ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
        ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
          ∑ m ∈ Finset.range (M_bin ℓ), ∫ V in Set.Icc A B, term ℓ m V
      ≤ ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
          ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
            ∑ m ∈ Finset.range (M_bin ℓ),
              (2 * C_34 * δ ^ (-(1 / 4 : ℝ))) *
                Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
                    (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                  C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) :=
        Finset.sum_le_sum fun ℓ hℓ => Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun m hm => hterm_le ℓ hℓ m hm
    _ = (2 * C_34 * δ ^ (-(1 / 4 : ℝ))) *
          ∑ ℓ ∈ Finset.Icc 1 (LargeLambda.K_bfh θ T),
            ∑ _j ∈ Finset.Icc ℓ (LargeLambda.K_bfh θ T),
              ∑ m ∈ Finset.range (M_bin ℓ),
                Real.exp (-(LargeLambda.c_bfh ℓ T + (m : ℝ)) /
                    (2 * Real.log (LargeLambda.c_bfh ℓ T + (m : ℝ))) +
                  C'_34 * (LargeLambda.z_bfh ℓ T) ^ 2) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (2 * C_34 * δ ^ (-(1 / 4 : ℝ))) * M_34 :=
        mul_le_mul_of_nonneg_left hM34 (by positivity)
    _ = 2 * C_34 * M_34 * δ ^ (-(1 / 4 : ℝ)) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `exp_neg_126_L2_le_cor2_env` instantiated at `L2 = 10, Lδ = 10, V = 5`. -/
example : Real.exp (-126 * (10 : ℝ)) ≤ (10 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(5 : ℝ) ^ 2 / 10) :=
  exp_neg_126_L2_le_cor2_env (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MicroWindow.Main
