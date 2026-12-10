/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHLemma62Aux
import Mathlib.Tactic

/-!
# companion Pillar B — BFH Lemma 6.2 (Upper-Barrier Events `S_ℓ^{(j)} > U_ℓ`) (`BFHLemma62`)

100% pure-Mathlib (`Bucket B = 0`) proofs of **BFH Lemma 6.2** for both continuous (`P_cont`) and
discrete RH (`P_disc`) probability measures:
1. `bfh_lemma62_cont`: BOTH pointwise Cor. 2 (`κ₀ L_δ ≤ V ≤ 60 L_2 T`, every `κ₀ > 0`, with
   `θ₀` and `T₀` 100% independent of `κ₀`) AND integrated Thm. 1 (`V ∈ [(1/8) L_δ, 60 L_2 T]`).
2. `bfh_lemma62_disc`: matching discrete RH pointwise + integrated bounds.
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

private lemma measurable_P_cont_bfhUpper (T δ θ : ℝ) :
    Measurable (fun V : ℝ => P_cont T (bfhUpperEv1 V T δ θ) +
      ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (bfhUpperEv V T δ θ ℓ)) := by
  have h1 : Measurable (fun V : ℝ => P_cont T (bfhUpperEv1 V T δ θ)) := by
    have h := measurable_P_cont_of_prod T (measurableSet_bfhUpperEv1_prod T δ θ)
    have heq : (fun V : ℝ => P_cont T {t : ℝ | (V, t) ∈ {p : ℝ × ℝ | p.2 ∈ bfhUpperEv1 p.1 T δ θ}}) =
        (fun V : ℝ => P_cont T (bfhUpperEv1 V T δ θ)) := funext fun V => congrArg (P_cont T) rfl
    rwa [heq] at h
  have h2 : ∀ ℓ : ℕ, Measurable (fun V : ℝ => P_cont T (bfhUpperEv V T δ θ ℓ)) := fun ℓ => by
    have h := measurable_P_cont_of_prod T (measurableSet_bfhUpperEv_prod T δ θ ℓ)
    have heq : (fun V : ℝ => P_cont T {t : ℝ | (V, t) ∈ {p : ℝ × ℝ | p.2 ∈ bfhUpperEv p.1 T δ θ ℓ}}) =
        (fun V : ℝ => P_cont T (bfhUpperEv V T δ θ ℓ)) := funext fun V => congrArg (P_cont T) rfl
    rwa [heq] at h
  exact h1.add (Finset.measurable_sum _ fun ℓ _ => h2 ℓ)

private lemma measurable_P_disc_bfhUpper (T δ θ : ℝ) :
    Measurable (fun V : ℝ => P_disc T (bfhUpperEv1 V T δ θ) +
      ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (bfhUpperEv V T δ θ ℓ)) := by
  have h1 : Measurable (fun V : ℝ => P_disc T (bfhUpperEv1 V T δ θ)) := by
    have h := measurable_P_disc_of_prod T (measurableSet_bfhUpperEv1_prod T δ θ)
    have heq : (fun V : ℝ => P_disc T {t : ℝ | (V, t) ∈ {p : ℝ × ℝ | p.2 ∈ bfhUpperEv1 p.1 T δ θ}}) =
        (fun V : ℝ => P_disc T (bfhUpperEv1 V T δ θ)) := funext fun V => congrArg (P_disc T) rfl
    rwa [heq] at h
  have h2 : ∀ ℓ : ℕ, Measurable (fun V : ℝ => P_disc T (bfhUpperEv V T δ θ ℓ)) := fun ℓ => by
    have h := measurable_P_disc_of_prod T (measurableSet_bfhUpperEv_prod T δ θ ℓ)
    have heq : (fun V : ℝ => P_disc T {t : ℝ | (V, t) ∈ {p : ℝ × ℝ | p.2 ∈ bfhUpperEv p.1 T δ θ ℓ}}) =
        (fun V : ℝ => P_disc T (bfhUpperEv V T δ θ ℓ)) := funext fun V => congrArg (P_disc T) rfl
    rwa [heq] at h
  exact h1.add (Finset.measurable_sum _ fun ℓ _ => h2 ℓ)

private lemma bfh_lemma62_setup {c θ T δ T_p T_S1 C_0 : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) (hTp_200 : Real.exp (Real.exp (Real.exp 200)) ≤ T_p)
    (hT : max (max T_p T_S1) (Real.exp (Real.exp (max (1 / θ) (C_0 + 8)))) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) :
    T_p ≤ T ∧ T_S1 ≤ T ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T ∧ beta0 T ≤ θ ∧
      C_0 + 8 ≤ L_2 T ∧ 0 < L_delta δ ∧ (1 : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
  have hT_p : T_p ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT_S1 : T_S1 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hTp_200.trans hT_p
  have hTL : Real.exp (Real.exp (max (1 / θ) (C_0 + 8))) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT_pos, hLT_pos, hL2_pos, hL3_ge200, hL2_huge, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hL2_ge : max (1 / θ) (C_0 + 8) ≤ L_2 T := by
    have h1 : Real.exp (max (1 / θ) (C_0 + 8)) ≤ Real.log T := by
      rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (Real.exp_pos _) hTL
    unfold L_2; rw [← Real.log_exp (max _ _)]; exact Real.log_le_log (Real.exp_pos _) h1
  have hθ_gt : beta0 T ≤ θ := by
    have h1 : 1 / θ ≤ L_2 T := (le_max_left _ _).trans hL2_ge
    have h2 : L_2 T ≤ (L_2 T) ^ (30 : ℝ) := by
      simpa [Real.rpow_natCast] using pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 30)
    unfold beta0; rw [Real.rpow_neg hL2_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hL2_pos _)]
    have h3 : 1 ≤ θ * L_2 T := by have := (div_le_iff₀ hθ).mp h1; linarith only [this]
    exact h3.trans (mul_le_mul_of_nonneg_left h2 hθ.le)
  have hLδ_pos : 0 < L_delta δ := by
    obtain ⟨hLδ_lo, _, _⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le, hL2_pos]
  have hT14 : (1 : ℝ) ≤ T ^ (1 / 4 : ℝ) := Real.one_le_rpow (by
    change 0 < Real.log T at hLT_pos
    have := Real.exp_le_exp.mpr hLT_pos.le; rwa [Real.exp_zero, Real.exp_log hT_pos] at this) (by norm_num)
  exact ⟨hT_p, hT_S1, hT200, hθ_gt, (le_max_right _ _).trans hL2_ge, hLδ_pos, hT14⟩

private lemma bfh_lemma62_cov1 {V T δ θ C_0 : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    bfhUpperEv1 V T δ θ ⊆
      {t | ∃ m ∈ Finset.Icc 1 (K_bfh (1 / 10) T), C_0 * L_2 T < |S_ell_j 1 m T δ t|} ∪
      (⋃ j ∈ Finset.Icc 1 (K_bfh θ T),
        ⋃ k ∈ Finset.Icc (⌊V + c_bfh 1 T⌋ + 1) (⌈C_0 * L_2 T⌉ + 1),
          {t | S_ell_j 1 j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ) ∧ |S_ell_j 1 j T δ t| ≤ C_0 * L_2 T}) := by
  intro t ⟨j, hj, hgt⟩
  by_cases hbad : ∃ m ∈ Finset.Icc 1 (K_bfh (1 / 10) T), C_0 * L_2 T < |S_ell_j 1 m T δ t|
  · exact Or.inl hbad
  · refine Or.inr ?_
    have hj_big : j ∈ Finset.Icc 1 (K_bfh (1 / 10) T) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (K_bfh_mono_theta hθ hθ1 hT200)⟩
    have habs : |S_ell_j 1 j T δ t| ≤ C_0 * L_2 T := by
      by_contra hlt; push Not at hlt; exact hbad ⟨j, hj_big, hlt⟩
    have hhi : S_ell_j 1 j T δ t ≤ C_0 * L_2 T := (abs_le.mp habs).2
    unfold U_ell at hgt; set y := S_ell_j 1 j T δ t
    have hk_lo : ⌊V + c_bfh 1 T⌋ + 1 ≤ ⌈y⌉ := by
      have : (⌊V + c_bfh 1 T⌋ : ℝ) < (⌈y⌉ : ℝ) := (Int.floor_le _).trans_lt (hgt.trans_le (Int.le_ceil y))
      have : ⌊V + c_bfh 1 T⌋ < ⌈y⌉ := by exact_mod_cast this
      omega
    have hk_hi : ⌈y⌉ ≤ ⌈C_0 * L_2 T⌉ := Int.ceil_mono hhi
    exact Set.mem_biUnion hj (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk_lo, by omega⟩)
      ⟨⟨by linarith [Int.ceil_lt_add_one y], Int.le_ceil y⟩, habs⟩)

private lemma bfh_lemma62_cov_ge2 {V T δ θ : ℝ} (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) :
    bfhUpperEv V T δ θ ℓ ⊆
      ⋃ j ∈ Finset.Icc ℓ (K_bfh θ T),
        ⋃ k ∈ Finset.Icc (⌊V + c_bfh ℓ T⌋ + 1) (⌈V + 4 * c_bfh ℓ T⌉ + 1),
          (G_ell V T δ θ (ℓ - 1) ∩ A_ell V T δ θ ℓ ∩
            {t | S_ell_j ℓ j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)}) := by
  rintro t ⟨⟨htG, htA⟩, j, hj, hgt⟩
  obtain ⟨hℓj, hjK⟩ := Finset.mem_Icc.mp hj
  have hhi := (G_ell_inter_A_ell_mem_Icc_prime hT200 hℓ2 hℓj hjK htG htA).2
  unfold U_ell at hgt; unfold U_ell' at hhi; set y := S_ell_j ℓ j T δ t
  have hk_lo : ⌊V + c_bfh ℓ T⌋ + 1 ≤ ⌈y⌉ := by
    have : (⌊V + c_bfh ℓ T⌋ : ℝ) < (⌈y⌉ : ℝ) := (Int.floor_le _).trans_lt (hgt.trans_le (Int.le_ceil y))
    have : ⌊V + c_bfh ℓ T⌋ < ⌈y⌉ := by exact_mod_cast this
    omega
  have hk_hi : ⌈y⌉ ≤ ⌈V + 4 * c_bfh ℓ T⌉ := Int.ceil_mono hhi
  exact Set.mem_biUnion hj (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk_lo, by omega⟩)
    ⟨⟨htG, htA⟩, by linarith [Int.ceil_lt_add_one y], Int.le_ceil y⟩)

private lemma bfh_lemma62_combine {θ T δ V C_0 C_p C_z κ₀ M_κ : ℝ}
    (hCp_pos : 0 < C_p) (hMκ_pos : 0 < M_κ) (hLδ_pos : 0 < L_delta δ)
    (h1_term : ℝ) (hge2 : ℕ → ℝ)
    (hlev1 : h1_term ≤ Real.exp (-3000 * L_2 T) +
      C_p * ((K_bfh θ T : ℝ) - (1 : ℝ) + 1) * ((C_0 + 8) * (c_bfh 1 T) ^ 3) *
        ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh 1 T) ^ 2) - 2 * κ₀ * c_bfh 1 T) +
          Real.exp (-4000 * L_2 T)))
    (hlev_ge2 : ∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T), hge2 ℓ ≤
      C_p * ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) *
        ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) +
          Real.exp (-4000 * L_2 T)))
    (hmain : ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T),
      ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) *
        Real.exp (C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) ≤ M_κ)
    (htail_sum : (∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T),
      ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3)) * Real.exp (-4000 * L_2 T) ≤
      Real.exp (-3000 * L_2 T)) :
    h1_term + ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), hge2 ℓ ≤
      (C_p * M_κ + C_p + 1) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)) := by
  have hK1 : 1 ≤ K_bfh θ T := by unfold K_bfh; omega
  have hIcc_split : Finset.Icc 1 (K_bfh θ T) = insert 1 (Finset.Icc 2 (K_bfh θ T)) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hcomb_sum : h1_term + ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), hge2 ℓ ≤
      Real.exp (-3000 * L_2 T) +
      ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T),
        C_p * ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) +
            Real.exp (-4000 * L_2 T)) := by
    rw [hIcc_split, Finset.sum_insert (by simp)]
    have h2 := Finset.sum_le_sum hlev_ge2; linarith only [hlev1, h2]
  have hsplit_terms : ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T),
        C_p * ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) +
            Real.exp (-4000 * L_2 T)) =
      C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) *
        (∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) *
          Real.exp (C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T)) +
      C_p * ((∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3)) *
        Real.exp (-4000 * L_2 T)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [show -V ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T =
      -V ^ 2 / L_delta δ + (C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) by ring, Real.exp_add]; ring
  have h1 := mul_le_mul_of_nonneg_left hmain
    (mul_nonneg hCp_pos.le (mul_nonneg (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ))) (Real.exp_pos (-V ^ 2 / L_delta δ)).le))
  have h2 := mul_le_mul_of_nonneg_left htail_sum hCp_pos.le
  rw [hsplit_terms] at hcomb_sum
  have hL_nn : 0 ≤ (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) :=
    mul_nonneg (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ))) (Real.exp_pos _).le
  have hE_nn : 0 ≤ Real.exp (-3000 * L_2 T) := (Real.exp_pos _).le
  have h1' : C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) * M_κ =
      (C_p * M_κ) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) := by ring
  have hstep : h1_term + ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), hge2 ℓ ≤
      (C_p * M_κ) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) +
        (C_p + 1) * Real.exp (-3000 * L_2 T) := by linarith only [hcomb_sum, h1, h1', h2]
  have hCM_nn : 0 ≤ C_p * M_κ := mul_nonneg hCp_pos.le hMκ_pos.le
  nlinarith only [hstep, hCp_pos, hCM_nn, hL_nn, hE_nn]

/-- **BFH Lemma 6.2 (Continuous, `bfh_lemma62_cont`):**
Pointwise (every `κ₀ > 0`, `κ₀ L_δ ≤ V ≤ 60 L_2 T`, with `θ₀` and `T₀` 100% independent of `κ₀`)
and integrated (`V ∈ [(1/8) L_δ, 60 L_2 T]`, yielding `≤ C_int δ^{-1/4}`) bounds on the Range-2
upper-barrier events `bfhUpperEv1` + `∑_{ℓ=2}^K P_cont (bfhUpperEv ℓ)`. -/
theorem bfh_lemma62_cont (c : ℝ) (hc : 0 < c) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∃ T₀ C_int : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧ 0 < C_int ∧
          (∀ κ₀ : ℝ, 0 < κ₀ →
            ∃ C_62 : ℝ, 0 < C_62 ∧
              ∀ {T δ V : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
                κ₀ * L_delta δ ≤ V → V ≤ 60 * L_2 T →
                P_cont T (bfhUpperEv1 V T δ θ) +
                    ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (bfhUpperEv V T δ θ ℓ) ≤
                  C_62 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))) ∧
          (∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
            ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
              Real.exp V * (P_cont T (bfhUpperEv1 V T δ θ) +
                ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (bfhUpperEv V T δ θ ℓ)) ≤
              C_int * δ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨C_0, T_S1, hC0_pos, hTS1_200, hS1_tail⟩ :=
    bfh_max_S1_tail_cont (c := c) (θ := 1 / 10) (B := 2000) hc (by norm_num) le_rfl (by norm_num)
  set B_bd : ℝ := max 80 (C_0 + 20)
  have hB80 : 80 ≤ B_bd := le_max_left _ _
  have hB_C0 : C_0 + 20 ≤ B_bd := le_max_right _ _
  obtain ⟨θ₀, C_p, C_z, hθ₀_pos, hθ₀_le, hCp_pos, hCz_pos, hprop51⟩ :=
    bfh_prop51_cont c B_bd hc (by linarith only [hB80])
  refine ⟨θ₀, hθ₀_pos, hθ₀_le, fun θ hθ hθ_le => ?_⟩
  obtain ⟨T_p, hTp_200, h51⟩ := hprop51 θ hθ hθ_le
  set T₀ : ℝ := max (max T_p T_S1) (Real.exp (Real.exp (max (1 / θ) (C_0 + 8))))
  have hT0_200 : Real.exp (Real.exp (Real.exp 200)) ≤ T₀ := hTp_200.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hθ1 : θ ≤ 1 / 10 := hθ_le.trans hθ₀_le
  have hq1 : ∑ n ∈ Finset.Icc 1 1, ‖qOne n‖ ^ 2 = 1 := by simp [qOne]
  have hpt_all : ∀ κ₀ : ℝ, 0 < κ₀ →
      ∃ C_62 : ℝ, 0 < C_62 ∧
        ∀ {T δ V : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ 60 * L_2 T →
          P_cont T (bfhUpperEv1 V T δ θ) +
              ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (bfhUpperEv V T δ θ ℓ) ≤
            C_62 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)) := by
    intro κ₀ hκ
    obtain ⟨M_κ, hMκ_pos, hMκ_sum⟩ := bfh_lemma62_exp_sum hC0_pos.le hCz_pos hκ
    refine ⟨C_p * M_κ + C_p + 1, by positivity, fun {T δ V} hT hδ_lo hδ_hi hδ_ub hV_lo hV60 => ?_⟩
    obtain ⟨hT_p, hT_S1, hT200, hθ_gt, hC0_L2, hLδ_pos, hT14⟩ :=
      bfh_lemma62_setup hc hθ hTp_200 hT hδ_lo hδ_hi
    have hT_pos : 0 < T := (large_lambda_tower_L3 hT200).1
    have hL2_pos : 0 < L_2 T := (large_lambda_tower_L3 hT200).2.2.1
    have hV0 : 0 ≤ V := by nlinarith only [hV_lo, hκ, hLδ_pos]
    obtain ⟨hcard1, hcard2, htail_sum⟩ := bfh_lemma62_card_and_tail hθ hθ1 hθ_gt hT200 hC0_pos hC0_L2
    have hlev1 : P_cont T (bfhUpperEv1 V T δ θ) ≤
        Real.exp (-3000 * L_2 T) +
        C_p * ((K_bfh θ T : ℝ) - (1 : ℝ) + 1) * ((C_0 + 8) * (c_bfh 1 T) ^ 3) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh 1 T) ^ 2) - 2 * κ₀ * c_bfh 1 T) +
            Real.exp (-4000 * L_2 T)) := by
      let S1_bad : Set ℝ := {t | ∃ m ∈ Finset.Icc 1 (K_bfh (1 / 10) T), C_0 * L_2 T < |S_ell_j 1 m T δ t|}
      let K1 : Finset ℤ := Finset.Icc (⌊V + c_bfh 1 T⌋ + 1) (⌈C_0 * L_2 T⌉ + 1)
      let E1 : ℕ → ℤ → Set ℝ := fun j k => {t | S_ell_j 1 j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ) ∧ |S_ell_j 1 j T δ t| ≤ C_0 * L_2 T}
      have htail1 : P_cont T S1_bad ≤ Real.exp (-3000 * L_2 T) :=
        (hS1_tail hT_S1 hδ_lo hδ_hi hδ_ub).trans (Real.exp_le_exp.mpr (by linarith only [hL2_pos]))
      have hsplit1 : P_cont T (bfhUpperEv1 V T δ θ) ≤
          P_cont T S1_bad + ∑ j ∈ Finset.Icc 1 (K_bfh θ T), ∑ k ∈ K1, P_cont T (E1 j k) := by
        have hcov := bfh_lemma62_cov1 (V := V) (δ := δ) (C_0 := C_0) hθ hθ1 hT200
        have hb1 := P_cont_biUnion_le hT_pos (Finset.Icc 1 (K_bfh θ T)) (fun j => ⋃ k ∈ K1, E1 j k)
        have hb2 : ∑ j ∈ Finset.Icc 1 (K_bfh θ T), P_cont T (⋃ k ∈ K1, E1 j k) ≤
            ∑ j ∈ Finset.Icc 1 (K_bfh θ T), ∑ k ∈ K1, P_cont T (E1 j k) :=
          Finset.sum_le_sum fun j _ => P_cont_biUnion_le hT_pos K1 (E1 j)
        exact (P_cont_mono hT_pos hcov).trans ((P_cont_union_le hT_pos _ _).trans (add_le_add le_rfl (hb1.trans hb2)))
      have hjk : ∀ j ∈ Finset.Icc 1 (K_bfh θ T), ∀ k ∈ K1,
          P_cont T (E1 j k) ≤ C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh 1 T) ^ 2) - 2 * κ₀ * c_bfh 1 T) + Real.exp (-4000 * L_2 T)) := fun j hj k hk => by
        obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
        obtain ⟨hk_abs, hk_exp⟩ := bfh_lemma62_level1_bins hT200 hLδ_pos hV_lo hV60 hκ hC0_pos hB_C0 hk
        have hE1_meas : MeasurableSet (E1 j k) :=
          (measurableSet_Icc.preimage (continuous_S_ell_j 1 j T δ).measurable).inter
            (measurableSet_Iic.preimage (continuous_S_ell_j 1 j T δ).abs.measurable)
        have h51k := h51 (X_Q := 1) (E := E1 j k) hT_p hδ_lo hδ_hi hδ_ub le_rfl hj1 hjK le_rfl (by simpa using hT14) hk_abs
          qOne ∅ qOne_supp (fun _ h => absurd h (Finset.notMem_empty _)) hE1_meas
          (fun _ ht => ht.1) (fun _ ht => ht.2.trans (by nlinarith only [hB_C0, hL2_pos]))
          (fun _ _ i hi0 => absurd (by omega : i.1 = 0) hi0)
        simp_rw [qOne_eval_norm_sq] at h51k; rw [hq1, mul_one] at h51k
        have hPk := (le_of_eq ((E_cont_ind_eq_P_cont hT_pos hE1_meas).symm.trans
          (congrArg (E_cont T) (funext fun t => by by_cases ht : t ∈ E1 j k <;> simp only [ht, ↓reduceIte])))).trans h51k
        exact hPk.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [hk_exp])) (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ)))) le_rfl) hCp_pos.le)
      refine hsplit1.trans (add_le_add htail1 ?_)
      have hsum_jk : ∑ j ∈ Finset.Icc 1 (K_bfh θ T), ∑ k ∈ K1, P_cont T (E1 j k) ≤
          ((Finset.Icc 1 (K_bfh θ T)).card : ℝ) * (K1.card : ℝ) *
            (C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh 1 T) ^ 2) - 2 * κ₀ * c_bfh 1 T) +
              Real.exp (-4000 * L_2 T))) :=
        (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hjk j hj k hk).trans_eq
          (by simp only [Finset.sum_const, nsmul_eq_mul]; ring)
      have hcardJ : ((Finset.Icc 1 (K_bfh θ T)).card : ℝ) = (K_bfh θ T : ℝ) - (1 : ℝ) + 1 := by rw [Nat.card_Icc]; simp
      refine hsum_jk.trans ?_; rw [hcardJ]
      have hcard_mul := mul_le_mul_of_nonneg_left (hcard1 V hV0) (show (0 : ℝ) ≤ (K_bfh θ T : ℝ) - 1 + 1 by linarith [Nat.cast_nonneg (α := ℝ) (K_bfh θ T)])
      exact (mul_le_mul_of_nonneg_right hcard_mul (by positivity)).trans_eq (by ring)
    have hlev_ge2 : ∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
        P_cont T (bfhUpperEv V T δ θ ℓ) ≤
          C_p * ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) *
            ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) +
              Real.exp (-4000 * L_2 T)) := fun ℓ hℓ => by
      obtain ⟨hℓ2, hℓK⟩ := Finset.mem_Icc.mp hℓ
      let Kℓ : Finset ℤ := Finset.Icc (⌊V + c_bfh ℓ T⌋ + 1) (⌈V + 4 * c_bfh ℓ T⌉ + 1)
      let Eℓ : ℕ → ℤ → Set ℝ := fun j k => G_ell V T δ θ (ℓ - 1) ∩ A_ell V T δ θ ℓ ∩
        {t | S_ell_j ℓ j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)}
      have hjk : ∀ j ∈ Finset.Icc ℓ (K_bfh θ T), ∀ k ∈ Kℓ,
          P_cont T (Eℓ j k) ≤ C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) + Real.exp (-4000 * L_2 T)) := fun j hj k hk => by
        obtain ⟨hℓj, hjK⟩ := Finset.mem_Icc.mp hj
        obtain ⟨hk_abs, hk_exp⟩ := bfh_lemma62_level_ge2_bins hT200 hLδ_pos hV_lo hV60 hκ hB80 hℓ2 hk
        have hEℓ_meas : MeasurableSet (Eℓ j k) :=
          ((measurableSet_G_ell V T δ θ (ℓ - 1)).inter (measurableSet_A_ell V T δ θ ℓ)).inter
            (measurableSet_Icc.preimage (continuous_S_ell_j ℓ j T δ).measurable)
        have h51k := h51 (X_Q := 1) (E := Eℓ j k) hT_p hδ_lo hδ_hi hδ_ub (by omega) hℓj hjK le_rfl (by simpa using hT14) hk_abs
          qOne ∅ qOne_supp (fun _ h => absurd h (Finset.notMem_empty _)) hEℓ_meas
          (fun _ ht => ht.2)
          (fun _ ht => (bfh_lemma62_ge2_props hT200 hV0 hV60 hB80 hℓ2 hℓj hjK ht.1.1 ht.1.2).1)
          (fun _ ht => (bfh_lemma62_ge2_props hT200 hV0 hV60 hB80 hℓ2 hℓj hjK ht.1.1 ht.1.2).2)
        simp_rw [qOne_eval_norm_sq] at h51k; rw [hq1, mul_one] at h51k
        have hPk := (le_of_eq ((E_cont_ind_eq_P_cont hT_pos hEℓ_meas).symm.trans
          (congrArg (E_cont T) (funext fun t => by by_cases ht : t ∈ Eℓ j k <;> simp only [ht, ↓reduceIte])))).trans h51k
        exact hPk.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [hk_exp])) (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ)))) le_rfl) hCp_pos.le)
      have hb1 := P_cont_biUnion_le hT_pos (Finset.Icc ℓ (K_bfh θ T)) (fun j => ⋃ k ∈ Kℓ, Eℓ j k)
      have hb2 : ∑ j ∈ Finset.Icc ℓ (K_bfh θ T), P_cont T (⋃ k ∈ Kℓ, Eℓ j k) ≤
          ∑ j ∈ Finset.Icc ℓ (K_bfh θ T), ∑ k ∈ Kℓ, P_cont T (Eℓ j k) :=
        Finset.sum_le_sum fun j _ => P_cont_biUnion_le hT_pos Kℓ (Eℓ j)
      have hsum_jk : P_cont T (bfhUpperEv V T δ θ ℓ) ≤
          ((Finset.Icc ℓ (K_bfh θ T)).card : ℝ) * (Kℓ.card : ℝ) *
            (C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) +
              Real.exp (-4000 * L_2 T))) :=
        ((P_cont_mono hT_pos (bfh_lemma62_cov_ge2 hT200 hℓ2)).trans (hb1.trans hb2)).trans
          ((Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hjk j hj k hk).trans_eq
            (by simp only [Finset.sum_const, nsmul_eq_mul]; ring))
      have hcardJ : ((Finset.Icc ℓ (K_bfh θ T)).card : ℝ) = (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 := by
        rw [Nat.card_Icc, Nat.cast_sub (by omega : ℓ ≤ K_bfh θ T + 1), Nat.cast_add, Nat.cast_one]; ring
      refine hsum_jk.trans ?_; rw [hcardJ]
      have hcard_mul := mul_le_mul_of_nonneg_left (hcard2 ℓ hℓ V)
        (show (0 : ℝ) ≤ (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 by have hle : (ℓ : ℝ) ≤ (K_bfh θ T : ℝ) := Nat.cast_le.mpr hℓK; linarith only [hle])
      exact (mul_le_mul_of_nonneg_right hcard_mul (by positivity)).trans_eq (by ring)
    exact bfh_lemma62_combine hCp_pos hMκ_pos hLδ_pos _ _ hlev1 hlev_ge2 (hMκ_sum hθ hθ1 hθ_gt hT200) htail_sum
  obtain ⟨C_18, hC18_pos, hpt_18⟩ := hpt_all (1 / 8) (by norm_num)
  refine ⟨T₀, 6 * C_18, hT0_200, by positivity, hpt_all, fun {T δ} hT hδ_lo hδ_hi hδ_ub => ?_⟩
  have hT_pos : 0 < T := (large_lambda_tower_L3 (hT0_200.trans hT)).1
  exact bfh_integrate_exp_mul_of_pointwise_3000 hc hC18_pos.le (hT0_200.trans hT) hδ_lo hδ_hi hδ_ub
    (measurable_P_cont_bfhUpper T δ θ)
    (fun V _ => add_nonneg (by unfold P_cont; positivity) (Finset.sum_nonneg fun _ _ => by unfold P_cont; positivity))
    (fun V hV => hpt_18 hT hδ_lo hδ_hi hδ_ub hV.1 hV.2)

/-- **BFH Lemma 6.2 (Discrete RH, `bfh_lemma62_disc`):**
Under `RiemannHypothesis`, pointwise (every `κ₀ > 0`, `κ₀ L_δ ≤ V ≤ 60 L_2 T`, with `θ₀` and `T₀`
100% independent of `κ₀`) and integrated (`V ∈ [(1/8) L_δ, 60 L_2 T]`, yielding `≤ C_int δ^{-1/4}`)
bounds on `P_disc T (bfhUpperEv1) + ∑_{ℓ=2}^K P_disc T (bfhUpperEv ℓ)`. -/
theorem bfh_lemma62_disc (c : ℝ) (hc : 0 < c) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∃ T₀ C_int : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧ 0 < C_int ∧
          (RiemannHypothesis →
            (∀ κ₀ : ℝ, 0 < κ₀ →
              ∃ C_62 : ℝ, 0 < C_62 ∧
                ∀ {T δ V : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
                  κ₀ * L_delta δ ≤ V → V ≤ 60 * L_2 T →
                  P_disc T (bfhUpperEv1 V T δ θ) +
                      ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (bfhUpperEv V T δ θ ℓ) ≤
                    C_62 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))) ∧
            (∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
              ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
                Real.exp V * (P_disc T (bfhUpperEv1 V T δ θ) +
                  ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (bfhUpperEv V T δ θ ℓ)) ≤
                C_int * δ ^ (-(1 / 4 : ℝ)))) := by
  obtain ⟨C_0, T_S1, hC0_pos, hTS1_200, hS1_tail⟩ :=
    bfh_max_S1_tail_disc (c := c) (θ := 1 / 10) (B := 2000) hc (by norm_num) le_rfl (by norm_num)
  set B_bd : ℝ := max 80 (C_0 + 20)
  have hB80 : 80 ≤ B_bd := le_max_left _ _
  have hB_C0 : C_0 + 20 ≤ B_bd := le_max_right _ _
  obtain ⟨θ₀, C_p, C_z, hθ₀_pos, hθ₀_le, hCp_pos, hCz_pos, hprop51⟩ :=
    bfh_prop51_disc_RH c B_bd hc (by linarith only [hB80])
  refine ⟨θ₀, hθ₀_pos, hθ₀_le, fun θ hθ hθ_le => ?_⟩
  obtain ⟨T_p, hTp_200, h51⟩ := hprop51 θ hθ hθ_le
  set T₀ : ℝ := max (max T_p T_S1) (Real.exp (Real.exp (max (1 / θ) (C_0 + 8))))
  have hT0_200 : Real.exp (Real.exp (Real.exp 200)) ≤ T₀ := hTp_200.trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨M_18, hM18_pos, hM18_sum⟩ := bfh_lemma62_exp_sum hC0_pos.le hCz_pos (by norm_num : (0 : ℝ) < 1 / 8)
  have hθ1 : θ ≤ 1 / 10 := hθ_le.trans hθ₀_le
  have hq1 : ∑ n ∈ Finset.Icc 1 1, ‖qOne n‖ ^ 2 = 1 := by simp [qOne]
  refine ⟨T₀, 6 * (C_p * M_18 + C_p + 1), hT0_200, by positivity, fun hRH => ?_⟩
  have hpt_all : ∀ κ₀ : ℝ, 0 < κ₀ →
      ∀ M_κ : ℝ, 0 < M_κ →
        (∀ {θ' T : ℝ}, 0 < θ' → θ' ≤ 1 / 10 → beta0 T ≤ θ' → Real.exp (Real.exp (Real.exp 200)) ≤ T →
          ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ' T), ((K_bfh θ' T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) *
            Real.exp (C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) ≤ M_κ) →
        ∀ {T δ V : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ 60 * L_2 T →
          P_disc T (bfhUpperEv1 V T δ θ) +
              ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (bfhUpperEv V T δ θ ℓ) ≤
            (C_p * M_κ + C_p + 1) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)) := by
    intro κ₀ hκ M_κ hMκ_pos hMκ_sum T δ V hT hδ_lo hδ_hi hδ_ub hV_lo hV60
    obtain ⟨hT_p, hT_S1, hT200, hθ_gt, hC0_L2, hLδ_pos, hT14⟩ :=
      bfh_lemma62_setup hc hθ hTp_200 hT hδ_lo hδ_hi
    have hL2_pos : 0 < L_2 T := (large_lambda_tower_L3 hT200).2.2.1
    have hV0 : 0 ≤ V := by nlinarith only [hV_lo, hκ, hLδ_pos]
    obtain ⟨hcard1, hcard2, htail_sum⟩ := bfh_lemma62_card_and_tail hθ hθ1 hθ_gt hT200 hC0_pos hC0_L2
    have hlev1 : P_disc T (bfhUpperEv1 V T δ θ) ≤
        Real.exp (-3000 * L_2 T) +
        C_p * ((K_bfh θ T : ℝ) - (1 : ℝ) + 1) * ((C_0 + 8) * (c_bfh 1 T) ^ 3) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh 1 T) ^ 2) - 2 * κ₀ * c_bfh 1 T) +
            Real.exp (-4000 * L_2 T)) := by
      let S1_bad : Set ℝ := {t | ∃ m ∈ Finset.Icc 1 (K_bfh (1 / 10) T), C_0 * L_2 T < |S_ell_j 1 m T δ t|}
      let K1 : Finset ℤ := Finset.Icc (⌊V + c_bfh 1 T⌋ + 1) (⌈C_0 * L_2 T⌉ + 1)
      let E1 : ℕ → ℤ → Set ℝ := fun j k => {t | S_ell_j 1 j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ) ∧ |S_ell_j 1 j T δ t| ≤ C_0 * L_2 T}
      have htail1 : P_disc T S1_bad ≤ Real.exp (-3000 * L_2 T) :=
        (hS1_tail hRH hT_S1 hδ_lo hδ_hi hδ_ub).trans (Real.exp_le_exp.mpr (by linarith only [hL2_pos]))
      have hsplit1 : P_disc T (bfhUpperEv1 V T δ θ) ≤
          P_disc T S1_bad + ∑ j ∈ Finset.Icc 1 (K_bfh θ T), ∑ k ∈ K1, P_disc T (E1 j k) := by
        have hcov := bfh_lemma62_cov1 (V := V) (δ := δ) (C_0 := C_0) hθ hθ1 hT200
        have hb1 := P_disc_biUnion_le T (Finset.Icc 1 (K_bfh θ T)) (fun j => ⋃ k ∈ K1, E1 j k)
        have hb2 : ∑ j ∈ Finset.Icc 1 (K_bfh θ T), P_disc T (⋃ k ∈ K1, E1 j k) ≤
            ∑ j ∈ Finset.Icc 1 (K_bfh θ T), ∑ k ∈ K1, P_disc T (E1 j k) :=
          Finset.sum_le_sum fun j _ => P_disc_biUnion_le T K1 (E1 j)
        exact (P_disc_mono T hcov).trans ((P_disc_union_le T _ _).trans (add_le_add le_rfl (hb1.trans hb2)))
      have hjk : ∀ j ∈ Finset.Icc 1 (K_bfh θ T), ∀ k ∈ K1,
          P_disc T (E1 j k) ≤ C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh 1 T) ^ 2) - 2 * κ₀ * c_bfh 1 T) + Real.exp (-4000 * L_2 T)) := fun j hj k hk => by
        obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
        obtain ⟨hk_abs, hk_exp⟩ := bfh_lemma62_level1_bins hT200 hLδ_pos hV_lo hV60 hκ hC0_pos hB_C0 hk
        have h51k := h51 hRH (X_Q := 1) (E := E1 j k) hT_p hδ_lo hδ_hi hδ_ub le_rfl hj1 hjK le_rfl (by simpa using hT14) hk_abs
          qOne ∅ qOne_supp qOne_homog (fun _ h => absurd h (Finset.notMem_empty _))
          (fun _ ht => ht.1) (fun _ ht => ht.2.trans (by nlinarith only [hB_C0, hL2_pos]))
          (fun _ _ i hi0 => absurd (by omega : i.1 = 0) hi0)
        simp_rw [qOne_eval_norm_sq] at h51k; rw [hq1, mul_one] at h51k
        have hPk := (le_of_eq ((E_disc_ind_eq_P_disc T (E1 j k)).symm.trans
          (congrArg (E_disc T) (funext fun t => by by_cases ht : t ∈ E1 j k <;> simp only [ht, ↓reduceIte])))).trans h51k
        exact hPk.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [hk_exp])) (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ)))) le_rfl) hCp_pos.le)
      refine hsplit1.trans (add_le_add htail1 ?_)
      have hsum_jk : ∑ j ∈ Finset.Icc 1 (K_bfh θ T), ∑ k ∈ K1, P_disc T (E1 j k) ≤
          ((Finset.Icc 1 (K_bfh θ T)).card : ℝ) * (K1.card : ℝ) *
            (C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh 1 T) ^ 2) - 2 * κ₀ * c_bfh 1 T) +
              Real.exp (-4000 * L_2 T))) :=
        (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hjk j hj k hk).trans_eq
          (by simp only [Finset.sum_const, nsmul_eq_mul]; ring)
      have hcardJ : ((Finset.Icc 1 (K_bfh θ T)).card : ℝ) = (K_bfh θ T : ℝ) - (1 : ℝ) + 1 := by rw [Nat.card_Icc]; simp
      refine hsum_jk.trans ?_; rw [hcardJ]
      have hcard_mul := mul_le_mul_of_nonneg_left (hcard1 V hV0) (show (0 : ℝ) ≤ (K_bfh θ T : ℝ) - 1 + 1 by linarith [Nat.cast_nonneg (α := ℝ) (K_bfh θ T)])
      exact (mul_le_mul_of_nonneg_right hcard_mul (by positivity)).trans_eq (by ring)
    have hlev_ge2 : ∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
        P_disc T (bfhUpperEv V T δ θ ℓ) ≤
          C_p * ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) *
            ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) +
              Real.exp (-4000 * L_2 T)) := fun ℓ hℓ => by
      obtain ⟨hℓ2, hℓK⟩ := Finset.mem_Icc.mp hℓ
      let Kℓ : Finset ℤ := Finset.Icc (⌊V + c_bfh ℓ T⌋ + 1) (⌈V + 4 * c_bfh ℓ T⌉ + 1)
      let Eℓ : ℕ → ℤ → Set ℝ := fun j k => G_ell V T δ θ (ℓ - 1) ∩ A_ell V T δ θ ℓ ∩
        {t | S_ell_j ℓ j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)}
      have hjk : ∀ j ∈ Finset.Icc ℓ (K_bfh θ T), ∀ k ∈ Kℓ,
          P_disc T (Eℓ j k) ≤ C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) + Real.exp (-4000 * L_2 T)) := fun j hj k hk => by
        obtain ⟨hℓj, hjK⟩ := Finset.mem_Icc.mp hj
        obtain ⟨hk_abs, hk_exp⟩ := bfh_lemma62_level_ge2_bins hT200 hLδ_pos hV_lo hV60 hκ hB80 hℓ2 hk
        have h51k := h51 hRH (X_Q := 1) (E := Eℓ j k) hT_p hδ_lo hδ_hi hδ_ub (by omega) hℓj hjK le_rfl (by simpa using hT14) hk_abs
          qOne ∅ qOne_supp qOne_homog (fun _ h => absurd h (Finset.notMem_empty _))
          (fun _ ht => ht.2)
          (fun _ ht => (bfh_lemma62_ge2_props hT200 hV0 hV60 hB80 hℓ2 hℓj hjK ht.1.1 ht.1.2).1)
          (fun _ ht => (bfh_lemma62_ge2_props hT200 hV0 hV60 hB80 hℓ2 hℓj hjK ht.1.1 ht.1.2).2)
        simp_rw [qOne_eval_norm_sq] at h51k; rw [hq1, mul_one] at h51k
        have hPk := (le_of_eq ((E_disc_ind_eq_P_disc T (Eℓ j k)).symm.trans
          (congrArg (E_disc T) (funext fun t => by by_cases ht : t ∈ Eℓ j k <;> simp only [ht, ↓reduceIte])))).trans h51k
        exact hPk.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [hk_exp])) (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ)))) le_rfl) hCp_pos.le)
      have hb1 := P_disc_biUnion_le T (Finset.Icc ℓ (K_bfh θ T)) (fun j => ⋃ k ∈ Kℓ, Eℓ j k)
      have hb2 : ∑ j ∈ Finset.Icc ℓ (K_bfh θ T), P_disc T (⋃ k ∈ Kℓ, Eℓ j k) ≤
          ∑ j ∈ Finset.Icc ℓ (K_bfh θ T), ∑ k ∈ Kℓ, P_disc T (Eℓ j k) :=
        Finset.sum_le_sum fun j _ => P_disc_biUnion_le T Kℓ (Eℓ j)
      have hsum_jk : P_disc T (bfhUpperEv V T δ θ ℓ) ≤
          ((Finset.Icc ℓ (K_bfh θ T)).card : ℝ) * (Kℓ.card : ℝ) *
            (C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) +
              Real.exp (-4000 * L_2 T))) :=
        ((P_disc_mono T (bfh_lemma62_cov_ge2 hT200 hℓ2)).trans (hb1.trans hb2)).trans
          ((Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hjk j hj k hk).trans_eq
            (by simp only [Finset.sum_const, nsmul_eq_mul]; ring))
      have hcardJ : ((Finset.Icc ℓ (K_bfh θ T)).card : ℝ) = (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 := by
        rw [Nat.card_Icc, Nat.cast_sub (by omega : ℓ ≤ K_bfh θ T + 1), Nat.cast_add, Nat.cast_one]; ring
      refine hsum_jk.trans ?_; rw [hcardJ]
      have hcard_mul := mul_le_mul_of_nonneg_left (hcard2 ℓ hℓ V)
        (show (0 : ℝ) ≤ (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 by have hle : (ℓ : ℝ) ≤ (K_bfh θ T : ℝ) := Nat.cast_le.mpr hℓK; linarith only [hle])
      exact (mul_le_mul_of_nonneg_right hcard_mul (by positivity)).trans_eq (by ring)
    exact bfh_lemma62_combine hCp_pos hMκ_pos hLδ_pos _ _ hlev1 hlev_ge2 (hMκ_sum hθ hθ1 hθ_gt hT200) htail_sum
  refine ⟨fun κ₀ hκ => ?_, fun {T δ} hT hδ_lo hδ_hi hδ_ub => ?_⟩
  · obtain ⟨M_κ, hMκ_pos, hMκ_sum⟩ := bfh_lemma62_exp_sum hC0_pos.le hCz_pos hκ
    exact ⟨C_p * M_κ + C_p + 1, by positivity, fun hT hδ_lo hδ_hi hδ_ub hV_lo hV60 =>
      hpt_all κ₀ hκ M_κ hMκ_pos hMκ_sum hT hδ_lo hδ_hi hδ_ub hV_lo hV60⟩
  · exact bfh_integrate_exp_mul_of_pointwise_3000 hc (by positivity) (hT0_200.trans hT) hδ_lo hδ_hi hδ_ub
      (measurable_P_disc_bfhUpper T δ θ)
      (fun V _ => add_nonneg (by unfold P_disc; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => by unfold P_disc; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (fun V hV => hpt_all (1 / 8) (by norm_num) M_18 hM18_pos hM18_sum hT hδ_lo hδ_hi hδ_ub hV.1 hV.2)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_lemma62_cont` yields explicit `θ₀ ∈ (0, 1/10]` for `c = 1`. -/
example : ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 := by
  obtain ⟨θ₀, h1, h2, _⟩ := bfh_lemma62_cont 1 one_pos
  exact ⟨θ₀, h1, h2⟩

end MicroWindow.LargeLambda
