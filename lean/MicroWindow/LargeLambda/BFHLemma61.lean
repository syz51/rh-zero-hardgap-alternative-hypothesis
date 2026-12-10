/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHLemma61Aux
import Mathlib.Tactic

/-!
# companion Pillar B — BFH Lemma 6.1 (Large-Increment Events `G_{ℓ-1} ∩ A_ℓᶜ`) (`BFHLemma61`)

100% pure-Mathlib (`Bucket B = 0`) proofs of **BFH Lemma 6.1** for both continuous (`P_cont`) and
discrete RH (`P_disc`) probability measures:
1. `bfh_lemma61_cont`: pointwise (`0 ≤ V ≤ 60 L_2 T`, ZERO `κ₀` dependence) bound on
   `∑_{ℓ=2}^K P_cont (G_{ℓ-1} ∩ A_ℓᶜ)`, explicit `L_ℓ'`-tail corollary via
   `G_ell_inter_lt_L_ell'_subset_Ac`, and integrated bound over `V ∈ [(1/8) L_δ, 60 L_2 T]`.
2. `bfh_lemma61_disc`: matching discrete RH pointwise + `L_ℓ'`-corollary + integrated bounds.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT
open MicroWindow.Localization
open MicroWindow.SeamC
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 1. Markov Helpers & Continuity of Increment Polynomials -/

private lemma continuous_prime_dirichlet_sum (s : Finset ℕ) (f : ℕ → ℂ) (k : ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    Continuous (fun t : ℝ => ∑ p ∈ s, f p * ((p ^ k : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons p u _ ih =>
    simp_rw [Finset.sum_cons]
    have hp0 : ((p ^ k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero k (by have := hs p (Finset.mem_cons_self p u); omega)
    have hexp : Continuous (fun t : ℝ => -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
    exact (continuous_const.mul (Continuous.const_cpow hexp (Or.inl hp0))).add
      (ih fun q hq => hs q (Finset.mem_cons_of_mem hq))

private lemma markov_P_cont_pow {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) {q : ℕ}
    {E : Set ℝ} (hE_meas : MeasurableSet E) {F : ℝ → ℂ} (hF_cont : Continuous F)
    (hE_gt : ∀ t ∈ E, lam < ‖F t‖) :
    P_cont T E ≤ (1 / lam ^ (2 * q)) * E_cont T (fun t => if t ∈ E then ‖(F t) ^ q‖ ^ 2 else 0) := by
  rw [← E_cont_ind_eq_P_cont hT hE_meas]
  unfold E_cont
  have h1 : IntegrableOn (fun t : ℝ => if t ∈ E then (1 : ℝ) else 0) (Set.Icc T (2 * T)) volume := by
    have heq : (fun t : ℝ => if t ∈ E then (1 : ℝ) else 0) = E.indicator (fun _ => (1 : ℝ)) := by
      ext t; by_cases ht : t ∈ E <;> simp only [Set.indicator_apply, ht, ↓reduceIte]
    rw [heq]; exact continuous_const.integrableOn_Icc.indicator hE_meas
  have h2 : IntegrableOn (fun t : ℝ => (1 / lam ^ (2 * q)) * (if t ∈ E then ‖(F t) ^ q‖ ^ 2 else 0)) (Set.Icc T (2 * T)) volume := by
    have heq : (fun t : ℝ => (1 / lam ^ (2 * q)) * (if t ∈ E then ‖(F t) ^ q‖ ^ 2 else 0)) =
        fun t : ℝ => (1 / lam ^ (2 * q)) * E.indicator (fun t => ‖(F t) ^ q‖ ^ 2) t :=
      funext fun t => by by_cases ht : t ∈ E <;> simp only [Set.indicator_apply, ht, ↓reduceIte]
    rw [heq]
    exact ((((hF_cont.pow q).norm.pow 2).integrableOn_Icc).indicator hE_meas).const_mul _
  have hpt : ∀ t ∈ Set.Icc T (2 * T),
      (if t ∈ E then (1 : ℝ) else 0) ≤ (1 / lam ^ (2 * q)) * (if t ∈ E then ‖(F t) ^ q‖ ^ 2 else 0) := fun t _ => by
    by_cases ht : t ∈ E
    · simp only [ht, ↓reduceIte, one_div, inv_mul_eq_div, one_le_div (pow_pos hlam (2 * q))]
      rw [norm_pow, ← pow_mul, mul_comm q 2]
      exact pow_le_pow_left₀ hlam.le (hE_gt t ht).le (2 * q)
    · simp only [ht, ↓reduceIte, mul_zero, le_rfl]
  have hint := MeasureTheory.setIntegral_mono_on h1 h2 measurableSet_Icc hpt
  rw [MeasureTheory.integral_const_mul] at hint
  have hmul := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ 1 / T)
  linarith only [hmul, show (1 / T) * ((1 / lam ^ (2 * q)) * ∫ t in Set.Icc T (2 * T), if t ∈ E then ‖(F t) ^ q‖ ^ 2 else 0) =
    (1 / lam ^ (2 * q)) * ((1 / T) * ∫ t in Set.Icc T (2 * T), if t ∈ E then ‖(F t) ^ q‖ ^ 2 else 0) by ring]

private lemma markov_P_disc_pow {T lam : ℝ} (hlam : 0 < lam) {q : ℕ}
    {E : Set ℝ} {F : ℝ → ℂ} (hE_gt : ∀ t ∈ E, lam < ‖F t‖) :
    P_disc T E ≤ (1 / lam ^ (2 * q)) * E_disc T (fun t => if t ∈ E then ‖(F t) ^ q‖ ^ 2 else 0) := by
  rw [← E_disc_ind_eq_P_disc T E]
  unfold E_disc
  rw [← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ρ _ => ?_) (Nat.cast_nonneg _)
  have hpt : (if ρ.im ∈ E then (1 : ℝ) else 0) ≤ (1 / lam ^ (2 * q)) * (if ρ.im ∈ E then ‖(F ρ.im) ^ q‖ ^ 2 else 0) := by
    by_cases ht : ρ.im ∈ E
    · simp only [ht, ↓reduceIte, one_div, inv_mul_eq_div, one_le_div (pow_pos hlam (2 * q))]
      rw [norm_pow, ← pow_mul, mul_comm q 2]
      exact pow_le_pow_left₀ hlam.le (hE_gt ρ.im ht).le (2 * q)
    · simp only [ht, ↓reduceIte, mul_zero, le_rfl]
  have hmul := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg (Zeta23.zeroMult ρ))
  linarith only [hmul, show (Zeta23.zeroMult ρ : ℝ) * ((1 / lam ^ (2 * q)) * (if ρ.im ∈ E then ‖(F ρ.im) ^ q‖ ^ 2 else 0)) =
    (1 / lam ^ (2 * q)) * ((Zeta23.zeroMult ρ : ℝ) * (if ρ.im ∈ E then ‖(F ρ.im) ^ q‖ ^ 2 else 0)) by ring]

private lemma bfh_lemma61_setup {c θ T δ T_p : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (hTp_200 : Real.exp (Real.exp (Real.exp 200)) ≤ T_p)
    (hT : max T_p (Real.exp (Real.exp (1 / θ))) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) :
    T_p ≤ T ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T ∧ beta0 T ≤ θ ∧ 0 < L_delta δ := by
  have hT_p : T_p ≤ T := (le_max_left _ _).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hTp_200.trans hT_p
  have hTL : Real.exp (Real.exp (1 / θ)) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨_, _, hL2_pos, hL3_ge200, hL2_huge, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hL2_ge : 1 / θ ≤ L_2 T := by
    have h1 : Real.exp (1 / θ) ≤ Real.log T := by rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (Real.exp_pos _) hTL
    unfold L_2; rw [← Real.log_exp (1 / θ)]; exact Real.log_le_log (Real.exp_pos _) h1
  have hθ_gt : beta0 T ≤ θ := by
    have h2 : L_2 T ≤ (L_2 T) ^ (30 : ℝ) := by
      simpa [Real.rpow_natCast] using pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : 1 ≤ 30)
    unfold beta0; rw [Real.rpow_neg hL2_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hL2_pos _)]
    have h3 : 1 ≤ θ * L_2 T := by have := (div_le_iff₀ hθ).mp hL2_ge; linarith only [this]
    exact h3.trans (mul_le_mul_of_nonneg_left h2 hθ.le)
  have hLδ_pos : 0 < L_delta δ := by
    obtain ⟨hLδ_lo, _, _⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le, hL2_pos]
  exact ⟨hT_p, hT200, hθ_gt, hLδ_pos⟩

private lemma bfh_lemma61_sum_combine {θ T δ V C_p C_z M_61 : ℝ}
    (hCp_pos : 0 < C_p) (hM61_pos : 0 < M_61) (hLδ_pos : 0 < L_delta δ)
    (f : ℕ → ℝ)
    (hf : ∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T), f ℓ ≤
      2 * C_p * ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6) *
        ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
            (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
          Real.exp (-4000 * L_2 T)))
    (hmain : ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
      ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6) *
        Real.exp (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5) ≤ M_61)
    (htail : (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6)) *
      Real.exp (-4000 * L_2 T) ≤ Real.exp (-3000 * L_2 T)) :
    ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), f ℓ ≤
      (2 * C_p * (M_61 + 1)) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)) := by
  have hsum := Finset.sum_le_sum hf
  have hsplit : ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
        2 * C_p * ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
              (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
            Real.exp (-4000 * L_2 T)) =
      2 * C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) *
        (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6) *
          Real.exp (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
      2 * C_p * ((∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6)) *
        Real.exp (-4000 * L_2 T)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Real.exp_add]; ring
  rw [hsplit] at hsum
  have h1 := mul_le_mul_of_nonneg_left hmain
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * C_p) (mul_nonneg (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ))) (Real.exp_pos (-V ^ 2 / L_delta δ)).le))
  have h2 := mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℝ) ≤ 2 * C_p)
  have hL_nn : 0 ≤ (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) :=
    mul_nonneg (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ))) (Real.exp_pos _).le
  have hE_nn : 0 ≤ Real.exp (-3000 * L_2 T) := (Real.exp_pos _).le
  have h1' : 2 * C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) * M_61 =
      (2 * C_p * M_61) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) := by ring
  have hstep : ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), f ℓ ≤
      (2 * C_p * M_61) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) +
        (2 * C_p) * Real.exp (-3000 * L_2 T) := by linarith only [hsum, h1, h1', h2]
  have hCM_nn : 0 ≤ 2 * C_p * M_61 := by positivity
  nlinarith only [hstep, hCp_pos, hCM_nn, hL_nn, hE_nn]

private lemma bfh_lemma61_markov_rhs {C_p L_δ V k c_ℓ C_z z_prev L2 D : ℝ}
    {q : ℕ} (hCp_pos : 0 < C_p) (hLδ_pos : 0 < L_δ)
    (hk_shift : -k ^ 2 / L_δ ≤ -V ^ 2 / L_δ + 2000 * c_ℓ)
    (hR_exp : (1 / c_ℓ ^ (2 * q)) * D ≤ Real.exp (-5000 * c_ℓ + 5))
    (hR_le1 : (1 / c_ℓ ^ (2 * q)) * D ≤ 1) :
    (1 / c_ℓ ^ (2 * q)) * (C_p * D *
        (L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-k ^ 2 / L_δ + C_z * (1 + z_prev ^ 2)) + Real.exp (-4000 * L2))) ≤
      C_p * (L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_δ +
          (2000 * c_ℓ + C_z * (1 + z_prev ^ 2) - 5000 * c_ℓ + 5)) +
        Real.exp (-4000 * L2)) := by
  set R := (1 / c_ℓ ^ (2 * q)) * D
  have hrearr : (1 / c_ℓ ^ (2 * q)) * (C_p * D *
        (L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-k ^ 2 / L_δ + C_z * (1 + z_prev ^ 2)) + Real.exp (-4000 * L2))) =
      C_p * (R * (L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-k ^ 2 / L_δ + C_z * (1 + z_prev ^ 2))) + R * Real.exp (-4000 * L2)) := by
    dsimp only [R]; ring
  rw [hrearr]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_of_le_one_left (Real.exp_pos _).le hR_le1)) hCp_pos.le
  calc R * (L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-k ^ 2 / L_δ + C_z * (1 + z_prev ^ 2)))
      ≤ Real.exp (-5000 * c_ℓ + 5) * (L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-k ^ 2 / L_δ + C_z * (1 + z_prev ^ 2))) :=
        mul_le_mul_of_nonneg_right hR_exp (mul_nonneg (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ))) (Real.exp_pos _).le)
    _ = L_δ ^ (-(1 / 2 : ℝ)) * Real.exp ((-5000 * c_ℓ + 5) + (-k ^ 2 / L_δ + C_z * (1 + z_prev ^ 2))) := by
        rw [mul_left_comm, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hk_shift]))
        (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ)))

/-! ## 2. Main Theorems: `bfh_lemma61_cont` and `bfh_lemma61_disc` -/

/-- **BFH Lemma 6.1 (Continuous, `bfh_lemma61_cont`):**
Pointwise (all `0 ≤ V ≤ 60 L_2 T`, ZERO `κ₀` dependence) bound on `∑_{ℓ=2}^K P_cont (G_{ℓ-1} ∩ A_ℓᶜ)`,
explicit `L_ℓ'`-tail corollary (`G_{ℓ-1} ∩ {∃ j ≥ ℓ, S_ℓ^{(j)} < L_ℓ'}`), and integrated bound
over `V ∈ [(1/8) L_δ, 60 L_2 T]`. -/
theorem bfh_lemma61_cont (c : ℝ) (hc : 0 < c) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∃ C_61 T₀ : ℝ, 0 < C_61 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
          ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
            (∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
              (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (G_ell V T δ θ (ℓ - 1) ∩ (A_ell V T δ θ ℓ)ᶜ) ≤
                C_61 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))) ∧
              (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
                  P_cont T (G_ell V T δ θ (ℓ - 1) ∩ {t | ∃ j ∈ Finset.Icc ℓ (K_bfh θ T), S_ell_j ℓ j T δ t < L_ell' V ℓ T}) ≤
                C_61 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)))) ∧
            (∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
                Real.exp V * (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (G_ell V T δ θ (ℓ - 1) ∩ (A_ell V T δ θ ℓ)ᶜ)) ≤
              6 * C_61 * δ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨θ_p, C_p, C_z, hθp_pos, hθp_le, hCp_pos, hCz_pos, hprop51⟩ := bfh_prop51_cont c 80 hc (by norm_num)
  obtain ⟨θ_61, M_61, hθ61_pos, hθ61_le, hM61_pos, hmk⟩ := bfh_lemma61_length_and_markov c C_z hc hCz_pos
  set θ₀ : ℝ := min θ_p θ_61
  refine ⟨θ₀, lt_min hθp_pos hθ61_pos, (min_le_left _ _).trans hθp_le, fun θ hθ hθ_le => ?_⟩
  obtain ⟨T_p, hTp_200, h51⟩ := hprop51 θ hθ (hθ_le.trans (min_le_left _ _))
  set C_61 : ℝ := 2 * C_p * (M_61 + 1)
  set T₀ : ℝ := max T_p (Real.exp (Real.exp (1 / θ)))
  have hC61_pos : 0 < C_61 := by dsimp only [C_61]; positivity
  refine ⟨C_61, T₀, hC61_pos, hTp_200.trans (le_max_left _ _), fun {T δ} hT hδ_lo hδ_hi hδ_ub => ?_⟩
  obtain ⟨hT_p, hT200, hθ_gt, hLδ_pos⟩ := bfh_lemma61_setup hc hθ hTp_200 hT hδ_lo hδ_hi
  have hT_pos : 0 < T := (large_lambda_tower_L3 hT200).1
  have hθ1 : θ ≤ 1 / 10 := (hθ_le.trans (min_le_left _ _)).trans hθp_le
  obtain ⟨hper, hmain_sum, htail_sum⟩ := hmk hθ (hθ_le.trans (min_le_right _ _)) hθ_gt hT200
  have hpt : ∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
      ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (bfhBadIncEv V T δ θ ℓ) ≤
        C_61 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)) := fun {V} hV0 hV60 => by
    have hℓ_bd : ∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
        P_cont T (bfhBadIncEv V T δ θ ℓ) ≤
          2 * C_p * ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6) *
            ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
                (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
              Real.exp (-4000 * L_2 T)) := fun ℓ hℓ => by
      obtain ⟨hℓ2, hℓK⟩ := Finset.mem_Icc.mp hℓ
      obtain ⟨hc1, hlen1, hlen2, hmk_exp, hmk_le1⟩ := hper ℓ hℓ
      have hc_pos : 0 < c_bfh ℓ T := by linarith only [hc1]
      set q := ⌊1000 * c_bfh ℓ T⌋₊
      set Kℓ : Finset ℤ := Finset.Icc (⌊V - 2 * c_bfh ℓ T⌋) (⌈V + 2 * c_bfh ℓ T⌉ + 1)
      obtain ⟨hcardK, hbins⟩ := bfh_lemma61_bin_props hc hT200 hδ_lo hδ_hi hV0 hV60 hℓ2 hc1
      let EP : ℕ → ℤ → Set ℝ := fun j k => G_ell V T δ θ (ℓ - 1) ∩
        {t | S_ell_j (ℓ - 1) j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)} ∩
        {t | c_bfh ℓ T < ‖P_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}
      let EQ : ℕ → ℤ → Set ℝ := fun j k => G_ell V T δ θ (ℓ - 1) ∩
        {t | S_ell_j (ℓ - 1) j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)} ∩
        {t | c_bfh ℓ T < ‖Q_sq_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}
      have hB1 : 1 ≤ ⌊T_j ℓ T⌋₊ := Nat.le_floor (le_trans (by push_cast; linarith [Real.add_one_le_exp (6 : ℝ)]) (T_j_ge_exp6 hT200 (by omega)).1)
      have hjk : ∀ j ∈ Finset.Icc ℓ (K_bfh θ T), ∀ k ∈ Kℓ,
          P_cont T (EP j k ∪ EQ j k) ≤
            2 * C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
                (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
              Real.exp (-4000 * L_2 T)) := fun j hj k hk => by
        obtain ⟨hℓj, hjK⟩ := Finset.mem_Icc.mp hj
        obtain ⟨hk_abs, hk_shift⟩ := hbins k hk
        set P₁ := primeIoc (T_j (ℓ - 1) T) (T_j ℓ T)
        set P₂ := primeIoc (min (T_j (ℓ - 1) T) (Real.sqrt (T_j j T))) (min (T_j ℓ T) (Real.sqrt (T_j j T)))
        have hP₁_pr : ∀ p ∈ P₁, Nat.Prime p := fun p hp => primeIoc_prime _ _ p hp
        have hP₂_pr : ∀ p ∈ P₂, Nat.Prime p := fun p hp => primeIoc_prime _ _ p hp
        have hP₁_B : ∀ p ∈ P₁, p ≤ ⌊T_j ℓ T⌋₊ := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
        have hP₁_gt : ∀ p ∈ P₁, ⌊T_j (ℓ - 1) T⌋₊ < p := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        obtain ⟨hP₂_range, hvar2⟩ := bfh_increment_sq_variance_upper hc hθ hθ1 hθ_gt hT200 hδ_lo hδ_ub hℓ2 hℓj hjK
        have hvar1 := bfh_increment_variance_upper hc hθ hθ1 hθ_gt hT200 hδ_lo hδ_ub hℓ2 hℓj hjK
        -- Prime increment part `EP j k`
        have hEP_bd : P_cont T (EP j k) ≤
            C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
                (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
              Real.exp (-4000 * L_2 T)) := by
          have hFP_cont : Continuous (fun t : ℝ => P_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
            unfold P_sub; simpa only [pow_one] using continuous_prime_dirichlet_sum P₁ (c_prime (T_j j T) δ) 1 fun p hp => (hP₁_pr p hp).one_le
          have hEP_meas : MeasurableSet (EP j k) :=
            ((measurableSet_G_ell V T δ θ (ℓ - 1)).inter (measurableSet_Icc.preimage (continuous_S_ell_j (ℓ - 1) j T δ).measurable)).inter
              (measurableSet_Ioi.preimage hFP_cont.norm.measurable)
          obtain ⟨hX1, heval1, hdiag1, hsupp1, _⟩ := qPrimeHom_props hP₁_pr hB1 hP₁_B (c_prime (T_j j T) δ)
          have hmk1 := markov_P_cont_pow hT_pos hc_pos (q := q) hEP_meas hFP_cont (fun _ ht => ht.2)
          have h51k := h51 (X_Q := ⌊T_j ℓ T⌋₊ ^ q) (E := EP j k) hT_p hδ_lo hδ_hi hδ_ub (by omega) (by omega) hjK hX1 hlen1 hk_abs
            (qPrimeHom P₁ q (c_prime (T_j j T) δ)) P₁ hsupp1 hP₁_gt hEP_meas
            (fun _ ht => ht.1.2)
            (fun _ ht => (bfh_lemma61_G_prev_props hT200 hV0 hV60 hℓ2 hℓj hjK ht.1.1).1)
            (fun _ ht => (bfh_lemma61_G_prev_props hT200 hV0 hV60 hℓ2 hℓj hjK ht.1.1).2)
          have hdiag_bd : (1 / (c_bfh ℓ T) ^ (2 * q)) * (∑ n ∈ Finset.Icc 1 (⌊T_j ℓ T⌋₊ ^ q), ‖qPrimeHom P₁ q (c_prime (T_j j T) δ) n‖ ^ 2) ≤
              (Nat.factorial q : ℝ) * ((100 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 400) * (1 + (z_bfh ℓ T) ^ 2)) ^ q / (c_bfh ℓ T) ^ (2 * q) := by
            rw [one_div, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right (hdiag1.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hvar1 q) (Nat.cast_nonneg _))) (by positivity)
          have hstep : P_cont T (EP j k) ≤ (1 / (c_bfh ℓ T) ^ (2 * q)) *
              (C_p * (∑ n ∈ Finset.Icc 1 (⌊T_j ℓ T⌋₊ ^ q), ‖qPrimeHom P₁ q (c_prime (T_j j T) δ) n‖ ^ 2) *
                ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2)) + Real.exp (-4000 * L_2 T))) :=
            hmk1.trans (mul_le_mul_of_nonneg_left ((le_of_eq (congrArg (E_cont T) (funext fun t => by
              by_cases ht : t ∈ EP j k
              · simp only [ht, ↓reduceIte]; rw [heval1 t]; rfl
              · simp only [ht, ↓reduceIte]))).trans h51k) (by positivity))
          exact hstep.trans (bfh_lemma61_markov_rhs hCp_pos hLδ_pos hk_shift (hdiag_bd.trans hmk_exp) (hdiag_bd.trans hmk_le1))
        -- Prime-square increment part `EQ j k`
        have hEQ_bd : P_cont T (EQ j k) ≤
            C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
                (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
              Real.exp (-4000 * L_2 T)) := by
          have hFQ_cont : Continuous (fun t : ℝ => Q_sq_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
            unfold Q_sq_sub; exact continuous_prime_dirichlet_sum P₂ (c_primeSq (T_j j T) δ) 2 fun p hp => (hP₂_pr p hp).one_le
          have hEQ_meas : MeasurableSet (EQ j k) :=
            ((measurableSet_G_ell V T δ θ (ℓ - 1)).inter (measurableSet_Icc.preimage (continuous_S_ell_j (ℓ - 1) j T δ).measurable)).inter
              (measurableSet_Ioi.preimage hFQ_cont.norm.measurable)
          obtain ⟨hX2, heval2, hdiag2, hsupp2, _⟩ := qSqHom_props hP₂_pr hB1 (fun p hp => (hP₂_range p hp).2) (c_primeSq (T_j j T) δ)
          have hmk2 := markov_P_cont_pow hT_pos hc_pos (q := q) hEQ_meas hFQ_cont (fun _ ht => ht.2)
          have h51k := h51 (X_Q := ⌊T_j ℓ T⌋₊ ^ (2 * q)) (E := EQ j k) hT_p hδ_lo hδ_hi hδ_ub (by omega) (by omega) hjK hX2 hlen2 hk_abs
            (qSqHom P₂ q (c_primeSq (T_j j T) δ)) P₂ hsupp2 (fun p hp => (hP₂_range p hp).1) hEQ_meas
            (fun _ ht => ht.1.2)
            (fun _ ht => (bfh_lemma61_G_prev_props hT200 hV0 hV60 hℓ2 hℓj hjK ht.1.1).1)
            (fun _ ht => (bfh_lemma61_G_prev_props hT200 hV0 hV60 hℓ2 hℓj hjK ht.1.1).2)
          have hdiag_bd : (1 / (c_bfh ℓ T) ^ (2 * q)) * (∑ n ∈ Finset.Icc 1 (⌊T_j ℓ T⌋₊ ^ (2 * q)), ‖qSqHom P₂ q (c_primeSq (T_j j T) δ) n‖ ^ 2) ≤
              (Nat.factorial q : ℝ) * ((100 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 400) * (1 + (z_bfh ℓ T) ^ 2)) ^ q / (c_bfh ℓ T) ^ (2 * q) := by
            rw [one_div, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right (hdiag2.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hvar2 q) (Nat.cast_nonneg _))) (by positivity)
          have hstep : P_cont T (EQ j k) ≤ (1 / (c_bfh ℓ T) ^ (2 * q)) *
              (C_p * (∑ n ∈ Finset.Icc 1 (⌊T_j ℓ T⌋₊ ^ (2 * q)), ‖qSqHom P₂ q (c_primeSq (T_j j T) δ) n‖ ^ 2) *
                ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2)) + Real.exp (-4000 * L_2 T))) :=
            hmk2.trans (mul_le_mul_of_nonneg_left ((le_of_eq (congrArg (E_cont T) (funext fun t => by
              by_cases ht : t ∈ EQ j k
              · simp only [ht, ↓reduceIte]; rw [heval2 t]; rfl
              · simp only [ht, ↓reduceIte]))).trans h51k) (by positivity))
          exact hstep.trans (bfh_lemma61_markov_rhs hCp_pos hLδ_pos hk_shift (hdiag_bd.trans hmk_exp) (hdiag_bd.trans hmk_le1))
        have hu := (P_cont_union_le hT_pos (EP j k) (EQ j k)).trans (add_le_add hEP_bd hEQ_bd)
        linarith only [hu]
      have hb1 := P_cont_biUnion_le hT_pos (Finset.Icc ℓ (K_bfh θ T)) (fun j => ⋃ k ∈ Kℓ, (EP j k ∪ EQ j k))
      have hb2 : ∑ j ∈ Finset.Icc ℓ (K_bfh θ T), P_cont T (⋃ k ∈ Kℓ, (EP j k ∪ EQ j k)) ≤
          ∑ j ∈ Finset.Icc ℓ (K_bfh θ T), ∑ k ∈ Kℓ, P_cont T (EP j k ∪ EQ j k) :=
        Finset.sum_le_sum fun j _ => P_cont_biUnion_le hT_pos Kℓ (fun k => EP j k ∪ EQ j k)
      have hsum_jk : P_cont T (bfhBadIncEv V T δ θ ℓ) ≤
          ((Finset.Icc ℓ (K_bfh θ T)).card : ℝ) * (Kℓ.card : ℝ) *
            (2 * C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
                (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
              Real.exp (-4000 * L_2 T))) :=
        ((P_cont_mono hT_pos (bfh_lemma61_cov hT200 hℓ2)).trans (hb1.trans hb2)).trans
          ((Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hjk j hj k hk).trans_eq
            (by simp only [Finset.sum_const, nsmul_eq_mul]; ring))
      have hcardJ : ((Finset.Icc ℓ (K_bfh θ T)).card : ℝ) = (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 := by
        rw [Nat.card_Icc, Nat.cast_sub (by omega : ℓ ≤ K_bfh θ T + 1), Nat.cast_add, Nat.cast_one]; ring
      refine hsum_jk.trans ?_; rw [hcardJ]
      have hcard_mul := mul_le_mul_of_nonneg_left hcardK
        (show (0 : ℝ) ≤ (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 by have hle : (ℓ : ℝ) ≤ (K_bfh θ T : ℝ) := Nat.cast_le.mpr hℓK; linarith only [hle])
      exact (mul_le_mul_of_nonneg_right hcard_mul (by positivity)).trans_eq (by ring)
    exact bfh_lemma61_sum_combine hCp_pos hM61_pos hLδ_pos _ hℓ_bd hmain_sum htail_sum
  refine ⟨fun {V} hV0 hV60 => ⟨hpt hV0 hV60, ?_⟩, ?_⟩
  · refine (Finset.sum_le_sum fun ℓ hℓ => P_cont_mono hT_pos ?_).trans (hpt hV0 hV60)
    rintro t ⟨htG, j, hj, hlt⟩
    obtain ⟨hℓ2, _⟩ := Finset.mem_Icc.mp hℓ
    obtain ⟨hℓj, hjK⟩ := Finset.mem_Icc.mp hj
    exact G_ell_inter_lt_L_ell'_subset_Ac hT200 hℓ2 hℓj hjK ⟨htG, hlt⟩
  · exact bfh_integrate_exp_mul_of_pointwise_3000 hc hC61_pos.le hT200 hδ_lo hδ_hi hδ_ub
      (measurable_P_cont_bfhBadInc T δ θ)
      (fun V _ => Finset.sum_nonneg fun _ _ => by unfold P_cont; positivity)
      (fun V hV => hpt (by linarith only [hV.1, hLδ_pos]) hV.2)

/-- **BFH Lemma 6.1 (Discrete RH, `bfh_lemma61_disc`):**
Under `RiemannHypothesis`, pointwise (all `0 ≤ V ≤ 60 L_2 T`, ZERO `κ₀` dependence) bound on
`∑_{ℓ=2}^K P_disc (G_{ℓ-1} ∩ A_ℓᶜ)`, explicit `L_ℓ'`-tail corollary, and integrated bound over
`V ∈ [(1/8) L_δ, 60 L_2 T]`. -/
theorem bfh_lemma61_disc (c : ℝ) (hc : 0 < c) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∃ C_61 T₀ : ℝ, 0 < C_61 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
          (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
            (∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
              (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (G_ell V T δ θ (ℓ - 1) ∩ (A_ell V T δ θ ℓ)ᶜ) ≤
                C_61 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))) ∧
              (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
                  P_disc T (G_ell V T δ θ (ℓ - 1) ∩ {t | ∃ j ∈ Finset.Icc ℓ (K_bfh θ T), S_ell_j ℓ j T δ t < L_ell' V ℓ T}) ≤
                C_61 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)))) ∧
            (∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
                Real.exp V * (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (G_ell V T δ θ (ℓ - 1) ∩ (A_ell V T δ θ ℓ)ᶜ)) ≤
              6 * C_61 * δ ^ (-(1 / 4 : ℝ)))) := by
  obtain ⟨θ_p, C_p, C_z, hθp_pos, hθp_le, hCp_pos, hCz_pos, hprop51⟩ := bfh_prop51_disc_RH c 80 hc (by norm_num)
  obtain ⟨θ_61, M_61, hθ61_pos, hθ61_le, hM61_pos, hmk⟩ := bfh_lemma61_length_and_markov c C_z hc hCz_pos
  set θ₀ : ℝ := min θ_p θ_61
  refine ⟨θ₀, lt_min hθp_pos hθ61_pos, (min_le_left _ _).trans hθp_le, fun θ hθ hθ_le => ?_⟩
  obtain ⟨T_p, hTp_200, h51⟩ := hprop51 θ hθ (hθ_le.trans (min_le_left _ _))
  set C_61 : ℝ := 2 * C_p * (M_61 + 1)
  set T₀ : ℝ := max T_p (Real.exp (Real.exp (1 / θ)))
  have hC61_pos : 0 < C_61 := by dsimp only [C_61]; positivity
  refine ⟨C_61, T₀, hC61_pos, hTp_200.trans (le_max_left _ _), fun hRH {T δ} hT hδ_lo hδ_hi hδ_ub => ?_⟩
  obtain ⟨hT_p, hT200, hθ_gt, hLδ_pos⟩ := bfh_lemma61_setup hc hθ hTp_200 hT hδ_lo hδ_hi
  have hθ1 : θ ≤ 1 / 10 := (hθ_le.trans (min_le_left _ _)).trans hθp_le
  obtain ⟨hper, hmain_sum, htail_sum⟩ := hmk hθ (hθ_le.trans (min_le_right _ _)) hθ_gt hT200
  have hpt : ∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
      ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (bfhBadIncEv V T δ θ ℓ) ≤
        C_61 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)) := fun {V} hV0 hV60 => by
    have hℓ_bd : ∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
        P_disc T (bfhBadIncEv V T δ θ ℓ) ≤
          2 * C_p * ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6) *
            ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
                (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
              Real.exp (-4000 * L_2 T)) := fun ℓ hℓ => by
      obtain ⟨hℓ2, hℓK⟩ := Finset.mem_Icc.mp hℓ
      obtain ⟨hc1, hlen1, hlen2, hmk_exp, hmk_le1⟩ := hper ℓ hℓ
      have hc_pos : 0 < c_bfh ℓ T := by linarith only [hc1]
      set q := ⌊1000 * c_bfh ℓ T⌋₊
      set Kℓ : Finset ℤ := Finset.Icc (⌊V - 2 * c_bfh ℓ T⌋) (⌈V + 2 * c_bfh ℓ T⌉ + 1)
      obtain ⟨hcardK, hbins⟩ := bfh_lemma61_bin_props hc hT200 hδ_lo hδ_hi hV0 hV60 hℓ2 hc1
      let EP : ℕ → ℤ → Set ℝ := fun j k => G_ell V T δ θ (ℓ - 1) ∩
        {t | S_ell_j (ℓ - 1) j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)} ∩
        {t | c_bfh ℓ T < ‖P_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}
      let EQ : ℕ → ℤ → Set ℝ := fun j k => G_ell V T δ θ (ℓ - 1) ∩
        {t | S_ell_j (ℓ - 1) j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)} ∩
        {t | c_bfh ℓ T < ‖Q_sq_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}
      have hB1 : 1 ≤ ⌊T_j ℓ T⌋₊ := Nat.le_floor (le_trans (by push_cast; linarith [Real.add_one_le_exp (6 : ℝ)]) (T_j_ge_exp6 hT200 (by omega)).1)
      have hjk : ∀ j ∈ Finset.Icc ℓ (K_bfh θ T), ∀ k ∈ Kℓ,
          P_disc T (EP j k ∪ EQ j k) ≤
            2 * C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
                (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
              Real.exp (-4000 * L_2 T)) := fun j hj k hk => by
        obtain ⟨hℓj, hjK⟩ := Finset.mem_Icc.mp hj
        obtain ⟨hk_abs, hk_shift⟩ := hbins k hk
        set P₁ := primeIoc (T_j (ℓ - 1) T) (T_j ℓ T)
        set P₂ := primeIoc (min (T_j (ℓ - 1) T) (Real.sqrt (T_j j T))) (min (T_j ℓ T) (Real.sqrt (T_j j T)))
        have hP₁_pr : ∀ p ∈ P₁, Nat.Prime p := fun p hp => primeIoc_prime _ _ p hp
        have hP₂_pr : ∀ p ∈ P₂, Nat.Prime p := fun p hp => primeIoc_prime _ _ p hp
        have hP₁_B : ∀ p ∈ P₁, p ≤ ⌊T_j ℓ T⌋₊ := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
        have hP₁_gt : ∀ p ∈ P₁, ⌊T_j (ℓ - 1) T⌋₊ < p := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        obtain ⟨hP₂_range, hvar2⟩ := bfh_increment_sq_variance_upper hc hθ hθ1 hθ_gt hT200 hδ_lo hδ_ub hℓ2 hℓj hjK
        have hvar1 := bfh_increment_variance_upper hc hθ hθ1 hθ_gt hT200 hδ_lo hδ_ub hℓ2 hℓj hjK
        -- Prime increment part `EP j k`
        have hEP_bd : P_disc T (EP j k) ≤
            C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
                (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
              Real.exp (-4000 * L_2 T)) := by
          obtain ⟨hX1, heval1, hdiag1, hsupp1, hhom1⟩ := qPrimeHom_props hP₁_pr hB1 hP₁_B (c_prime (T_j j T) δ)
          have hmk1 := markov_P_disc_pow (T := T) hc_pos (q := q) (E := EP j k)
            (F := fun t => P_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) (fun _ ht => ht.2)
          have h51k := h51 hRH (X_Q := ⌊T_j ℓ T⌋₊ ^ q) (q₀ := q) (E := EP j k) hT_p hδ_lo hδ_hi hδ_ub (by omega) (by omega) hjK hX1 hlen1 hk_abs
            (qPrimeHom P₁ q (c_prime (T_j j T) δ)) P₁ hsupp1 hhom1 hP₁_gt
            (fun _ ht => ht.1.2)
            (fun _ ht => (bfh_lemma61_G_prev_props hT200 hV0 hV60 hℓ2 hℓj hjK ht.1.1).1)
            (fun _ ht => (bfh_lemma61_G_prev_props hT200 hV0 hV60 hℓ2 hℓj hjK ht.1.1).2)
          have hdiag_bd : (1 / (c_bfh ℓ T) ^ (2 * q)) * (∑ n ∈ Finset.Icc 1 (⌊T_j ℓ T⌋₊ ^ q), ‖qPrimeHom P₁ q (c_prime (T_j j T) δ) n‖ ^ 2) ≤
              (Nat.factorial q : ℝ) * ((100 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 400) * (1 + (z_bfh ℓ T) ^ 2)) ^ q / (c_bfh ℓ T) ^ (2 * q) := by
            rw [one_div, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right (hdiag1.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hvar1 q) (Nat.cast_nonneg _))) (by positivity)
          have hstep : P_disc T (EP j k) ≤ (1 / (c_bfh ℓ T) ^ (2 * q)) *
              (C_p * (∑ n ∈ Finset.Icc 1 (⌊T_j ℓ T⌋₊ ^ q), ‖qPrimeHom P₁ q (c_prime (T_j j T) δ) n‖ ^ 2) *
                ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2)) + Real.exp (-4000 * L_2 T))) :=
            hmk1.trans (mul_le_mul_of_nonneg_left ((le_of_eq (congrArg (E_disc T) (funext fun t => by
              by_cases ht : t ∈ EP j k
              · simp only [ht, ↓reduceIte]; rw [heval1 t]; rfl
              · simp only [ht, ↓reduceIte]))).trans h51k) (by positivity))
          exact hstep.trans (bfh_lemma61_markov_rhs hCp_pos hLδ_pos hk_shift (hdiag_bd.trans hmk_exp) (hdiag_bd.trans hmk_le1))
        -- Prime-square increment part `EQ j k`
        have hEQ_bd : P_disc T (EQ j k) ≤
            C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
                (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
              Real.exp (-4000 * L_2 T)) := by
          obtain ⟨hX2, heval2, hdiag2, hsupp2, hhom2⟩ := qSqHom_props hP₂_pr hB1 (fun p hp => (hP₂_range p hp).2) (c_primeSq (T_j j T) δ)
          have hmk2 := markov_P_disc_pow (T := T) hc_pos (q := q) (E := EQ j k)
            (F := fun t => Q_sq_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) (fun _ ht => ht.2)
          have h51k := h51 hRH (X_Q := ⌊T_j ℓ T⌋₊ ^ (2 * q)) (q₀ := 2 * q) (E := EQ j k) hT_p hδ_lo hδ_hi hδ_ub (by omega) (by omega) hjK hX2 hlen2 hk_abs
            (qSqHom P₂ q (c_primeSq (T_j j T) δ)) P₂ hsupp2 hhom2 (fun p hp => (hP₂_range p hp).1)
            (fun _ ht => ht.1.2)
            (fun _ ht => (bfh_lemma61_G_prev_props hT200 hV0 hV60 hℓ2 hℓj hjK ht.1.1).1)
            (fun _ ht => (bfh_lemma61_G_prev_props hT200 hV0 hV60 hℓ2 hℓj hjK ht.1.1).2)
          have hdiag_bd : (1 / (c_bfh ℓ T) ^ (2 * q)) * (∑ n ∈ Finset.Icc 1 (⌊T_j ℓ T⌋₊ ^ (2 * q)), ‖qSqHom P₂ q (c_primeSq (T_j j T) δ) n‖ ^ 2) ≤
              (Nat.factorial q : ℝ) * ((100 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 400) * (1 + (z_bfh ℓ T) ^ 2)) ^ q / (c_bfh ℓ T) ^ (2 * q) := by
            rw [one_div, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right (hdiag2.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hvar2 q) (Nat.cast_nonneg _))) (by positivity)
          have hstep : P_disc T (EQ j k) ≤ (1 / (c_bfh ℓ T) ^ (2 * q)) *
              (C_p * (∑ n ∈ Finset.Icc 1 (⌊T_j ℓ T⌋₊ ^ (2 * q)), ‖qSqHom P₂ q (c_primeSq (T_j j T) δ) n‖ ^ 2) *
                ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2)) + Real.exp (-4000 * L_2 T))) :=
            hmk2.trans (mul_le_mul_of_nonneg_left ((le_of_eq (congrArg (E_disc T) (funext fun t => by
              by_cases ht : t ∈ EQ j k
              · simp only [ht, ↓reduceIte]; rw [heval2 t]; rfl
              · simp only [ht, ↓reduceIte]))).trans h51k) (by positivity))
          exact hstep.trans (bfh_lemma61_markov_rhs hCp_pos hLδ_pos hk_shift (hdiag_bd.trans hmk_exp) (hdiag_bd.trans hmk_le1))
        have hu := (P_disc_union_le T (EP j k) (EQ j k)).trans (add_le_add hEP_bd hEQ_bd)
        linarith only [hu]
      have hb1 := P_disc_biUnion_le T (Finset.Icc ℓ (K_bfh θ T)) (fun j => ⋃ k ∈ Kℓ, (EP j k ∪ EQ j k))
      have hb2 : ∑ j ∈ Finset.Icc ℓ (K_bfh θ T), P_disc T (⋃ k ∈ Kℓ, (EP j k ∪ EQ j k)) ≤
          ∑ j ∈ Finset.Icc ℓ (K_bfh θ T), ∑ k ∈ Kℓ, P_disc T (EP j k ∪ EQ j k) :=
        Finset.sum_le_sum fun j _ => P_disc_biUnion_le T Kℓ (fun k => EP j k ∪ EQ j k)
      have hsum_jk : P_disc T (bfhBadIncEv V T δ θ ℓ) ≤
          ((Finset.Icc ℓ (K_bfh θ T)).card : ℝ) * (Kℓ.card : ℝ) *
            (2 * C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ +
                (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) +
              Real.exp (-4000 * L_2 T))) :=
        ((P_disc_mono T (bfh_lemma61_cov hT200 hℓ2)).trans (hb1.trans hb2)).trans
          ((Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hjk j hj k hk).trans_eq
            (by simp only [Finset.sum_const, nsmul_eq_mul]; ring))
      have hcardJ : ((Finset.Icc ℓ (K_bfh θ T)).card : ℝ) = (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 := by
        rw [Nat.card_Icc, Nat.cast_sub (by omega : ℓ ≤ K_bfh θ T + 1), Nat.cast_add, Nat.cast_one]; ring
      refine hsum_jk.trans ?_; rw [hcardJ]
      have hcard_mul := mul_le_mul_of_nonneg_left hcardK
        (show (0 : ℝ) ≤ (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 by have hle : (ℓ : ℝ) ≤ (K_bfh θ T : ℝ) := Nat.cast_le.mpr hℓK; linarith only [hle])
      exact (mul_le_mul_of_nonneg_right hcard_mul (by positivity)).trans_eq (by ring)
    exact bfh_lemma61_sum_combine hCp_pos hM61_pos hLδ_pos _ hℓ_bd hmain_sum htail_sum
  refine ⟨fun {V} hV0 hV60 => ⟨hpt hV0 hV60, ?_⟩, ?_⟩
  · refine (Finset.sum_le_sum fun ℓ hℓ => P_disc_mono T ?_).trans (hpt hV0 hV60)
    rintro t ⟨htG, j, hj, hlt⟩
    obtain ⟨hℓ2, _⟩ := Finset.mem_Icc.mp hℓ
    obtain ⟨hℓj, hjK⟩ := Finset.mem_Icc.mp hj
    exact G_ell_inter_lt_L_ell'_subset_Ac hT200 hℓ2 hℓj hjK ⟨htG, hlt⟩
  · exact bfh_integrate_exp_mul_of_pointwise_3000 hc hC61_pos.le hT200 hδ_lo hδ_hi hδ_ub
      (measurable_P_disc_bfhBadInc T δ θ)
      (fun V _ => Finset.sum_nonneg fun _ _ => by unfold P_disc; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun V hV => hpt (by linarith only [hV.1, hLδ_pos]) hV.2)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_lemma61_cont` yields explicit `θ₀ ∈ (0, 1/10]` for `c = 1`. -/
example : ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 := by
  obtain ⟨θ₀, h1, h2, _⟩ := bfh_lemma61_cont 1 one_pos
  exact ⟨θ₀, h1, h2⟩

end MicroWindow.LargeLambda
