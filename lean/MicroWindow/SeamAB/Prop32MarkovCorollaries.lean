/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.Prop32OnGellj
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Standalone Prop. 3.2 Exports & Markov Corollaries (`Prop32MarkovCorollaries`)

100% pure-Mathlib standalone exports and Markov probability corollaries of **Proposition 3.2**
on `G_ell_j V T δ ℓ j u` (`this-series`, Wave 2A-2):
1. `prop32_G_ell_j_cont` & `prop32_G_ell_j_disc`: standalone continuous and discrete RH Prop. 3.2.
2. `prop32_G_ell_j_prime_block_prob_of_bound`: homogeneous prime-sum Markov probability bound
   for BOTH `P_cont` and `P_disc`.
3. `prop32_G_ell_j_primeSq_block_prob_of_bound`: homogeneous prime-square Markov probability bound
   for BOTH `P_cont` and `P_disc`.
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

/-- Standalone continuous Proposition 3.2 (`S01` Prop. 2.2, unconditional). -/
theorem prop32_G_ell_j_cont {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q : ℕ → ℂ},
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (U_ell' V ℓ T)) →
        (ℓ = 1 → |u| ≤ (B + C0 + 2) * L_2 T) →
        1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ (a_ell (100 * (B + C0 + 10)) ℓ T) →
        (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
        (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactors ⊆ S_Q) →
        (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀) →
        E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
            ‖∑ n ∈ Finset.Icc 1 X_Q, q n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
          C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
            (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) := by
  obtain ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, hboth⟩ := prop32_G_ell_j_both hc hB hC0
  exact ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    (hboth h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17).1⟩

/-- Standalone discrete Proposition 3.2 (`S01` Prop. 2.2, under `RiemannHypothesis`). -/
theorem prop32_G_ell_j_disc {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      (RiemannHypothesis → ∀ {θ T δ V u : ℝ} {ℓ j X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q : ℕ → ℂ},
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (U_ell' V ℓ T)) →
        (ℓ = 1 → |u| ≤ (B + C0 + 2) * L_2 T) →
        1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ (a_ell (100 * (B + C0 + 10)) ℓ T) →
        (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
        (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactors ⊆ S_Q) →
        (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀) →
        E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
            ‖∑ n ∈ Finset.Icc 1 X_Q, q n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
          C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
            (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) := by
  obtain ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, hboth⟩ := prop32_G_ell_j_both hc hB hC0
  exact ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, fun hRH {_ _ _ _ _ _ _ _ _ _ _} h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 =>
    (hboth h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17).2 hRH⟩

/-- **Markov Corollary for Homogeneous Prime Blocks (`P_cont` & `P_disc`):**
For any prime set `P` on `T_j ℓ T < p ≤ X_P`, `q : ℕ` with `X_P^q ≤ T^{a_ℓ}`, and `lam_th > 0`,
bounds `P_*(G_ℓ^{(j)}(u) ∩ {lam_th < ‖∑_{p ∈ P} γ p * p^{-it}‖})` by
`C * (q! * (∑ ‖γ p‖²)^q / lam_th^{2q}) * σ⁻¹ * exp(-u² / (2 σ²))`. -/
lemma prop32_G_ell_j_prime_block_prob_of_bound {C T δ V u lam_th : ℝ} {ℓ j X_P q : ℕ}
    {P : Finset ℕ} {γ : ℕ → ℂ} (hT : 0 < T) (hlam : 0 < lam_th) (hC : 0 ≤ C)
    (hP : ∀ p ∈ P, Nat.Prime p) (hXP1 : 1 ≤ X_P) (hP_le : ∀ p ∈ P, p ≤ X_P)
    (hE_cont : ∀ q_c : ℕ → ℂ,
      (∀ n ∈ Finset.Icc 1 (X_P ^ q), q_c n ≠ 0 → n.primeFactors ⊆ P) →
      (∀ n ∈ Finset.Icc 1 (X_P ^ q), q_c n ≠ 0 → n.primeFactorsList.length = q) →
      E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 (X_P ^ q), q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C * (∑ n ∈ Finset.Icc 1 (X_P ^ q), ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))))
    (hE_disc : ∀ q_c : ℕ → ℂ,
      (∀ n ∈ Finset.Icc 1 (X_P ^ q), q_c n ≠ 0 → n.primeFactors ⊆ P) →
      (∀ n ∈ Finset.Icc 1 (X_P ^ q), q_c n ≠ 0 → n.primeFactorsList.length = q) →
      E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ n ∈ Finset.Icc 1 (X_P ^ q), q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C * (∑ n ∈ Finset.Icc 1 (X_P ^ q), ‖q_c n‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) :
    let E_ev : Set ℝ := G_ell_j V T δ ℓ j u ∩
      {t | lam_th < ‖∑ p ∈ P, γ p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)‖}
    P_cont T E_ev ≤ C * ((Nat.factorial q : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q / lam_th ^ (2 * q)) *
        (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ∧
    P_disc T E_ev ≤ C * ((Nat.factorial q : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q / lam_th ^ (2 * q)) *
        (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) := by
  intro E_ev
  obtain ⟨q_c, hdet, hsupp, hhom, hdiag⟩ := homog_prime_pow_dirichlet_repr hP hXP1 hP_le γ q
  let f : ℝ → ℝ := fun t => if t ∈ G_ell_j V T δ ℓ j u then
    ‖∑ n ∈ Finset.Icc 1 (X_P ^ q), q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0
  have hf_nn : ∀ t, 0 ≤ f t := fun t => by dsimp only [f]; split_ifs <;> positivity
  have hf_ge : ∀ t ∈ E_ev, lam_th ^ (2 * q) ≤ f t := fun t ht => by
    dsimp only [f]; rw [ite_eq_left ht.1, ← hdet t, norm_pow, ← pow_mul, mul_comm q 2]
    exact pow_le_pow_left₀ hlam.le ht.2.le (2 * q)
  have hQ_cont : Continuous (fun t : ℝ => ∑ p ∈ P, γ p * (p : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
    refine continuous_finset_sum_ab _ _ fun p hp => continuous_const.mul ?_
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hP p hp).ne_zero
    have heq : (fun t : ℝ => (p : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        fun t : ℝ => Complex.exp ((-(t : ℂ) * Complex.I) * Complex.log (p : ℂ)) := by
      ext t; rw [Complex.cpow_def_of_ne_zero hp_ne, mul_comm]
    rw [heq]; exact Complex.continuous_exp.comp (((Complex.continuous_ofReal.neg).mul continuous_const).mul continuous_const)
  have hmeas_E : MeasurableSet {t ∈ Set.Icc T (2 * T) | t ∈ E_ev} :=
    measurableSet_Icc.inter ((measurableSet_G_ell_j V T δ ℓ j u).inter
      ((isOpen_lt continuous_const hQ_cont.norm).measurableSet))
  have hf_int : IntegrableOn f (Set.Icc T (2 * T)) volume := by
    have hcont_g : Continuous (fun t : ℝ => ‖∑ n ∈ Finset.Icc 1 (X_P ^ q), q_c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) :=
      (continuous_dirichletPoly_sum (X_P ^ q) q_c).norm.pow 2
    refine (hcont_g.integrableOn_Icc).mono'
      ((hcont_g.measurable.ite (measurableSet_G_ell_j V T δ ℓ j u) measurable_const).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (hf_nn t)]; dsimp only [f]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hpos_a : 0 < lam_th ^ (2 * q) := pow_pos hlam (2 * q)
  have hfac_le : C * (∑ n ∈ Finset.Icc 1 (X_P ^ q), ‖q_c n‖ ^ 2) *
        (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) / lam_th ^ (2 * q) ≤
      C * ((Nat.factorial q : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q / lam_th ^ (2 * q)) *
        (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiag hC) (inv_nonneg.mpr (Real.sqrt_nonneg (sigma_sq_ell_j ℓ j T δ))))
      (Real.exp_pos (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))).le
    exact (div_le_div_of_nonneg_right h1 hpos_a.le).trans_eq (by ring)
  exact ⟨(markov_cont hT (fun t _ => hf_nn t) hf_int hmeas_E hpos_a (fun t _ ht => hf_ge t ht)).trans
      ((div_le_div_of_nonneg_right (hE_cont q_c hsupp hhom) hpos_a.le).trans hfac_le),
    (markov_disc T hf_nn hpos_a hf_ge).trans
      ((div_le_div_of_nonneg_right (hE_disc q_c hsupp hhom) hpos_a.le).trans hfac_le)⟩

/-- **Markov Corollary for Homogeneous Prime-Square Blocks (`P_cont` & `P_disc`):**
For any prime set `P` on `T_j ℓ T < p ≤ X_P`, `q : ℕ` with `X_P^{2q} ≤ T^{a_ℓ}`, and `lam_th > 0`,
bounds `P_*(G_ℓ^{(j)}(u) ∩ {lam_th < ‖∑_{p ∈ P} γ p * (p²)^{-it}‖})` by
`C * (q! * (∑ ‖γ p‖²)^q / lam_th^{2q}) * σ⁻¹ * exp(-u² / (2 σ²))`. -/
lemma prop32_G_ell_j_primeSq_block_prob_of_bound {C T δ V u lam_th : ℝ} {ℓ j X_P q : ℕ}
    {P : Finset ℕ} {γ : ℕ → ℂ} (hT : 0 < T) (hlam : 0 < lam_th) (hC : 0 ≤ C)
    (hP : ∀ p ∈ P, Nat.Prime p) (hXP1 : 1 ≤ X_P) (hP_le : ∀ p ∈ P, p ≤ X_P)
    (hE_cont : ∀ q_c : ℕ → ℂ,
      (∀ m ∈ Finset.Icc 1 (X_P ^ (2 * q)), q_c m ≠ 0 → m.primeFactors ⊆ P) →
      (∀ m ∈ Finset.Icc 1 (X_P ^ (2 * q)), q_c m ≠ 0 → m.primeFactorsList.length = 2 * q) →
      E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ m ∈ Finset.Icc 1 (X_P ^ (2 * q)), q_c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C * (∑ m ∈ Finset.Icc 1 (X_P ^ (2 * q)), ‖q_c m‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))))
    (hE_disc : ∀ q_c : ℕ → ℂ,
      (∀ m ∈ Finset.Icc 1 (X_P ^ (2 * q)), q_c m ≠ 0 → m.primeFactors ⊆ P) →
      (∀ m ∈ Finset.Icc 1 (X_P ^ (2 * q)), q_c m ≠ 0 → m.primeFactorsList.length = 2 * q) →
      E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
          ‖∑ m ∈ Finset.Icc 1 (X_P ^ (2 * q)), q_c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
        C * (∑ m ∈ Finset.Icc 1 (X_P ^ (2 * q)), ‖q_c m‖ ^ 2) *
          (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
          Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) :
    let E_ev : Set ℝ := G_ell_j V T δ ℓ j u ∩
      {t | lam_th < ‖∑ p ∈ P, γ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)‖}
    P_cont T E_ev ≤ C * ((Nat.factorial q : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q / lam_th ^ (2 * q)) *
        (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) ∧
    P_disc T E_ev ≤ C * ((Nat.factorial q : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q / lam_th ^ (2 * q)) *
        (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) := by
  intro E_ev
  obtain ⟨q_c, hdet, hsupp, hhom, hdiag⟩ := homog_primeSq_pow_dirichlet_repr hP hXP1 hP_le γ q
  let f : ℝ → ℝ := fun t => if t ∈ G_ell_j V T δ ℓ j u then
    ‖∑ m ∈ Finset.Icc 1 (X_P ^ (2 * q)), q_c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0
  have hf_nn : ∀ t, 0 ≤ f t := fun t => by dsimp only [f]; split_ifs <;> positivity
  have hf_ge : ∀ t ∈ E_ev, lam_th ^ (2 * q) ≤ f t := fun t ht => by
    dsimp only [f]; rw [ite_eq_left ht.1, ← hdet t, norm_pow, ← pow_mul, mul_comm q 2]
    exact pow_le_pow_left₀ hlam.le ht.2.le (2 * q)
  have hQ_cont : Continuous (fun t : ℝ => ∑ p ∈ P, γ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
    refine continuous_finset_sum_ab _ _ fun p hp => continuous_const.mul ?_
    have hp_ne : ((p ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 (hP p hp).ne_zero)
    have heq : (fun t : ℝ => ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) =
        fun t : ℝ => Complex.exp ((-(t : ℂ) * Complex.I) * Complex.log ((p ^ 2 : ℕ) : ℂ)) := by
      ext t; rw [Complex.cpow_def_of_ne_zero hp_ne, mul_comm]
    rw [heq]; exact Complex.continuous_exp.comp (((Complex.continuous_ofReal.neg).mul continuous_const).mul continuous_const)
  have hmeas_E : MeasurableSet {t ∈ Set.Icc T (2 * T) | t ∈ E_ev} :=
    measurableSet_Icc.inter ((measurableSet_G_ell_j V T δ ℓ j u).inter
      ((isOpen_lt continuous_const hQ_cont.norm).measurableSet))
  have hf_int : IntegrableOn f (Set.Icc T (2 * T)) volume := by
    have hcont_g : Continuous (fun t : ℝ => ‖∑ m ∈ Finset.Icc 1 (X_P ^ (2 * q)), q_c m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) :=
      (continuous_dirichletPoly_sum (X_P ^ (2 * q)) q_c).norm.pow 2
    refine (hcont_g.integrableOn_Icc).mono'
      ((hcont_g.measurable.ite (measurableSet_G_ell_j V T δ ℓ j u) measurable_const).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (hf_nn t)]; dsimp only [f]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hpos_a : 0 < lam_th ^ (2 * q) := pow_pos hlam (2 * q)
  have hfac_le : C * (∑ m ∈ Finset.Icc 1 (X_P ^ (2 * q)), ‖q_c m‖ ^ 2) *
        (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) / lam_th ^ (2 * q) ≤
      C * ((Nat.factorial q : ℝ) * (∑ p ∈ P, ‖γ p‖ ^ 2) ^ q / lam_th ^ (2 * q)) *
        (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ * Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))) := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiag hC) (inv_nonneg.mpr (Real.sqrt_nonneg (sigma_sq_ell_j ℓ j T δ))))
      (Real.exp_pos (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))).le
    exact (div_le_div_of_nonneg_right h1 hpos_a.le).trans_eq (by ring)
  exact ⟨(markov_cont hT (fun t _ => hf_nn t) hf_int hmeas_E hpos_a (fun t _ ht => hf_ge t ht)).trans
      ((div_le_div_of_nonneg_right (hE_cont q_c hsupp hhom) hpos_a.le).trans hfac_le),
    (markov_disc T hf_nn hpos_a hf_ge).trans
      ((div_le_div_of_nonneg_right (hE_disc q_c hsupp hhom) hpos_a.le).trans hfac_le)⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `prop32_G_ell_j_cont` at `c = 1, B = 60, C0 = 100`. -/
example :
    ∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ := by
  obtain ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀, _⟩ :=
    prop32_G_ell_j_cont (c := 1) (B := 60) (C0 := 100) one_pos (by norm_num) (by norm_num)
  exact ⟨C, θ₀, T₀, hC, hθ₀, hθ₁, hT₀⟩

end MicroWindow.SeamAB
