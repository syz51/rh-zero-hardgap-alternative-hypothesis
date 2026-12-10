/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHProp51
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# companion Pillar B — Gaussian `V`-Integration, Measurability & BFH Lemma 6.5 (`BFHLemma65`)

100% pure-Mathlib (`Bucket B = 0`) foundation for integrating Range-2 tail bounds over
`V ∈ [(1/8) L_δ, 60 L_2 T]` plus **BFH Lemma 6.5** (final-scale good event `G_K`):
1. `bfh_gaussian_interval_integral_le`: integrates `e^V ((L_δ)^{-1/2} e^{-V²/L_δ} + e^{-4000 L_2})`
   over `[(1/8) L_δ, 60 L_2 T]` to `≤ 4 δ^{-1/4}` via `integral_gaussian`.
2. `continuous_S_ell_j`, `measurable_P_cont_of_prod`, `measurable_P_disc_of_prod`,
   `measurableSet_G_ell`, `measurableSet_A_ell`, `measurableSet_G_ell_prod`: shared continuity &
   measurability primitives for Lemmas 6.5, 6.2, and 6.1.
3. `bfh_lemma65_cont` & `bfh_lemma65_disc`: BOTH pointwise (Cor. 2, all `0 ≤ V ≤ 60 L_2 T`) and
   integrated (Thm. 1, `≤ C_θ δ^{-1/4}`) bounds on `P_*(G_K)` and `P_*({V < W_δ} ∩ G_K)` for both
   `P_cont` and `P_disc` (under RH), with `θ₀, T₀` 100% independent of `κ₀`.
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

/-! ## 1. Reusable Gaussian `V`-Integration & Measurability Primitives -/

/-- Shared `V`-integration lemma for BFH Lemmas 6.5, 6.2, and 6.1:
`∫_{V ∈ [(1/8) L_δ, 60 L_2 T]} e^V ((L_δ)^{-1/2} e^{-V²/L_δ} + e^{-4000 L_2 T}) ≤ 4 δ^{-1/4}`. -/
lemma bfh_gaussian_interval_integral_le {c T δ : ℝ} (hc : 0 < c)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (hδ_ub : δ ≤ 1 / 2) :
    ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
      Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) +
        Real.exp (-4000 * L_2 T)) ≤
      4 * δ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨_, _, hL2_pos, hL3_ge200, hL2_huge, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hLδ_lo, _, hδ_pos⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hLδ_ge : (1 / 2 : ℝ) * L_2 T ≤ L_delta δ := by
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le]
  have hLδ_pos : 0 < L_delta δ := by linarith only [hLδ_ge, hL2_pos]
  have hexp_Lδ4 : Real.exp (L_delta δ / 4) = δ ^ (-(1 / 4 : ℝ)) := by
    unfold L_delta
    rw [show Real.log (1 / δ) / 4 = Real.log (1 / δ) * (1 / 4 : ℝ) by ring,
      ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 1 / δ),
      one_div, Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le]
  have hf1_eq : ∀ V : ℝ, Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) =
      (δ ^ (-(1 / 4 : ℝ)) * (L_delta δ) ^ (-(1 / 2 : ℝ))) *
        Real.exp (-(1 / L_delta δ) * (V - L_delta δ / 2) ^ 2) := fun V => by
    rw [← hexp_Lδ4]
    calc Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ))
        = (L_delta δ) ^ (-(1 / 2 : ℝ)) * (Real.exp V * Real.exp (-V ^ 2 / L_delta δ)) := by ring
      _ = (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (V + -V ^ 2 / L_delta δ) := by rw [Real.exp_add]
      _ = (L_delta δ) ^ (-(1 / 2 : ℝ)) * (Real.exp (L_delta δ / 4) *
            Real.exp (-(1 / L_delta δ) * (V - L_delta δ / 2) ^ 2)) := by
          rw [← Real.exp_add]; congr 2; field_simp [hLδ_pos.ne']; ring
      _ = _ := by ring
  have hgauss_int : Integrable (fun V : ℝ => Real.exp (-(1 / L_delta δ) * (V - L_delta δ / 2) ^ 2)) volume := by
    simpa only [neg_mul] using (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / L_delta δ)).comp_sub_right (L_delta δ / 2)
  have hterm1 : ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
        Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) ≤
      2 * δ ^ (-(1 / 4 : ℝ)) := by
    simp_rw [hf1_eq]
    rw [MeasureTheory.integral_const_mul]
    have hle_full : ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
          Real.exp (-(1 / L_delta δ) * (V - L_delta δ / 2) ^ 2) ≤
        ∫ V : ℝ, Real.exp (-(1 / L_delta δ) * (V - L_delta δ / 2) ^ 2) :=
      MeasureTheory.setIntegral_le_integral hgauss_int (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
    have hfull_eq : ∫ V : ℝ, Real.exp (-(1 / L_delta δ) * (V - L_delta δ / 2) ^ 2) =
        Real.sqrt Real.pi * (L_delta δ) ^ (1 / 2 : ℝ) := by
      rw [MeasureTheory.integral_sub_right_eq_self (fun x => Real.exp (-(1 / L_delta δ) * x ^ 2)) (L_delta δ / 2)]
      rw [integral_gaussian (1 / L_delta δ), one_div, div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (L_delta δ)]
    have hmul := mul_le_mul_of_nonneg_left (hle_full.trans_eq hfull_eq)
      (mul_nonneg (Real.rpow_nonneg hδ_pos.le (-(1 / 4 : ℝ))) (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ))))
    have hcancel : δ ^ (-(1 / 4 : ℝ)) * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
        (Real.sqrt Real.pi * (L_delta δ) ^ (1 / 2 : ℝ)) = Real.sqrt Real.pi * δ ^ (-(1 / 4 : ℝ)) := by
      calc _ = Real.sqrt Real.pi * δ ^ (-(1 / 4 : ℝ)) * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * (L_delta δ) ^ (1 / 2 : ℝ)) := by ring
        _ = Real.sqrt Real.pi * δ ^ (-(1 / 4 : ℝ)) * (L_delta δ) ^ (-(1 / 2 : ℝ) + 1 / 2) := by rw [← Real.rpow_add hLδ_pos]
        _ = Real.sqrt Real.pi * δ ^ (-(1 / 4 : ℝ)) := by norm_num
    rw [hcancel] at hmul
    have hsqpi : Real.sqrt Real.pi ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    exact hmul.trans (mul_le_mul_of_nonneg_right hsqpi (Real.rpow_nonneg hδ_pos.le _))
  have hterm2 : ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
        Real.exp V * Real.exp (-4000 * L_2 T) ≤ 2 * δ ^ (-(1 / 4 : ℝ)) := by
    have hdom : ∀ V ∈ Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
        Real.exp V * Real.exp (-4000 * L_2 T) ≤ Real.exp (-3940 * L_2 T) := fun V hV => by
      calc Real.exp V * Real.exp (-4000 * L_2 T)
          ≤ Real.exp (60 * L_2 T) * Real.exp (-4000 * L_2 T) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hV.2) (Real.exp_pos _).le
        _ = Real.exp (-3940 * L_2 T) := by rw [← Real.exp_add]; ring_nf
    have hint1 : IntegrableOn (fun V : ℝ => Real.exp V * Real.exp (-4000 * L_2 T))
        (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume :=
      (Real.continuous_exp.mul continuous_const).integrableOn_Icc
    have hint2 : IntegrableOn (fun _ : ℝ => Real.exp (-3940 * L_2 T))
        (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume := continuous_const.integrableOn_Icc
    have hle := MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Icc hdom
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc] at hle
    have hlen_le : (ENNReal.ofReal (60 * L_2 T - (1 / 8 : ℝ) * L_delta δ)).toReal ≤ 60 * L_2 T := by
      by_cases h : 0 ≤ 60 * L_2 T - (1 / 8 : ℝ) * L_delta δ
      · rw [ENNReal.toReal_ofReal h]; linarith only [hLδ_pos]
      · rw [ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.toReal_zero]; positivity
    have h60_le : 60 * L_2 T * Real.exp (-3940 * L_2 T) ≤ 1 := by
      have h1 : 60 * L_2 T ≤ Real.exp (60 * L_2 T) := by linarith [Real.add_one_le_exp (60 * L_2 T)]
      calc 60 * L_2 T * Real.exp (-3940 * L_2 T)
          ≤ Real.exp (60 * L_2 T) * Real.exp (-3940 * L_2 T) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-3880 * L_2 T) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hL2_pos])
        _ = 1 := Real.exp_zero
    have hδ_ge1 : (1 : ℝ) ≤ δ ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
      exact Real.rpow_le_one hδ_pos.le (by linarith only [hδ_ub]) (by norm_num)
    calc _ ≤ 60 * L_2 T * Real.exp (-3940 * L_2 T) := hle.trans (mul_le_mul_of_nonneg_right hlen_le (Real.exp_pos _).le)
      _ ≤ 1 := h60_le
      _ ≤ 2 * δ ^ (-(1 / 4 : ℝ)) := by linarith only [hδ_ge1]
  have hint_a : IntegrableOn (fun V : ℝ => Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)))
      (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume :=
    (Real.continuous_exp.mul (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_id.pow 2).neg.div_const _)))).integrableOn_Icc
  have hint_b : IntegrableOn (fun V : ℝ => Real.exp V * Real.exp (-4000 * L_2 T))
      (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume :=
    (Real.continuous_exp.mul continuous_const).integrableOn_Icc
  have hadd : ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
        Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) =
      (∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
        Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ))) +
      (∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), Real.exp V * Real.exp (-4000 * L_2 T)) := by
    simp_rw [mul_add]; exact MeasureTheory.integral_add hint_a hint_b
  linarith only [hadd, hterm1, hterm2]

/-- Continuity of `t ↦ S_ell_j m j T δ t`. -/
lemma continuous_S_ell_j (m j : ℕ) (T δ : ℝ) : Continuous (S_ell_j m j T δ) := by
  have hgen : ∀ (s : Finset ℕ) (f : ℕ → ℂ) (k : ℕ), (∀ p ∈ s, 1 ≤ p) →
      Continuous (fun t : ℝ => ∑ p ∈ s, f p * ((p ^ k : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := fun s f k hs => by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons p u _ ih =>
      simp_rw [Finset.sum_cons]
      have hp0 : ((p ^ k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero k (by have := hs p (Finset.mem_cons_self p u); omega)
      have hexp : Continuous (fun t : ℝ => -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
      exact (continuous_const.mul (Continuous.const_cpow hexp (Or.inl hp0))).add
        (ih fun q hq => hs q (Finset.mem_cons_of_mem hq))
  unfold S_ell_j S_ell_x S_sub P_sub Q_sq_sub
  have h1 : Continuous (fun t : ℝ => ∑ p ∈ primeIoc 0 (T_j m T),
      c_prime (T_j j T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
    simpa only [pow_one] using hgen (primeIoc 0 (T_j m T)) (c_prime (T_j j T) δ) 1 fun p hp => (primeIoc_prime _ _ p hp).one_le
  have h2 : Continuous (fun t : ℝ => ∑ p ∈ primeIoc (min 0 (Real.sqrt (T_j j T))) (min (T_j m T) (Real.sqrt (T_j j T))),
      c_primeSq (T_j j T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) :=
    hgen _ (c_primeSq (T_j j T) δ) 2 fun p hp => (primeIoc_prime _ _ p hp).one_le
  exact Complex.continuous_re.comp (h1.add h2)

/-- Measurability of `G_ell V T δ θ ℓ`. -/
lemma measurableSet_G_ell (V T δ θ : ℝ) (ℓ : ℕ) : MeasurableSet (G_ell V T δ θ ℓ) := by
  have heq : G_ell V T δ θ ℓ =
      ⋂ m ∈ Finset.Icc 1 ℓ, ⋂ j ∈ Finset.Icc m (K_bfh θ T),
        {t | S_ell_j m j T δ t ∈ Set.Icc (L_ell V m T) (U_ell V m T)} := by
    ext t; simp only [G_ell, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc, Set.mem_Icc]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun m _ =>
    Finset.measurableSet_biInter _ fun j _ =>
      measurableSet_Icc.preimage (continuous_S_ell_j m j T δ).measurable

/-- Measurability of `A_ell V T δ θ ℓ`. -/
lemma measurableSet_A_ell (V T δ θ : ℝ) (ℓ : ℕ) : MeasurableSet (A_ell V T δ θ ℓ) := by
  have heq : A_ell V T δ θ ℓ =
      ⋂ j ∈ Finset.Icc ℓ (K_bfh θ T),
        {t | |S_ell_j ℓ j T δ t - S_ell_j (ℓ - 1) j T δ t| ≤ 2 * c_bfh ℓ T} := by
    ext t; simp [A_ell]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ =>
    measurableSet_Iic.preimage (((continuous_S_ell_j ℓ j T δ).sub (continuous_S_ell_j (ℓ - 1) j T δ)).abs).measurable

/-- Product-set measurability of `{(V, t) | t ∈ G_ell V T δ θ ℓ}`. -/
lemma measurableSet_G_ell_prod (T δ θ : ℝ) (ℓ : ℕ) :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ G_ell p.1 T δ θ ℓ} := by
  have heq : {p : ℝ × ℝ | p.2 ∈ G_ell p.1 T δ θ ℓ} =
      ⋂ m ∈ Finset.Icc 1 ℓ, ⋂ j ∈ Finset.Icc m (K_bfh θ T),
        {p : ℝ × ℝ | S_ell_j m j T δ p.2 - p.1 ∈ Set.Icc (-c_bfh m T) (c_bfh m T)} := by
    ext ⟨V, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, G_ell, Set.mem_Icc, L_ell, U_ell]
    constructor <;> intro h m hm j hj <;> have hmj := h m hm j hj <;> exact ⟨by linarith, by linarith⟩
  rw [heq]
  exact Finset.measurableSet_biInter _ fun m _ =>
    Finset.measurableSet_biInter _ fun j _ =>
      measurableSet_Icc.preimage (((continuous_S_ell_j m j T δ).comp continuous_snd).sub continuous_fst).measurable

/-- Product-set measurability implies `V ↦ P_cont T {t | (V, t) ∈ S}` is measurable. -/
lemma measurable_P_cont_of_prod (T : ℝ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    Measurable (fun V : ℝ => P_cont T {t : ℝ | (V, t) ∈ S}) := by
  have hS' : MeasurableSet ((Set.univ ×ˢ Set.Icc T (2 * T)) ∩ S) :=
    (MeasurableSet.univ.prod measurableSet_Icc).inter hS
  have heq : (fun V : ℝ => P_cont T {t : ℝ | (V, t) ∈ S}) =
      fun V : ℝ => (1 / T) * (∫⁻ t : ℝ, Set.indicator ((Set.univ ×ˢ Set.Icc T (2 * T)) ∩ S)
        (fun _ => (1 : ENNReal)) (V, t) ∂volume).toReal := by
    ext V; unfold P_cont; congr 2
    have hset : {t ∈ Set.Icc T (2 * T) | t ∈ {t : ℝ | (V, t) ∈ S}} = Set.Icc T (2 * T) ∩ (Prod.mk V ⁻¹' S) := rfl
    have hind : (fun t : ℝ => Set.indicator ((Set.univ ×ˢ Set.Icc T (2 * T)) ∩ S) (fun _ => (1 : ENNReal)) (V, t)) =
        Set.indicator (Set.Icc T (2 * T) ∩ (Prod.mk V ⁻¹' S)) (fun _ => (1 : ENNReal)) := by
      ext t; simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage]
    have hm : MeasurableSet (Set.Icc T (2 * T) ∩ (Prod.mk V ⁻¹' S)) :=
      measurableSet_Icc.inter (hS.preimage (measurable_const.prodMk measurable_id))
    rw [hset, hind, MeasureTheory.lintegral_indicator hm, MeasureTheory.setLIntegral_one]
  rw [heq]
  refine measurable_const.mul (ENNReal.measurable_toReal.comp ?_)
  exact (measurable_const.indicator hS').lintegral_prod_right'

lemma P_cont_biUnion_le {ι : Type*} {T : ℝ} (hT : 0 < T) (s : Finset ι) (F : ι → Set ℝ) :
    P_cont T (⋃ i ∈ s, F i) ≤ ∑ i ∈ s, P_cont T (F i) := by
  unfold P_cont; rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : {t ∈ Set.Icc T (2 * T) | t ∈ ⋃ i ∈ s, F i} ⊆ ⋃ i ∈ s, {t ∈ Set.Icc T (2 * T) | t ∈ F i} := by
    rintro t ⟨ht1, ht2⟩; obtain ⟨i, hi, hti⟩ := Set.mem_iUnion₂.mp ht2; exact Set.mem_biUnion hi ⟨ht1, hti⟩
  have hfin : ∀ i ∈ s, volume {t ∈ Set.Icc T (2 * T) | t ∈ F i} ≠ ⊤ := fun _ _ =>
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun _ h => h.1)
  have hvol := (measure_mono (μ := volume) hsub).trans (measure_biUnion_finset_le _ _)
  have hto := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun i hi => (hfin i hi).lt_top).ne hvol
  rwa [ENNReal.toReal_sum hfin] at hto

lemma P_disc_biUnion_le {ι : Type*} (T : ℝ) (s : Finset ι) (F : ι → Set ℝ) :
    P_disc T (⋃ i ∈ s, F i) ≤ ∑ i ∈ s, P_disc T (F i) := by
  unfold P_disc; rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ρ _ => ?_
  by_cases hρ : ρ.im ∈ ⋃ i ∈ s, F i
  · simp only [hρ, ↓reduceIte]
    obtain ⟨i₀, hi₀, hti₀⟩ := Set.mem_iUnion₂.mp hρ
    calc (Zeta23.zeroMult ρ : ℝ) = (if ρ.im ∈ F i₀ then (Zeta23.zeroMult ρ : ℝ) else 0) := by simp [hti₀]
      _ ≤ ∑ i ∈ s, (if ρ.im ∈ F i then (Zeta23.zeroMult ρ : ℝ) else 0) :=
          Finset.single_le_sum (f := fun i => if ρ.im ∈ F i then (Zeta23.zeroMult ρ : ℝ) else 0)
            (fun _ _ => by split_ifs <;> positivity) hi₀
  · simp only [hρ, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Product-set measurability implies `V ↦ P_disc T {t | (V, t) ∈ S}` is measurable. -/
lemma measurable_P_disc_of_prod (T : ℝ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    Measurable (fun V : ℝ => P_disc T {t : ℝ | (V, t) ∈ S}) := by
  have heq : (fun V : ℝ => P_disc T {t : ℝ | (V, t) ∈ S}) =
      fun V : ℝ => (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        if (V, ρ.im) ∈ S then (Zeta23.zeroMult ρ : ℝ) else 0) / (Zeta23.Ncount T (2 * T) : ℝ) := by
    ext V; unfold P_disc; congr 1
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ρ _ => by simp
  rw [heq]
  refine (Finset.measurable_sum _ fun ρ _ => ?_).div_const _
  exact measurable_const.ite (hS.preimage (measurable_id.prodMk measurable_const)) measurable_const

/-- Shared integration helper: pointwise `P_*(E V) ≤ C * (...)` + measurability yields integrated `≤ 4 * C * δ^{-1/4}`. -/
lemma bfh_integrate_exp_mul_of_pointwise {c T δ C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (hδ_ub : δ ≤ 1 / 2)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ V ∈ Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), 0 ≤ f V)
    (hf_le : ∀ V ∈ Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
      f V ≤ C * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) :
    ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), Real.exp V * f V ≤
      4 * C * δ ^ (-(1 / 4 : ℝ)) := by
  let g : ℝ → ℝ := fun V => C * (Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)))
  have hg_int : IntegrableOn g (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume :=
    (continuous_const.mul (Real.continuous_exp.mul ((continuous_const.mul
      (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const _))).add continuous_const))).integrableOn_Icc
  have hf_int : IntegrableOn (fun V => Real.exp V * f V) (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume := by
    refine hg_int.mono' (Real.continuous_exp.measurable.mul hf_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with V hV
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos V).le (hf_nn V hV))]
    calc Real.exp V * f V ≤ Real.exp V * (C * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) :=
          mul_le_mul_of_nonneg_left (hf_le V hV) (Real.exp_pos V).le
      _ = g V := by dsimp only [g]; ring
  have hmono : ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), Real.exp V * f V ≤
      ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), g V :=
    MeasureTheory.setIntegral_mono_on hf_int hg_int measurableSet_Icc fun V hV => by
      have := mul_le_mul_of_nonneg_left (hf_le V hV) (Real.exp_pos V).le
      dsimp only [g]; linarith only [this]
  have hpull : ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), g V =
      C * ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
        Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) :=
    MeasureTheory.integral_const_mul C _
  calc _ ≤ C * (4 * δ ^ (-(1 / 4 : ℝ))) :=
        hmono.trans (hpull.le.trans (mul_le_mul_of_nonneg_left (bfh_gaussian_interval_integral_le hc hT200 hδ_lo hδ_hi hδ_ub) hC))
    _ = 4 * C * δ ^ (-(1 / 4 : ℝ)) := by ring

/-! ## 2. BFH Lemma 6.5 Helpers & Main Theorems (`cont` & `disc`) -/

private lemma bfh_lemma65_K_bounds {θ T : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    1 ≤ K_bfh θ T ∧
    c_bfh (K_bfh θ T) T ≤ (2 / θ) ^ (1 / 90 : ℝ) ∧
    z_bfh (K_bfh θ T) T ≤ Real.log (2 / θ) := by
  have hK1 : 1 ≤ K_bfh θ T := by unfold K_bfh; omega
  have hbK := beta_j_K_bounds hθ hθ_gt hT200
  have hb_lo : θ / 2 ≤ beta_j (K_bfh θ T) T := by linarith only [hbK.1, hθ]
  have hcK : c_bfh (K_bfh θ T) T ≤ (2 / θ) ^ (1 / 90 : ℝ) := by
    unfold c_bfh
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hb_lo (by norm_num : -(1 / 90 : ℝ) ≤ 0)
    have h2 : (θ / 2) ^ (-(1 / 90 : ℝ)) = (2 / θ) ^ (1 / 90 : ℝ) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    linarith only [h1, h2]
  have hzK : z_bfh (K_bfh θ T) T ≤ Real.log (2 / θ) := by
    unfold z_bfh
    have h1 : 1 / beta_j (K_bfh θ T) T ≤ 2 / θ := by
      rw [div_le_div_iff₀ (beta_j_pos hT200) hθ]; linarith only [hb_lo]
    exact Real.log_le_log (by have := beta_j_pos (j := K_bfh θ T) hT200; positivity) h1
  have _ := hθ1
  exact ⟨hK1, hcK, hzK⟩

private lemma bfh_lemma65_Gk_props {V T δ θ : ℝ} (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hV0 : 0 ≤ V) (hV60 : V ≤ 60 * L_2 T) (hK1 : 1 ≤ K_bfh θ T) {k : ℤ} {t : ℝ}
    (htG : t ∈ G_ell V T δ θ (K_bfh θ T)) (htk : S_ell_j (K_bfh θ T) (K_bfh θ T) T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)) :
    S_ell_j (K_bfh θ T) (K_bfh θ T) T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ) ∧
    |S_ell_j 1 (K_bfh θ T) T δ t| ≤ (80 + 10) * L_2 T ∧
    (∀ i : Fin (K_bfh θ T), i.1 ≠ 0 →
      |S_ell_j (i.1 + 1) (K_bfh θ T) T δ t - S_ell_j i.1 (K_bfh θ T) T δ t| ≤ 10 * c_bfh (i.1 + 1) T) := by
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  refine ⟨htk, ?_, ?_⟩
  · have h1 := htG 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩) (K_bfh θ T) (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
    have hc1 : c_bfh 1 T ≤ L_2 T := by
      rw [c_bfh_one_eq hT200]
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    unfold L_ell U_ell at h1
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hV0, hV60, hc1]
  · intro i hi0
    have ha := htG (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩)
      (K_bfh θ T) (Finset.mem_Icc.mpr ⟨by have := i.2; omega, le_rfl⟩)
    have hb := htG i.1 (Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩)
      (K_bfh θ T) (Finset.mem_Icc.mpr ⟨by have := i.2; omega, le_rfl⟩)
    have hc2 : c_bfh i.1 T ≤ 2 * c_bfh (i.1 + 1) T := by
      have := c_bfh_prev_le_two_mul (ℓ := i.1 + 1) (by omega) hT200; simpa using this
    have hc_pos := (c_bfh_pos_and_anti (i := i.1 + 1) le_rfl hT200).1
    unfold L_ell U_ell at ha hb
    rw [abs_le]; constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc2, hc_pos]

private lemma bfh_lemma65_bin_sum {c θ T δ V C_z : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ_gt : beta0 T ≤ θ) (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13)
    (hV0 : 0 ≤ V) (hV60 : V ≤ 60 * L_2 T) (hCz : 0 < C_z)
    (hzK : z_bfh (K_bfh θ T) T ≤ Real.log (2 / θ))
    (hR_le : (2 / θ) ^ (1 / 90 : ℝ) + 4 ≤ L_2 T) :
    let R_θ := (2 / θ) ^ (1 / 90 : ℝ)
    let K_bins := Finset.Icc (⌊V - R_θ⌋) (⌈V + R_θ⌉ + 1)
    let C_θ := (2 * R_θ + 6) * Real.exp (400 * (R_θ + 3) + C_z * (1 + (Real.log (2 / θ)) ^ 2))
    (∀ k ∈ K_bins, |(k : ℝ)| ≤ (80 + 15) * L_2 T) ∧
    (∑ k ∈ K_bins, ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (K_bfh θ T) T) ^ 2)) +
        Real.exp (-4000 * L_2 T)) ≤
      C_θ * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) := by
  intro R_θ K_bins C_θ
  obtain ⟨_, _, hL2_pos, hL3_ge200, _, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hLδ_lo, _, _⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hLδ_ge : (1 / 2 : ℝ) * L_2 T ≤ L_delta δ := by
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le]
  have hLδ_pos : 0 < L_delta δ := by linarith only [hLδ_ge, hL2_pos]
  have hR_nn : 0 ≤ R_θ := by dsimp only [R_θ]; positivity
  have hk_diff : ∀ k ∈ K_bins, |(k : ℝ) - V| ≤ R_θ + 3 ∧ |(k : ℝ)| ≤ (80 + 15) * L_2 T := fun k hk => by
    have hmem := Finset.mem_Icc.mp hk
    have hlo : V - R_θ - 1 ≤ (k : ℝ) := by
      have h1 : (⌊V - R_θ⌋ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmem.1
      linarith only [h1, Int.sub_one_lt_floor (V - R_θ)]
    have hhi : (k : ℝ) ≤ V + R_θ + 2 := by
      have h1 : (k : ℝ) ≤ (⌈V + R_θ⌉ : ℝ) + 1 := by exact_mod_cast hmem.2
      linarith only [h1, Int.ceil_lt_add_one (V + R_θ)]
    have hd : |(k : ℝ) - V| ≤ R_θ + 3 := abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
    have ha : |(k : ℝ)| ≤ (80 + 15) * L_2 T := by
      have htri := abs_add_le ((k : ℝ) - V) V; rw [sub_add_cancel, abs_of_nonneg hV0] at htri
      linarith only [htri, hd, hV60, hR_le, hL2_pos]
    exact ⟨hd, ha⟩
  refine ⟨fun k hk => (hk_diff k hk).2, ?_⟩
  have hcard : (K_bins.card : ℝ) ≤ 2 * R_θ + 6 := by
    dsimp only [K_bins]
    have hle : ⌊V - R_θ⌋ ≤ ⌈V + R_θ⌉ + 1 :=
      (Int.floor_mono (by linarith only [hR_nn])).trans ((Int.floor_le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
    rw [Int.card_Icc]
    have hnn : 0 ≤ ⌈V + R_θ⌉ + 1 + 1 - ⌊V - R_θ⌋ := by linarith only [hle]
    have heq : ((⌈V + R_θ⌉ + 1 + 1 - ⌊V - R_θ⌋).toNat : ℝ) = (⌈V + R_θ⌉ : ℝ) + 2 - (⌊V - R_θ⌋ : ℝ) := by
      have h1 : ((⌈V + R_θ⌉ + 1 + 1 - ⌊V - R_θ⌋).toNat : ℤ) = ⌈V + R_θ⌉ + 1 + 1 - ⌊V - R_θ⌋ := Int.toNat_of_nonneg hnn
      have h2 : (((⌈V + R_θ⌉ + 1 + 1 - ⌊V - R_θ⌋).toNat : ℤ) : ℝ) = ((⌈V + R_θ⌉ + 1 + 1 - ⌊V - R_θ⌋ : ℤ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith only [h2]
    rw [heq]; linarith only [Int.ceil_lt_add_one (V + R_θ), Int.sub_one_lt_floor (V - R_θ)]
  have hz_sq : (z_bfh (K_bfh θ T) T) ^ 2 ≤ (Real.log (2 / θ)) ^ 2 := by
    have hz_nn : 0 ≤ z_bfh (K_bfh θ T) T := by
      unfold z_bfh
      have h1 := (beta_j_K_bounds hθ hθ_gt hT200).2
      exact Real.log_nonneg ((one_le_div (beta_j_pos hT200)).mpr (h1.trans (by linarith only [hθ1])))
    exact pow_le_pow_left₀ hz_nn hzK 2
  set E_fac : ℝ := Real.exp (400 * (R_θ + 3) + C_z * (1 + (Real.log (2 / θ)) ^ 2))
  have hEfac_ge1 : 1 ≤ E_fac := Real.one_le_exp (by positivity)
  have hterm : ∀ k ∈ K_bins,
      (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (K_bfh θ T) T) ^ 2)) +
        Real.exp (-4000 * L_2 T) ≤
      E_fac * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) := fun k hk => by
    obtain ⟨hd, ha⟩ := hk_diff k hk
    have hdiff_le : (V ^ 2 - (k : ℝ) ^ 2) / L_delta δ ≤ 400 * (R_θ + 3) := by
      have hsum_abs : |V + (k : ℝ)| ≤ 200 * L_2 T :=
        (abs_add_le V (k : ℝ)).trans (by rw [abs_of_nonneg hV0]; linarith only [hV60, ha, hL2_pos])
      have hsq : V ^ 2 - (k : ℝ) ^ 2 ≤ 200 * L_2 T * (R_θ + 3) := by
        calc V ^ 2 - (k : ℝ) ^ 2 ≤ |V ^ 2 - (k : ℝ) ^ 2| := le_abs_self _
          _ = |V + (k : ℝ)| * |V - (k : ℝ)| := by rw [show V ^ 2 - (k : ℝ) ^ 2 = (V + (k : ℝ)) * (V - (k : ℝ)) by ring, abs_mul]
          _ ≤ 200 * L_2 T * (R_θ + 3) := mul_le_mul hsum_abs (by rw [abs_sub_comm]; exact hd) (abs_nonneg _) (by positivity)
      rw [div_le_iff₀ hLδ_pos]
      have h1 := mul_le_mul_of_nonneg_left hLδ_ge (by positivity : 0 ≤ 400 * (R_θ + 3))
      linarith only [hsq, h1, show 400 * (R_θ + 3) * (1 / 2 * L_2 T) = 200 * L_2 T * (R_θ + 3) by ring]
    have hexp1 : Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (K_bfh θ T) T) ^ 2)) ≤
        E_fac * Real.exp (-V ^ 2 / L_delta δ) := by
      dsimp only [E_fac]; rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsub : V ^ 2 / L_delta δ - (k : ℝ) ^ 2 / L_delta δ = (V ^ 2 - (k : ℝ) ^ 2) / L_delta δ := (sub_div _ _ _).symm
      have hneg1 : -((k : ℝ) ^ 2) / L_delta δ = -((k : ℝ) ^ 2 / L_delta δ) := neg_div _ _
      have hneg2 : -V ^ 2 / L_delta δ = -(V ^ 2 / L_delta δ) := neg_div _ _
      nlinarith only [hdiff_le, hz_sq, hCz, hsub, hneg1, hneg2]
    have h1 : (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (K_bfh θ T) T) ^ 2)) ≤
        E_fac * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) := by
      calc _ ≤ (L_delta δ) ^ (-(1 / 2 : ℝ)) * (E_fac * Real.exp (-V ^ 2 / L_delta δ)) :=
            mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg hLδ_pos.le _)
        _ = _ := by ring
    have h2 : Real.exp (-4000 * L_2 T) ≤ E_fac * Real.exp (-4000 * L_2 T) := le_mul_of_one_le_left (Real.exp_pos _).le hEfac_ge1
    linarith only [h1, h2]
  calc _ ≤ ∑ _k ∈ K_bins, (E_fac * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) :=
        Finset.sum_le_sum hterm
    _ = (K_bins.card : ℝ) * (E_fac * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * R_θ + 6) * (E_fac * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = C_θ * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) := by
        dsimp only [C_θ, E_fac]; ring

private lemma bfh_lemma65_setup {c θ T δ T_p : ℝ} (hc : 0 < c) (hθ : 0 < θ) (_hθ1 : θ ≤ 1 / 10)
    (hTp_200 : Real.exp (Real.exp (Real.exp 200)) ≤ T_p)
    (hT : max T_p (Real.exp (Real.exp (max (1 / θ) ((2 / θ) ^ (1 / 90 : ℝ) + 4)))) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) :
    T_p ≤ T ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T ∧ beta0 T ≤ θ ∧
      (2 / θ) ^ (1 / 90 : ℝ) + 4 ≤ L_2 T ∧ 0 < L_delta δ ∧ (1 : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
  have hT_p : T_p ≤ T := (le_max_left _ _).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hTp_200.trans hT_p
  have hTL : Real.exp (Real.exp (max (1 / θ) ((2 / θ) ^ (1 / 90 : ℝ) + 4))) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hT_pos, hLT_pos, hL2_pos, hL3_ge200, hL2_huge, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hL2_ge : max (1 / θ) ((2 / θ) ^ (1 / 90 : ℝ) + 4) ≤ L_2 T := by
    have h1 : Real.exp (max (1 / θ) ((2 / θ) ^ (1 / 90 : ℝ) + 4)) ≤ Real.log T := by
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
  exact ⟨hT_p, hT200, hθ_gt, (le_max_right _ _).trans hL2_ge, hLδ_pos, hT14⟩

/-- **BFH Lemma 6.5 (Continuous, `bfh_lemma65_cont`):**
Pointwise (all `0 ≤ V ≤ 60 L_2 T`) and integrated (`V ∈ [(1/8) L_δ, 60 L_2 T]`) bounds on
`P_cont T (G_K)` (and hence `{V < W_δ} ∩ G_K`), with `θ₀` and `T₀` 100% independent of `κ₀`. -/
theorem bfh_lemma65_cont (c : ℝ) (hc : 0 < c) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∃ C_65 T₀ : ℝ, 0 < C_65 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
          ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
            (∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
              P_cont T (G_ell V T δ θ (K_bfh θ T)) ≤
                C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) ∧
              P_cont T ({t | V < W_delta δ t} ∩ G_ell V T δ θ (K_bfh θ T)) ≤
                C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) ∧
            (∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
                Real.exp V * P_cont T (G_ell V T δ θ (K_bfh θ T)) ≤ 4 * C_65 * δ ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨θ₀, C_p, C_z, hθ₀_pos, hθ₀_le, hCp_pos, hCz_pos, hprop51⟩ := bfh_prop51_cont c 80 hc (by norm_num)
  refine ⟨θ₀, hθ₀_pos, hθ₀_le, fun θ hθ hθ_le => ?_⟩
  obtain ⟨T_p, hTp_200, h51⟩ := hprop51 θ hθ hθ_le
  set R_θ : ℝ := (2 / θ) ^ (1 / 90 : ℝ)
  set C_θ : ℝ := (2 * R_θ + 6) * Real.exp (400 * (R_θ + 3) + C_z * (1 + (Real.log (2 / θ)) ^ 2))
  set C_65 : ℝ := C_p * C_θ
  set T₀ : ℝ := max T_p (Real.exp (Real.exp (max (1 / θ) (R_θ + 4))))
  have hC65_pos : 0 < C_65 := by dsimp only [C_65, C_θ, R_θ]; positivity
  refine ⟨C_65, T₀, hC65_pos, hTp_200.trans (le_max_left _ _), fun {T δ} hT hδ_lo hδ_hi hδ_ub => ?_⟩
  have hθ1 : θ ≤ 1 / 10 := hθ_le.trans hθ₀_le
  obtain ⟨hT_p, hT200, hθ_gt, hR_le, hLδ_pos, hT14⟩ := bfh_lemma65_setup hc hθ hθ1 hTp_200 hT hδ_lo hδ_hi
  have hT_pos : 0 < T := (large_lambda_tower_L3 hT200).1
  obtain ⟨hK1, hcK, hzK⟩ := bfh_lemma65_K_bounds hθ hθ1 hθ_gt hT200
  have hpt : ∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
      P_cont T (G_ell V T δ θ (K_bfh θ T)) ≤
        C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) := fun {V} hV0 hV60 => by
    set K_bins : Finset ℤ := Finset.Icc (⌊V - R_θ⌋) (⌈V + R_θ⌉ + 1)
    let E_bin : ℤ → Set ℝ := fun k => G_ell V T δ θ (K_bfh θ T) ∩ {t | S_ell_j (K_bfh θ T) (K_bfh θ T) T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)}
    have hEbin_meas : ∀ k : ℤ, MeasurableSet (E_bin k) := fun k =>
      (measurableSet_G_ell V T δ θ (K_bfh θ T)).inter (measurableSet_Icc.preimage (continuous_S_ell_j _ _ T δ).measurable)
    have hsub : G_ell V T δ θ (K_bfh θ T) ⊆ ⋃ k ∈ K_bins, E_bin k := fun t htG => by
      have hmem := htG (K_bfh θ T) (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩) (K_bfh θ T) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      unfold L_ell U_ell at hmem
      set y := S_ell_j (K_bfh θ T) (K_bfh θ T) T δ t
      have hfl : ⌊V - R_θ⌋ ≤ ⌈y⌉ := (Int.floor_mono (by linarith only [hmem.1, hcK])).trans (Int.floor_le_ceil _)
      have hce : ⌈y⌉ ≤ ⌈V + R_θ⌉ := Int.ceil_mono (by linarith only [hmem.2, hcK])
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hfl, by omega⟩) ⟨htG, by linarith [Int.ceil_lt_add_one y], Int.le_ceil y⟩
    have hunion : P_cont T (G_ell V T δ θ (K_bfh θ T)) ≤ ∑ k ∈ K_bins, P_cont T (E_bin k) :=
      (P_cont_mono hT_pos hsub).trans (P_cont_biUnion_le hT_pos K_bins E_bin)
    obtain ⟨hk_abs, hsum_bins⟩ := bfh_lemma65_bin_sum hc hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hV0 hV60 hCz_pos hzK hR_le
    have hq1 : ∑ n ∈ Finset.Icc 1 1, ‖qOne n‖ ^ 2 = 1 := by simp [qOne]
    have hbin_le : ∀ k ∈ K_bins, P_cont T (E_bin k) ≤
        C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (K_bfh θ T) T) ^ 2)) +
          Real.exp (-4000 * L_2 T)) := fun k hk => by
      have h51k := h51 (X_Q := 1) (E := E_bin k) hT_p hδ_lo hδ_hi hδ_ub hK1 le_rfl le_rfl le_rfl (by simpa using hT14) (hk_abs k hk)
        qOne ∅ qOne_supp (fun _ h => absurd h (Finset.notMem_empty _)) (hEbin_meas k)
        (fun t ht => ht.2) (fun t ht => (bfh_lemma65_Gk_props hT200 hV0 hV60 hK1 ht.1 ht.2).2.1)
        (fun t ht => (bfh_lemma65_Gk_props hT200 hV0 hV60 hK1 ht.1 ht.2).2.2)
      simp_rw [qOne_eval_norm_sq] at h51k; rw [hq1, mul_one] at h51k
      rw [← E_cont_ind_eq_P_cont hT_pos (hEbin_meas k)]
      refine (le_of_eq (congrArg (E_cont T) (funext fun t => ?_))).trans h51k
      by_cases ht : t ∈ E_bin k <;> simp only [ht, ↓reduceIte]
    calc _ ≤ ∑ k ∈ K_bins, C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (K_bfh θ T) T) ^ 2)) +
            Real.exp (-4000 * L_2 T)) := hunion.trans (Finset.sum_le_sum hbin_le)
      _ = C_p * ∑ k ∈ K_bins, ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (K_bfh θ T) T) ^ 2)) +
            Real.exp (-4000 * L_2 T)) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_p * (C_θ * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) :=
            mul_le_mul_of_nonneg_left hsum_bins hCp_pos.le
      _ = C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) := by
            dsimp only [C_65]; ring
  refine ⟨fun {V} hV0 hV60 => ⟨hpt hV0 hV60,
    (P_cont_mono hT_pos (E₁ := {t | V < W_delta δ t} ∩ G_ell V T δ θ (K_bfh θ T)) fun _ h => h.2).trans (hpt hV0 hV60)⟩, ?_⟩
  have hmeas_G : Measurable (fun V : ℝ => P_cont T (G_ell V T δ θ (K_bfh θ T))) := by
    have h1 := measurable_P_cont_of_prod T (measurableSet_G_ell_prod T δ θ (K_bfh θ T))
    have heq : (fun V : ℝ => P_cont T {t : ℝ | (V, t) ∈ {p : ℝ × ℝ | p.2 ∈ G_ell p.1 T δ θ (K_bfh θ T)}}) =
        (fun V : ℝ => P_cont T (G_ell V T δ θ (K_bfh θ T))) := funext fun V => congrArg (P_cont T) rfl
    rwa [heq] at h1
  exact bfh_integrate_exp_mul_of_pointwise hc hC65_pos.le hT200 hδ_lo hδ_hi hδ_ub hmeas_G
    (fun V _ => by unfold P_cont; positivity) (fun V hV => hpt (by linarith only [hV.1, hLδ_pos]) hV.2)

/-- **BFH Lemma 6.5 (Discrete RH, `bfh_lemma65_disc`):**
Under `RiemannHypothesis`, pointwise (all `0 ≤ V ≤ 60 L_2 T`) and integrated
(`V ∈ [(1/8) L_δ, 60 L_2 T]`) bounds on `P_disc T (G_K)` (and hence `{V < W_δ} ∩ G_K`), with
`θ₀` and `T₀` 100% independent of `κ₀`. -/
theorem bfh_lemma65_disc (c : ℝ) (hc : 0 < c) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∃ C_65 T₀ : ℝ, 0 < C_65 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
          (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
            (∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
              P_disc T (G_ell V T δ θ (K_bfh θ T)) ≤
                C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) ∧
              P_disc T ({t | V < W_delta δ t} ∩ G_ell V T δ θ (K_bfh θ T)) ≤
                C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) ∧
            (∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
                Real.exp V * P_disc T (G_ell V T δ θ (K_bfh θ T)) ≤ 4 * C_65 * δ ^ (-(1 / 4 : ℝ)))) := by
  obtain ⟨θ₀, C_p, C_z, hθ₀_pos, hθ₀_le, hCp_pos, hCz_pos, hprop51⟩ := bfh_prop51_disc_RH c 80 hc (by norm_num)
  refine ⟨θ₀, hθ₀_pos, hθ₀_le, fun θ hθ hθ_le => ?_⟩
  obtain ⟨T_p, hTp_200, h51⟩ := hprop51 θ hθ hθ_le
  set R_θ : ℝ := (2 / θ) ^ (1 / 90 : ℝ)
  set C_θ : ℝ := (2 * R_θ + 6) * Real.exp (400 * (R_θ + 3) + C_z * (1 + (Real.log (2 / θ)) ^ 2))
  set C_65 : ℝ := C_p * C_θ
  set T₀ : ℝ := max T_p (Real.exp (Real.exp (max (1 / θ) (R_θ + 4))))
  have hC65_pos : 0 < C_65 := by dsimp only [C_65, C_θ, R_θ]; positivity
  refine ⟨C_65, T₀, hC65_pos, hTp_200.trans (le_max_left _ _), fun hRH {T δ} hT hδ_lo hδ_hi hδ_ub => ?_⟩
  have hθ1 : θ ≤ 1 / 10 := hθ_le.trans hθ₀_le
  obtain ⟨hT_p, hT200, hθ_gt, hR_le, hLδ_pos, hT14⟩ := bfh_lemma65_setup hc hθ hθ1 hTp_200 hT hδ_lo hδ_hi
  obtain ⟨hK1, hcK, hzK⟩ := bfh_lemma65_K_bounds hθ hθ1 hθ_gt hT200
  have hpt : ∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
      P_disc T (G_ell V T δ θ (K_bfh θ T)) ≤
        C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) := fun {V} hV0 hV60 => by
    set K_bins : Finset ℤ := Finset.Icc (⌊V - R_θ⌋) (⌈V + R_θ⌉ + 1)
    let E_bin : ℤ → Set ℝ := fun k => G_ell V T δ θ (K_bfh θ T) ∩ {t | S_ell_j (K_bfh θ T) (K_bfh θ T) T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)}
    have hsub : G_ell V T δ θ (K_bfh θ T) ⊆ ⋃ k ∈ K_bins, E_bin k := fun t htG => by
      have hmem := htG (K_bfh θ T) (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩) (K_bfh θ T) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      unfold L_ell U_ell at hmem
      set y := S_ell_j (K_bfh θ T) (K_bfh θ T) T δ t
      have hfl : ⌊V - R_θ⌋ ≤ ⌈y⌉ := (Int.floor_mono (by linarith only [hmem.1, hcK])).trans (Int.floor_le_ceil _)
      have hce : ⌈y⌉ ≤ ⌈V + R_θ⌉ := Int.ceil_mono (by linarith only [hmem.2, hcK])
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hfl, by omega⟩) ⟨htG, by linarith [Int.ceil_lt_add_one y], Int.le_ceil y⟩
    have hunion : P_disc T (G_ell V T δ θ (K_bfh θ T)) ≤ ∑ k ∈ K_bins, P_disc T (E_bin k) :=
      (P_disc_mono T hsub).trans (P_disc_biUnion_le T K_bins E_bin)
    obtain ⟨hk_abs, hsum_bins⟩ := bfh_lemma65_bin_sum hc hθ hθ1 hθ_gt hT200 hδ_lo hδ_hi hV0 hV60 hCz_pos hzK hR_le
    have hq1 : ∑ n ∈ Finset.Icc 1 1, ‖qOne n‖ ^ 2 = 1 := by simp [qOne]
    have hbin_le : ∀ k ∈ K_bins, P_disc T (E_bin k) ≤
        C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (K_bfh θ T) T) ^ 2)) +
          Real.exp (-4000 * L_2 T)) := fun k hk => by
      have h51k := h51 hRH (X_Q := 1) (E := E_bin k) hT_p hδ_lo hδ_hi hδ_ub hK1 le_rfl le_rfl le_rfl (by simpa using hT14) (hk_abs k hk)
        qOne ∅ qOne_supp qOne_homog (fun _ h => absurd h (Finset.notMem_empty _))
        (fun t ht => ht.2) (fun t ht => (bfh_lemma65_Gk_props hT200 hV0 hV60 hK1 ht.1 ht.2).2.1)
        (fun t ht => (bfh_lemma65_Gk_props hT200 hV0 hV60 hK1 ht.1 ht.2).2.2)
      simp_rw [qOne_eval_norm_sq] at h51k; rw [hq1, mul_one] at h51k
      rw [← E_disc_ind_eq_P_disc T (E_bin k)]
      refine (le_of_eq (congrArg (E_disc T) (funext fun t => ?_))).trans h51k
      by_cases ht : t ∈ E_bin k <;> simp only [ht, ↓reduceIte]
    calc _ ≤ ∑ k ∈ K_bins, C_p * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (K_bfh θ T) T) ^ 2)) +
            Real.exp (-4000 * L_2 T)) := hunion.trans (Finset.sum_le_sum hbin_le)
      _ = C_p * ∑ k ∈ K_bins, ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-((k : ℝ) ^ 2) / L_delta δ + C_z * (1 + (z_bfh (K_bfh θ T) T) ^ 2)) +
            Real.exp (-4000 * L_2 T)) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_p * (C_θ * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) :=
            mul_le_mul_of_nonneg_left hsum_bins hCp_pos.le
      _ = C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) := by
            dsimp only [C_65]; ring
  refine ⟨fun {V} hV0 hV60 => ⟨hpt hV0 hV60,
    (P_disc_mono T (E₁ := {t | V < W_delta δ t} ∩ G_ell V T δ θ (K_bfh θ T)) fun _ h => h.2).trans (hpt hV0 hV60)⟩, ?_⟩
  have hmeas_G : Measurable (fun V : ℝ => P_disc T (G_ell V T δ θ (K_bfh θ T))) := by
    have h1 := measurable_P_disc_of_prod T (measurableSet_G_ell_prod T δ θ (K_bfh θ T))
    have heq : (fun V : ℝ => P_disc T {t : ℝ | (V, t) ∈ {p : ℝ × ℝ | p.2 ∈ G_ell p.1 T δ θ (K_bfh θ T)}}) =
        (fun V : ℝ => P_disc T (G_ell V T δ θ (K_bfh θ T))) := funext fun V => congrArg (P_disc T) rfl
    rwa [heq] at h1
  exact bfh_integrate_exp_mul_of_pointwise hc hC65_pos.le hT200 hδ_lo hδ_hi hδ_ub hmeas_G
    (fun V _ => by unfold P_disc; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun V hV => hpt (by linarith only [hV.1, hLδ_pos]) hV.2)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_lemma65_cont` produces explicit `θ₀ ∈ (0, 1/10]` for `c = 1`. -/
example : ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 := by
  obtain ⟨θ₀, h1, h2, _⟩ := bfh_lemma65_cont 1 one_pos
  exact ⟨θ₀, h1, h2⟩

end MicroWindow.LargeLambda
