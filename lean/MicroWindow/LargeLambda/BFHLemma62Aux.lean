/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHLemma65
import Mathlib.Tactic

/-!
# companion Pillar B — BFH Lemma 6.2 Auxiliary Events, Measurability & Bin Estimates (`BFHLemma62Aux`)

100% pure-Mathlib (`Bucket B = 0`) auxiliary definitions and analytic lemmas for **BFH Lemma 6.2**:
1. `bfhUpperEv1`, `bfhUpperEv`: the exact Range-2 upper-barrier events from
   `bfh_range2_set_partition`.
2. Product measurability of `bfhUpperEv1` and `bfhUpperEv`, plus `bfh_integrate_exp_mul_of_pointwise_3000`.
3. `bfh_lemma62_exp_sum`: unified geometric + cubic-Taylor decay bound valid for ALL `κ₀ > 0`
   with ZERO `κ₀` restriction on `θ₀` or `T₀`.
4. `bfh_lemma62_level1_bins`, `bfh_lemma62_level_ge2_bins`, `bfh_lemma62_ge2_props`,
   `bfh_lemma62_card_and_tail`: bin-level exponent & cardinality estimates.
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

/-! ## 1. Upper-Barrier Events, Monotonicity & Measurability -/

/-- Level-1 upper-barrier event `{t | ∃ j ∈ Icc 1 K, U_1 < S_1^{(j)}(t)}`. -/
def bfhUpperEv1 (V T δ θ : ℝ) : Set ℝ :=
  {t | ∃ j ∈ Finset.Icc 1 (K_bfh θ T), U_ell V 1 T < S_ell_j 1 j T δ t}

/-- Level-`ℓ` (`2 ≤ ℓ ≤ K`) upper-barrier event `G_{ℓ-1} ∩ A_ℓ ∩ {∃ j ≥ ℓ, U_ℓ < S_ℓ^{(j)}}`. -/
def bfhUpperEv (V T δ θ : ℝ) (ℓ : ℕ) : Set ℝ :=
  G_ell V T δ θ (ℓ - 1) ∩ A_ell V T δ θ ℓ ∩
    {t | ∃ j ∈ Finset.Icc ℓ (K_bfh θ T), U_ell V ℓ T < S_ell_j ℓ j T δ t}

lemma K_bfh_mono_theta {θ₁ θ₂ T : ℝ} (hθ₁ : 0 < θ₁) (h12 : θ₁ ≤ θ₂)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) :
    K_bfh θ₁ T ≤ K_bfh θ₂ T := by
  have hb0 := (beta0_pos_and_le hT).1
  unfold K_bfh
  refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hθ₁ hb0) (div_le_div_of_nonneg_right h12 hb0.le))
    (Real.log_pos (by norm_num : (1 : ℝ) < 101 / 100)).le

lemma measurableSet_bfhUpperEv1_prod (T δ θ : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ bfhUpperEv1 p.1 T δ θ} := by
  have heq : {p : ℝ × ℝ | p.2 ∈ bfhUpperEv1 p.1 T δ θ} =
      ⋃ j ∈ Finset.Icc 1 (K_bfh θ T), {p : ℝ × ℝ | c_bfh 1 T < S_ell_j 1 j T δ p.2 - p.1} := by
    ext ⟨V, t⟩; simp only [Set.mem_ofPred_eq, bfhUpperEv1, U_ell, Set.mem_iUnion, exists_prop]
    exact exists_congr fun j => and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun j _ =>
    measurableSet_Ioi.preimage (((continuous_S_ell_j 1 j T δ).comp continuous_snd).sub continuous_fst).measurable

lemma measurableSet_bfhUpperEv_prod (T δ θ : ℝ) (ℓ : ℕ) :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ bfhUpperEv p.1 T δ θ ℓ} := by
  have hA_prod : MeasurableSet {p : ℝ × ℝ | p.2 ∈ A_ell p.1 T δ θ ℓ} := by
    have heq : {p : ℝ × ℝ | p.2 ∈ A_ell p.1 T δ θ ℓ} = Set.univ ×ˢ A_ell 0 T δ θ ℓ := by
      ext ⟨V, t⟩; simp [A_ell]
    rw [heq]; exact MeasurableSet.univ.prod (measurableSet_A_ell 0 T δ θ ℓ)
  have hU_prod : MeasurableSet {p : ℝ × ℝ | ∃ j ∈ Finset.Icc ℓ (K_bfh θ T), U_ell p.1 ℓ T < S_ell_j ℓ j T δ p.2} := by
    have heq : {p : ℝ × ℝ | ∃ j ∈ Finset.Icc ℓ (K_bfh θ T), U_ell p.1 ℓ T < S_ell_j ℓ j T δ p.2} =
        ⋃ j ∈ Finset.Icc ℓ (K_bfh θ T), {p : ℝ × ℝ | c_bfh ℓ T < S_ell_j ℓ j T δ p.2 - p.1} := by
      ext ⟨V, t⟩; simp only [Set.mem_ofPred_eq, U_ell, Set.mem_iUnion, exists_prop]
      exact exists_congr fun j => and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun j _ =>
      measurableSet_Ioi.preimage (((continuous_S_ell_j ℓ j T δ).comp continuous_snd).sub continuous_fst).measurable
  have heq : {p : ℝ × ℝ | p.2 ∈ bfhUpperEv p.1 T δ θ ℓ} =
      ({p : ℝ × ℝ | p.2 ∈ G_ell p.1 T δ θ (ℓ - 1)} ∩ {p : ℝ × ℝ | p.2 ∈ A_ell p.1 T δ θ ℓ}) ∩
      {p : ℝ × ℝ | ∃ j ∈ Finset.Icc ℓ (K_bfh θ T), U_ell p.1 ℓ T < S_ell_j ℓ j T δ p.2} := rfl
  rw [heq]
  exact ((measurableSet_G_ell_prod T δ θ (ℓ - 1)).inter hA_prod).inter hU_prod

/-- Unified `V`-integration for `exp(-3000 * L_2 T)` tail (extending `bfh_gaussian_interval_integral_le`). -/
lemma bfh_integrate_exp_mul_of_pointwise_3000 {c T δ C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (hδ_ub : δ ≤ 1 / 2)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ V ∈ Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), 0 ≤ f V)
    (hf_le : ∀ V ∈ Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
      f V ≤ C * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))) :
    ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), Real.exp V * f V ≤
      6 * C * δ ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨_, _, hL2_pos, hL3_ge200, _, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hLδ_lo, _, hδ_pos⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hLδ_pos : 0 < L_delta δ := by
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le, hL2_pos]
  let g1 : ℝ → ℝ := fun V => Real.exp V * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))
  let g2 : ℝ → ℝ := fun V => Real.exp V * Real.exp (-3000 * L_2 T)
  have hg1_int : IntegrableOn g1 (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume :=
    (Real.continuous_exp.mul ((continuous_const.mul (Real.continuous_exp.comp
      ((continuous_id.pow 2).neg.div_const _))).add continuous_const)).integrableOn_Icc
  have hg2_int : IntegrableOn g2 (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume :=
    (Real.continuous_exp.mul continuous_const).integrableOn_Icc
  have hg_int : IntegrableOn (fun V => C * (g1 V + g2 V)) (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume :=
    (hg1_int.add hg2_int).const_mul C
  have hpt_le : ∀ V ∈ Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), Real.exp V * f V ≤ C * (g1 V + g2 V) := fun V hV => by
    have h1 := mul_le_mul_of_nonneg_left (hf_le V hV) (Real.exp_pos V).le
    have h2 : 0 ≤ C * (Real.exp V * Real.exp (-4000 * L_2 T)) := by positivity
    dsimp only [g1, g2]; linarith only [h1, h2]
  have hf_int : IntegrableOn (fun V => Real.exp V * f V) (Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T)) volume := by
    refine hg_int.mono' (Real.continuous_exp.measurable.mul hf_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with V hV
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos V).le (hf_nn V hV))]
    exact hpt_le V hV
  have hmono := MeasureTheory.setIntegral_mono_on hf_int hg_int measurableSet_Icc hpt_le
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hg1_int hg2_int] at hmono
  have hi1 := bfh_gaussian_interval_integral_le hc hT200 hδ_lo hδ_hi hδ_ub
  have hi2 : ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), g2 V ≤ 2 * δ ^ (-(1 / 4 : ℝ)) := by
    have hdom : ∀ V ∈ Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T), g2 V ≤ Real.exp (-2940 * L_2 T) := fun V hV => by
      calc Real.exp V * Real.exp (-3000 * L_2 T)
          ≤ Real.exp (60 * L_2 T) * Real.exp (-3000 * L_2 T) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hV.2) (Real.exp_pos _).le
        _ = Real.exp (-2940 * L_2 T) := by rw [← Real.exp_add]; ring_nf
    have hle := MeasureTheory.setIntegral_mono_on hg2_int continuous_const.integrableOn_Icc measurableSet_Icc hdom
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc] at hle
    have hlen : (ENNReal.ofReal (60 * L_2 T - (1 / 8 : ℝ) * L_delta δ)).toReal ≤ 60 * L_2 T := by
      by_cases h : 0 ≤ 60 * L_2 T - (1 / 8 : ℝ) * L_delta δ
      · rw [ENNReal.toReal_ofReal h]; linarith only [hLδ_pos]
      · rw [ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.toReal_zero]; positivity
    have h60 : 60 * L_2 T * Real.exp (-2940 * L_2 T) ≤ 1 := by
      have h1 : 60 * L_2 T ≤ Real.exp (60 * L_2 T) := by linarith [Real.add_one_le_exp (60 * L_2 T)]
      calc _ ≤ Real.exp (60 * L_2 T) * Real.exp (-2940 * L_2 T) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-2880 * L_2 T) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hL2_pos])
        _ = 1 := Real.exp_zero
    have hδ1 : (1 : ℝ) ≤ δ ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
      exact Real.rpow_le_one hδ_pos.le (by linarith only [hδ_ub]) (by norm_num)
    exact (hle.trans (mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le)).trans (h60.trans (by linarith only [hδ1]))
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add hi1 hi2) hC
  exact (hmono.trans hcomb).trans_eq (by ring)

/-! ## 2. Exponential Sum & Bin Estimates -/

/-- Elementary `κ₀`-uniform exponential sum bound over ALL `ℓ ∈ Icc 1 K`, with ZERO `κ₀`
restriction on `θ` or `T`. -/
lemma bfh_lemma62_exp_sum {C_0 C_z κ₀ : ℝ} (hC0 : 0 ≤ C_0) (hCz : 0 < C_z) (hκ : 0 < κ₀) :
    ∃ M_κ : ℝ, 0 < M_κ ∧
      ∀ {θ T : ℝ}, 0 < θ → θ ≤ 1 / 10 → beta0 T ≤ θ → Real.exp (Real.exp (Real.exp 200)) ≤ T →
        ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T),
          ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) *
            Real.exp (C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) ≤ M_κ := by
  set A : ℝ := C_z + 1
  have hA_pos : 0 < A := by dsimp only [A]; linarith only [hCz]
  set Z₀ : ℝ := 6 * (90 : ℝ) ^ 3 * A / κ₀
  set E_sup : ℝ := Real.exp (A * (1 + Z₀ ^ 2))
  set M_κ : ℝ := 9090 * (C_0 + 8) * E_sup * (1 / (1 - Real.exp (-κ₀ / 10000)))
  have hq_lt1 : Real.exp (-κ₀ / 10000) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith only [hκ])
  have hM_pos : 0 < M_κ := by
    have h1m : 0 < 1 - Real.exp (-κ₀ / 10000) := by linarith only [hq_lt1]
    dsimp only [M_κ, E_sup]; positivity
  refine ⟨M_κ, hM_pos, fun {θ T} hθ hθ1 hθ_gt hT200 => ?_⟩
  have hsup : ∀ z : ℝ, 0 ≤ z → A * (1 + z ^ 2) - κ₀ * Real.exp (z / 90) ≤ A * (1 + Z₀ ^ 2) := fun z hz => by
    by_cases hle : z ≤ Z₀
    · have hz2 : z ^ 2 ≤ Z₀ ^ 2 := pow_le_pow_left₀ hz hle 2
      have h1 := mul_le_mul_of_nonneg_left (show 1 + z ^ 2 ≤ 1 + Z₀ ^ 2 by linarith only [hz2]) hA_pos.le
      have h2 : 0 ≤ κ₀ * Real.exp (z / 90) := by positivity
      linarith only [h1, h2]
    · push Not at hle
      have hcube : (z / 90) ^ 3 / 6 ≤ Real.exp (z / 90) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ z / 90) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, Nat.factorial,
          Nat.cast_one, div_one, zero_add, pow_one] at hsum
        have hsq : 0 ≤ (z / 90) ^ 2 / 2 := by positivity
        norm_num at hsum; linarith only [hsum, hz, hsq]
      have hAz2 : A * z ^ 2 ≤ κ₀ * ((z / 90) ^ 3 / 6) := by
        have h1 : 6 * (90 : ℝ) ^ 3 * A ≤ κ₀ * z := by
          have := (div_lt_iff₀ hκ).mp hle; linarith only [this]
        have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg z)
        have heq : κ₀ * z * z ^ 2 = 6 * (90 : ℝ) ^ 3 * (κ₀ * ((z / 90) ^ 3 / 6)) := by ring
        have h690 : (0 : ℝ) < 6 * (90 : ℝ) ^ 3 := by norm_num
        nlinarith only [hmul, heq, h690]
      have h2 := mul_le_mul_of_nonneg_left hcube hκ.le
      have hZ2 : 0 ≤ A * Z₀ ^ 2 := by positivity
      linarith only [hAz2, h2, hZ2]
  have hterm : ∀ ℓ ∈ Finset.Icc 1 (K_bfh θ T),
      ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) *
          Real.exp (C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) ≤
        9090 * (C_0 + 8) * E_sup * Real.exp (-κ₀ * c_bfh ℓ T) := fun ℓ hℓ => by
    obtain ⟨hℓ1, hℓK⟩ := Finset.mem_Icc.mp hℓ
    have hb_pos := beta_j_pos (j := ℓ) hT200
    have hc_eq : c_bfh ℓ T = Real.exp (z_bfh ℓ T / 90) := by
      unfold c_bfh z_bfh
      rw [Real.rpow_def_of_pos hb_pos, Real.log_div one_ne_zero hb_pos.ne', Real.log_one, zero_sub]
      congr 1; ring
    have hz_nn : 0 ≤ z_bfh ℓ T := (z_bfh_bounds hθ hθ1 hθ_gt hT200 hℓ1 hℓK).1.le
    have hK_diff : (K_bfh θ T : ℝ) - (ℓ : ℝ) ≤ 101 * z_bfh ℓ T := by
      have hstep : beta_j (K_bfh θ T) T = (101 / 100 : ℝ) ^ (K_bfh θ T - ℓ) * beta_j ℓ T := by
        unfold beta_j; rw [← mul_assoc, ← pow_add, show K_bfh θ T - ℓ + (ℓ - 1) = K_bfh θ T - 1 by omega]
      have hpow_le : (101 / 100 : ℝ) ^ (K_bfh θ T - ℓ) ≤ 1 / beta_j ℓ T := by
        rw [le_div_iff₀ hb_pos, ← hstep]
        exact (beta_j_K_bounds hθ hθ_gt hT200).2.trans (by linarith only [hθ1])
      have hlog := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow] at hlog
      have hlogr : (1 / 101 : ℝ) ≤ Real.log (101 / 100 : ℝ) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 101 / 100)
        norm_num at h1; exact h1
      have hnat : ((K_bfh θ T - ℓ : ℕ) : ℝ) = (K_bfh θ T : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓK
      rw [hnat] at hlog
      have hdiff_nn : 0 ≤ (K_bfh θ T : ℝ) - (ℓ : ℝ) := by exact_mod_cast (by omega : 0 ≤ K_bfh θ T - ℓ)
      have hmul := mul_le_mul_of_nonneg_left hlogr hdiff_nn
      change ((K_bfh θ T : ℝ) - (ℓ : ℝ)) * Real.log (101 / 100) ≤ z_bfh ℓ T at hlog
      linarith only [hmul, hlog]
    have hK1_le : (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 ≤ 9090 * c_bfh ℓ T := by
      have hexp : z_bfh ℓ T / 90 + 1 ≤ c_bfh ℓ T := by rw [hc_eq]; linarith [Real.add_one_le_exp (z_bfh ℓ T / 90)]
      linarith only [hK_diff, hexp]
    have hc4_le : (c_bfh ℓ T) ^ 4 ≤ Real.exp (1 + (z_bfh ℓ T) ^ 2) := by
      rw [hc_eq, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_; push_cast
      nlinarith [sq_nonneg (z_bfh ℓ T - 1)]
    have hpre : ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) ≤
        9090 * (C_0 + 8) * Real.exp (1 + (z_bfh ℓ T) ^ 2) := by
      have hc_nn : 0 ≤ c_bfh ℓ T := (c_bfh_pos_and_anti (i := ℓ) le_rfl hT200).1.le
      calc _ ≤ (9090 * c_bfh ℓ T) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) :=
            mul_le_mul_of_nonneg_right hK1_le (by positivity)
        _ = 9090 * (C_0 + 8) * (c_bfh ℓ T) ^ 4 := by ring
        _ ≤ 9090 * (C_0 + 8) * Real.exp (1 + (z_bfh ℓ T) ^ 2) := mul_le_mul_of_nonneg_left hc4_le (by positivity)
    have hexp_comb : Real.exp (1 + (z_bfh ℓ T) ^ 2) * Real.exp (C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) ≤
        E_sup * Real.exp (-κ₀ * c_bfh ℓ T) := by
      dsimp only [E_sup]; rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 := hsup (z_bfh ℓ T) hz_nn; rw [← hc_eq] at h1
      dsimp only [A] at h1 ⊢; linarith only [h1]
    calc _ ≤ (9090 * (C_0 + 8) * Real.exp (1 + (z_bfh ℓ T) ^ 2)) *
            Real.exp (C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T) :=
          mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
      _ = 9090 * (C_0 + 8) * (Real.exp (1 + (z_bfh ℓ T) ^ 2) *
            Real.exp (C_z * (1 + (z_bfh ℓ T) ^ 2) - 2 * κ₀ * c_bfh ℓ T)) := by ring
      _ ≤ 9090 * (C_0 + 8) * (E_sup * Real.exp (-κ₀ * c_bfh ℓ T)) := mul_le_mul_of_nonneg_left hexp_comb (by positivity)
      _ = 9090 * (C_0 + 8) * E_sup * Real.exp (-κ₀ * c_bfh ℓ T) := by ring
  have hgeom : ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), Real.exp (-κ₀ * c_bfh ℓ T) ≤
      1 / (1 - Real.exp (-κ₀ / 10000)) := by
    have hcl_ge : ∀ ℓ ∈ Finset.Icc 1 (K_bfh θ T), ((K_bfh θ T - ℓ : ℕ) : ℝ) / 10000 ≤ c_bfh ℓ T := fun ℓ hℓ => by
      obtain ⟨hℓ1, hℓK⟩ := Finset.mem_Icc.mp hℓ
      have hb_pos := beta_j_pos (j := ℓ) hT200
      have hbK_pos := beta_j_pos (j := K_bfh θ T) hT200
      have hstep : beta_j (K_bfh θ T) T = (101 / 100 : ℝ) ^ (K_bfh θ T - ℓ) * beta_j ℓ T := by
        unfold beta_j; rw [← mul_assoc, ← pow_add, show K_bfh θ T - ℓ + (ℓ - 1) = K_bfh θ T - 1 by omega]
      have hcK_ge1 : 1 ≤ c_bfh (K_bfh θ T) T := by
        unfold c_bfh; rw [Real.rpow_neg hbK_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hbK_pos _)]
        exact Real.rpow_le_one hbK_pos.le ((beta_j_K_bounds hθ hθ_gt hT200).2.trans (by linarith only [hθ1])) (by norm_num)
      have hc_eq : c_bfh ℓ T = ((101 / 100 : ℝ) ^ (K_bfh θ T - ℓ)) ^ (1 / 90 : ℝ) * c_bfh (K_bfh θ T) T := by
        unfold c_bfh
        rw [hstep, Real.mul_rpow (by positivity) hb_pos.le, ← mul_assoc,
          ← Real.rpow_add (by positivity : (0 : ℝ) < (101 / 100 : ℝ) ^ (K_bfh θ T - ℓ))]
        norm_num
      have hpow_ge : ((K_bfh θ T - ℓ : ℕ) : ℝ) / 10000 ≤ ((101 / 100 : ℝ) ^ (K_bfh θ T - ℓ)) ^ (1 / 90 : ℝ) := by
        rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
        have hlogr : (1 / 101 : ℝ) ≤ Real.log (101 / 100 : ℝ) := by
          have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 101 / 100)
          norm_num at h1; exact h1
        have h1 : ((K_bfh θ T - ℓ : ℕ) : ℝ) / 10000 ≤ ((K_bfh θ T - ℓ : ℕ) : ℝ) * Real.log (101 / 100 : ℝ) * (1 / 90) := by
          have hnn : (0 : ℝ) ≤ ((K_bfh θ T - ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_left hlogr hnn
          linarith only [hmul, hnn]
        exact h1.trans (by linarith [Real.add_one_le_exp (((K_bfh θ T - ℓ : ℕ) : ℝ) * Real.log (101 / 100 : ℝ) * (1 / 90))])
      rw [hc_eq]
      exact hpow_ge.trans (le_mul_of_one_le_right (by positivity) hcK_ge1)
    have hreidx : ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), Real.exp (-κ₀ * (((K_bfh θ T - ℓ : ℕ) : ℝ) / 10000)) =
        ∑ m ∈ Finset.range (K_bfh θ T), (Real.exp (-κ₀ / 10000)) ^ m := by
      refine Finset.sum_nbij (fun ℓ => K_bfh θ T - ℓ) ?_ ?_ ?_ ?_
      · intro ℓ hℓ; have := Finset.mem_Icc.mp hℓ; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab; dsimp only at hab; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
      · intro m hm
        have hlt := Finset.mem_range.mp (Finset.mem_coe.mp hm)
        exact ⟨K_bfh θ T - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro ℓ _; rw [← Real.exp_nat_mul]; congr 1; ring
    calc ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), Real.exp (-κ₀ * c_bfh ℓ T)
        ≤ ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), Real.exp (-κ₀ * (((K_bfh θ T - ℓ : ℕ) : ℝ) / 10000)) :=
          Finset.sum_le_sum fun ℓ hℓ => Real.exp_le_exp.mpr (by nlinarith only [hcl_ge ℓ hℓ, hκ])
      _ = ∑ m ∈ Finset.range (K_bfh θ T), (Real.exp (-κ₀ / 10000)) ^ m := hreidx
      _ = (1 - (Real.exp (-κ₀ / 10000)) ^ K_bfh θ T) / (1 - Real.exp (-κ₀ / 10000)) := by
          rw [geom_sum_eq hq_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      _ ≤ 1 / (1 - Real.exp (-κ₀ / 10000)) := by
          refine div_le_div_of_nonneg_right ?_ (by linarith only [hq_lt1])
          have : 0 ≤ (Real.exp (-κ₀ / 10000)) ^ K_bfh θ T := by positivity
          linarith only [this]
  calc _ ≤ ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), 9090 * (C_0 + 8) * E_sup * Real.exp (-κ₀ * c_bfh ℓ T) :=
        Finset.sum_le_sum hterm
    _ = 9090 * (C_0 + 8) * E_sup * ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), Real.exp (-κ₀ * c_bfh ℓ T) := (Finset.mul_sum _ _ _).symm
    _ ≤ 9090 * (C_0 + 8) * E_sup * (1 / (1 - Real.exp (-κ₀ / 10000))) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = M_κ := rfl

lemma bfh_lemma62_level1_bins {V T δ C_0 B_bd κ₀ : ℝ}
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hLδ_pos : 0 < L_delta δ) (hV_lo : κ₀ * L_delta δ ≤ V) (_hV60 : V ≤ 60 * L_2 T)
    (hκ : 0 < κ₀) (_hC0_pos : 0 < C_0) (hB_ge : C_0 + 20 ≤ B_bd)
    {k : ℤ} (hk : k ∈ Finset.Icc (⌊V + c_bfh 1 T⌋ + 1) (⌈C_0 * L_2 T⌉ + 1)) :
    |(k : ℝ)| ≤ (B_bd + 15) * L_2 T ∧
    -((k : ℝ) ^ 2) / L_delta δ ≤ -V ^ 2 / L_delta δ - 2 * κ₀ * c_bfh 1 T := by
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hc1_pos := (c_bfh_pos_and_anti (i := 1) le_rfl hT200).1
  have hV0 : 0 ≤ V := by nlinarith only [hV_lo, hκ, hLδ_pos]
  have hmem := Finset.mem_Icc.mp hk
  have hk_lo : V + c_bfh 1 T ≤ (k : ℝ) := by
    have h1 : (⌊V + c_bfh 1 T⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmem.1
    linarith only [h1, Int.lt_floor_add_one (V + c_bfh 1 T)]
  have hk_hi : (k : ℝ) ≤ C_0 * L_2 T + 2 := by
    have h1 : (k : ℝ) ≤ (⌈C_0 * L_2 T⌉ : ℝ) + 1 := by exact_mod_cast hmem.2
    linarith only [h1, Int.ceil_lt_add_one (C_0 * L_2 T)]
  have hk_nn : 0 ≤ (k : ℝ) := by linarith only [hk_lo, hV0, hc1_pos]
  refine ⟨by rw [abs_of_nonneg hk_nn]; nlinarith only [hk_hi, hB_ge, hL2_huge], ?_⟩
  have hsq : V ^ 2 + 2 * V * c_bfh 1 T ≤ (k : ℝ) ^ 2 := by
    have h1 : (V + c_bfh 1 T) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith only [hV0, hc1_pos]) hk_lo 2
    nlinarith only [h1, sq_nonneg (c_bfh 1 T)]
  have h2Vc : 2 * κ₀ * c_bfh 1 T * L_delta δ ≤ 2 * V * c_bfh 1 T := by nlinarith only [hV_lo, hc1_pos]
  have hdiv := div_le_div_of_nonneg_right (show V ^ 2 + 2 * κ₀ * c_bfh 1 T * L_delta δ ≤ (k : ℝ) ^ 2 by linarith only [hsq, h2Vc]) hLδ_pos.le
  rw [add_div, mul_div_cancel_right₀ _ hLδ_pos.ne'] at hdiv
  have hneg1 : -((k : ℝ) ^ 2) / L_delta δ = -((k : ℝ) ^ 2 / L_delta δ) := neg_div _ _
  have hneg2 : -V ^ 2 / L_delta δ = -(V ^ 2 / L_delta δ) := neg_div _ _
  linarith only [hdiv, hneg1, hneg2]

lemma bfh_lemma62_level_ge2_bins {V T δ B_bd κ₀ : ℝ}
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hLδ_pos : 0 < L_delta δ) (hV_lo : κ₀ * L_delta δ ≤ V) (hV60 : V ≤ 60 * L_2 T)
    (hκ : 0 < κ₀) (hB80 : 80 ≤ B_bd) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ)
    {k : ℤ} (hk : k ∈ Finset.Icc (⌊V + c_bfh ℓ T⌋ + 1) (⌈V + 4 * c_bfh ℓ T⌉ + 1)) :
    |(k : ℝ)| ≤ (B_bd + 15) * L_2 T ∧
    -((k : ℝ) ^ 2) / L_delta δ ≤ -V ^ 2 / L_delta δ - 2 * κ₀ * c_bfh ℓ T := by
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hc_pos := (c_bfh_pos_and_anti (i := ℓ) le_rfl hT200).1
  have hc_le_L2 : c_bfh ℓ T ≤ L_2 T := by
    have h1 := (c_bfh_pos_and_anti (i := 1) (j := ℓ) (by omega) hT200).2
    rw [c_bfh_one_eq hT200] at h1
    exact h1.trans (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : (1 / 3 : ℝ) ≤ 1))
  have hV0 : 0 ≤ V := by nlinarith only [hV_lo, hκ, hLδ_pos]
  have hmem := Finset.mem_Icc.mp hk
  have hk_lo : V + c_bfh ℓ T ≤ (k : ℝ) := by
    have h1 : (⌊V + c_bfh ℓ T⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmem.1
    linarith only [h1, Int.lt_floor_add_one (V + c_bfh ℓ T)]
  have hk_hi : (k : ℝ) ≤ V + 4 * c_bfh ℓ T + 2 := by
    have h1 : (k : ℝ) ≤ (⌈V + 4 * c_bfh ℓ T⌉ : ℝ) + 1 := by exact_mod_cast hmem.2
    linarith only [h1, Int.ceil_lt_add_one (V + 4 * c_bfh ℓ T)]
  have hk_nn : 0 ≤ (k : ℝ) := by linarith only [hk_lo, hV0, hc_pos]
  refine ⟨by rw [abs_of_nonneg hk_nn]; nlinarith only [hk_hi, hV60, hc_le_L2, hB80, hL2_huge], ?_⟩
  have hsq : V ^ 2 + 2 * V * c_bfh ℓ T ≤ (k : ℝ) ^ 2 := by
    have h1 : (V + c_bfh ℓ T) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith only [hV0, hc_pos]) hk_lo 2
    nlinarith only [h1, sq_nonneg (c_bfh ℓ T)]
  have h2Vc : 2 * κ₀ * c_bfh ℓ T * L_delta δ ≤ 2 * V * c_bfh ℓ T := by nlinarith only [hV_lo, hc_pos]
  have hdiv := div_le_div_of_nonneg_right (show V ^ 2 + 2 * κ₀ * c_bfh ℓ T * L_delta δ ≤ (k : ℝ) ^ 2 by linarith only [hsq, h2Vc]) hLδ_pos.le
  rw [add_div, mul_div_cancel_right₀ _ hLδ_pos.ne'] at hdiv
  have hneg1 : -((k : ℝ) ^ 2) / L_delta δ = -((k : ℝ) ^ 2 / L_delta δ) := neg_div _ _
  have hneg2 : -V ^ 2 / L_delta δ = -(V ^ 2 / L_delta δ) := neg_div _ _
  linarith only [hdiv, hneg1, hneg2]

lemma bfh_lemma62_ge2_props {V T δ θ B_bd : ℝ} (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hV0 : 0 ≤ V) (hV60 : V ≤ 60 * L_2 T) (hB80 : 80 ≤ B_bd)
    {ℓ j : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T) {t : ℝ}
    (htG : t ∈ G_ell V T δ θ (ℓ - 1)) (htA : t ∈ A_ell V T δ θ ℓ) :
    |S_ell_j 1 j T δ t| ≤ (B_bd + 10) * L_2 T ∧
    (∀ i : Fin ℓ, i.1 ≠ 0 → |S_ell_j (i.1 + 1) j T δ t - S_ell_j i.1 j T δ t| ≤ 10 * c_bfh (i.1 + 1) T) := by
  obtain ⟨_, _, _, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  constructor
  · have h1 := htG 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega, hjK⟩)
    have hc1 : c_bfh 1 T ≤ L_2 T := by
      rw [c_bfh_one_eq hT200]
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    unfold L_ell U_ell at h1
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, hV0, hV60, hc1, hB80, hL2_huge]
  · intro i hi0
    by_cases htop : i.1 + 1 = ℓ
    · rw [htop]
      have hA := htA j (Finset.mem_Icc.mpr ⟨hℓj, hjK⟩)
      have hc_pos := (c_bfh_pos_and_anti (i := ℓ) le_rfl hT200).1
      rw [show i.1 = ℓ - 1 by omega]; linarith only [hA, hc_pos]
    · have ha := htG (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩) j (Finset.mem_Icc.mpr ⟨by have := i.2; omega, hjK⟩)
      have hb := htG i.1 (Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩) j (Finset.mem_Icc.mpr ⟨by have := i.2; omega, hjK⟩)
      have hc2 : c_bfh i.1 T ≤ 2 * c_bfh (i.1 + 1) T := by
        have := c_bfh_prev_le_two_mul (ℓ := i.1 + 1) (by omega) hT200; simpa using this
      have hc_pos := (c_bfh_pos_and_anti (i := i.1 + 1) le_rfl hT200).1
      unfold L_ell U_ell at ha hb
      rw [abs_le]; constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc2, hc_pos]

lemma bfh_lemma62_card_and_tail {θ T C_0 : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ_gt : beta0 T ≤ θ) (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hC0_pos : 0 < C_0) (hL2_C0 : C_0 + 8 ≤ L_2 T) :
    (∀ V : ℝ, 0 ≤ V →
      ((Finset.Icc (⌊V + c_bfh 1 T⌋ + 1) (⌈C_0 * L_2 T⌉ + 1)).card : ℝ) ≤ (C_0 + 8) * (c_bfh 1 T) ^ 3) ∧
    (∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T), ∀ V : ℝ,
      ((Finset.Icc (⌊V + c_bfh ℓ T⌋ + 1) (⌈V + 4 * c_bfh ℓ T⌉ + 1)).card : ℝ) ≤ (C_0 + 8) * (c_bfh ℓ T) ^ 3) ∧
    ((∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T),
      ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3)) * Real.exp (-4000 * L_2 T) ≤
      Real.exp (-3000 * L_2 T)) := by
  obtain ⟨_, _, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hc1_3 : (c_bfh 1 T) ^ 3 = L_2 T := by
    rw [c_bfh_one_eq hT200, ← Real.rpow_natCast, ← Real.rpow_mul hL2_pos.le]; norm_num
  have h1 : ∀ V : ℝ, 0 ≤ V → ((Finset.Icc (⌊V + c_bfh 1 T⌋ + 1) (⌈C_0 * L_2 T⌉ + 1)).card : ℝ) ≤ (C_0 + 8) * (c_bfh 1 T) ^ 3 := fun V hV0 => by
    rw [hc1_3, Int.card_Icc]
    have hc1_pos := (c_bfh_pos_and_anti (i := 1) le_rfl hT200).1
    by_cases hle : ⌊V + c_bfh 1 T⌋ + 1 ≤ ⌈C_0 * L_2 T⌉ + 1
    · have hnn : 0 ≤ ⌈C_0 * L_2 T⌉ + 1 + 1 - (⌊V + c_bfh 1 T⌋ + 1) := by omega
      have heq : ((⌈C_0 * L_2 T⌉ + 1 + 1 - (⌊V + c_bfh 1 T⌋ + 1)).toNat : ℝ) =
          (⌈C_0 * L_2 T⌉ : ℝ) + 1 - (⌊V + c_bfh 1 T⌋ : ℝ) := by
        have h1' : ((⌈C_0 * L_2 T⌉ + 1 + 1 - (⌊V + c_bfh 1 T⌋ + 1)).toNat : ℤ) =
            ⌈C_0 * L_2 T⌉ + 1 + 1 - (⌊V + c_bfh 1 T⌋ + 1) := Int.toNat_of_nonneg hnn
        have h2' : (((⌈C_0 * L_2 T⌉ + 1 + 1 - (⌊V + c_bfh 1 T⌋ + 1)).toNat : ℤ) : ℝ) =
            ((⌈C_0 * L_2 T⌉ + 1 + 1 - (⌊V + c_bfh 1 T⌋ + 1) : ℤ) : ℝ) := by exact_mod_cast h1'
        push_cast at h2'; linarith only [h2']
      rw [heq]
      have hfl0 : (0 : ℝ) ≤ (⌊V + c_bfh 1 T⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (by linarith only [hV0, hc1_pos])
      linarith only [Int.ceil_lt_add_one (C_0 * L_2 T), hfl0, hL2_huge]
    · have h0 : (⌈C_0 * L_2 T⌉ + 1 + 1 - (⌊V + c_bfh 1 T⌋ + 1)).toNat = 0 := by omega
      rw [h0]; simp; positivity
  have h2 : ∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T), ∀ V : ℝ,
      ((Finset.Icc (⌊V + c_bfh ℓ T⌋ + 1) (⌈V + 4 * c_bfh ℓ T⌉ + 1)).card : ℝ) ≤ (C_0 + 8) * (c_bfh ℓ T) ^ 3 := fun ℓ hℓ V => by
    obtain ⟨hℓ2, hℓK⟩ := Finset.mem_Icc.mp hℓ
    have hc_ge1 : 1 ≤ c_bfh ℓ T := by
      have hb_pos := beta_j_pos (j := ℓ) hT200
      unfold c_bfh; rw [Real.rpow_neg hb_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hb_pos _)]
      exact Real.rpow_le_one hb_pos.le ((beta_j_le_theta hθ hθ_gt hT200 hℓK).trans (by linarith only [hθ1])) (by norm_num)
    rw [Int.card_Icc]
    have hle : ⌊V + c_bfh ℓ T⌋ + 1 ≤ ⌈V + 4 * c_bfh ℓ T⌉ + 1 :=
      Int.add_le_add_right ((Int.floor_mono (by linarith only [hc_ge1])).trans (Int.floor_le_ceil _)) 1
    have hnn : 0 ≤ ⌈V + 4 * c_bfh ℓ T⌉ + 1 + 1 - (⌊V + c_bfh ℓ T⌋ + 1) := by omega
    have heq : ((⌈V + 4 * c_bfh ℓ T⌉ + 1 + 1 - (⌊V + c_bfh ℓ T⌋ + 1)).toNat : ℝ) =
        (⌈V + 4 * c_bfh ℓ T⌉ : ℝ) + 1 - (⌊V + c_bfh ℓ T⌋ : ℝ) := by
      have h1' : ((⌈V + 4 * c_bfh ℓ T⌉ + 1 + 1 - (⌊V + c_bfh ℓ T⌋ + 1)).toNat : ℤ) =
          ⌈V + 4 * c_bfh ℓ T⌉ + 1 + 1 - (⌊V + c_bfh ℓ T⌋ + 1) := Int.toNat_of_nonneg hnn
      have h2' : (((⌈V + 4 * c_bfh ℓ T⌉ + 1 + 1 - (⌊V + c_bfh ℓ T⌋ + 1)).toNat : ℤ) : ℝ) =
          ((⌈V + 4 * c_bfh ℓ T⌉ + 1 + 1 - (⌊V + c_bfh ℓ T⌋ + 1) : ℤ) : ℝ) := by exact_mod_cast h1'
      push_cast at h2'; linarith only [h2']
    rw [heq]
    have hlin : (⌈V + 4 * c_bfh ℓ T⌉ : ℝ) + 1 - (⌊V + c_bfh ℓ T⌋ : ℝ) ≤ 3 * c_bfh ℓ T + 3 := by
      linarith only [Int.ceil_lt_add_one (V + 4 * c_bfh ℓ T), Int.sub_one_lt_floor (V + c_bfh ℓ T)]
    have hc3 : c_bfh ℓ T ≤ (c_bfh ℓ T) ^ 3 := by simpa using pow_le_pow_right₀ hc_ge1 (by norm_num : 1 ≤ 3)
    have h1c3 : 1 ≤ (c_bfh ℓ T) ^ 3 := one_le_pow₀ hc_ge1
    nlinarith only [hlin, hc3, h1c3, hC0_pos]
  refine ⟨h1, h2, ?_⟩
  have hK_le : (K_bfh θ T : ℝ) ≤ 4000 * L_2 T := by
    have hK := K_bfh_le_4000_L3 hθ (by linarith only [hθ1]) hT200
    have hL3 : L_3 T ≤ L_2 T := by change Real.log (L_2 T) ≤ L_2 T; linarith [Real.log_le_sub_one_of_pos hL2_pos]
    linarith only [hK, hL3]
  have hsum_le : ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) ≤
      (4000 * L_2 T) ^ 2 * (L_2 T) ^ 2 := by
    have hterm : ∀ ℓ ∈ Finset.Icc 1 (K_bfh θ T),
        ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * ((C_0 + 8) * (c_bfh ℓ T) ^ 3) ≤ 4000 * L_2 T * (L_2 T) ^ 2 := fun ℓ hℓ => by
      obtain ⟨hℓ1, _⟩ := Finset.mem_Icc.mp hℓ
      have hc_le : (c_bfh ℓ T) ^ 3 ≤ L_2 T := by
        rw [← hc1_3]
        exact pow_le_pow_left₀ (c_bfh_pos_and_anti (i := ℓ) le_rfl hT200).1.le (c_bfh_pos_and_anti hℓ1 hT200).2 3
      have hK1 : (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 ≤ 4000 * L_2 T := by
        have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
        linarith only [hK_le, hℓR]
      have hc_nn : 0 ≤ (c_bfh ℓ T) ^ 3 := pow_nonneg (c_bfh_pos_and_anti (i := ℓ) le_rfl hT200).1.le 3
      exact mul_le_mul hK1 ((mul_le_mul hL2_C0 hc_le hc_nn hL2_pos.le).trans_eq (sq _).symm)
        (mul_nonneg (by linarith only [hC0_pos]) hc_nn) (by positivity)
    calc _ ≤ ∑ _ℓ ∈ Finset.Icc 1 (K_bfh θ T), (4000 * L_2 T * (L_2 T) ^ 2) := Finset.sum_le_sum hterm
      _ = (K_bfh θ T : ℝ) * (4000 * L_2 T * (L_2 T) ^ 2) := by simp [Nat.card_Icc]
      _ ≤ (4000 * L_2 T) * (4000 * L_2 T * (L_2 T) ^ 2) := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (4000 * L_2 T) ^ 2 * (L_2 T) ^ 2 := by ring
  have hexp : (4000 * L_2 T) ^ 2 * (L_2 T) ^ 2 ≤ Real.exp (1000 * L_2 T) := by
    have h1' : (4000 * L_2 T) ^ 2 * (L_2 T) ^ 2 ≤ (L_2 T) ^ 5 := by
      have h4k : (4000 : ℝ) ^ 2 ≤ L_2 T := by linarith only [hL2_huge]
      have hmul := mul_le_mul_of_nonneg_right h4k (pow_nonneg hL2_pos.le 4)
      linarith only [hmul, show (4000 * L_2 T) ^ 2 * (L_2 T) ^ 2 = 4000 ^ 2 * (L_2 T) ^ 4 by ring,
        show L_2 T * (L_2 T) ^ 4 = (L_2 T) ^ 5 by ring]
    have h5 : (L_2 T) ^ 5 ≤ Real.exp (5 * L_2 T) := by
      have := pow_le_pow_left₀ hL2_pos.le (by linarith [Real.add_one_le_exp (L_2 T)] : L_2 T ≤ Real.exp (L_2 T)) 5
      rwa [← Real.exp_nat_mul] at this
    exact h1'.trans (h5.trans (Real.exp_le_exp.mpr (by linarith only [hL2_pos])))
  calc _ ≤ Real.exp (1000 * L_2 T) * Real.exp (-4000 * L_2 T) :=
        mul_le_mul_of_nonneg_right (hsum_le.trans hexp) (Real.exp_pos _).le
    _ = Real.exp (-3000 * L_2 T) := by rw [← Real.exp_add]; ring_nf

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_lemma62_exp_sum` yields explicit `M_κ > 0` for `C_0 = 1, C_z = 1, κ₀ = 1/8`. -/
example : ∃ M : ℝ, 0 < M := by
  obtain ⟨M, hM, _⟩ := bfh_lemma62_exp_sum (C_0 := 1) (C_z := 1) (κ₀ := 1 / 8) (by norm_num) one_pos (by norm_num)
  exact ⟨M, hM⟩

end MicroWindow.LargeLambda
