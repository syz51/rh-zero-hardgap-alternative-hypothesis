/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.LargeLambdaCor2Bins
import Mathlib.Tactic

/-!
# companion Large-Λ — Pillar A2: Corollary 2 (`large_lambda_cor2_cont` & `large_lambda_cor2_disc`)

100% pure-Mathlib (`Bucket B = 0`) Pillar A2 headline theorems for `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`
and `κ₀ * L_delta δ ≤ V ≤ (1/2) * L_delta δ` (`0 < κ₀ < 1/2`), with **`T_2` independent of `κ₀`**:
- `large_lambda_cor2_cont`: `P_cont T {t | V < W_delta δ t} ≤ C_2 * (L_delta δ)^(-1/2) * exp(-V² / L_delta δ)`.
- `large_lambda_cor2_disc`: `P_disc T {t | V < W_delta δ t} ≤ C_2 * (L_delta δ)^(-1/2) * exp(-V² / L_delta δ)`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.Localization
open MicroWindow.SeamC

namespace MicroWindow.LargeLambda

noncomputable section

private lemma cor2_P_cont_le_one {T : ℝ} (hT : 0 < T) (E : Set ℝ) : P_cont T E ≤ 1 := by
  unfold P_cont
  have h1 : volume {t ∈ Set.Icc T (2 * T) | t ∈ E} ≤ volume (Set.Icc T (2 * T)) :=
    measure_mono fun _ h => h.1
  have h2 : (volume {t ∈ Set.Icc T (2 * T) | t ∈ E}).toReal ≤ T := by
    have hvol : volume (Set.Icc T (2 * T)) = ENNReal.ofReal T := by
      rw [Real.volume_Icc]; congr 1; ring
    have hle := ENNReal.toReal_mono (by rw [hvol]; exact ENNReal.ofReal_ne_top) h1
    rwa [hvol, ENNReal.toReal_ofReal hT.le] at hle
  rw [one_div_mul_eq_div, div_le_one hT]; exact h2

private lemma cor2_P_disc_le_one (T : ℝ) (E : Set ℝ) : P_disc T E ≤ 1 := by
  unfold P_disc
  by_cases hN : Zeta23.Ncount T (2 * T) = 0
  · simp [hN]
  · have hpos : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [div_le_one hpos]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun ρ => (Zeta23.zeroMult ρ : ℝ))
      (Finset.filter_subset (fun ρ => ρ.im ∈ E) (Zeta23.zerosIn_finite T (2 * T)).toFinset)
      fun _ _ _ => Nat.cast_nonneg _
    have hN_eq : (Zeta23.Ncount T (2 * T) : ℝ) = ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) := by
      unfold Zeta23.Ncount
      rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]
      push_cast; rfl
    linarith only [hsub, hN_eq]

private lemma cor2_P_cont_mul_le_E_cont {T c : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Icc T (2 * T)) volume) (hf_nn : ∀ t, 0 ≤ f t)
    {E : Set ℝ} (hE : MeasurableSet E) (hfc : ∀ t ∈ E, c ≤ f t) :
    P_cont T E * c ≤ E_cont T f := by
  unfold P_cont E_cont
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hind : ∀ t ∈ Set.Icc T (2 * T), Set.indicator E (fun _ => c) t ≤ f t := fun t _ => by
    by_cases ht : t ∈ E
    · rw [Set.indicator_of_mem ht]; exact hfc t ht
    · rw [Set.indicator_of_notMem ht]; exact hf_nn t
  have hint1 : IntegrableOn (Set.indicator E (fun _ => c)) (Set.Icc T (2 * T)) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator hE
  have hle := setIntegral_mono_on hint1 hf_int measurableSet_Icc hind
  rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, Measure.real] at hle
  have hinter : Set.Icc T (2 * T) ∩ E = {t ∈ Set.Icc T (2 * T) | t ∈ E} := rfl
  rw [hinter] at hle; exact hle

private lemma cor2_P_disc_mul_le_E_disc (T : ℝ) {c : ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) {E : Set ℝ} (hfc : ∀ t ∈ E, c ≤ f t) :
    P_disc T E * c ≤ E_disc T f := by
  unfold P_disc E_disc
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum fun ρ _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hfc ρ.im h) (Nat.cast_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (hf_nn ρ.im)

private lemma cor2_small_Ldelta_triv {L_cut L_δ V p : ℝ}
    (hp : p ≤ 1) (hL_lo : 1 / 2 ≤ L_δ) (hL_hi : L_δ ≤ L_cut)
    (hV_nn : 0 ≤ V) (hV_hi : V ≤ (1 / 2 : ℝ) * L_δ) :
    p ≤ (Real.sqrt L_cut * Real.exp (L_cut / 4)) * L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_δ) := by
  have hL0 : 0 < L_δ := by linarith
  have hLcut0 : 0 < L_cut := by linarith
  have h1 : (1 : ℝ) ≤ Real.sqrt L_cut * L_δ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hL0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr hL0)]
    exact Real.sqrt_le_sqrt hL_hi
  have h2 : (1 : ℝ) ≤ Real.exp (L_cut / 4) * Real.exp (-V ^ 2 / L_δ) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have hV2 : V ^ 2 / L_δ ≤ L_δ / 4 := by
      rw [div_le_div_iff₀ hL0 (by norm_num : (0 : ℝ) < 4)]; nlinarith only [hV_nn, hV_hi]
    rw [neg_div]; linarith only [hV2, hL_hi]
  calc p ≤ 1 := hp
    _ ≤ (Real.sqrt L_cut * L_δ ^ (-(1 / 2 : ℝ))) * (Real.exp (L_cut / 4) * Real.exp (-V ^ 2 / L_δ)) := by
        nlinarith only [h1, h2]
    _ = (Real.sqrt L_cut * Real.exp (L_cut / 4)) * L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_δ) := by ring

private lemma cor2_err_sum_le {L_2T L_δ V : ℝ} (hL2 : (10 ^ 26 : ℝ) ≤ L_2T)
    (hLδ_pos : 0 < L_δ) (hLδ_le : L_δ ≤ L_2T) (hV_nn : 0 ≤ V) (hV_hi : V ≤ (1 / 2 : ℝ) * L_δ)
    {K : ℕ} (hK : K ≤ ⌊10 * L_δ⌋₊ + 1) :
    (K : ℝ) * Real.exp (-2 * L_2T) ≤ L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_δ) := by
  have hK_le : (K : ℝ) ≤ 11 * L_2T := by
    have h1 : (K : ℝ) ≤ (⌊10 * L_δ⌋₊ : ℝ) + 1 := by exact_mod_cast hK
    have hfl := Nat.floor_le (by positivity : 0 ≤ 10 * L_δ)
    linarith only [h1, hfl, hLδ_le, hL2]
  have hL_rpow : L_δ ^ (1 / 2 : ℝ) ≤ L_2T := by
    have h1 : L_δ ^ (1 / 2 : ℝ) ≤ L_2T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hLδ_pos.le hLδ_le (by norm_num)
    have h2 : L_2T ^ (1 / 2 : ℝ) ≤ L_2T := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2] : (1 : ℝ) ≤ L_2T) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact h1.trans h2
  have h11 : 11 * L_2T * L_2T ≤ Real.exp L_2T := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ L_2T) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum; nlinarith only [hsum, hL2]
  have hV_bd : -L_2T ≤ -V ^ 2 / L_δ := by
    have hV2 : V ^ 2 / L_δ ≤ L_δ / 4 := by
      rw [div_le_div_iff₀ hLδ_pos (by norm_num : (0 : ℝ) < 4)]; nlinarith only [hV_nn, hV_hi]
    rw [neg_div]; linarith only [hV2, hLδ_le, hLδ_pos]
  rw [Real.rpow_neg hLδ_pos.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hLδ_pos _)]
  calc (K : ℝ) * Real.exp (-2 * L_2T) * L_δ ^ (1 / 2 : ℝ)
      ≤ (11 * L_2T) * Real.exp (-2 * L_2T) * L_2T :=
        mul_le_mul (mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le) hL_rpow
          (Real.rpow_nonneg hLδ_pos.le _) (by positivity)
    _ = (11 * L_2T * L_2T) * Real.exp (-2 * L_2T) := by ring
    _ ≤ Real.exp L_2T * Real.exp (-2 * L_2T) := mul_le_mul_of_nonneg_right h11 (Real.exp_pos _).le
    _ = Real.exp (-L_2T) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-V ^ 2 / L_δ) := Real.exp_le_exp.mpr hV_bd

private lemma cor2_subset_union_bins {C_big T δ V : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lb : (L_2 T) ^ 13 / L_T T ≤ δ) (hδ_ub : δ ≤ 1 / 2)
    (hW : ∀ t ∈ Set.Icc T (2 * T), W_delta δ t ≤ S_x (x_big T) δ t + C_big) :
    let C_sm := C_big + 18 * (10 ^ 8 : ℝ)
    let Y := primeBlockSum (primeIoc (10 ^ 8 : ℝ) (x_big T)) (cor2V T δ) (cor2W T δ)
    let P_gt := fun t : ℝ => ∑ p ∈ primeIoc (10 ^ 8 : ℝ) (x_big T),
      c_prime (x_big T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    let Q_gt := fun t : ℝ => ∑ p ∈ primeIoc (10 ^ 8 : ℝ) (Real.sqrt (x_big T)),
      c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    ∀ t ∈ Set.Icc T (2 * T), V < W_delta δ t →
      (5 * L_delta δ < ‖P_gt t‖) ∨ (5 * L_delta δ < ‖Q_gt t‖) ∨
      ∃ k ∈ Finset.range (⌊10 * L_delta δ - (V - C_sm)⌋₊ + 1),
        Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1) := by
  intro C_sm Y P_gt Q_gt t ht hVW
  have hY_gt : V - C_sm < Y t := by
    have h1 := W_delta_le_cor2_primeBlockSum hT hδ_lb hδ_ub ht (hW t ht)
    linarith only [hVW, h1]
  by_cases hbig : 10 * L_delta δ < Y t
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hx2, _⟩ := large_lambda_tower_L3 hT
    have hY_eq : Y t = (P_gt t + Q_gt t).re := cor2_primeBlockSum_eq (by linarith) δ t
    have hnorm : Y t ≤ ‖P_gt t‖ + ‖Q_gt t‖ := by
      rw [hY_eq]; exact (Complex.re_le_norm _).trans (norm_add_le _ _)
    by_contra hnot; push Not at hnot
    linarith only [hbig, hnorm, hnot.1, hnot.2.1]
  · push Not at hbig
    right; right
    set d : ℝ := Y t - (V - C_sm)
    have hd_pos : 0 ≤ d := by linarith only [hY_gt]
    set k := ⌊d⌋₊
    have hk_lt : k < ⌊10 * L_delta δ - (V - C_sm)⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.floor_mono (by linarith only [hbig]))
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_, ?_⟩
    · linarith [Nat.floor_le hd_pos]
    · linarith [(Nat.lt_floor_add_one d).le]

lemma P_cont_union_finset {T : ℝ} (hT : 0 < T) {ι : Type*} (s : Finset ι) (E : ι → Set ℝ) :
    P_cont T (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P_cont T (E i) := by
  induction s using Finset.cons_induction with
  | empty => simp [P_cont]
  | cons a u ha ih =>
    rw [Finset.sum_cons]
    have hEq : (⋃ i ∈ Finset.cons a u ha, E i) = E a ∪ (⋃ i ∈ u, E i) := by
      ext t; simp only [Set.mem_iUnion, Finset.mem_cons, Set.mem_union]
      exact ⟨fun ⟨i, hi, ht⟩ => hi.elim (fun h => Or.inl (h ▸ ht)) (fun h => Or.inr ⟨i, h, ht⟩),
        fun h => h.elim (fun ht => ⟨a, Or.inl rfl, ht⟩) (fun ⟨i, hi, ht⟩ => ⟨i, Or.inr hi, ht⟩)⟩
    rw [hEq]
    exact (P_cont_union_le hT _ _).trans (add_le_add le_rfl ih)

lemma P_disc_union_finset (T : ℝ) {ι : Type*} (s : Finset ι) (E : ι → Set ℝ) :
    P_disc T (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, P_disc T (E i) := by
  induction s using Finset.cons_induction with
  | empty => simp [P_disc]
  | cons a u ha ih =>
    rw [Finset.sum_cons]
    have hEq : (⋃ i ∈ Finset.cons a u ha, E i) = E a ∪ (⋃ i ∈ u, E i) := by
      ext t; simp only [Set.mem_iUnion, Finset.mem_cons, Set.mem_union]
      exact ⟨fun ⟨i, hi, ht⟩ => hi.elim (fun h => Or.inl (h ▸ ht)) (fun h => Or.inr ⟨i, h, ht⟩),
        fun h => h.elim (fun ht => ⟨a, Or.inl rfl, ht⟩) (fun ⟨i, hi, ht⟩ => ⟨i, Or.inr hi, ht⟩)⟩
    rw [hEq]
    exact (P_disc_union_le T _ _).trans (add_le_add le_rfl ih)

private lemma sum_bins_assemble {C_bin κ₀ L_2T L_δ V C_sm : ℝ}
    (hCb : 0 ≤ C_bin) (hκ : 0 < κ₀) (hL2 : (10 ^ 26 : ℝ) ≤ L_2T)
    (hLδ_pos : 0 < L_δ) (hLδ_le : L_δ ≤ L_2T) (hV_lo : κ₀ * L_δ ≤ V)
    (hV_hi : V ≤ (1 / 2 : ℝ) * L_δ) (hCsm : 0 ≤ C_sm) (hV_sub : (3 / 4 : ℝ) * V ≤ V - C_sm)
    {K : ℕ} (hK : K ≤ ⌊10 * L_δ⌋₊ + 1) :
    ∑ k ∈ Finset.range K, C_bin * (Real.exp (4 * 10 ^ 8) * L_δ ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((V - C_sm + (k : ℝ)) ^ 2) / L_δ) + Real.exp (-2 * L_2T)) ≤
      (C_bin * Real.exp (4 * 10 ^ 8) * (Real.exp C_sm / (1 - Real.exp (-(3 / 2 : ℝ) * κ₀))) + C_bin) *
        L_δ ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_δ) := by
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 := sum_unit_bins_gaussian_le hκ hLδ_pos hV_lo hV_hi hCsm hV_sub K
  have h2 := cor2_err_sum_le hL2 hLδ_pos hLδ_le (le_trans (by positivity) hV_lo) hV_hi hK
  have h1m := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.exp (4 * 10 ^ 8) * L_δ ^ (-(1 / 2 : ℝ)))
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add h1m h2) hCb
  refine hcomb.trans_eq (by ring)

/-- **Pillar A2 (Continuous Large-`Λ` Corollary 2, `T_2` independent of `κ₀`):**
Under `RiemannHypothesis`, `∃ T_2` (independent of `κ₀`) such that for every `0 < κ₀ < 1/2`,
`∃ C_2 > 0` with `P_cont T {t | V < W_delta δ t} ≤ C_2 * (L_delta δ)^(-1/2) * exp(-V² / L_delta δ)`. -/
theorem large_lambda_cor2_cont :
    ∃ T_2 : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T_2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 →
        ∃ C_2 : ℝ, 0 < C_2 ∧
          (RiemannHypothesis → ∀ {T δ V : ℝ}, T_2 ≤ T →
            (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
            κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
            P_cont T {t | V < W_delta δ t} ≤
              C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) := by
  obtain ⟨C_big, hCbig, hWbig⟩ := W_delta_le_x_big
  obtain ⟨C_mv1, hC1, hmv1⟩ := bfh_lemma24_cont_moment
  obtain ⟨C_mv2, hC2, hmv2⟩ := bfh_lemma24_sq_cont_moment
  refine ⟨Real.exp (Real.exp (Real.exp 200)), le_rfl, fun {κ₀} hκ0 _ => ?_⟩
  set C_sm : ℝ := C_big + 18 * (10 ^ 8 : ℝ)
  set L_cut : ℝ := max (10 ^ 6 : ℝ) (4 * C_sm / κ₀)
  have hCsm_pos : 0 < C_sm := by dsimp only [C_sm]; linarith
  have h1mr : 0 < 1 - Real.exp (-(3 / 2 : ℝ) * κ₀) := by
    have : Real.exp (-(3 / 2 : ℝ) * κ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  set C_2 : ℝ := max (Real.sqrt L_cut * Real.exp (L_cut / 4))
    (100 * (1 + C_mv1) + 100 * (1 + C_mv2) +
      (108 * Real.exp (4 * 10 ^ 8) * (Real.exp C_sm / (1 - Real.exp (-(3 / 2 : ℝ) * κ₀))) + 108))
  refine ⟨C_2, by dsimp only [C_2]; positivity, fun hRH {T δ V} hT hδ_lb hδ_ub hV_lo hV_hi => ?_⟩
  obtain ⟨hT_pos, hLT_pos, _, _, hL2_huge, _, hL2_31, _, _, _, hx2, _⟩ := large_lambda_tower_L3 hT
  have ht_self : T ∈ Set.Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  obtain ⟨hδ_pos, _, _, _, hZ1, hLδ_le, _⟩ := large_lambda_Z_and_err_le hT hδ_lb hδ_ub ht_self
  have hLδ_half : 1 / 2 ≤ L_delta δ := by
    unfold L_delta; have h2 : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
    linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
  have hLδ_pos : 0 < L_delta δ := by linarith
  have hV_nn : 0 ≤ V := le_trans (by positivity) hV_lo
  by_cases hsmall : L_delta δ ≤ L_cut
  · have htriv := cor2_small_Ldelta_triv (cor2_P_cont_le_one hT_pos {t | V < W_delta δ t}) hLδ_half hsmall hV_nn hV_hi
    exact htriv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hLδ_pos.le _)) (Real.exp_pos _).le)
  · push Not at hsmall
    have hLδ_big : (10 ^ 6 : ℝ) ≤ L_delta δ := (le_max_left _ _).trans hsmall.le
    have hV_sub : (3 / 4 : ℝ) * V ≤ V - C_sm := by
      have h2' : 4 * C_sm ≤ L_delta δ * κ₀ := (div_le_iff₀ hκ0).mp ((le_max_right _ _).trans hsmall.le)
      linarith only [h2', hV_lo]
    have hV_sub_nn : 0 ≤ V - C_sm := by nlinarith only [hV_sub, hV_nn]
    set S₀ := primeIoc (10 ^ 8 : ℝ) (x_big T)
    set Q_set := primeIoc (10 ^ 8 : ℝ) (Real.sqrt (x_big T))
    set P_gt : ℝ → ℂ := fun t => ∑ p ∈ S₀, c_prime (x_big T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    set Q_gt : ℝ → ℂ := fun t => ∑ p ∈ Q_set, c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    set Y := primeBlockSum S₀ (cor2V T δ) (cor2W T δ)
    set K := ⌊10 * L_delta δ - (V - C_sm)⌋₊ + 1
    have hK_le : K ≤ ⌊10 * L_delta δ⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono (by linarith only [hV_sub_nn])) 1
    have hcover : {t ∈ Set.Icc T (2 * T) | V < W_delta δ t} ⊆
        {t ∈ Set.Icc T (2 * T) | t ∈ {t | 5 * L_delta δ < ‖P_gt t‖} ∪ ({t | 5 * L_delta δ < ‖Q_gt t‖} ∪
          ⋃ k ∈ Finset.range K, {t | Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1)})} := by
      intro t ⟨ht, hVW⟩; refine ⟨ht, ?_⟩
      rcases cor2_subset_union_bins hT hδ_lb hδ_ub (fun s hs => hWbig hRH hT hδ_lb hδ_ub hs) t ht hVW with h1 | h2 | ⟨k, hk, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, h3⟩))
    have hP_le : P_cont T {t | V < W_delta δ t} ≤
        P_cont T {t | 5 * L_delta δ < ‖P_gt t‖} + P_cont T {t | 5 * L_delta δ < ‖Q_gt t‖} +
        ∑ k ∈ Finset.range K, P_cont T {t | Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1)} := by
      have h1 : P_cont T {t | V < W_delta δ t} ≤
          P_cont T ({t | 5 * L_delta δ < ‖P_gt t‖} ∪ ({t | 5 * L_delta δ < ‖Q_gt t‖} ∪
            ⋃ k ∈ Finset.range K, {t | Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1)})) := by
        unfold P_cont
        exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (by
          have hfin : volume (Set.Icc T (2 * T)) < ⊤ := by simp [Real.volume_Icc]
          exact ne_of_lt (lt_of_le_of_lt (measure_mono (fun _ h => h.1)) hfin)) (measure_mono hcover)) (by positivity)
      set Ubins : Set ℝ := ⋃ k ∈ Finset.range K, {t | Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1)}
      have h2 := P_cont_union_le hT_pos {t | 5 * L_delta δ < ‖P_gt t‖} ({t | 5 * L_delta δ < ‖Q_gt t‖} ∪ Ubins)
      have h3 := P_cont_union_le hT_pos {t | 5 * L_delta δ < ‖Q_gt t‖} Ubins
      have h4 := P_cont_union_finset hT_pos (Finset.range K)
        (fun k => {t | Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1)})
      linarith only [h1, h2, h3, h4]
    set q := ⌊L_delta δ⌋₊
    set B₁ := ⌊x_big T⌋₊
    have hB1 : 1 ≤ B₁ := Nat.le_floor (by push_cast; linarith only [hx2])
    have hB2q_le_T : ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ T := by
      have hq_le : q ≤ ⌊100 * L_2 T⌋₊ := Nat.floor_mono (by linarith only [hLδ_le, hLδ_pos])
      have h1 : ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ ((B₁ ^ (2 * ⌊100 * L_2 T⌋₊) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right hB1 (by omega)
      have hLT1 : 1 ≤ L_T T := by
        have h2' : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num : 1 ≤ 31)
        linarith only [hL2_huge, h2', hL2_31]
      exact (h1.trans (xbig_pow_2q_le_div_L4 hT)).trans (div_le_self hT_pos.le (one_le_pow₀ hLT1))
    have hBq_le_T : ((B₁ ^ q : ℕ) : ℝ) ≤ T :=
      (by exact_mod_cast Nat.pow_le_pow_right hB1 (by omega : q ≤ 2 * q) : ((B₁ ^ q : ℕ) : ℝ) ≤ ((B₁ ^ (2 * q) : ℕ) : ℝ)).trans hB2q_le_T
    have hcF : ∀ (s : Finset ℕ) (g : ℕ → ℂ) (k : ℕ → ℕ), (∀ p ∈ s, 1 ≤ k p) →
        Continuous (fun t : ℝ => ∑ p ∈ s, g p * (k p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := fun s g k hs => by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons p u _ ih =>
        simp_rw [Finset.sum_cons]
        have hne : (k p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hs p (Finset.mem_cons_self p u); omega)
        have heq : (fun t : ℝ => g p * (k p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) =
            fun t : ℝ => g p * Complex.exp (Complex.log (k p : ℂ) * (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
          ext t; rw [Complex.cpow_def_of_ne_zero hne]
        exact (show Continuous (fun t : ℝ => g p * (k p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) by
          rw [heq]; fun_prop).add (ih fun r hr => hs r (Finset.mem_cons_of_mem hr))
    have htail_P : P_cont T {t | 5 * L_delta δ < ‖P_gt t‖} ≤
        100 * (1 + C_mv1) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by
      have hcP : Continuous (fun t => ‖P_gt t‖ ^ (2 * q)) :=
        (hcF S₀ _ id fun p hp => (primeIoc_prime _ _ p hp).one_le).norm.pow (2 * q)
      have hmk : P_cont T {t | 5 * L_delta δ < ‖P_gt t‖} ≤ E_cont T (fun t => ‖P_gt t‖ ^ (2 * q)) / (5 * L_delta δ) ^ (2 * q) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := cor2_P_cont_mul_le_E_cont hT_pos (f := fun t => ‖P_gt t‖ ^ (2 * q))
          (hcP.continuousOn.integrableOn_Icc) (fun t => by positivity)
          (E := {t | 5 * L_delta δ < ‖P_gt t‖})
          (measurableSet_lt measurable_const (hcF S₀ _ id fun p hp => (primeIoc_prime _ _ p hp).one_le).norm.measurable)
          (c := (5 * L_delta δ) ^ (2 * q)) (fun t ht => pow_le_pow_left₀ (by positivity) ht.le (2 * q))
        linarith only [h1]
      have hm1 := hmv1 (primeIoc_prime (10 ^ 8 : ℝ) (x_big T)) hB1 (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        (c_prime (x_big T) δ) hT_pos (q := q)
      have hfac : 1 + C_mv1 * ((B₁ ^ q : ℕ) : ℝ) / T ≤ 1 + C_mv1 := by
        rw [mul_div_assoc]; nlinarith only [hC1, (div_le_one hT_pos).mpr hBq_le_T]
      have hvar : ∑ p ∈ S₀, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) ≤ 2 * L_delta δ := by
        have hsub : S₀ ⊆ primeSet (x_big T) := fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(primeIoc_prime _ _ p hp).two_le,
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩, primeIoc_prime _ _ p hp⟩
        have hv := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (variance_x_big_le hT hδ_lb hδ_ub)
        linarith only [hv, hLδ_big]
      have hrat := cor2_tail_markov_ratio_le hLδ_big hV_hi hV_nn (Finset.sum_nonneg fun _ _ => by positivity) hvar
      have hE_le : E_cont T (fun t => ‖P_gt t‖ ^ (2 * q)) ≤
          (1 + C_mv1) * ((Nat.factorial q : ℝ) * (∑ p ∈ S₀, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ^ q) :=
        hm1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hfac (by positivity))
      calc P_cont T {t | 5 * L_delta δ < ‖P_gt t‖}
          ≤ ((1 + C_mv1) * ((Nat.factorial q : ℝ) * (∑ p ∈ S₀, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ^ q)) / (5 * L_delta δ) ^ (2 * q) :=
            hmk.trans (div_le_div_of_nonneg_right hE_le (by positivity))
        _ = (1 + C_mv1) * (((Nat.factorial q : ℝ) * (∑ p ∈ S₀, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ^ q) / (5 * L_delta δ) ^ (2 * q)) := by ring
        _ ≤ (1 + C_mv1) * (100 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = 100 * (1 + C_mv1) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by ring
    have htail_Q : P_cont T {t | 5 * L_delta δ < ‖Q_gt t‖} ≤
        100 * (1 + C_mv2) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by
      have hcQ : Continuous (fun t => ‖Q_gt t‖ ^ (2 * q)) :=
        (hcF Q_set _ (fun p => p ^ 2) fun p hp => Nat.pow_pos (primeIoc_prime _ _ p hp).pos).norm.pow (2 * q)
      have hmk : P_cont T {t | 5 * L_delta δ < ‖Q_gt t‖} ≤ E_cont T (fun t => ‖Q_gt t‖ ^ (2 * q)) / (5 * L_delta δ) ^ (2 * q) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := cor2_P_cont_mul_le_E_cont hT_pos (f := fun t => ‖Q_gt t‖ ^ (2 * q))
          (hcQ.continuousOn.integrableOn_Icc) (fun t => by positivity)
          (E := {t | 5 * L_delta δ < ‖Q_gt t‖})
          (measurableSet_lt measurable_const (hcF Q_set _ (fun p => p ^ 2) fun p hp => Nat.pow_pos (primeIoc_prime _ _ p hp).pos).norm.measurable)
          (c := (5 * L_delta δ) ^ (2 * q)) (fun t ht => pow_le_pow_left₀ (by positivity) ht.le (2 * q))
        linarith only [h1]
      have hQB : ∀ p ∈ Q_set, p ≤ B₁ := fun p hp => by
        have hpsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
          le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
        exact Nat.le_floor (hpsq.trans (by rw [Real.sqrt_le_left (by linarith)]; nlinarith))
      have hm2 := hmv2 (primeIoc_prime _ _) hB1 hQB (c_primeSq (x_big T) δ) hT_pos (q := q)
      have hfac : 1 + C_mv2 * ((B₁ ^ (2 * q) : ℕ) : ℝ) / T ≤ 1 + C_mv2 := by
        rw [mul_div_assoc]; nlinarith only [hC2, (div_le_one hT_pos).mpr hB2q_le_T]
      have hvar : ∑ p ∈ Q_set, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 2 * L_delta δ := by
        have hsub : Q_set ⊆ primeIoc 100 (Real.sqrt (x_big T)) := fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.floor_mono (by norm_num))
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩,
            primeIoc_prime _ _ p hp⟩
        have hv := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (variance_Q_sq_gt_le (M := 100) (by norm_num) hx2 hδ_pos hZ1)
        linarith only [hv, hLδ_big]
      have hrat := cor2_tail_markov_ratio_le hLδ_big hV_hi hV_nn (Finset.sum_nonneg fun _ _ => by positivity) hvar
      have hE_le : E_cont T (fun t => ‖Q_gt t‖ ^ (2 * q)) ≤
          (1 + C_mv2) * ((Nat.factorial q : ℝ) * (∑ p ∈ Q_set, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) :=
        hm2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hfac (by positivity))
      calc P_cont T {t | 5 * L_delta δ < ‖Q_gt t‖}
          ≤ ((1 + C_mv2) * ((Nat.factorial q : ℝ) * (∑ p ∈ Q_set, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)) / (5 * L_delta δ) ^ (2 * q) :=
            hmk.trans (div_le_div_of_nonneg_right hE_le (by positivity))
        _ = (1 + C_mv2) * (((Nat.factorial q : ℝ) * (∑ p ∈ Q_set, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) / (5 * L_delta δ) ^ (2 * q)) := by ring
        _ ≤ (1 + C_mv2) * (100 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = 100 * (1 + C_mv2) * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by ring
    have hbins : ∑ k ∈ Finset.range K, P_cont T {t | Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1)} ≤
        (108 * Real.exp (4 * 10 ^ 8) * (Real.exp C_sm / (1 - Real.exp (-(3 / 2 : ℝ) * κ₀))) + 108) *
          (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by
      refine (Finset.sum_le_sum fun k hk => ?_).trans
        (sum_bins_assemble (by norm_num) hκ0 hL2_huge hLδ_pos hLδ_le hV_lo hV_hi hCsm_pos.le hV_sub hK_le)
      have hk_le : (k : ℝ) ≤ 10 * L_delta δ - (V - C_sm) := by
        have hlt : k ≤ ⌊10 * L_delta δ - (V - C_sm)⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact (by exact_mod_cast hlt : (k : ℝ) ≤ (⌊10 * L_delta δ - (V - C_sm)⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith only [hV_hi, hCsm_pos, hLδ_pos]))
      exact cor2_single_bin_cont hT hδ_lb hδ_ub hLδ_big (add_nonneg hV_sub_nn (Nat.cast_nonneg k)) (by linarith only [hk_le])
    have hC_ge : 100 * (1 + C_mv1) + 100 * (1 + C_mv2) +
        (108 * Real.exp (4 * 10 ^ 8) * (Real.exp C_sm / (1 - Real.exp (-(3 / 2 : ℝ) * κ₀))) + 108) ≤ C_2 :=
      le_max_right _ _
    have htot := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ)))) (Real.exp_pos (-V ^ 2 / L_delta δ)).le
    linarith only [hP_le, htail_P, htail_Q, hbins, htot]

/-- **Pillar A2 (Discrete RH Large-`Λ` Corollary 2, `T_2` independent of `κ₀`):**
Under `RiemannHypothesis`, `∃ T_2` (independent of `κ₀`) such that for every `0 < κ₀ < 1/2`,
`∃ C_2 > 0` with `P_disc T {t | V < W_delta δ t} ≤ C_2 * (L_delta δ)^(-1/2) * exp(-V² / L_delta δ)`. -/
theorem large_lambda_cor2_disc :
    ∃ T_2 : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T_2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 →
        ∃ C_2 : ℝ, 0 < C_2 ∧
          (RiemannHypothesis → ∀ {T δ V : ℝ}, T_2 ≤ T →
            (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
            κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
            P_disc T {t | V < W_delta δ t} ≤
              C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) := by
  obtain ⟨C_big, hCbig, hWbig⟩ := W_delta_le_x_big
  obtain ⟨C_d1, T_d1, hCd1, _, hdisc1⟩ := bfh_lemma24_disc_moment
  obtain ⟨C_d2, T_d2, hCd2, _, hdisc2⟩ := bfh_lemma24_sq_disc_moment
  obtain ⟨C_bin, T_bin, hCbin, hTbin, hbin⟩ := cor2_single_bin_disc_RH
  set T_2 : ℝ := max T_bin (max T_d1 T_d2)
  refine ⟨T_2, hTbin.trans (le_max_left _ _), fun {κ₀} hκ0 _ => ?_⟩
  set C_sm : ℝ := C_big + 18 * (10 ^ 8 : ℝ)
  set L_cut : ℝ := max (10 ^ 6 : ℝ) (4 * C_sm / κ₀)
  have hCsm_pos : 0 < C_sm := by dsimp only [C_sm]; linarith
  have h1mr : 0 < 1 - Real.exp (-(3 / 2 : ℝ) * κ₀) := by
    have : Real.exp (-(3 / 2 : ℝ) * κ₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  set C_2 : ℝ := max (Real.sqrt L_cut * Real.exp (L_cut / 4))
    (100 * C_d1 + 100 * C_d2 +
      (C_bin * Real.exp (4 * 10 ^ 8) * (Real.exp C_sm / (1 - Real.exp (-(3 / 2 : ℝ) * κ₀))) + C_bin))
  refine ⟨C_2, by dsimp only [C_2]; positivity, fun hRH {T δ V} hT hδ_lb hδ_ub hV_lo hV_hi => ?_⟩
  have hTbin_T : T_bin ≤ T := (le_max_left _ _).trans hT
  have hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T := hTbin.trans hTbin_T
  have hTd1 : T_d1 ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTd2 : T_d2 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  obtain ⟨hT_pos, hLT_pos, _, _, hL2_huge, _, hL2_31, _, _, _, hx2, _⟩ := large_lambda_tower_L3 hT200
  have ht_self : T ∈ Set.Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  obtain ⟨hδ_pos, _, _, _, hZ1, hLδ_le, _⟩ := large_lambda_Z_and_err_le hT200 hδ_lb hδ_ub ht_self
  have hLδ_half : 1 / 2 ≤ L_delta δ := by
    unfold L_delta; have h2 : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith)
    linarith [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
  have hLδ_pos : 0 < L_delta δ := by linarith
  have hV_nn : 0 ≤ V := le_trans (by positivity) hV_lo
  by_cases hsmall : L_delta δ ≤ L_cut
  · have htriv := cor2_small_Ldelta_triv (cor2_P_disc_le_one T {t | V < W_delta δ t}) hLδ_half hsmall hV_nn hV_hi
    exact htriv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hLδ_pos.le _)) (Real.exp_pos _).le)
  · push Not at hsmall
    have hLδ_big : (10 ^ 6 : ℝ) ≤ L_delta δ := (le_max_left _ _).trans hsmall.le
    have hV_sub : (3 / 4 : ℝ) * V ≤ V - C_sm := by
      have h2' : 4 * C_sm ≤ L_delta δ * κ₀ := (div_le_iff₀ hκ0).mp ((le_max_right _ _).trans hsmall.le)
      linarith only [h2', hV_lo]
    have hV_sub_nn : 0 ≤ V - C_sm := by nlinarith only [hV_sub, hV_nn]
    set S₀ := primeIoc (10 ^ 8 : ℝ) (x_big T)
    set Q_set := primeIoc (10 ^ 8 : ℝ) (Real.sqrt (x_big T))
    set P_gt : ℝ → ℂ := fun t => ∑ p ∈ S₀, c_prime (x_big T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    set Q_gt : ℝ → ℂ := fun t => ∑ p ∈ Q_set, c_primeSq (x_big T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    set Y := primeBlockSum S₀ (cor2V T δ) (cor2W T δ)
    set K := ⌊10 * L_delta δ - (V - C_sm)⌋₊ + 1
    have hK_le : K ≤ ⌊10 * L_delta δ⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono (by linarith only [hV_sub_nn])) 1
    have hP_le : P_disc T {t | V < W_delta δ t} ≤
        P_disc T {t | 5 * L_delta δ < ‖P_gt t‖} + P_disc T {t | 5 * L_delta δ < ‖Q_gt t‖} +
        ∑ k ∈ Finset.range K, P_disc T {t | Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1)} := by
      have h1 : P_disc T {t | V < W_delta δ t} ≤
          P_disc T ({t | 5 * L_delta δ < ‖P_gt t‖} ∪ ({t | 5 * L_delta δ < ‖Q_gt t‖} ∪
            ⋃ k ∈ Finset.range K, {t | Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1)})) := by
        unfold P_disc
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
        intro ρ hρ
        obtain ⟨hρZ, hVW⟩ := Finset.mem_filter.mp hρ
        have hρ' := (Set.Finite.mem_toFinset (Zeta23.zerosIn_finite T (2 * T))).mp hρZ
        have hht : ρ.im ∈ Set.Icc T (2 * T) := ⟨hρ'.2.1.le, hρ'.2.2⟩
        simp only [Finset.mem_filter]; refine ⟨hρZ, ?_⟩
        rcases cor2_subset_union_bins hT200 hδ_lb hδ_ub (fun s hs => hWbig hRH hT200 hδ_lb hδ_ub hs) ρ.im hht hVW with h1 | h2 | ⟨k, hk, h3⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, h3⟩))
      set Ubins : Set ℝ := ⋃ k ∈ Finset.range K, {t | Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1)}
      have h2 := P_disc_union_le T {t | 5 * L_delta δ < ‖P_gt t‖} ({t | 5 * L_delta δ < ‖Q_gt t‖} ∪ Ubins)
      have h3 := P_disc_union_le T {t | 5 * L_delta δ < ‖Q_gt t‖} Ubins
      have h4 := P_disc_union_finset T (Finset.range K)
        (fun k => {t | Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1)})
      linarith only [h1, h2, h3, h4]
    set q := ⌊L_delta δ⌋₊
    set B₁ := ⌊x_big T⌋₊
    have hB1 : 1 ≤ B₁ := Nat.le_floor (by push_cast; linarith only [hx2])
    have hB1_2 : 2 ≤ B₁ := Nat.le_floor (by push_cast; exact hx2)
    have hq_pos : 1 ≤ q := Nat.le_floor (by push_cast; linarith only [hLδ_big])
    have hB2q_len : ((B₁ ^ (2 * q) : ℕ) : ℝ) * (Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ T := by
      have hq_le : q ≤ ⌊100 * L_2 T⌋₊ := Nat.floor_mono (by linarith only [hLδ_le, hLδ_pos])
      have hdiv : ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ T / (L_T T) ^ 4 :=
        (by exact_mod_cast Nat.pow_le_pow_right hB1 (by omega) : ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ ((B₁ ^ (2 * ⌊100 * L_2 T⌋₊) : ℕ) : ℝ)).trans
          (xbig_pow_2q_le_div_L4 hT200)
      have hLT4 : 4 ≤ L_T T := by
        have h2' : L_2 T ≤ (L_2 T) ^ 31 := by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge]) (by norm_num : 1 ≤ 31)
        linarith only [hL2_huge, h2', hL2_31]
      have hX1 : (1 : ℝ) ≤ ((B₁ ^ (2 * q) : ℕ) : ℝ) := by exact_mod_cast one_le_pow₀ hB1
      have hT1 : (1 : ℝ) ≤ T := by
        have := Real.add_one_le_exp (Real.exp (Real.exp 200)); have := Real.exp_pos (Real.exp 200); linarith
      have hX_le_T : ((B₁ ^ (2 * q) : ℕ) : ℝ) ≤ T := hdiv.trans (div_le_self hT_pos.le (one_le_pow₀ (by linarith)))
      have hlogXT : Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T) ≤ 2 * L_T T := by
        rw [Real.log_mul (by linarith) hT_pos.ne']
        have := Real.log_le_log (by linarith) hX_le_T; unfold L_T at *; linarith
      have hlogXT_nn : 0 ≤ Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T) := Real.log_nonneg (by nlinarith only [hX1, hT1])
      have hsq : (Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2 ≤ 4 * (L_T T) ^ 2 := by
        have hp2 := pow_le_pow_left₀ hlogXT_nn hlogXT 2; linarith only [hp2]
      calc ((B₁ ^ (2 * q) : ℕ) : ℝ) * (Real.log (((B₁ ^ (2 * q) : ℕ) : ℝ) * T)) ^ 2
          ≤ (T / (L_T T) ^ 4) * (4 * (L_T T) ^ 2) := mul_le_mul hdiv hsq (sq_nonneg _) (by positivity)
        _ = T * (4 / (L_T T) ^ 2) := by field_simp [hLT_pos.ne']
        _ ≤ T * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by nlinarith only [hLT4])) hT_pos.le
        _ = T := mul_one T
    have hBq_len : ((B₁ ^ q : ℕ) : ℝ) * (Real.log (((B₁ ^ q : ℕ) : ℝ) * T)) ^ 2 ≤ T := by
      have hleR : ((B₁ ^ q : ℕ) : ℝ) ≤ ((B₁ ^ (2 * q) : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right hB1 (by omega)
      have hX1 : (1 : ℝ) ≤ ((B₁ ^ q : ℕ) : ℝ) := by exact_mod_cast one_le_pow₀ hB1
      have hT1 : (1 : ℝ) ≤ T := by
        have := Real.add_one_le_exp (Real.exp (Real.exp 200)); have := Real.exp_pos (Real.exp 200); linarith
      have hlog_le := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hleR hT_pos.le)
      exact (mul_le_mul hleR (pow_le_pow_left₀ (Real.log_nonneg (by nlinarith only [hX1, hT1])) hlog_le 2) (sq_nonneg _) (Nat.cast_nonneg _)).trans hB2q_len
    have htail_P : P_disc T {t | 5 * L_delta δ < ‖P_gt t‖} ≤
        100 * C_d1 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by
      have hmk : P_disc T {t | 5 * L_delta δ < ‖P_gt t‖} ≤ E_disc T (fun t => ‖P_gt t‖ ^ (2 * q)) / (5 * L_delta δ) ^ (2 * q) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := cor2_P_disc_mul_le_E_disc T (f := fun t => ‖P_gt t‖ ^ (2 * q)) (fun _ => by positivity)
          (E := {t | 5 * L_delta δ < ‖P_gt t‖}) (c := (5 * L_delta δ) ^ (2 * q))
          (fun _ ht => pow_le_pow_left₀ (by positivity) ht.le (2 * q))
        linarith only [h1]
      have hm1 := hdisc1 hRH (primeIoc_prime (10 ^ 8 : ℝ) (x_big T)) hB1 (fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        (c_prime (x_big T) δ) hTd1 (hB1_2.trans (Nat.le_self_pow (by omega) B₁)) hBq_len
      have hvar : ∑ p ∈ S₀, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ) ≤ 2 * L_delta δ := by
        have hsub : S₀ ⊆ primeSet (x_big T) := fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(primeIoc_prime _ _ p hp).two_le,
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩, primeIoc_prime _ _ p hp⟩
        have hv := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (variance_x_big_le hT200 hδ_lb hδ_ub)
        linarith only [hv, hLδ_big]
      have hrat := cor2_tail_markov_ratio_le hLδ_big hV_hi hV_nn (Finset.sum_nonneg fun _ _ => by positivity) hvar
      calc P_disc T {t | 5 * L_delta δ < ‖P_gt t‖}
          ≤ (C_d1 * ((Nat.factorial q : ℝ) * (∑ p ∈ S₀, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ^ q)) / (5 * L_delta δ) ^ (2 * q) :=
            hmk.trans (div_le_div_of_nonneg_right (by rw [← mul_assoc]; exact hm1) (by positivity))
        _ = C_d1 * (((Nat.factorial q : ℝ) * (∑ p ∈ S₀, ‖c_prime (x_big T) δ p‖ ^ 2 / (p : ℝ)) ^ q) / (5 * L_delta δ) ^ (2 * q)) := by ring
        _ ≤ C_d1 * (100 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) := mul_le_mul_of_nonneg_left hrat hCd1.le
        _ = 100 * C_d1 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by ring
    have htail_Q : P_disc T {t | 5 * L_delta δ < ‖Q_gt t‖} ≤
        100 * C_d2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by
      have hmk : P_disc T {t | 5 * L_delta δ < ‖Q_gt t‖} ≤ E_disc T (fun t => ‖Q_gt t‖ ^ (2 * q)) / (5 * L_delta δ) ^ (2 * q) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := cor2_P_disc_mul_le_E_disc T (f := fun t => ‖Q_gt t‖ ^ (2 * q)) (fun _ => by positivity)
          (E := {t | 5 * L_delta δ < ‖Q_gt t‖}) (c := (5 * L_delta δ) ^ (2 * q))
          (fun _ ht => pow_le_pow_left₀ (by positivity) ht.le (2 * q))
        linarith only [h1]
      have hQB : ∀ p ∈ Q_set, p ≤ B₁ := fun p hp => by
        have hpsq : (p : ℝ) ≤ Real.sqrt (x_big T) :=
          le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le (Real.sqrt_nonneg _))
        exact Nat.le_floor (hpsq.trans (by rw [Real.sqrt_le_left (by linarith)]; nlinarith))
      have hm2 := hdisc2 hRH (primeIoc_prime _ _) hB1 hQB (c_primeSq (x_big T) δ)
        hTd2 (hB1_2.trans (Nat.le_self_pow (by omega) B₁)) hB2q_len
      have hvar : ∑ p ∈ Q_set, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ 2 * L_delta δ := by
        have hsub : Q_set ⊆ primeIoc 100 (Real.sqrt (x_big T)) := fun p hp =>
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.floor_mono (by norm_num))
            (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩,
            primeIoc_prime _ _ p hp⟩
        have hv := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
          (variance_Q_sq_gt_le (M := 100) (by norm_num) hx2 hδ_pos hZ1)
        linarith only [hv, hLδ_big]
      have hrat := cor2_tail_markov_ratio_le hLδ_big hV_hi hV_nn (Finset.sum_nonneg fun _ _ => by positivity) hvar
      calc P_disc T {t | 5 * L_delta δ < ‖Q_gt t‖}
          ≤ (C_d2 * ((Nat.factorial q : ℝ) * (∑ p ∈ Q_set, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q)) / (5 * L_delta δ) ^ (2 * q) :=
            hmk.trans (div_le_div_of_nonneg_right (by rw [← mul_assoc]; exact hm2) (by positivity))
        _ = C_d2 * (((Nat.factorial q : ℝ) * (∑ p ∈ Q_set, ‖c_primeSq (x_big T) δ p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) / (5 * L_delta δ) ^ (2 * q)) := by ring
        _ ≤ C_d2 * (100 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) := mul_le_mul_of_nonneg_left hrat hCd2.le
        _ = 100 * C_d2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by ring
    have hbins : ∑ k ∈ Finset.range K, P_disc T {t | Y t ∈ Set.Icc (V - C_sm + (k : ℝ)) (V - C_sm + (k : ℝ) + 1)} ≤
        (C_bin * Real.exp (4 * 10 ^ 8) * (Real.exp C_sm / (1 - Real.exp (-(3 / 2 : ℝ) * κ₀))) + C_bin) *
          (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) := by
      refine (Finset.sum_le_sum fun k hk => ?_).trans
        (sum_bins_assemble hCbin.le hκ0 hL2_huge hLδ_pos hLδ_le hV_lo hV_hi hCsm_pos.le hV_sub hK_le)
      have hk_le : (k : ℝ) ≤ 10 * L_delta δ - (V - C_sm) := by
        have hlt : k ≤ ⌊10 * L_delta δ - (V - C_sm)⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact (by exact_mod_cast hlt : (k : ℝ) ≤ (⌊10 * L_delta δ - (V - C_sm)⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith only [hV_hi, hCsm_pos, hLδ_pos]))
      exact hbin hRH hTbin_T hδ_lb hδ_ub hLδ_big (add_nonneg hV_sub_nn (Nat.cast_nonneg k)) (by linarith only [hk_le])
    have hC_ge : 100 * C_d1 + 100 * C_d2 +
        (C_bin * Real.exp (4 * 10 ^ 8) * (Real.exp C_sm / (1 - Real.exp (-(3 / 2 : ℝ) * κ₀))) + C_bin) ≤ C_2 :=
      le_max_right _ _
    have htot := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hLδ_pos.le (-(1 / 2 : ℝ)))) (Real.exp_pos (-V ^ 2 / L_delta δ)).le
    linarith only [hP_le, htail_P, htail_Q, hbins, htot]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Pillar A2 `large_lambda_cor2_cont` at `κ₀ = 1/4` yields `C_2 > 0`. -/
example : ∃ C_2 : ℝ, 0 < C_2 := by
  obtain ⟨_, _, hκ⟩ := large_lambda_cor2_cont
  obtain ⟨C_2, hC, _⟩ := hκ (κ₀ := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨C_2, hC⟩

end MicroWindow.LargeLambda
