/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.MergedClumps.Main
import MultiscaleBulk.Bulk.Main
import MultiscaleBulk.OptHarper.Main
import MicroWindow.Main.Main
import Mathlib.Tactic

/-!
# All Isolated `0`-`BLD` `m ≥ 1` Clumps Down to `L_T^{-2} exp(-C L_2 / L_3)` (`IsolatedZeroBLDClumps`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `whitney_square_box_hin_bound`: unconditional Whitney square-box interior bound
   `(1/2) ∑_{γ ∈ S} log(((a_j + b)² + (u - γ)²) / (a_j² + (u - γ)²)) ≤ 4 λ b` at
   `a_j = m / (4 λ)` (`α_j = π m / (2 λ L_T)`), compressing `exp(2 m log m)` down to `exp(O(m))`
   with ZERO `BLD` assumptions.
2. `isolated_unit_clump_measure_and_ccm`: combines `B25MultiscaleBulk.rh_ccm_short_interval_zero_count`
   (`m ≤ 2 C_CCM L_T / L_2`), `B22MergedClumps.merged_clump_hadamard_vertical_shift`, and
   `B22MergedClumps.eventA_eventB_hl_measure_bound` (`F141Main` Event A + unconditional Hardy–Littlewood
   Event B) to bound EVERY unit-width isolated `m`-clump (`m ≥ 4`) by
   `exp(-(2/3)(m log m - c0_had * m + π - 1)) * (C_1 α₀^{-1/4} + 350 log T)`.
3. `isolated_zero_bld_all_m_clumps_closure`: closes ALL isolated `0`-`BLD` `m ≥ 1` clumps down to
   `η_e ≤ L_T^{-2} exp(-C L_2 / L_3)` by splitting at `m_split = C_split L_2 / L_3`:
   - Regime I (`1 ≤ m ≤ m_split`): Whitney compression `exp(C_W m) L_T √η_e ≤ exp(-(C_iso/4) L_2 / L_3) → 0`;
   - Regime II (`m_split < m ≤ 2 C_CCM L_T / L_2`): automatic RH + `companion` + `HL` + `CCM` kill
     `exp(C_W m) L_T² (vol(S_m)/T)^{1/2} ≤ exp(-m)` (summable across all `m > m_split` with ZERO budget cap!).
4. `isolated_and_merged_zero_bld_unified_closure`: clean composition with `B22MergedClumps` (`785`
   Thms. 1A–1B), simultaneously closing isolated `m ≥ 1` clumps (`L_T^{-2} exp(-C L_2 / L_3)`) and
   arbitrary non-isolated/merged `0`-`BLD` clumps (`L_T^{-2} exp(-C L_2^{4/5} L_3^{4/5})`, separated
   `L_T^{-1} exp(-C L_2^{5/6} L_3)`, non-adaptive `L_T^{-1/4} exp(-C L_2^{2/3} L_3^2)`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptHarper
open ZeroHardGapAH.MergedClumps
open ZeroHardGapAH.ParityLipschitz
open ZeroHardGapAH.PureAHBase
open MicroWindow.Main

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-! ## 1. Unconditional Whitney Square-Box Interior Bound (Zero `BLD`) -/

/-- **Unconditional Whitney Square-Box Interior Bound (`whitney_square_box_hin_bound`):**
For ANY finite clump `S : Finset ℝ` of `m = S.card ≥ 1` zeros (ZERO `BLD` or spacing assumptions),
setting Whitney depth `a_j = m / (4 * lam)` (`lam > 0`) unconditionally forces
`(1/2) ∑_{γ ∈ S} log(((a_j + b)² + (u - γ)²) / (a_j² + (u - γ)²)) ≤ 4 * lam * b` for all `u, b` (`b > 0`). -/
theorem whitney_square_box_hin_bound (S : Finset ℝ) (u lam b : ℝ)
    (hS : 0 < S.card) (hlam : 0 < lam) (hb : 0 < b) :
    let a_j : ℝ := (S.card : ℝ) / (4 * lam)
    (1 / 2 : ℝ) * ∑ γ ∈ S, Real.log (((a_j + b) ^ 2 + (u - γ) ^ 2) / (a_j ^ 2 + (u - γ) ^ 2)) ≤
      4 * lam * b := by
  intro a_j
  have hm_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
  have ha_pos : 0 < a_j := div_pos hm_pos (by linarith)
  have hterm : ∀ γ ∈ S,
      Real.log (((a_j + b) ^ 2 + (u - γ) ^ 2) / (a_j ^ 2 + (u - γ) ^ 2)) ≤ 2 * (b / a_j) := by
    intro γ _
    have hden : 0 < a_j ^ 2 + (u - γ) ^ 2 := by positivity
    have hnum : 0 < (a_j + b) ^ 2 + (u - γ) ^ 2 := by positivity
    have hrat : ((a_j + b) ^ 2 + (u - γ) ^ 2) / (a_j ^ 2 + (u - γ) ^ 2) ≤ (1 + b / a_j) ^ 2 := by
      rw [div_le_iff₀ hden]
      have h1 : (1 + b / a_j) ^ 2 = (a_j + b) ^ 2 / a_j ^ 2 := by field_simp [ha_pos.ne']
      rw [h1, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha_pos)]
      have hdiff : (a_j + b) ^ 2 * (a_j ^ 2 + (u - γ) ^ 2) -
          ((a_j + b) ^ 2 + (u - γ) ^ 2) * a_j ^ 2 = (2 * a_j * b + b ^ 2) * (u - γ) ^ 2 := by ring
      have hnn : 0 ≤ (2 * a_j * b + b ^ 2) * (u - γ) ^ 2 := by positivity
      linarith
    have hlog1 := Real.log_le_log (div_pos hnum hden) hrat
    have hlog2 : Real.log ((1 + b / a_j) ^ 2) = 2 * Real.log (1 + b / a_j) := by rw [Real.log_pow]; ring
    have hlog3 : Real.log (1 + b / a_j) ≤ b / a_j := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + b / a_j)]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hsimp : (1 / 2 : ℝ) * ((S.card : ℝ) * (2 * (b / a_j))) = 4 * lam * b := by
    dsimp only [a_j]; field_simp [hm_pos.ne', hlam.ne']
  linarith

/-! ## 2. Unit-Width Isolated `m`-Clump `companion` + `HL` + `CCM` Bound -/

private lemma c0_had_lt_five_halves : c0_had < 5 / 2 := by
  unfold c0_had
  have hsq2 : Real.sqrt 2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have he3 : (446 / 100 : ℝ) < Real.exp (3 / 2 : ℝ) := by
    have he1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq_e : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have h446 : (446 / 100 : ℝ) ^ 2 < (Real.exp (3 / 2 : ℝ)) ^ 2 := by
      rw [hsq_e]; nlinarith [pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 3 ≠ 0)]
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hprod : Real.pi * Real.sqrt 2 < Real.exp (3 / 2 : ℝ) := by nlinarith [Real.pi_pos, Real.sqrt_nonneg 2]
  have hlog := Real.log_lt_log (by positivity) hprod
  rw [Real.log_exp] at hlog; linarith

/-- **Unit-Width Isolated `m`-Clump Measure Bound & `CCM` Cap (`isolated_unit_clump_measure_and_ccm`):**
Under `RiemannHypothesis`, there exist `C_1, C_CCM > 0` and `T₁ ≥ 1000` such that for ALL `T ≥ T₁`:
1. Every unit-width interval `[u_L, u_L + α₀(T)] ⊆ [T, 2T]` obeys the `CCM` cap
   `(Zeta23.Ncount u_L (u_L + alpha0 T) : ℝ) ≤ 2 * C_CCM * (L_T T / L_2 T)`;
2. For EVERY `m : ℕ` (`4 ≤ m`, `2 m / L_T T ≤ 3/2`) and ANY measurable set `S ⊆ [T, 2T]` covered by
   unit-width `m`-clumps (each `u ∈ S` lies in some `[u_L, u_R] ⊆ [T, 2T]` with
   `unfoldedWidth T u_L u_R = 1` and `Zeta23.Ncount u_L u_R = m`):
   `(volume S).toReal / T ≤ exp(-(2/3)(m log m - c0_had * m + π - 1)) * (C_1 α₀(T)^{-1/4} + 350 log T)`. -/
theorem isolated_unit_clump_measure_and_ccm :
    ∃ C_1 C_CCM T₁ : ℝ, 0 < C_1 ∧ 0 < C_CCM ∧ 1000 ≤ T₁ ∧
      ∀ (_hRH : RiemannHypothesis) {T : ℝ}, T₁ ≤ T →
        (∀ u_L : ℝ, T ≤ u_L → u_L + alpha0 T ≤ 2 * T →
          (Zeta23.Ncount u_L (u_L + alpha0 T) : ℝ) ≤ 2 * C_CCM * (L_T T / L_2 T)) ∧
        (∀ {m : ℕ} {S : Set ℝ}, 4 ≤ m → 2 * (m : ℝ) / L_T T ≤ 3 / 2 →
          MeasurableSet S → S ⊆ Set.Icc T (2 * T) →
          (∀ u ∈ S, ∃ u_L u_R : ℝ, T ≤ u_L ∧ u_L < u_R ∧ u_R ≤ 2 * T ∧
            unfoldedWidth T u_L u_R = 1 ∧ Zeta23.Ncount u_L u_R = m ∧ u ∈ Set.Icc u_L u_R) →
          (MeasureTheory.volume S).toReal / T ≤
            Real.exp (-(2 / 3 : ℝ) * ((m : ℝ) * Real.log (m : ℝ) - c0_had * (m : ℝ) + Real.pi - 1)) *
              (C_1 * (alpha0 T) ^ (-(1 / 4 : ℝ)) + 350 * Real.log T)) := by
  obtain ⟨T_ccm, C_CCM, hTccm, hCCCM, hccm⟩ := rh_ccm_short_interval_zero_count
  obtain ⟨C_1, T_hl, hC1, hThl, hhl⟩ := eventA_eventB_hl_measure_bound (c := 2 * Real.pi) (by positivity)
  set T_cut : ℝ := max (max T_ccm T_hl) (Real.exp 16)
  have hTcut_ge : 1000 ≤ T_cut := le_trans hTccm (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_1, max 1 C_CCM, T_cut, hC1, lt_of_lt_of_le one_pos (le_max_left _ _), hTcut_ge,
    fun hRH {T} hT => ?_⟩
  have hT_ccm : T_ccm ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT_hl : T_hl ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT_e16 : Real.exp 16 ≤ T := le_trans (le_max_right _ _) hT
  have hT1000 : 1000 ≤ T := hTcut_ge.trans hT
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T T := L_T_pos hT_pi
  have hlogT_ge16 : 16 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) hT_e16
  have hLT_ge13 : 13 ≤ L_T T := by
    have hlog2pi : Real.log (2 * Real.pi) ≤ 3 := by
      have h1 : 2 * Real.pi ≤ Real.exp 3 := by
        have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he3 : (8 : ℝ) < Real.exp 3 := by
          rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
          nlinarith [sq_nonneg (Real.exp 1)]
        linarith [Real.pi_lt_four]
      simpa [Real.log_exp] using Real.log_le_log (by positivity) h1
    unfold L_T; rw [Real.log_div (by linarith) (by positivity)]; linarith
  have hα₀_le_half : alpha0 T ≤ 1 / 2 := by
    unfold alpha0; rw [div_le_iff₀ hLT]; linarith [Real.pi_lt_d2]
  have hL2_pos : 0 < L_2 T := L_2_pos (by linarith)
  constructor
  · intro u_L huL huR
    have hα₀_pos := alpha0_pos hT_pi
    have hc := hccm hRH hT_ccm (t := u_L) (h := alpha0 T) (by linarith) (by linarith)
      hα₀_pos.le (by linarith)
    have hmain : (alpha0 T / (2 * Real.pi)) * L_T T = 1 := by
      unfold alpha0; field_simp [Real.pi_pos.ne', hLT.ne']
    rw [hmain] at hc
    have habs := (abs_le.mp hc).2
    have hdiv_ge1 : 1 ≤ L_T T / L_2 T := by
      have hL2_le : L_2 T ≤ L_T T := by
        unfold L_2
        have hle := Real.log_le_sub_one_of_pos (show 0 < Real.log T / 2 by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at hle
        linarith [Real.log_two_lt_d9, half_log_le_L_T (T := T) (by linarith)]
      exact (one_le_div hL2_pos).mpr hL2_le
    have hM1 : 1 ≤ max 1 C_CCM * (L_T T / L_2 T) := by
      have := mul_le_mul (le_max_left (1 : ℝ) C_CCM) hdiv_ge1 zero_le_one (by positivity)
      linarith
    have hM2 : C_CCM * (L_T T / L_2 T) ≤ max 1 C_CCM * (L_T T / L_2 T) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  · intro m S hm4 hσ1_le hSm hSsub hcov
    set D : ℝ := (m : ℝ) * Real.log (m : ℝ) - c0_had * (m : ℝ) + Real.pi - 1
    by_cases hD_pos : 0 < D
    · have hlb : ∀ u ∈ S,
          D ≤ Real.log (‖riemannZeta (((1 / 2 + 2 * (m : ℝ) / L_T T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                        ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) := by
        intro u hu
        obtain ⟨u_L, u_R, huL, huLR, huR, hW1, hm_eq, hu_mem⟩ := hcov u hu
        have hshift := merged_clump_hadamard_vertical_shift hRH hT1000 huL huLR huR
        simp only [hW1, hm_eq, div_one, mul_one] at hshift
        have hm_gt_pi : Real.pi < (m : ℝ) := by
          have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
          linarith [Real.pi_lt_four]
        have hbound := hshift hm_gt_pi hσ1_le u hu_mem
        have hlog_nn : 0 ≤ ((m : ℝ) / 2) * Real.log (1 + Real.pi ^ 2 / (m : ℝ) ^ 2) :=
          mul_nonneg (by positivity) (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg Real.pi) (sq_nonneg (m : ℝ))]))
        have hαeq : 2 * Real.pi / L_T T = alpha0 T := rfl
        rw [hαeq] at hbound
        linarith
      exact hhl hRH hT_hl (le_refl (alpha0 T)) hα₀_le_half (by positivity) (by linarith) hD_pos hSm hSsub hlb
    · push Not at hD_pos
      have hexp_ge1 : 1 ≤ Real.exp (-(2 / 3 : ℝ) * D) := Real.one_le_exp (by linarith)
      have hvol_le : (MeasureTheory.volume S).toReal / T ≤ 1 := by
        have hv : MeasureTheory.volume S ≤ MeasureTheory.volume (Set.Icc T (2 * T)) := measure_mono hSsub
        have hv_r : (MeasureTheory.volume S).toReal ≤ T := by
          have h1 := ENNReal.toReal_mono (by simp [Real.volume_Icc]) hv
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h1; linarith
        exact (div_le_one (by linarith)).mpr hv_r
      have hrhs_ge1 : 1 ≤ C_1 * (alpha0 T) ^ (-(1 / 4 : ℝ)) + 350 * Real.log T := by
        have h1 : 0 ≤ C_1 * (alpha0 T) ^ (-(1 / 4 : ℝ)) :=
          mul_nonneg hC1.le (Real.rpow_nonneg (alpha0_pos hT_pi).le _)
        linarith
      calc (MeasureTheory.volume S).toReal / T ≤ 1 := hvol_le
        _ ≤ Real.exp (-(2 / 3 : ℝ) * D) * (C_1 * (alpha0 T) ^ (-(1 / 4 : ℝ)) + 350 * Real.log T) :=
            one_le_mul_of_one_le_of_one_le hexp_ge1 hrhs_ge1

/-! ## 3. All Isolated `0`-`BLD` `m ≥ 1` Clumps Down to `L_T^{-2} exp(-C L_2 / L_3)` -/

private lemma exists_large_T_for_clumps {C_1 C_W C_split : ℝ}
    (hC1 : 0 < C_1) (_hCW : 0 < C_W) (hCs : 72 ≤ C_split) :
    ∃ T₀ : ℝ, 1000 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        2 ≤ L_2 T ∧ 2 ≤ L_3 T ∧ 16 ≤ L_T T ∧
        C_1 * (alpha0 T) ^ (-(1 / 4 : ℝ)) + 350 * Real.log T ≤ (L_T T) ^ 2 ∧
        2 * (C_W + 2) ≤ (1 / 6 : ℝ) * Real.log (C_split * (L_2 T / L_3 T)) ∧
        3 * L_2 T ≤ (1 / 12 : ℝ) * (C_split * (L_2 T / L_3 T)) * Real.log (C_split * (L_2 T / L_3 T)) ∧
        4 ≤ C_split * (L_2 T / L_3 T) := by
  set M_req : ℝ := max 4 (max (Real.exp (12 * (C_W + 2))) (C_1 + 1000))
  set L2_min : ℝ := max 100 ((max 4 M_req) ^ 2)
  set T₀ : ℝ := max 1000 (Real.exp (Real.exp L2_min))
  have hL2_min_ge100 : 100 ≤ L2_min := le_max_left _ _
  refine ⟨T₀, le_max_left _ _, fun T hT => ?_⟩
  have hT1000 : 1000 ≤ T := (le_max_left _ _).trans hT
  have hT_ee : Real.exp (Real.exp L2_min) ≤ T := (le_max_right _ _).trans hT
  have hlogT_ge : Real.exp L2_min ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_ee
  have hL2_ge : L2_min ≤ L_2 T := by
    unfold L_2; simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hL2_100 : 100 ≤ L_2 T := hL2_min_ge100.trans hL2_ge
  have hL3_ge2 : 2 ≤ L_3 T := by
    unfold L_3
    have he2 : Real.exp 2 ≤ 100 := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith [Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (he2.trans hL2_100)
  have hlogT_ge100 : 100 ≤ Real.log T := by
    have : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    exact this.trans ((Real.exp_le_exp.mpr hL2_min_ge100).trans hlogT_ge)
  have hLT_ge16 : 16 ≤ L_T T := by linarith [half_log_le_L_T (T := T) (by linarith)]
  have hLT_pos : 0 < L_T T := by linarith
  have hL3_le_sqrt : L_3 T ≤ Real.sqrt (L_2 T) := by
    unfold L_3
    have hsq_ge10 : 10 ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hpow3 := Real.pow_div_factorial_le_exp (Real.sqrt (L_2 T)) (by linarith) 3
    have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfac3] at hpow3
    have hsq2 : (Real.sqrt (L_2 T)) ^ 2 = L_2 T := Real.sq_sqrt (by linarith)
    have hcube : L_2 T ≤ (Real.sqrt (L_2 T)) ^ 3 / 6 := by
      have : (Real.sqrt (L_2 T)) ^ 3 = L_2 T * Real.sqrt (L_2 T) := by rw [pow_succ, hsq2]
      rw [this]; nlinarith
    have hle := Real.log_le_log (by linarith) (hcube.trans hpow3)
    rwa [Real.log_exp] at hle
  have hratio_ge : max 4 M_req ≤ L_2 T / L_3 T := by
    have hsq : max 4 M_req ≤ Real.sqrt (L_2 T) := by
      rw [Real.le_sqrt (by positivity) (by linarith)]
      exact (le_max_right _ _).trans hL2_ge
    rw [le_div_iff₀ (by linarith : 0 < L_3 T)]
    have h1 := mul_le_mul_of_nonneg_left hL3_le_sqrt (by positivity : 0 ≤ max 4 M_req)
    have h2 : max 4 M_req * Real.sqrt (L_2 T) ≤ Real.sqrt (L_2 T) * Real.sqrt (L_2 T) :=
      mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (by linarith)] at h2
    exact h1.trans h2
  have harg_ge_M : M_req ≤ C_split * (L_2 T / L_3 T) := by
    have h1 : M_req ≤ L_2 T / L_3 T := (le_max_right _ _).trans hratio_ge
    have hM0 : (4 : ℝ) ≤ M_req := le_max_left _ _
    nlinarith [hCs, h1, hM0]
  have harg_ge4 : 4 ≤ C_split * (L_2 T / L_3 T) := le_trans (le_max_left _ _) harg_ge_M
  have hlog_arg_ge : 12 * (C_W + 2) ≤ Real.log (C_split * (L_2 T / L_3 T)) := by
    have h1 : Real.exp (12 * (C_W + 2)) ≤ C_split * (L_2 T / L_3 T) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans harg_ge_M
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlog_ratio_ge : L_3 T / 2 ≤ Real.log (C_split * (L_2 T / L_3 T)) := by
    have h1 : L_2 T / L_3 T ≤ C_split * (L_2 T / L_3 T) := by
      nlinarith [hCs, div_pos (by linarith : 0 < L_2 T) (by linarith : 0 < L_3 T)]
    have h2 := Real.log_le_log (div_pos (by linarith) (by linarith)) h1
    rw [Real.log_div (by linarith) (by linarith)] at h2
    change L_3 T - Real.log (L_3 T) ≤ Real.log (C_split * (L_2 T / L_3 T)) at h2
    have hlogy : Real.log (L_3 T) ≤ L_3 T / 2 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < L_3 T / 2 by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at h
      linarith [Real.log_two_lt_d9]
    linarith
  have hterm_ge_3L2 : 3 * L_2 T ≤ (1 / 12 : ℝ) * (C_split * (L_2 T / L_3 T)) * Real.log (C_split * (L_2 T / L_3 T)) := by
    have h1 : (1 / 12 : ℝ) * (C_split * (L_2 T / L_3 T)) * (L_3 T / 2) = (C_split / 24) * L_2 T := by
      field_simp [(by linarith : L_3 T ≠ 0)]; ring
    have h2 : (1 / 12 : ℝ) * (C_split * (L_2 T / L_3 T)) * (L_3 T / 2) ≤
        (1 / 12 : ℝ) * (C_split * (L_2 T / L_3 T)) * Real.log (C_split * (L_2 T / L_3 T)) :=
      mul_le_mul_of_nonneg_left hlog_ratio_ge (by positivity)
    rw [h1] at h2
    nlinarith [hCs, hL2_100]
  have hLT_big : C_1 + 1000 ≤ L_T T := by
    have hM_le_LT : M_req ≤ L_T T := by
      have h1 : M_req ≤ L_2 T := le_trans ((le_max_right _ _).trans hratio_ge)
        (div_le_self (by linarith) (by linarith))
      have h2 : L_2 T ≤ L_T T := by
        unfold L_2
        have hle := Real.log_le_sub_one_of_pos (show 0 < Real.log T / 2 by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at hle
        linarith [Real.log_two_lt_d9, half_log_le_L_T (T := T) (by linarith)]
      exact h1.trans h2
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hM_le_LT
  have hhl_le_sq : C_1 * (alpha0 T) ^ (-(1 / 4 : ℝ)) + 350 * Real.log T ≤ (L_T T) ^ 2 := by
    have hα_pow : (alpha0 T) ^ (-(1 / 4 : ℝ)) ≤ L_T T := by
      unfold alpha0
      have hinv : (2 * Real.pi / L_T T)⁻¹ = L_T T / (2 * Real.pi) := by field_simp [hLT_pos.ne', Real.pi_pos.ne']
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), hinv]
      have hdiv_le : L_T T / (2 * Real.pi) ≤ L_T T := div_le_self hLT_pos.le (by linarith [Real.pi_gt_three])
      calc (L_T T / (2 * Real.pi)) ^ (1 / 4 : ℝ) ≤ (L_T T) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)
        _ ≤ (L_T T) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = L_T T := Real.rpow_one _
    have hlog_le : Real.log T ≤ 2 * L_T T := by linarith [half_log_le_L_T (T := T) (by linarith)]
    nlinarith [hLT_big, hα_pow, hlog_le, hC1]
  exact ⟨by linarith, hL3_ge2, hLT_ge16, hhl_le_sq, by linarith, hterm_ge_3L2, harg_ge4⟩

/-- **All Isolated `0`-`BLD` `m ≥ 1` Clumps Down to `L_T^{-2} exp(-C L_2 / L_3)` (`isolated_zero_bld_all_m_clumps_closure`):**
For ANY Whitney box exponential factor `C_W > 0`, under `RiemannHypothesis`, there exist
`C_iso > 0`, `C_split ≥ 72`, `C_CCM > 0`, and `T₀ ≥ 1000` such that for ALL `T ≥ T₀`:
1. **(CCM cap):** Every unit-width interval in `[T, 2T]` contains at most `2 C_CCM (L_T / L_2)` zeros;
2. **(Regime I — small/moderate `1 ≤ m ≤ C_split (L_2 / L_3)`):**
   For EVERY budget `0 ≤ η_e ≤ (L_T T)^{-2} exp(-C_iso (L_2 T / L_3 T))`, the Whitney-weighted
   Shifted-Harper `p = 2` contribution satisfies
   `exp(C_W * m) * L_T T * √η_e ≤ exp(-(C_iso / 4) * (L_2 T / L_3 T))` (tending to `0` as `T → ∞`);
3. **(Regime II — large `C_split (L_2 / L_3) ≤ m ≤ 3 L_T / 4`):**
   Automatically (ZERO budget assumption!), for EVERY measurable union `S_m ⊆ [T, 2T]` of unit-width
   `m`-clumps, `exp(C_W * m) * (L_T T)² * ((volume S_m).toReal / T)^{1/2} ≤ exp(-(m : ℝ))`
   (summing geometrically across all `m ≥ C_split L_2 / L_3` to `≤ 2 exp(-C_split L_2 / L_3) → 0`). -/
theorem isolated_zero_bld_all_m_clumps_closure (hRH : RiemannHypothesis) {C_W : ℝ} (hCW : 0 < C_W) :
    ∃ C_iso C_split C_CCM T₀ : ℝ, 0 < C_iso ∧ 72 ≤ C_split ∧ 0 < C_CCM ∧ 1000 ≤ T₀ ∧
      (∀ {T : ℝ}, T₀ ≤ T →
        (∀ u_L : ℝ, T ≤ u_L → u_L + alpha0 T ≤ 2 * T →
          (Zeta23.Ncount u_L (u_L + alpha0 T) : ℝ) ≤ 2 * C_CCM * (L_T T / L_2 T)) ∧
        (∀ {m : ℕ} {η_e : ℝ}, 1 ≤ m → (m : ℝ) ≤ C_split * (L_2 T / L_3 T) →
          0 ≤ η_e → η_e ≤ (L_T T) ^ (-(2 : ℝ)) * Real.exp (-C_iso * (L_2 T / L_3 T)) →
          Real.exp (C_W * (m : ℝ)) * L_T T * Real.sqrt η_e ≤
            Real.exp (-(C_iso / 4) * (L_2 T / L_3 T))) ∧
        (∀ {m : ℕ} {S : Set ℝ}, C_split * (L_2 T / L_3 T) ≤ (m : ℝ) →
          2 * (m : ℝ) / L_T T ≤ 3 / 2 →
          MeasurableSet S → S ⊆ Set.Icc T (2 * T) →
          (∀ u ∈ S, ∃ u_L u_R : ℝ, T ≤ u_L ∧ u_L < u_R ∧ u_R ≤ 2 * T ∧
            unfoldedWidth T u_L u_R = 1 ∧ Zeta23.Ncount u_L u_R = m ∧ u ∈ Set.Icc u_L u_R) →
          Real.exp (C_W * (m : ℝ)) * (L_T T) ^ 2 * ((MeasureTheory.volume S).toReal / T) ^ (1 / 2 : ℝ) ≤
            Real.exp (-(m : ℝ)))) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_iso / 4) * (L_2 T / L_3 T))) atTop (𝓝 0) := by
  obtain ⟨C_1, C_CCM, T₁, hC1, hCCCM, hT1, hiso⟩ := isolated_unit_clump_measure_and_ccm
  set C_split : ℝ := 72
  set C_iso : ℝ := 4 * C_W * C_split
  obtain ⟨T₂, hT2, hlarge⟩ := exists_large_T_for_clumps hC1 hCW (le_refl C_split)
  refine ⟨C_iso, C_split, C_CCM, max T₁ T₂, by positivity, le_rfl, hCCCM,
    le_trans hT1 (le_max_left _ _), fun {T} hT => ?_, ?_⟩
  · have hT_1 : T₁ ≤ T := (le_max_left _ _).trans hT
    have hT_2 : T₂ ≤ T := (le_max_right _ _).trans hT
    obtain ⟨hL2, hL3, hLT16, hhl_sq, hlog_m, h3L2, harg4⟩ := hlarge T hT_2
    have hLT_pos : 0 < L_T T := by linarith
    obtain ⟨hccm_T, hmeas_T⟩ := hiso hRH hT_1
    refine ⟨hccm_T, ?_, ?_⟩
    · intro m η_e _ hm_le hη0 hη_ub
      have hsqrt_ub : Real.sqrt η_e ≤ (L_T T)⁻¹ * Real.exp (-(C_iso / 2) * (L_2 T / L_3 T)) := by
        have hrw : (L_T T) ^ (-(2 : ℝ)) * Real.exp (-C_iso * (L_2 T / L_3 T)) =
            ((L_T T)⁻¹ * Real.exp (-(C_iso / 2) * (L_2 T / L_3 T))) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul, Real.rpow_neg hLT_pos.le,
            show (L_T T) ^ (2 : ℝ) = (L_T T) ^ 2 by exact_mod_cast Real.rpow_natCast (L_T T) 2, inv_pow]
          congr 2; push_cast; ring
        rw [hrw] at hη_ub
        calc Real.sqrt η_e ≤ Real.sqrt (((L_T T)⁻¹ * Real.exp (-(C_iso / 2) * (L_2 T / L_3 T))) ^ 2) :=
              Real.sqrt_le_sqrt hη_ub
          _ = (L_T T)⁻¹ * Real.exp (-(C_iso / 2) * (L_2 T / L_3 T)) := Real.sqrt_sq (by positivity)
      have h1 : Real.exp (C_W * (m : ℝ)) * L_T T * Real.sqrt η_e ≤
          Real.exp (C_W * (m : ℝ) - (C_iso / 2) * (L_2 T / L_3 T)) := by
        calc Real.exp (C_W * (m : ℝ)) * L_T T * Real.sqrt η_e
            ≤ Real.exp (C_W * (m : ℝ)) * L_T T * ((L_T T)⁻¹ * Real.exp (-(C_iso / 2) * (L_2 T / L_3 T))) :=
              mul_le_mul_of_nonneg_left hsqrt_ub (by positivity)
          _ = Real.exp (C_W * (m : ℝ)) * Real.exp (-(C_iso / 2) * (L_2 T / L_3 T)) * (L_T T * (L_T T)⁻¹) := by ring
          _ = Real.exp (C_W * (m : ℝ) - (C_iso / 2) * (L_2 T / L_3 T)) := by
              rw [mul_inv_cancel₀ hLT_pos.ne', mul_one, ← Real.exp_add]; congr 1; ring
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hCWm : C_W * (m : ℝ) ≤ (C_iso / 4) * (L_2 T / L_3 T) := by
        dsimp only [C_iso]; nlinarith [hm_le, hCW]
      linarith
    · intro m S hm_ge hσ1_le hSm hSsub hcov
      have hm4_r : (4 : ℝ) ≤ (m : ℝ) := harg4.trans hm_ge
      have hm4 : 4 ≤ m := by exact_mod_cast hm4_r
      have hmb := hmeas_T hm4 hσ1_le hSm hSsub hcov
      have hmb2 : (MeasureTheory.volume S).toReal / T ≤
          Real.exp (-(2 / 3 : ℝ) * ((m : ℝ) * Real.log (m : ℝ) - c0_had * (m : ℝ) + Real.pi - 1)) * (L_T T) ^ 2 :=
        hmb.trans (mul_le_mul_of_nonneg_left hhl_sq (Real.exp_pos _).le)
      have hsqrt_vol : ((MeasureTheory.volume S).toReal / T) ^ (1 / 2 : ℝ) ≤
          Real.exp (-(1 / 3 : ℝ) * ((m : ℝ) * Real.log (m : ℝ) - c0_had * (m : ℝ) + Real.pi - 1)) * L_T T := by
        have h1 := Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg (by linarith)) hmb2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [Real.mul_rpow (Real.exp_pos _).le (sq_nonneg _), ← Real.exp_mul,
          ← Real.rpow_natCast, ← Real.rpow_mul hLT_pos.le] at h1
        have hrew : (-(2 / 3 : ℝ) * ((m : ℝ) * Real.log (m : ℝ) - c0_had * (m : ℝ) + Real.pi - 1)) * (1 / 2 : ℝ) =
            -(1 / 3 : ℝ) * ((m : ℝ) * Real.log (m : ℝ) - c0_had * (m : ℝ) + Real.pi - 1) := by ring
        rw [hrew, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
        exact h1
      have hLT3_le : (L_T T) ^ 3 ≤ Real.exp (3 * L_2 T) := by
        have hLT_le : L_T T ≤ Real.log T := L_T_le_log (by linarith)
        have hlog_eq : Real.exp (L_2 T) = Real.log T := Real.exp_log (by linarith [half_log_le_L_T (T := T) (by linarith)])
        have h1 : (L_T T) ^ 3 ≤ (Real.exp (L_2 T)) ^ 3 :=
          pow_le_pow_left₀ hLT_pos.le (by rw [hlog_eq]; exact hLT_le) 3
        rwa [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * L_2 T = 3 * L_2 T by norm_num] at h1
      have hprod : Real.exp (C_W * (m : ℝ)) * (L_T T) ^ 2 * ((MeasureTheory.volume S).toReal / T) ^ (1 / 2 : ℝ) ≤
          Real.exp (C_W * (m : ℝ) + 3 * L_2 T -
            (1 / 3 : ℝ) * ((m : ℝ) * Real.log (m : ℝ) - c0_had * (m : ℝ) + Real.pi - 1)) := by
        calc Real.exp (C_W * (m : ℝ)) * (L_T T) ^ 2 * ((MeasureTheory.volume S).toReal / T) ^ (1 / 2 : ℝ)
            ≤ Real.exp (C_W * (m : ℝ)) * (L_T T) ^ 2 *
                (Real.exp (-(1 / 3 : ℝ) * ((m : ℝ) * Real.log (m : ℝ) - c0_had * (m : ℝ) + Real.pi - 1)) * L_T T) :=
              mul_le_mul_of_nonneg_left hsqrt_vol (by positivity)
          _ = Real.exp (C_W * (m : ℝ)) * (L_T T) ^ 3 *
                Real.exp (-(1 / 3 : ℝ) * ((m : ℝ) * Real.log (m : ℝ) - c0_had * (m : ℝ) + Real.pi - 1)) := by ring
          _ ≤ Real.exp (C_W * (m : ℝ)) * Real.exp (3 * L_2 T) *
                Real.exp (-(1 / 3 : ℝ) * ((m : ℝ) * Real.log (m : ℝ) - c0_had * (m : ℝ) + Real.pi - 1)) := by
              gcongr
          _ = Real.exp (C_W * (m : ℝ) + 3 * L_2 T -
                (1 / 3 : ℝ) * ((m : ℝ) * Real.log (m : ℝ) - c0_had * (m : ℝ) + Real.pi - 1)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      refine hprod.trans (Real.exp_le_exp.mpr ?_)
      have hlogm_ge : Real.log (C_split * (L_2 T / L_3 T)) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by linarith) hm_ge
      have h1 : 2 * (C_W + 2) * (m : ℝ) ≤ (1 / 6 : ℝ) * (m : ℝ) * Real.log (m : ℝ) := by
        have hle' : 2 * (C_W + 2) ≤ (1 / 6 : ℝ) * Real.log (m : ℝ) :=
          hlog_m.trans (mul_le_mul_of_nonneg_left hlogm_ge (by norm_num))
        have := mul_le_mul_of_nonneg_right hle' (by linarith : 0 ≤ (m : ℝ))
        linarith
      have h2 : 3 * L_2 T ≤ (1 / 12 : ℝ) * (m : ℝ) * Real.log (m : ℝ) := by
        have hmul : (C_split * (L_2 T / L_3 T)) * Real.log (C_split * (L_2 T / L_3 T)) ≤
            (m : ℝ) * Real.log (m : ℝ) :=
          mul_le_mul hm_ge hlogm_ge (Real.log_nonneg (by linarith)) (by linarith)
        linarith
      have hc0 : c0_had * (m : ℝ) ≤ (5 / 2 : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right c0_had_lt_five_halves.le (by linarith)
      have hpi1 : 0 ≤ Real.pi - 1 := by linarith [Real.pi_gt_three]
      linarith
  · -- Show `exp(-(C_iso / 4) * (L_2 T / L_3 T)) → 0` as `T → ∞`
    have htend_inf : Tendsto (fun T : ℝ => (C_iso / 4) * (L_2 T / L_3 T)) atTop atTop := by
      have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
      have hdiv_top : Tendsto (fun u : ℝ => u / Real.log u) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
        filter_upwards [eventually_ge_atTop (100 : ℝ)] with u hu
        have hsq : Real.log u ≤ Real.sqrt u := by
          have hsq10 : 10 ≤ Real.sqrt u := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
          have hpow3 := Real.pow_div_factorial_le_exp (Real.sqrt u) (by linarith) 3
          have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
          rw [hfac3] at hpow3
          have hcube : u ≤ (Real.sqrt u) ^ 3 / 6 := by
            rw [pow_succ, Real.sq_sqrt (by linarith)]; nlinarith
          have hle := Real.log_le_log (by linarith) (hcube.trans hpow3)
          rwa [Real.log_exp] at hle
        rw [← Real.sqrt_eq_rpow, le_div_iff₀ (Real.log_pos (by linarith))]
        calc Real.sqrt u * Real.log u ≤ Real.sqrt u * Real.sqrt u :=
              mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
          _ = u := Real.mul_self_sqrt (by linarith)
      have hcomp : Tendsto (fun T : ℝ => L_2 T / L_3 T) atTop atTop := hdiv_top.comp hL2_top
      exact Tendsto.const_mul_atTop (by positivity) hcomp
    have hneg : Tendsto (fun T : ℝ => -((C_iso / 4) * (L_2 T / L_3 T))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp htend_inf
    exact (Real.tendsto_exp_atBot.comp hneg).congr fun T => by simp [neg_mul]

/-- **Unified Isolated + Merged `0`-`BLD` Clumps Closure (`isolated_and_merged_zero_bld_unified_closure`):**
Cleanly composes `isolated_zero_bld_all_m_clumps_closure` (ALL isolated `0`-`BLD` `m ≥ 1` clumps
down to `L_T^{-2} exp(-C L_2 / L_3)`) with `B22MergedClumps.b22_merged_clumps_master_bundle`
(`785` Thms. 1A–1B closing arbitrary non-isolated/merged `0`-`BLD` clumps at
`L_T^{-2} exp(-C L_2^{4/5} L_3^{4/5})`, separated `L_T^{-1} exp(-C L_2^{5/6} L_3)`, and
non-adaptive `L_T^{-1/4} exp(-C L_2^{2/3} L_3²)`, plus Chowla-free Strict Pure `AH`). -/
theorem isolated_and_merged_zero_bld_unified_closure (hRH : RiemannHypothesis)
    {C_W δ lam C₀ : ℝ} (hCW : 0 < C_W) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hlam : 0 < lam) (hC₀ : 1 ≤ C₀) :
    -- (1) All isolated 0-BLD m ≥ 1 clumps down to L_T^{-2} exp(-C L_2 / L_3)
    (∃ C_iso C_split C_CCM T₀ : ℝ, 0 < C_iso ∧ 72 ≤ C_split ∧ 0 < C_CCM ∧ 1000 ≤ T₀ ∧
      (∀ {T : ℝ}, T₀ ≤ T →
        (∀ u_L : ℝ, T ≤ u_L → u_L + alpha0 T ≤ 2 * T →
          (Zeta23.Ncount u_L (u_L + alpha0 T) : ℝ) ≤ 2 * C_CCM * (L_T T / L_2 T)) ∧
        (∀ {m : ℕ} {η_e : ℝ}, 1 ≤ m → (m : ℝ) ≤ C_split * (L_2 T / L_3 T) →
          0 ≤ η_e → η_e ≤ (L_T T) ^ (-(2 : ℝ)) * Real.exp (-C_iso * (L_2 T / L_3 T)) →
          Real.exp (C_W * (m : ℝ)) * L_T T * Real.sqrt η_e ≤
            Real.exp (-(C_iso / 4) * (L_2 T / L_3 T))) ∧
        (∀ {m : ℕ} {S : Set ℝ}, C_split * (L_2 T / L_3 T) ≤ (m : ℝ) →
          2 * (m : ℝ) / L_T T ≤ 3 / 2 →
          MeasurableSet S → S ⊆ Set.Icc T (2 * T) →
          (∀ u ∈ S, ∃ u_L u_R : ℝ, T ≤ u_L ∧ u_L < u_R ∧ u_R ≤ 2 * T ∧
            unfoldedWidth T u_L u_R = 1 ∧ Zeta23.Ncount u_L u_R = m ∧ u ∈ Set.Icc u_L u_R) →
          Real.exp (C_W * (m : ℝ)) * (L_T T) ^ 2 * ((MeasureTheory.volume S).toReal / T) ^ (1 / 2 : ℝ) ≤
            Real.exp (-(m : ℝ)))) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_iso / 4) * (L_2 T / L_3 T))) atTop (𝓝 0)) ∧
    -- (2) Arbitrary non-isolated/merged 0-BLD clumps (B22MergedClumps 785 Thm 1B)
    (∃ C_omni C_sep C_na T₀ : ℝ, 0 < C_omni ∧ 0 < C_sep ∧ 0 < C_na ∧ 1000 ≤ T₀ ∧
      (∀ {T : ℝ}, T₀ ≤ T →
        (∀ {η_e : ℝ}, 0 ≤ η_e →
          η_e ≤ (L_T T) ^ (-(2 : ℝ)) * Real.exp (-C_omni * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) →
          (Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 2 T * Real.log (optimalM0Star 2 T))) *
            M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 2 T)) /
              (T * (L_T T) ^ (3 : ℝ))) * η_e ≤
            Real.exp (-(C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) ∧
        (∀ {η_e : ℝ}, 0 ≤ η_e →
          η_e ≤ (L_T T) ^ (-(1 : ℝ)) * Real.exp (-C_sep * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T) →
          (Real.exp (4 * Real.pi * L_2 T / (optimalM0Star (5 / 2) T * Real.log (optimalM0Star (5 / 2) T))) *
            M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star (5 / 2) T)) /
              (T * (L_T T) ^ (25 / 4 : ℝ))) * η_e ≤
            Real.exp (-(C_sep / 2) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T)) ∧
        (∀ {η_e : ℝ}, 0 ≤ η_e →
          η_e ≤ (L_T T) ^ (-(1 / 4 : ℝ)) * Real.exp (-C_na * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) →
          (Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 1 T * Real.log (optimalM0Star 1 T))) *
            M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 1 T)) /
              (T * (L_T T) ^ (7 / 4 : ℝ))) * η_e ≤
            Real.exp (-(C_na / 2) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)))) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) atTop (𝓝 0)) := by
  have hM := b22_merged_clumps_master_bundle hRH hδ0 hδ_half hlam hC₀
  obtain ⟨C_omni, C_sep, C_na, T₀, hCo, hCs, hCn, hT₀, hB, htend, _⟩ := hM.2.2.1.2.1
  exact ⟨isolated_zero_bld_all_m_clumps_closure hRH hCW,
    ⟨C_omni, C_sep, C_na, T₀, hCo, hCs, hCn, hT₀, fun hT =>
      ⟨(hB hT).2.1, (hB hT).2.2.2.1, (hB hT).2.2.2.2.2⟩, htend⟩⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: Whitney interior bound on `{0}` at `lam = 1/2, b = 1` and unified
isolated + merged `0`-`BLD` clump closure at `C_W = 4, δ = 1/4, lam = 1, C₀ = 200`. -/
example (hRH : RiemannHypothesis) :
    ((1 / 2 : ℝ) * ∑ γ ∈ ({(0 : ℝ)} : Finset ℝ),
      Real.log (((((({(0 : ℝ)} : Finset ℝ).card : ℝ) / (4 * (1 / 2 : ℝ)) + 1) ^ 2 + (0 - γ) ^ 2) /
        (((({(0 : ℝ)} : Finset ℝ).card : ℝ) / (4 * (1 / 2 : ℝ))) ^ 2 + (0 - γ) ^ 2))) ≤ 4 * (1 / 2 : ℝ) * 1) ∧
    (∃ C_iso C_split C_CCM T₀ : ℝ, 0 < C_iso ∧ 72 ≤ C_split ∧ 0 < C_CCM ∧ 1000 ≤ T₀) := by
  have hU := isolated_and_merged_zero_bld_unified_closure hRH (C_W := 4) (δ := 1 / 4) (lam := 1) (C₀ := 200)
    (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num)
  obtain ⟨C_iso, C_split, C_CCM, T₀, h1, h2, h3, h4, _⟩ := hU.1
  have hW := whitney_square_box_hin_bound (lam := 1 / 2) (b := 1) (u := 0) (S := {(0 : ℝ)})
    (by simp) (by norm_num) one_pos
  exact ⟨hW, ⟨C_iso, C_split, C_CCM, T₀, h1, h2, h3, h4⟩⟩

end ZeroHardGapAH.ShiftedHarper

