/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import ZeroHardGapAH.MergedClumps.MergedClumpHadamard
import MicroWindow.Main.Main
import MultiscaleBulk.OptHarper.OptLambdaHarperBulk
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (`785` Thm. 1A, Part 4) — `(1 + ε)`-Adic Bins, Event A+B & Fixed-`M₀` Closure

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. **`adicBinIndex` & `adic_bin_covering_and_count`:** `(1 + ε)`-adic `(m_J, W̃_J)`-binning of
   merged clumps into `≤ (3 / ε)² (L_2 T)²` bins preserving `(m_J, W̃_J)` and `(σ₀, σ₁)` up to `1 + ε`.
2. **`eventA_eventB_general_k_measure_bound` & `eventA_eventB_hl_measure_bound`:** Direct
   Chebyshev/Markov closure combining Event A (`F141Main.f141_main_bucket_b_zero_bundle` on
   `I_neg_half`) and Event B (unconditional `hardy_littlewood_second_moment_le` at `k = 1`, giving
   `2/3`, plus general-`k` `2k/(2k+1)` covering Ingham `k = 2` `LP9 = 4/5`).
3. **`mergedClumpSlope`, `fixedM0PowerLoss` & `merged_clump_slope_LP6_LP7_LP9_and_power_loss_tendsto_zero`:**
   Certified `LP6` (`M₀ = 200`, `κ > 4/15`), `LP7` (`M₀ = 500`, `κ > 181/300`), `LP9` (`4/5`), and
   `fixedM0PowerLoss M₀ k p → 0` as `M₀ → ∞`.
4. **`thm1A_fixed_M0_merged_clump_closure`:** Full fixed-`M₀` merged-clump closure wired to
   `B25OptLambdaHarper.f146_M_hor_B_L_bound`, `F141Main`, and `merged_clump_hadamard_vertical_shift`,
   closing arbitrary merged `0`-`BLD` clumps to `L_T^{-(2 + δ)}`, `L_T^{-(1 + δ)}`, `L_T^{-(1/4 + δ)}`
   for all `δ > 0`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptHarper
open MicroWindow.Core
open MicroWindow.Main
open MicroWindow.SeamC (I_neg_half)
open HardGapBarrier1.HadamardBFH

namespace ZeroHardGapAH.MergedClumps

noncomputable section

/-! ## 1. `(1 + ε)`-Adic `(m_J, W̃_J)`-Binning (`O(ε⁻² L_2²)` Bins) -/

/-- `(1 + ε)`-adic bin index `⌊log x / log (1 + ε)⌋₊`. -/
def adicBinIndex (ε x : ℝ) : ℕ :=
  ⌊Real.log x / Real.log (1 + ε)⌋₊

private lemma log_one_add_ge_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have h1 : 0 < (1 + ε)⁻¹ := inv_pos.mpr (by linarith)
  have h2 := Real.log_le_sub_one_of_pos h1
  rw [Real.log_inv] at h2
  have h3 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp [(by linarith : 1 + ε ≠ 0)]; ring
  have h4 : ε / 2 ≤ ε / (1 + ε) := by
    rw [div_le_div_iff₀ zero_lt_two (by linarith)]; nlinarith
  linarith

private lemma adic_bin_bracket {ε x : ℝ} (hε0 : 0 < ε) (hx : 1 ≤ x) :
    (1 + ε) ^ adicBinIndex ε x ≤ x ∧ x ≤ (1 + ε) ^ (adicBinIndex ε x + 1) := by
  have h1ε : 1 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos h1ε
  have hratio_nn : 0 ≤ Real.log x / Real.log (1 + ε) :=
    div_nonneg (Real.log_nonneg hx) hlog_pos.le
  set j : ℕ := adicBinIndex ε x
  have hj_le : (j : ℝ) ≤ Real.log x / Real.log (1 + ε) := Nat.floor_le hratio_nn
  have hj_lt : Real.log x / Real.log (1 + ε) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : (j : ℝ) * Real.log (1 + ε) ≤ Real.log x := (le_div_iff₀ hlog_pos).mp hj_le
  have hhi : Real.log x ≤ ((j + 1 : ℕ) : ℝ) * Real.log (1 + ε) := by
    push_cast; exact ((div_lt_iff₀ hlog_pos).mp hj_lt).le
  constructor
  · calc (1 + ε) ^ j = Real.exp ((j : ℝ) * Real.log (1 + ε)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]; ring_nf
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hlo
      _ = x := Real.exp_log (by linarith)
  · calc x = Real.exp (Real.log x) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (((j + 1 : ℕ) : ℝ) * Real.log (1 + ε)) := Real.exp_le_exp.mpr hhi
      _ = (1 + ε) ^ (j + 1) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]; ring_nf

/-- **`(1 + ε)`-Adic `(m_J, W̃_J)`-Binning & `O(ε⁻² L_2²)` Count (`785` Thm. 1A):**
For every `ε ∈ (0, 1]` and `T ≥ 1000` with `L_2 T ≥ 1`, let `B = adicBinIndex ε (L_T T)` and
`bins = Finset.range (B + 1) ×ˢ Finset.range (B + 1)`. Then:
1. `(bins.card : ℝ) ≤ (3 / ε) ^ 2 * (L_2 T) ^ 2`;
2. Every box `(u_L, u_R)` with `1 ≤ m_J ≤ L_T T` and `1 ≤ W_J ≤ L_T T` lands in
   `(j_m, j_W) = (adicBinIndex ε m_J, adicBinIndex ε W_J) ∈ bins` with
   `(1 + ε) ^ j_m ≤ m_J ≤ (1 + ε) ^ (j_m + 1)` and `(1 + ε) ^ j_W ≤ W_J ≤ (1 + ε) ^ (j_W + 1)`. -/
theorem adic_bin_covering_and_count {T ε : ℝ} (hT : 1000 ≤ T) (hL2 : 1 ≤ L_2 T)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let B : ℕ := adicBinIndex ε (L_T T)
    let bins : Finset (ℕ × ℕ) := Finset.range (B + 1) ×ˢ Finset.range (B + 1)
    (bins.card : ℝ) ≤ (3 / ε) ^ 2 * (L_2 T) ^ 2 ∧
    ∀ {m_J W_J : ℝ}, 1 ≤ m_J → m_J ≤ L_T T → 1 ≤ W_J → W_J ≤ L_T T →
      (adicBinIndex ε m_J, adicBinIndex ε W_J) ∈ bins ∧
      (1 + ε) ^ adicBinIndex ε m_J ≤ m_J ∧ m_J ≤ (1 + ε) ^ (adicBinIndex ε m_J + 1) ∧
      (1 + ε) ^ adicBinIndex ε W_J ≤ W_J ∧ W_J ≤ (1 + ε) ^ (adicBinIndex ε W_J + 1) := by
  intro B bins
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT_pos : 0 < L_T T := L_T_pos hT_pi
  have hLT_le_log : L_T T ≤ Real.log T := L_T_le_log (by linarith)
  have hlogLT_le : Real.log (L_T T) ≤ L_2 T := by
    unfold L_2; exact Real.log_le_log hLT_pos hLT_le_log
  have hlog_ge : ε / 2 ≤ Real.log (1 + ε) := log_one_add_ge_half hε0 hε1
  have hlog_pos : 0 < Real.log (1 + ε) := lt_of_lt_of_le (by positivity) hlog_ge
  have hB_le : ((B + 1 : ℕ) : ℝ) ≤ (3 / ε) * L_2 T := by
    have hLT_ge1 : (1 : ℝ) ≤ L_T T := by
      unfold L_T; rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_four, Real.pi_pos, Real.exp_one_lt_d9, Real.exp_pos 1]
    have h1 : (B : ℝ) ≤ Real.log (L_T T) / Real.log (1 + ε) :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hLT_ge1) hlog_pos.le)
    have h2 : Real.log (L_T T) / Real.log (1 + ε) ≤ L_2 T / (ε / 2) := by
      calc Real.log (L_T T) / Real.log (1 + ε)
          ≤ L_2 T / Real.log (1 + ε) := div_le_div_of_nonneg_right hlogLT_le hlog_pos.le
        _ ≤ L_2 T / (ε / 2) := div_le_div_of_nonneg_left (by linarith) (by positivity) hlog_ge
    have h3 : L_2 T / (ε / 2) = (2 / ε) * L_2 T := by ring
    have h4 : (1 : ℝ) ≤ (1 / ε) * L_2 T := by
      have : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
      nlinarith
    have h32 : (2 / ε) * L_2 T + (1 / ε) * L_2 T = (3 / ε) * L_2 T := by ring
    push_cast; linarith
  refine ⟨?_, fun {m_J W_J} hm1 hmU hW1 hWU => ?_⟩
  · have hcard : (bins.card : ℝ) = ((B + 1 : ℕ) : ℝ) ^ 2 := by
      dsimp only [bins]; rw [Finset.card_product, Finset.card_range]; push_cast; ring
    rw [hcard]
    calc ((B + 1 : ℕ) : ℝ) ^ 2 ≤ ((3 / ε) * L_2 T) ^ 2 := pow_le_pow_left₀ (by positivity) hB_le 2
      _ = (3 / ε) ^ 2 * (L_2 T) ^ 2 := by ring
  · have hbm := adic_bin_bracket hε0 hm1
    have hbW := adic_bin_bracket hε0 hW1
    have hjm : adicBinIndex ε m_J ≤ B := Nat.floor_mono
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hmU) hlog_pos.le)
    have hjW : adicBinIndex ε W_J ≤ B := Nat.floor_mono
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hWU) hlog_pos.le)
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      hbm.1, hbm.2, hbW.1, hbW.2⟩

/-! ## 2. Two-Event Measure Bound (Event A `F141Main` + Event B `HL` / General `k`) -/

/-- **General-`k` Two-Event Measure Bound (Event A `companion` + Event B `2k`-th Moment):**
For any `T ≥ 10`, `σ₀ > 0`, `σ₁ ≥ 0`, `k > 0`, `D > 0`, and measurable `S ⊆ [T, 2T]` on which
`log (‖ζ(1/2 + σ₁ + i u)‖ / ‖ζ(1/2 + σ₀ + i u)‖) ≥ D` (with `ζ(1/2 + σ₀ + i u) ≠ 0` on `[T, 2T]`),
let `θ = 2k / (2k + 1)`. Then:
`(volume S).toReal / T ≤ exp(-θ D) * (I_neg_half σ₀ T + (1 / T) ∫_T^{2T} ‖ζ(1/2 + σ₁ + i u)‖^{2k} du)`. -/
theorem eventA_eventB_general_k_measure_bound {T σ₀ σ₁ k D : ℝ} (hT : 10 ≤ T)
    (hσ₀ : 0 < σ₀) (_hσ₁ : 0 ≤ σ₁) (hk : 0 < k) (hD : 0 < D)
    (hRH : RiemannHypothesis) {S : Set ℝ} (hSm : MeasurableSet S) (hSsub : S ⊆ Set.Icc T (2 * T))
    (hlog_lb : ∀ u ∈ S,
      D ≤ Real.log (‖riemannZeta (((1 / 2 + σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                    ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖)) :
    (MeasureTheory.volume S).toReal / T ≤
      Real.exp (-(2 * k / (2 * k + 1)) * D) *
        (I_neg_half σ₀ T +
          (1 / T) * ∫ u in T..(2 * T),
            ‖riemannZeta (((1 / 2 + σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (2 * k)) := by
  have hT_pos : 0 < T := by linarith
  set θ : ℝ := 2 * k / (2 * k + 1)
  have hθ_pos : 0 < θ := by positivity
  have hθ_ident : 2 * k * (1 - θ) = θ := by dsimp only [θ]; field_simp [(by positivity : 2 * k + 1 ≠ 0)]; ring
  let f₀ : ℝ → ℝ := fun u => ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹
  let f₁ : ℝ → ℝ := fun u => ‖riemannZeta (((1 / 2 + σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (2 * k)
  -- Pointwise domination on `S`: `exp (θ D) ≤ f₀ u + f₁ u`
  have hpt : ∀ u ∈ S, Real.exp (θ * D) ≤ f₀ u + f₁ u := by
    intro u hu
    have huI : u ∈ Set.Icc T (2 * T) := hSsub hu
    have hζ₀_ne : riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_re_gt_half_RH hRH hσ₀ (by linarith [huI.1])
    have hn₀ : 0 < ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr hζ₀_ne
    have hrat : Real.exp D ≤
        ‖riemannZeta (((1 / 2 + σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ * f₀ u := by
      have hexp := Real.exp_le_exp.mpr (hlog_lb u hu)
      have hpos_rat : 0 < ‖riemannZeta (((1 / 2 + σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
          ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
        by_contra hle; push Not at hle
        have hzero : ‖riemannZeta (((1 / 2 + σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
            ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ = 0 :=
          le_antisymm hle (div_nonneg (norm_nonneg _) hn₀.le)
        have hld := hlog_lb u hu
        rw [hzero, Real.log_zero] at hld; linarith
      rw [Real.exp_log hpos_rat, div_eq_mul_inv] at hexp
      exact hexp
    have hf₀_nn : 0 ≤ f₀ u := inv_nonneg.mpr hn₀.le
    have hf₁_nn : 0 ≤ f₁ u := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hA : Real.exp (θ * D) ≤ f₀ u
    · linarith
    · push Not at hA
      have hB : Real.exp ((1 - θ) * D) ≤ ‖riemannZeta (((1 / 2 + σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
        by_contra hlt; push Not at hlt
        have hmul := mul_lt_mul'' hlt hA (norm_nonneg _) hf₀_nn
        have hprod : Real.exp ((1 - θ) * D) * Real.exp (θ * D) = Real.exp D := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have hpow : Real.exp (θ * D) ≤ f₁ u := by
        calc Real.exp (θ * D) = Real.exp (2 * k * ((1 - θ) * D)) := by congr 1; rw [← mul_assoc, hθ_ident]
          _ = (Real.exp ((1 - θ) * D)) ^ (2 * k) := by rw [← Real.exp_mul, mul_comm]
          _ ≤ ‖riemannZeta (((1 / 2 + σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (2 * k) :=
              Real.rpow_le_rpow (Real.exp_pos _).le hB (by positivity)
      linarith
  -- Continuity & integrability of `f₀` and `f₁` on `[T, 2T]`
  have hcont_z : ∀ σ : ℝ, ContinuousOn (fun u : ℝ => riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I))
      (Set.Icc T (2 * T)) := fun σ u hu => by
    have hs1 : (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith [hu.1]
    have hdiff : ContinuousAt riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
      (differentiableAt_riemannZeta hs1).continuousAt
    have hlin : Continuous (fun v : ℝ => (((1 / 2 + σ : ℝ) : ℂ) + (v : ℂ) * Complex.I)) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (ContinuousAt.comp (f := fun v : ℝ => (((1 / 2 + σ : ℝ) : ℂ) + (v : ℂ) * Complex.I))
      hdiff hlin.continuousAt).continuousWithinAt
  have hcont_f₀ : ContinuousOn f₀ (Set.Icc T (2 * T)) := fun u hu => by
    have hζ₀_ne : riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
      riemannZeta_ne_zero_of_re_gt_half_RH hRH hσ₀ (by linarith [hu.1])
    exact ((hcont_z σ₀ u hu).norm.inv₀ (norm_ne_zero_iff.mpr hζ₀_ne))
  have hcont_f₁ : ContinuousOn f₁ (Set.Icc T (2 * T)) := fun u hu =>
    ((hcont_z σ₁ u hu).norm.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 2 * k)))
  have hint_f₀ : IntegrableOn f₀ (Set.Icc T (2 * T)) := hcont_f₀.integrableOn_compact isCompact_Icc
  have hint_f₁ : IntegrableOn f₁ (Set.Icc T (2 * T)) := hcont_f₁.integrableOn_compact isCompact_Icc
  have hfin_S : MeasureTheory.volume S ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hSsub)
  have hint_c : IntegrableOn (fun _ : ℝ => Real.exp (θ * D)) S :=
    integrableOn_const (hs := hfin_S)
  have hstep1 : Real.exp (θ * D) * (MeasureTheory.volume S).toReal ≤ ∫ u in S, (f₀ u + f₁ u) := by
    have h1 : ∫ _ in S, Real.exp (θ * D) = (MeasureTheory.volume S).toReal * Real.exp (θ * D) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]
    have h2 : ∫ _ in S, Real.exp (θ * D) ≤ ∫ u in S, (f₀ u + f₁ u) :=
      MeasureTheory.setIntegral_mono_on hint_c ((hint_f₀.add hint_f₁).mono_set hSsub) hSm hpt
    linarith
  have hstep2 : ∫ u in S, (f₀ u + f₁ u) ≤ ∫ u in Set.Icc T (2 * T), (f₀ u + f₁ u) :=
    MeasureTheory.setIntegral_mono_set (hint_f₀.add hint_f₁)
      (ae_of_all _ fun u => add_nonneg (inv_nonneg.mpr (norm_nonneg _)) (Real.rpow_nonneg (norm_nonneg _) _))
      (ae_of_all _ fun u hu => hSsub hu)
  have hstep3 : ∫ u in Set.Icc T (2 * T), (f₀ u + f₁ u) =
      (∫ u in T..(2 * T), f₀ u) + (∫ u in T..(2 * T), f₁ u) := by
    rw [MeasureTheory.integral_add hint_f₀ hint_f₁,
        MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T),
        ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
  have htot : Real.exp (θ * D) * ((MeasureTheory.volume S).toReal / T) ≤
      I_neg_half σ₀ T + (1 / T) * ∫ u in T..(2 * T), f₁ u := by
    unfold I_neg_half
    have h1 := div_le_div_of_nonneg_right (hstep1.trans (hstep2.trans_eq hstep3)) hT_pos.le
    have h2 : Real.exp (θ * D) * (MeasureTheory.volume S).toReal / T =
        Real.exp (θ * D) * ((MeasureTheory.volume S).toReal / T) := by ring
    have h3 : ((∫ u in T..(2 * T), f₀ u) + ∫ u in T..(2 * T), f₁ u) / T =
        (1 / T) * (∫ u in T..(2 * T), f₀ u) + (1 / T) * ∫ u in T..(2 * T), f₁ u := by ring
    linarith
  have hexp_pos : 0 < Real.exp (θ * D) := Real.exp_pos _
  calc (MeasureTheory.volume S).toReal / T
      = Real.exp (-(θ * D)) * (Real.exp (θ * D) * ((MeasureTheory.volume S).toReal / T)) := by
          rw [Real.exp_neg]; field_simp [hexp_pos.ne']
    _ ≤ Real.exp (-(θ * D)) * (I_neg_half σ₀ T + (1 / T) * ∫ u in T..(2 * T), f₁ u) :=
        mul_le_mul_of_nonneg_left htot (Real.exp_pos _).le
    _ = _ := by congr 2; dsimp only [θ]; ring

/-- **Concrete `k = 1` Two-Event Measure Bound (Event A `F141Main` + Event B Unconditional `HL`):**
For every `c > 0`, there exist `C_1 > 0` and `T_1 ≥ 1000` such that under `RiemannHypothesis`,
for all `T ≥ T_1`, `c / L_T T ≤ σ₀ ≤ 1/2`, `0 ≤ σ₁ ≤ 2`, `D > 0`, and measurable `S ⊆ [T, 2T]`
with `log (‖ζ(1/2 + σ₁ + iu)‖ / ‖ζ(1/2 + σ₀ + iu)‖) ≥ D` on `S`:
`(volume S).toReal / T ≤ exp(-(2/3) D) * (C_1 * σ₀^{-1/4} + 350 * log T)`. -/
theorem eventA_eventB_hl_measure_bound {c : ℝ} (hc : 0 < c) :
    ∃ C_1 T_1 : ℝ, 0 < C_1 ∧ 1000 ≤ T_1 ∧
      ∀ (_hRH : RiemannHypothesis) {T σ₀ σ₁ D : ℝ} {S : Set ℝ},
        T_1 ≤ T → c / L_T T ≤ σ₀ → σ₀ ≤ 1 / 2 → 0 ≤ σ₁ → σ₁ ≤ 2 → 0 < D →
        MeasurableSet S → S ⊆ Set.Icc T (2 * T) →
        (∀ u ∈ S, D ≤ Real.log (‖riemannZeta (((1 / 2 + σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                                 ‖riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖)) →
        (MeasureTheory.volume S).toReal / T ≤
          Real.exp (-(2 / 3 : ℝ) * D) * (C_1 * σ₀ ^ (-(1 / 4 : ℝ)) + 350 * Real.log T) := by
  obtain ⟨C_1, T_1, hC₁, hT₁, hf141⟩ := f141_main_bucket_b_zero_bundle.1 hc
  refine ⟨C_1, max T_1 1000, hC₁, le_max_right _ _, fun hRH {T σ₀ σ₁ D S} hT hσ₀_lo hσ₀_hi hσ₁_lo hσ₁_hi hD hSm hSsub hlb => ?_⟩
  have hT1000 : 1000 ≤ T := le_trans (le_max_right _ _) hT
  have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
  have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le (div_pos hc hLT) hσ₀_lo
  have hgen := eventA_eventB_general_k_measure_bound (k := 1) (by linarith) hσ₀_pos hσ₁_lo
    zero_lt_one hD hRH hSm hSsub hlb
  have hσ₀_seam : c / MicroWindow.SeamC.L_T T ≤ σ₀ := by
    have hle : c / MicroWindow.SeamC.L_T T ≤ c / L_T T :=
      div_le_div_of_nonneg_left hc.le hLT (L_T_le_log (by linarith))
    exact hle.trans hσ₀_lo
  have hA := hf141 hRH (le_trans (le_max_left _ _) hT) hσ₀_seam hσ₀_hi
  have hB := hardy_littlewood_second_moment_le (T := T) (by linarith) hσ₁_lo hσ₁_hi
  have hpow2 : (∫ u in T..(2 * T), ‖riemannZeta (((1 / 2 + σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ (2 * (1 : ℝ))) =
      ∫ u in T..(2 * T), ‖riemannZeta (((1 / 2 + σ₁ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun u _ => ?_; norm_num
  rw [hpow2] at hgen
  have h23 : -(2 * (1 : ℝ) / (2 * (1 : ℝ) + 1)) * D = -(2 / 3 : ℝ) * D := by ring
  rw [h23] at hgen
  exact hgen.trans (mul_le_mul_of_nonneg_left (add_le_add hA hB) (Real.exp_pos _).le)

/-! ## 3. Merged-Clump Slope `κ`, Certified `LP6`/`LP7`/`LP9` & Power Loss `ε(M₀) → 0` -/

/-- Net merged-clump exponential decay slope
`κ(M₀, k, p) = (1 - 1/p) * (2k / (2k + 1)) * (log (M₀ / 6) - c0_had) - 4π / M₀`. -/
def mergedClumpSlope (M₀ k p : ℝ) : ℝ :=
  (1 - 1 / p) * (2 * k / (2 * k + 1)) * (Real.log (M₀ / 6) - c0_had) - 4 * Real.pi / M₀

/-- Fixed-`M₀` sub-threshold power loss exponent
`ε(M₀, k, p) = (4π / M₀) * (1 + p + (1 - 1/p) * k / 2) / κ(M₀, k, p)`. -/
def fixedM0PowerLoss (M₀ k p : ℝ) : ℝ :=
  (4 * Real.pi / M₀) * (1 + p + (1 - 1 / p) * k / 2) / mergedClumpSlope M₀ k p

private lemma c0_had_lt_25 : c0_had < 25 / 10 := by
  unfold c0_had
  have hsq2 : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hprod : Real.pi * Real.sqrt 2 < Real.exp (3 / 2 : ℝ) := by
    have he1 : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (271 / 100 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hsq_e : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have h446 : (446 / 100 : ℝ) ^ 2 < (Real.exp (3 / 2 : ℝ)) ^ 2 := by
      rw [hsq_e]; linarith [show (446 / 100 : ℝ) ^ 2 < (271 / 100 : ℝ) ^ 3 by norm_num]
    have h446' : (446 / 100 : ℝ) < Real.exp (3 / 2 : ℝ) := by nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    nlinarith [Real.pi_pos, Real.sqrt_nonneg 2]
  have hlog : Real.log (Real.pi * Real.sqrt 2) < 3 / 2 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]; exact hprod
  linarith

private lemma log_200_div_6_sub_c0_gt_one : 1 < Real.log (200 / 6 : ℝ) - c0_had := by
  unfold c0_had
  have hsq2 : Real.sqrt 2 < 142 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have he2 : Real.exp 2 < 74 / 10 := by
    have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have h2 : (Real.exp 1) ^ 2 < (272 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_nat_mul] at h2; norm_num at h2 ⊢; linarith
  have hpisq : Real.pi * Real.sqrt 2 < 45 / 10 := by nlinarith [Real.pi_pos, Real.sqrt_nonneg 2]
  have hprod : Real.exp 2 * (Real.pi * Real.sqrt 2) < 200 / 6 := by
    nlinarith [Real.exp_pos 2, Real.pi_pos, Real.sqrt_nonneg 2, hpisq]
  have hlog := Real.log_lt_log (by positivity) hprod
  rw [Real.log_mul (Real.exp_pos 2).ne' (by positivity), Real.log_exp] at hlog
  linarith

private lemma log_500_div_6_sub_c0_gt_19_div_10 : (19 / 10 : ℝ) < Real.log (500 / 6 : ℝ) - c0_had := by
  have h1 := log_200_div_6_sub_c0_gt_one
  have h25 : Real.exp (9 / 10 : ℝ) < 5 / 2 := by
    have h10 : (Real.exp (9 / 10 : ℝ)) ^ 10 = (Real.exp 1) ^ 9 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
    have he1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have h9 : (Real.exp 1) ^ 9 < (272 / 100 : ℝ) ^ 9 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have hcmp : (272 / 100 : ℝ) ^ 9 < (5 / 2 : ℝ) ^ 10 := by norm_num
    have hlt10 : (Real.exp (9 / 10 : ℝ)) ^ 10 < (5 / 2 : ℝ) ^ 10 := by linarith
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) hge 10
    linarith
  have hlog25 : (9 / 10 : ℝ) < Real.log (5 / 2 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact h25
  have hsplit : Real.log (500 / 6 : ℝ) = Real.log (200 / 6 : ℝ) + Real.log (5 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
  linarith

/-- **Certified `LP6`, `LP7`, `LP9` & Asymptotic Fixed-`M₀` Power Loss `ε(M₀) → 0` (`785` Thm. 1A):**
1. `LP6`: `4 / 15 < mergedClumpSlope 200 1 2`;
2. `LP7`: `181 / 300 < mergedClumpSlope 500 1 2`;
3. `LP9`: `2 * 2 / (2 * 2 + 1) = 4 / 5` (Ingham `k = 2` Event B slope);
4. For every `k > 0` and `p > 1`, `Tendsto (fun M₀ => fixedM0PowerLoss M₀ k p) atTop (𝓝 0)` with
   explicit `O(1 / (M₀ log M₀))` bound for large `M₀`. -/
theorem merged_clump_slope_LP6_LP7_LP9_and_power_loss_tendsto_zero :
    (4 / 15 : ℝ) < mergedClumpSlope 200 1 2 ∧
    (181 / 300 : ℝ) < mergedClumpSlope 500 1 2 ∧
    (2 * (2 : ℝ) / (2 * (2 : ℝ) + 1) = 4 / 5) ∧
    (∀ {k p : ℝ}, 0 < k → 1 < p →
      Tendsto (fun M₀ : ℝ => fixedM0PowerLoss M₀ k p) atTop (𝓝 0)) := by
  have hlp6 : (4 / 15 : ℝ) < mergedClumpSlope 200 1 2 := by
    unfold mergedClumpSlope
    have hlog := log_200_div_6_sub_c0_gt_one
    have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hcoeff : (1 - 1 / (2 : ℝ)) * (2 * 1 / (2 * 1 + 1)) = 1 / 3 := by norm_num
    rw [hcoeff]; linarith
  have hlp7 : (181 / 300 : ℝ) < mergedClumpSlope 500 1 2 := by
    unfold mergedClumpSlope
    have hlog := log_500_div_6_sub_c0_gt_19_div_10
    have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
    have hcoeff : (1 - 1 / (2 : ℝ)) * (2 * 1 / (2 * 1 + 1)) = 1 / 3 := by norm_num
    rw [hcoeff]; linarith
  have hlp9 : 2 * (2 : ℝ) / (2 * (2 : ℝ) + 1) = 4 / 5 := by norm_num
  refine ⟨hlp6, hlp7, hlp9, fun {k p} hk hp => ?_⟩
  set c_kp : ℝ := (1 - 1 / p) * (2 * k / (2 * k + 1))
  have hckp : 0 < c_kp := mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)) (by positivity)
  set B_kp : ℝ := 1 + p + (1 - 1 / p) * k / 2
  have hBkp : 0 < B_kp := by
    have : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)
    positivity
  set M_cut : ℝ := max 500 (max (6 * Real.exp (c0_had + 2)) (8 * Real.pi / c_kp))
  have hMcut_pos : 0 < M_cut := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine squeeze_zero' (g := fun M₀ : ℝ => (4 * Real.pi * B_kp / c_kp) / M₀) ?_ ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop M_cut] with M₀ hM₀
    have hM0_pos : 0 < M₀ := lt_of_lt_of_le hMcut_pos hM₀
    have hlog_ge2 : 2 ≤ Real.log (M₀ / 6) - c0_had := by
      have h1 : 6 * Real.exp (c0_had + 2) ≤ M₀ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM₀
      have h2 : Real.exp (c0_had + 2) ≤ M₀ / 6 := by linarith
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp] at h3; linarith
    have h4pi_le : 4 * Real.pi / M₀ ≤ c_kp / 2 := by
      have h1 : 8 * Real.pi / c_kp ≤ M₀ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM₀
      rw [div_le_iff₀ hM0_pos]
      have h2 := (div_le_iff₀ hckp).mp h1
      linarith
    have hκ_ge : c_kp ≤ mergedClumpSlope M₀ k p := by
      unfold mergedClumpSlope; change c_kp ≤ c_kp * (Real.log (M₀ / 6) - c0_had) - 4 * Real.pi / M₀
      nlinarith
    unfold fixedM0PowerLoss
    exact div_nonneg (by positivity) (lt_of_lt_of_le hckp hκ_ge).le
  · filter_upwards [Filter.eventually_ge_atTop M_cut] with M₀ hM₀
    have hM0_pos : 0 < M₀ := lt_of_lt_of_le hMcut_pos hM₀
    have hlog_ge2 : 2 ≤ Real.log (M₀ / 6) - c0_had := by
      have h1 : 6 * Real.exp (c0_had + 2) ≤ M₀ :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM₀
      have h2 := Real.log_le_log (Real.exp_pos _) (show Real.exp (c0_had + 2) ≤ M₀ / 6 by linarith)
      rw [Real.log_exp] at h2; linarith
    have h4pi_le : 4 * Real.pi / M₀ ≤ c_kp / 2 := by
      have h1 : 8 * Real.pi / c_kp ≤ M₀ :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM₀
      rw [div_le_iff₀ hM0_pos]
      have h2 := (div_le_iff₀ hckp).mp h1
      linarith
    have hκ_ge : c_kp ≤ mergedClumpSlope M₀ k p := by
      unfold mergedClumpSlope; change c_kp ≤ c_kp * (Real.log (M₀ / 6) - c0_had) - 4 * Real.pi / M₀
      nlinarith
    unfold fixedM0PowerLoss
    calc (4 * Real.pi / M₀) * B_kp / mergedClumpSlope M₀ k p
        ≤ (4 * Real.pi / M₀) * B_kp / c_kp :=
          div_le_div_of_nonneg_left (by positivity) hckp hκ_ge
      _ = (4 * Real.pi * B_kp / c_kp) / M₀ := by ring
  · have hinv : Tendsto (fun M₀ : ℝ => (4 * Real.pi * B_kp / c_kp) * M₀⁻¹) atTop (𝓝 ((4 * Real.pi * B_kp / c_kp) * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using hinv

/-! ## 4. Headline `785` Theorem 1A: Fixed-`M₀` Arbitrary Merged-Clump Closure -/

/-- **Headline `785` Theorem 1A (Fixed-`M₀` Arbitrary Merged-Clump Closure):**
Under `RiemannHypothesis`, for EVERY `δ > 0` and `C₀ ≥ 1`, there exist `M₀ ≥ 500`, `C_1 > 0`,
`K_Har > 0`, and `T₀ ≥ 1000` such that:
1. Positive net slope `0 < mergedClumpSlope M₀ 1 2` and sub-`δ` power loss
   `fixedM0PowerLoss M₀ 1 2 < δ / 2`;
2. **Explicit `(1 + ε)`-Adic `(m_J, W̃_J)`-Bin Grid (`≤ (3/ε)² L_2²` bins):** for all `T ≥ T₀` and
   `ε ∈ (0, 1]`, the finite bin grid `Finset.range (B + 1) ×ˢ Finset.range (B + 1)` has cardinality
   `≤ (3 / ε)² * (L_2 T)²` and brackets every merged clump `(m_J, W_J) ∈ [1, L_T T]²`;
3. **Binned Merged-Clump Hadamard + Event A (`companion`) + Event B (`HL`) Measure Bound:**
   for every `T ≥ T₀`, every merged clump `[u_L, u_R] ⊆ [T, 2T]` of width `W_J ≥ 1`, zero count
   `m_J = (Zeta23.Ncount u_L u_R : ℝ)`, density `ρ_J = m_J / W_J ≥ M₀ / 6`, `2 m_J / L_T T ≤ 3/2`,
   and `2π W_J / L_T T ≤ 1/2`, every measurable `S ⊆ [u_L, u_R]` obeys
   `(volume S).toReal / T ≤ exp(-(2/3) * (m_J * (log ρ_J - c0_had) + π W_J - 1)) * (C_1 * (2π W_J / L_T T)^{-1/4} + 350 log T)`;
4. **Three-Regime Bulk `M_hor_subset` + Coupled Fixed-`M₀` Closure (`L_T^{-(2+δ)}`, `L_T^{-(1+δ)}`, `L_T^{-(1/4+δ)}`):**
   for all `T ≥ T₀`, `M_hor_subset p T (alpha0 T) (B_L T C₀ (2 C_roof M₀)) ≤ K_Har * T * (L_T T)^{1 + p²}`
   across omni (`p = 2, θ₀ = 2`), separated (`p = 5/2, θ₀ = 1`), and non-adaptive (`p = 1, θ₀ = 1/4`),
   and multiplying by any `0 ≤ η_e ≤ (L_T T)^{-(θ₀ + δ)}` closes
   `(M_hor_subset p T (alpha0 T) (B_L T C₀ (2 C_roof M₀)) / (T * (L_T T)^{1 + p² - θ₀ - fixedM0PowerLoss M₀ 1 2})) * η_e ≤ K_Har * (L_T T)^{-δ/2} → 0`! -/
theorem thm1A_fixed_M0_merged_clump_closure (hRH : RiemannHypothesis) {δ C₀ : ℝ}
    (hδ : 0 < δ) (hC₀ : 1 ≤ C₀) :
    ∃ M₀ C_1 K_Har T₀ : ℝ, 500 ≤ M₀ ∧ 0 < C_1 ∧ 0 < K_Har ∧ 1000 ≤ T₀ ∧
      0 < mergedClumpSlope M₀ 1 2 ∧
      fixedM0PowerLoss M₀ 1 2 < δ / 2 ∧
      (∀ {T ε : ℝ}, T₀ ≤ T → 0 < ε → ε ≤ 1 →
        let B : ℕ := adicBinIndex ε (L_T T)
        let bins : Finset (ℕ × ℕ) := Finset.range (B + 1) ×ˢ Finset.range (B + 1)
        (bins.card : ℝ) ≤ (3 / ε) ^ 2 * (L_2 T) ^ 2 ∧
        ∀ {m_J W_J : ℝ}, 1 ≤ m_J → m_J ≤ L_T T → 1 ≤ W_J → W_J ≤ L_T T →
          (adicBinIndex ε m_J, adicBinIndex ε W_J) ∈ bins ∧
          (1 + ε) ^ adicBinIndex ε m_J ≤ m_J ∧ m_J ≤ (1 + ε) ^ (adicBinIndex ε m_J + 1) ∧
          (1 + ε) ^ adicBinIndex ε W_J ≤ W_J ∧ W_J ≤ (1 + ε) ^ (adicBinIndex ε W_J + 1)) ∧
      (∀ {T u_L u_R : ℝ} {S : Set ℝ}, T₀ ≤ T → T ≤ u_L → u_L < u_R → u_R ≤ 2 * T →
        let W_J : ℝ := unfoldedWidth T u_L u_R
        let m_J : ℝ := (Zeta23.Ncount u_L u_R : ℝ)
        let ρ_J : ℝ := m_J / W_J
        1 ≤ W_J → M₀ / 6 ≤ ρ_J → 2 * m_J / L_T T ≤ 3 / 2 → 2 * Real.pi * W_J / L_T T ≤ 1 / 2 →
        MeasurableSet S → S ⊆ Set.Icc u_L u_R →
        (MeasureTheory.volume S).toReal / T ≤
          Real.exp (-(2 / 3 : ℝ) * (m_J * Real.log ρ_J - c0_had * m_J + Real.pi * W_J - 1)) *
            (C_1 * (2 * Real.pi * W_J / L_T T) ^ (-(1 / 4 : ℝ)) + 350 * Real.log T)) ∧
      (∀ {T : ℝ}, T₀ ≤ T →
        -- Omni (`p = 2`, `θ₀ = 2`)
        M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤ K_Har * T * (L_T T) ^ (5 : ℝ) ∧
        (∀ {η_e : ℝ}, 0 ≤ η_e → η_e ≤ (L_T T) ^ (-(2 + δ)) →
          (M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) /
            (T * (L_T T) ^ (3 - fixedM0PowerLoss M₀ 1 2))) * η_e ≤ K_Har * (L_T T) ^ (-(δ / 2))) ∧
        -- Separated (`p = 5/2`, `θ₀ = 1`)
        M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤ K_Har * T * (L_T T) ^ (29 / 4 : ℝ) ∧
        (∀ {η_e : ℝ}, 0 ≤ η_e → η_e ≤ (L_T T) ^ (-(1 + δ)) →
          (M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) /
            (T * (L_T T) ^ (25 / 4 - fixedM0PowerLoss M₀ 1 2))) * η_e ≤ K_Har * (L_T T) ^ (-(δ / 2))) ∧
        -- Non-adaptive (`p = 1`, `θ₀ = 1/4`)
        M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤ K_Har * T * (L_T T) ^ (2 : ℝ) ∧
        (∀ {η_e : ℝ}, 0 ≤ η_e → η_e ≤ (L_T T) ^ (-(1 / 4 + δ)) →
          (M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) /
            (T * (L_T T) ^ (7 / 4 - fixedM0PowerLoss M₀ 1 2))) * η_e ≤ K_Har * (L_T T) ^ (-(δ / 2)))) ∧
      Tendsto (fun T : ℝ => K_Har * (L_T T) ^ (-(δ / 2))) atTop (𝓝 0) := by
  have htend := merged_clump_slope_LP6_LP7_LP9_and_power_loss_tendsto_zero.2.2.2
    (k := 1) (p := 2) zero_lt_one one_lt_two
  have hev_loss : ∀ᶠ M₀ in atTop, fixedM0PowerLoss M₀ 1 2 < δ / 2 :=
    (tendsto_order.mp htend).2 (δ / 2) (by positivity)
  have hev_M : ∀ᶠ M₀ in atTop, (500 : ℝ) ≤ M₀ ∧ fixedM0PowerLoss M₀ 1 2 < δ / 2 :=
    (Filter.eventually_ge_atTop (500 : ℝ)).and hev_loss
  obtain ⟨M₀, hM₀_500, hloss_lt⟩ := hev_M.exists
  have hκ_pos : 0 < mergedClumpSlope M₀ 1 2 := by
    have h500 := merged_clump_slope_LP6_LP7_LP9_and_power_loss_tendsto_zero.2.1
    have hlog_mono : Real.log (500 / 6 : ℝ) ≤ Real.log (M₀ / 6) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hinv_mono : 4 * Real.pi / M₀ ≤ 4 * Real.pi / 500 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hM₀_500
    unfold mergedClumpSlope at h500 ⊢
    have hcoeff : (1 - 1 / (2 : ℝ)) * (2 * 1 / (2 * 1 + 1)) = 1 / 3 := by norm_num
    rw [hcoeff] at h500 ⊢; linarith
  obtain ⟨C_1, T_1, hC₁, hT₁, hAB⟩ := eventA_eventB_hl_measure_bound (c := 2 * Real.pi) (by positivity)
  have hC₁_nn : 0 ≤ 2 * C_roof * M₀ := by unfold C_roof; positivity
  obtain ⟨K_o, T_o, hKo, hTo, hMhor_o⟩ := f146_M_hor_B_L_bound (k := 2) (C₀ := C₀)
    (C₁ := 2 * C_roof * M₀) hRH zero_lt_two hC₀ hC₁_nn
  obtain ⟨K_s, T_s, hKs, hTs, hMhor_s⟩ := f146_M_hor_B_L_bound (k := 5 / 2) (C₀ := C₀)
    (C₁ := 2 * C_roof * M₀) hRH (by norm_num) hC₀ hC₁_nn
  obtain ⟨K_n, T_n, hKn, hTn, hMhor_n⟩ := f146_M_hor_B_L_bound (k := 1) (C₀ := C₀)
    (C₁ := 2 * C_roof * M₀) hRH zero_lt_one hC₀ hC₁_nn
  set K_Har : ℝ := max K_o (max K_s K_n)
  have hKHar : 0 < K_Har := lt_of_lt_of_le hKo (le_max_left _ _)
  set T₀ : ℝ := max (max (max T_1 T_o) (max T_s T_n)) 1000
  have hT₀_1000 : 1000 ≤ T₀ := le_max_right _ _
  refine ⟨M₀, C_1, K_Har, T₀, hM₀_500, hC₁, hKHar, hT₀_1000, hκ_pos, hloss_lt, ?_, ?_, ?_, ?_⟩
  · intro T ε hT hε0 hε1
    have hT1000 : 1000 ≤ T := le_trans hT₀_1000 hT
    have hL2_1 : 1 ≤ L_2 T := by
      unfold L_2; rw [Real.le_log_iff_exp_le (Real.log_pos (by linarith)),
        Real.le_log_iff_exp_le (by linarith)]
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he3 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr he1
      have h3 : Real.exp 3 < 27 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
        linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
      linarith
    exact adic_bin_covering_and_count hT1000 hL2_1 hε0 hε1
  · intro T u_L u_R S hT huL huLR huR W_J m_J ρ_J hW1 hρ hm_cap hσ₀_hi hSm hSsub
    have hT1000 : 1000 ≤ T := le_trans hT₀_1000 hT
    have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
    have hLT : 0 < L_T T := L_T_pos hT_pi
    have hρ_gt_pi : Real.pi < ρ_J := by linarith [Real.pi_lt_four]
    have hD_pos : 0 < m_J * Real.log ρ_J - c0_had * m_J + Real.pi * W_J - 1 := by
      have hm_ge : (500 / 6 : ℝ) ≤ m_J := by
        have hW_pos : 0 < W_J := by linarith
        have hm_eq : m_J = ρ_J * W_J := by dsimp only [ρ_J]; exact (div_mul_cancel₀ m_J hW_pos.ne').symm
        nlinarith
      have hlog_ge : (19 / 10 : ℝ) < Real.log ρ_J - c0_had := by
        have h1 := log_500_div_6_sub_c0_gt_19_div_10
        have h2 : Real.log (500 / 6 : ℝ) ≤ Real.log ρ_J := Real.log_le_log (by norm_num) (by linarith)
        linarith
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hS_T : S ⊆ Set.Icc T (2 * T) := hSsub.trans (Set.Icc_subset_Icc huL huR)
    have hσ₀_lo : 2 * Real.pi / L_T T ≤ 2 * Real.pi * W_J / L_T T :=
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hLT.le
    have hσ₁_nn : 0 ≤ 2 * m_J / L_T T := div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hLT.le
    refine hAB hRH (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hT)
      hσ₀_lo hσ₀_hi hσ₁_nn (by linarith) hD_pos hSm hS_T fun u hu => ?_
    have hhad := merged_clump_hadamard_vertical_shift hRH hT1000 huL huLR huR hρ_gt_pi hm_cap u (hSsub hu)
    have hmargin_nn : 0 ≤ (m_J / 2) * Real.log (1 + Real.pi ^ 2 / ρ_J ^ 2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg Real.pi) (sq_nonneg ρ_J)]))
    linarith
  · intro T hT
    have hT1000 : 1000 ≤ T := le_trans hT₀_1000 hT
    have hTpos : 0 < T := by linarith
    have hLT_gt1 : 1 < L_T T := by
      unfold L_T; rw [Real.lt_log_iff_exp_lt (by positivity)]
      have h1 : 2 * Real.pi * Real.exp 1 < 1000 := by
        nlinarith [Real.pi_lt_four, Real.pi_pos, Real.exp_one_lt_d9, Real.exp_pos 1]
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hLT : 0 < L_T T := by linarith
    have hMo : M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤ K_Har * T * (L_T T) ^ (5 : ℝ) := by
      have h1 := hMhor_o T (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hT)
      rw [show (1 + (2 : ℝ) ^ 2) = 5 by norm_num] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hTpos.le) (Real.rpow_nonneg hLT.le _))
    have hMs : M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤ K_Har * T * (L_T T) ^ (29 / 4 : ℝ) := by
      have h1 := hMhor_s T (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hT)
      rw [show (1 + (5 / 2 : ℝ) ^ 2) = 29 / 4 by norm_num] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (le_max_right _ _)) hTpos.le) (Real.rpow_nonneg hLT.le _))
    have hMn : M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) ≤ K_Har * T * (L_T T) ^ (2 : ℝ) := by
      have h1 := hMhor_n T (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hT)
      rw [show (1 + (1 : ℝ) ^ 2) = 2 by norm_num] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _) (le_max_right _ _)) hTpos.le) (Real.rpow_nonneg hLT.le _))
    have hcouple : ∀ {M_val α_m θ₀ η_e : ℝ}, M_val ≤ K_Har * T * (L_T T) ^ α_m →
        0 ≤ η_e → η_e ≤ (L_T T) ^ (-(θ₀ + δ)) →
        (M_val / (T * (L_T T) ^ (α_m - θ₀ - fixedM0PowerLoss M₀ 1 2))) * η_e ≤ K_Har * (L_T T) ^ (-(δ / 2)) := by
      intro M_val α_m θ₀ η_e hM hη0 hη
      have hden_pos : 0 < T * (L_T T) ^ (α_m - θ₀ - fixedM0PowerLoss M₀ 1 2) :=
        mul_pos hTpos (Real.rpow_pos_of_pos hLT _)
      have hdiv : M_val / (T * (L_T T) ^ (α_m - θ₀ - fixedM0PowerLoss M₀ 1 2)) ≤
          K_Har * (L_T T) ^ (θ₀ + fixedM0PowerLoss M₀ 1 2) := by
        rw [div_le_iff₀ hden_pos]
        calc M_val ≤ K_Har * T * (L_T T) ^ α_m := hM
          _ = K_Har * (L_T T) ^ (θ₀ + fixedM0PowerLoss M₀ 1 2) * (T * (L_T T) ^ (α_m - θ₀ - fixedM0PowerLoss M₀ 1 2)) := by
              have hadd : (L_T T) ^ (θ₀ + fixedM0PowerLoss M₀ 1 2) * (L_T T) ^ (α_m - θ₀ - fixedM0PowerLoss M₀ 1 2) = (L_T T) ^ α_m := by
                rw [← Real.rpow_add hLT]; congr 1; ring
              calc K_Har * T * (L_T T) ^ α_m
                  = K_Har * T * ((L_T T) ^ (θ₀ + fixedM0PowerLoss M₀ 1 2) * (L_T T) ^ (α_m - θ₀ - fixedM0PowerLoss M₀ 1 2)) := by rw [hadd]
                _ = _ := by ring
      have hprod := (mul_le_mul_of_nonneg_right hdiv hη0).trans
        (mul_le_mul_of_nonneg_left hη (mul_nonneg hKHar.le (Real.rpow_nonneg hLT.le _)))
      have hrhs : K_Har * (L_T T) ^ (θ₀ + fixedM0PowerLoss M₀ 1 2) * (L_T T) ^ (-(θ₀ + δ)) =
          K_Har * (L_T T) ^ (θ₀ + fixedM0PowerLoss M₀ 1 2 + -(θ₀ + δ)) := by
        rw [mul_assoc, ← Real.rpow_add hLT]
      exact (hprod.trans_eq hrhs).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLT_gt1.le (by linarith)) hKHar.le)
    refine ⟨hMo, fun hη0 hη => ?_, hMs, fun hη0 hη => ?_, hMn, fun hη0 hη => ?_⟩
    · simpa only [show (5 : ℝ) - 2 = 3 by norm_num] using hcouple (α_m := 5) (θ₀ := 2) hMo hη0 hη
    · simpa only [show (29 / 4 : ℝ) - 1 = 25 / 4 by norm_num] using hcouple (α_m := 29 / 4) (θ₀ := 1) hMs hη0 hη
    · simpa only [show (2 : ℝ) - 1 / 4 = 7 / 4 by norm_num] using hcouple (α_m := 2) (θ₀ := 1 / 4) hMn hη0 hη
  · have hLT_top : Tendsto L_T atTop atTop := by
      unfold L_T
      exact Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
    have hrpow : Tendsto (fun x : ℝ => x ^ (-(δ / 2))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by positivity)
    simpa using tendsto_const_nhds.mul (hrpow.comp hLT_top)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `LP6` (`κ(200,1,2) > 4/15`), `LP7` (`κ(500,1,2) > 181/300`), `LP9 = 4/5`,
and `thm1A_fixed_M0_merged_clump_closure` at `δ = 1/10, C₀ = 200` under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    (4 / 15 : ℝ) < mergedClumpSlope 200 1 2 ∧
    (181 / 300 : ℝ) < mergedClumpSlope 500 1 2 ∧
    (∃ M₀ C_1 K_Har T₀ : ℝ, 500 ≤ M₀ ∧ 0 < C_1 ∧ 0 < K_Har ∧ 1000 ≤ T₀ ∧
      0 < mergedClumpSlope M₀ 1 2 ∧ fixedM0PowerLoss M₀ 1 2 < (1 / 10 : ℝ) / 2) := by
  obtain ⟨h6, h7, _, _⟩ := merged_clump_slope_LP6_LP7_LP9_and_power_loss_tendsto_zero
  obtain ⟨M₀, C_1, K_Har, T₀, hM, hC, hK, hT, hκ, hε, _⟩ :=
    thm1A_fixed_M0_merged_clump_closure hRH (δ := 1 / 10) (C₀ := 200) (by norm_num) (by norm_num)
  exact ⟨h6, h7, ⟨M₀, C_1, K_Har, T₀, hM, hC, hK, hT, hκ, hε⟩⟩

end ZeroHardGapAH.MergedClumps
