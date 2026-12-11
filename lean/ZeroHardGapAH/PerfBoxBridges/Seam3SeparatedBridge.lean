/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.Seam3CZWallToMHor
import ZeroHardGapAH.PerfBoxBridges.Seam2ShiftedHarperCore
import ZeroHardGapAH.MergedClumps.Main
import ZeroHardGapAH.ChowlaShell.Main

/-!
# Paper B2-2A (`this-series`) — Seam 3 End-to-End CZ-Excised Merged-Clump `perfBoxShellEnergy` Bridges

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions):
Closes **Referee-4 Seam 3** (`B22MergedClumps` `M_hor_subset ↔ perfBoxSum` over CZ-excised merged
boxes) end-to-end under `RiemannHypothesis`, wired directly to `B22MergedClumps.{cz_besicovitch_nudge_merge_theorem,
ccm_merged_clump_cap, roof_ibp_hadamard_bound, horizontal_wall_shift_bound, wall_disk_overlap_le_three,
f153_uniform_growing_C1_bound, thm1B_f153_zero_power_loss_merged_clumps}` and `B22TT25Chowla`:
1. **`b22a_merged_clumps_separated_perfBox_bridge`:** Separated `785` Thm. 1B regime
   `η_e ≤ L_T^{-1} e^{-C_sep L_2^{5/6} L_3}` — 100% direct from `M_hor_subset` via
   `f153_uniform_growing_C1_bound` at `p = 1 + L_2^{-1/6}`, `M₀ = optimalM0Star (5/2) T`,
   yielding `perfBoxShellEnergy ≤ exp(-(C_sep / 4) L_2^{2/3} L_3) → 0 < shellEnergySmooth`.
2. **`b22a_merged_clumps_omni_perfBox_bridge`:** Omniscient clustered `785` Thm. 1B regime
   `η_e ≤ L_T^{-2} e^{-C_omni L_2^{4/5} L_3^{4/5}}` — bridges BOTH the direct `M_hor_subset 2`
   CZ horizontal-wall `L²` sum AND full `perfBoxShellEnergy ≤ exp(-(C_omni / 4) L_2^{4/5} L_3^{4/5}) → 0 < shellEnergySmooth`.
3. **`b22a_merged_clumps_nonadapt_perfBox_bridge`:** Non-adaptive `785` Thm. 1B regime
   `η_e ≤ L_T^{-1/4} e^{-C_na L_2^{2/3} L_3^2}` — bridges BOTH `M_hor_subset 1` diagonal energy
   AND full `ω`-averaged `perfBoxShellEnergy ≤ exp(-(C_na / 4) L_2^{2/3} L_3^2) → 0 < shellEnergySmooth`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.MergedClumps
open ZeroHardGapAH.ShiftedHarper
open ZeroHardGapAH.ChowlaShell
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

/-! ## 1. Shared Log-Tower Dominance & `czWallShiftExp` Helpers -/

private lemma tendsto_L2_s3 : Tendsto L_2 atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_L3_s3 : Tendsto L_3 atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L2_s3

lemma eventually_L3_pow_le_L2_rpow_s3 {α β c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, (L_3 T) ^ β ≤ c * (L_2 T) ^ α := by
  set N : ℕ := max 1 (Nat.ceil β)
  have ht : Tendsto (fun x : ℝ => (Real.log x) ^ N / x ^ α) atTop (𝓝 0) := by
    have hpow1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 N one_ne_zero
    have hsim : (fun y : ℝ => (Real.log y) ^ N / y) = fun y : ℝ => (Real.log y) ^ N / (1 * y + 0) := by ext y; ring
    rw [← hsim] at hpow1
    have hconst : Tendsto (fun x : ℝ => (α ^ N)⁻¹ * ((Real.log (x ^ α)) ^ N / (x ^ α)))
        atTop (𝓝 ((α ^ N)⁻¹ * 0)) := tendsto_const_nhds.mul (hpow1.comp (tendsto_rpow_atTop hα))
    rw [mul_zero] at hconst
    refine hconst.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_rpow hx, mul_pow]; field_simp [pow_ne_zero N hα.ne']
  filter_upwards [tendsto_L2_s3.eventually ((tendsto_order.mp ht).2 c hc),
    tendsto_L2_s3.eventually (eventually_gt_atTop (Real.exp 1))] with T hlt hL2
  have hL2p : 0 < L_2 T := lt_trans (Real.exp_pos 1) hL2
  have hL3_1 : (1 : ℝ) ≤ L_3 T := by unfold L_3; rw [Real.le_log_iff_exp_le hL2p]; exact hL2.le
  have hβN : β ≤ (N : ℝ) := (Nat.le_ceil β).trans (by exact_mod_cast le_max_right 1 (Nat.ceil β))
  have h1 : (L_3 T) ^ β ≤ (L_3 T) ^ N := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL3_1 hβN
  exact h1.trans ((div_le_iff₀ (Real.rpow_pos_of_pos hL2p α)).mp hlt.le)

lemma czWallShiftExp_le_M0_log {M₀ C_w : ℝ} (hM₀ : 3 ≤ M₀) (hCw : 0 < C_w) :
    czWallShiftExp M₀ C_w ≤ (6 + Real.pi + C_w) * M₀ * Real.log M₀ := by
  have hlog_ge1 : 1 ≤ Real.log M₀ := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have h3M : 3 * (M₀ + 1) ≤ M₀ ^ 3 := by
    have hMsq : 9 ≤ M₀ ^ 2 := by nlinarith
    have hM3 : 9 * M₀ ≤ M₀ ^ 3 := by nlinarith
    linarith
  have hlog3 : Real.log (3 * (M₀ + 1)) ≤ 3 * Real.log M₀ := by
    calc Real.log (3 * (M₀ + 1)) ≤ Real.log (M₀ ^ 3) := Real.log_le_log (by linarith) h3M
      _ = 3 * Real.log M₀ := by rw [Real.log_pow]; norm_num
  unfold czWallShiftExp
  have ht1 : 2 * M₀ * Real.log (3 * (M₀ + 1)) ≤ 6 * M₀ * Real.log M₀ := by
    have := mul_le_mul_of_nonneg_left hlog3 (by linarith : 0 ≤ 2 * M₀); linarith
  have ht2 : Real.pi * M₀ ≤ Real.pi * M₀ * Real.log M₀ :=
    le_mul_of_one_le_right (mul_nonneg Real.pi_pos.le (by linarith)) hlog_ge1
  have ht3 : C_w ≤ C_w * M₀ * Real.log M₀ := by
    have h1 : 1 ≤ M₀ * Real.log M₀ := by nlinarith
    exact (le_mul_of_one_le_right hCw.le h1).trans_eq (by ring)
  linarith

lemma eventually_optimalM0_range {p : ℝ} (hp : 0 < p) :
    ∀ᶠ T : ℝ in atTop,
      3 ≤ optimalM0Star p T ∧
      2 ≤ 2 * C_roof * optimalM0Star p T ∧
      2 * C_roof * optimalM0Star p T ≤ L_2 T / 4 ∧
      optimalM0Star p T ≤ (L_2 T) ^ (1 / (2 * p + 1)) ∧
      Real.log (optimalM0Star p T) ≤ L_3 T := by
  have h2p1 : 0 < 2 * p + 1 := by linarith
  have hCroof : 1 < 2 * C_roof := by unfold C_roof; linarith [Real.pi_gt_three]
  have hlo := eventually_L3_pow_le_L2_rpow_s3 (α := 1 / (2 * p + 1)) (β := 9 / (2 * p + 1))
    (c := 1 / 3) (by positivity) (by positivity)
  have hhi := eventually_L3_pow_le_L2_rpow_s3 (α := 1 - 1 / (2 * p + 1)) (β := 0)
    (c := 1 / (8 * C_roof)) (by
      have : 1 / (2 * p + 1) < 1 := (div_lt_one h2p1).mpr (by linarith); linarith) (div_pos one_pos (by linarith))
  filter_upwards [hlo, hhi, tendsto_L2_s3.eventually (eventually_gt_atTop (Real.exp 1)),
    tendsto_L3_s3.eventually (eventually_ge_atTop (1 : ℝ))] with T h1 h2 hL2 hL3
  have hL2p : 0 < L_2 T := lt_trans (Real.exp_pos 1) hL2
  have hL3p : 0 < L_3 T := by linarith
  have hL3_neg : (L_3 T) ^ (-(9 / (2 * p + 1))) ≤ 1 := by
    rw [Real.rpow_neg hL3p.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL3 (by positivity))
  have hM_le : optimalM0Star p T ≤ (L_2 T) ^ (1 / (2 * p + 1)) := by
    unfold optimalM0Star; exact mul_le_of_le_one_right (Real.rpow_nonneg hL2p.le _) hL3_neg
  have hM_ge3 : 3 ≤ optimalM0Star p T := by
    unfold optimalM0Star
    rw [Real.rpow_neg hL3p.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL3p _)]
    linarith
  have hM_hi : 2 * C_roof * optimalM0Star p T ≤ L_2 T / 4 := by
    rw [Real.rpow_zero] at h2
    have h8 : 8 * C_roof ≤ (L_2 T) ^ (1 - 1 / (2 * p + 1)) := by
      have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 8 * C_roof)
      rwa [mul_one, ← mul_assoc, mul_one_div_cancel (by linarith : 8 * C_roof ≠ 0), one_mul] at this
    have hprod : 8 * C_roof * (L_2 T) ^ (1 / (2 * p + 1)) ≤ L_2 T := by
      calc 8 * C_roof * (L_2 T) ^ (1 / (2 * p + 1))
          ≤ (L_2 T) ^ (1 - 1 / (2 * p + 1)) * (L_2 T) ^ (1 / (2 * p + 1)) :=
            mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hL2p.le _)
        _ = (L_2 T) ^ ((1 - 1 / (2 * p + 1)) + 1 / (2 * p + 1)) := (Real.rpow_add hL2p _ _).symm
        _ = L_2 T := by ring_nf; exact Real.rpow_one _
    have := mul_le_mul_of_nonneg_left hM_le (by linarith : 0 ≤ 8 * C_roof)
    linarith
  have hlogM : Real.log (optimalM0Star p T) ≤ L_3 T := by
    calc Real.log (optimalM0Star p T) ≤ Real.log ((L_2 T) ^ (1 / (2 * p + 1))) :=
          Real.log_le_log (by linarith) hM_le
      _ = (1 / (2 * p + 1)) * L_3 T := by rw [Real.log_rpow hL2p]; rfl
      _ ≤ 1 * L_3 T := mul_le_mul_of_nonneg_right ((div_le_one h2p1).mpr (by linarith)) hL3p.le
      _ = L_3 T := one_mul _
  exact ⟨hM_ge3, by nlinarith, hM_hi, hM_le, hlogM⟩

lemma tt25_omega_s3 {β : ℝ} (hβ : 0 < β) :
    ∃ X_ω : ℝ, 16 ≤ X_ω ∧ ∀ {X T₀ : ℝ}, X_ω ≤ X → T₀ ∈ Set.Icc (Real.sqrt X) X →
      4 ≤ β * L_2 T₀ ∧ β * L_2 T₀ ≤ β * Real.log (Real.log X) ∧
      β * L_2 T₀ ≤ Real.log T₀ ∧ alpha0 T₀ ≤ 1 / (β * L_2 T₀) ∧
      Real.exp 16 ≤ T₀ ∧ 1000 ≤ T₀ := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; rw [Real.sqrt_eq_rpow]
  have hL2_top : Tendsto (fun X : ℝ => β * L_2 (Real.sqrt X)) atTop atTop :=
    Tendsto.const_mul_atTop hβ (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hsqrt_top))
  have hL2_div_log : Tendsto (fun T : ℝ => L_2 T / Real.log T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_id
    exact h1.comp Real.tendsto_log_atTop
  have hT_all : ∀ᶠ T : ℝ in atTop, β * L_2 T ≤ Real.log T ∧ alpha0 T ≤ 1 / (β * L_2 T) ∧
      Real.exp 16 ≤ T ∧ 1000 ≤ T := by
    have ht1 : Tendsto (fun T : ℝ => β * (L_2 T / Real.log T)) atTop (𝓝 0) := by
      simpa using hL2_div_log.const_mul β
    have ht2 : Tendsto (fun T : ℝ => (4 * Real.pi * β) * (L_2 T / Real.log T)) atTop (𝓝 0) := by
      simpa using hL2_div_log.const_mul (4 * Real.pi * β)
    filter_upwards [(tendsto_order.mp ht1).2 1 one_pos,
      (tendsto_order.mp ht2).2 1 one_pos,
      eventually_ge_atTop (Real.exp 16), eventually_ge_atTop (1000 : ℝ)] with T h1 h2 h16 h1000
    have hlogp : 0 < Real.log T := Real.log_pos (by linarith)
    have hLTp : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have hL2p : 0 < L_2 T := L_2_pos (by linarith [Real.exp_one_lt_d9])
    have hhalf := half_log_le_L_T (by linarith : 100 ≤ T)
    have h1' : β * L_2 T / Real.log T < 1 := by simpa [mul_div_assoc] using h1
    have h2a : 4 * Real.pi * β * L_2 T / Real.log T < 1 := by simpa [mul_div_assoc] using h2
    refine ⟨(by simpa only [one_mul] using ((div_lt_iff₀ hlogp).mp h1').le), ?_, h16, h1000⟩
    unfold alpha0
    rw [div_le_div_iff₀ hLTp (mul_pos hβ hL2p), one_mul]
    have h2' : 4 * Real.pi * β * L_2 T ≤ Real.log T := by
      simpa only [one_mul] using ((div_lt_iff₀ hlogp).mp h2a).le
    linarith
  rw [Filter.eventually_atTop] at hT_all
  obtain ⟨T_cut, hT_cut⟩ := hT_all
  have hevX : ∀ᶠ X : ℝ in atTop, 16 ≤ X ∧ 4 ≤ β * L_2 (Real.sqrt X) ∧ T_cut ≤ Real.sqrt X :=
    (eventually_ge_atTop (16 : ℝ)).and ((hL2_top.eventually_ge_atTop 4).and (hsqrt_top.eventually_ge_atTop T_cut))
  rw [Filter.eventually_atTop] at hevX
  obtain ⟨X_ω, hX⟩ := hevX
  refine ⟨max 16 X_ω, le_max_left _ _, fun {X T₀} hX_ge hT => ?_⟩
  obtain ⟨h16, h4, hTsq⟩ := hX X (le_trans (le_max_right _ _) hX_ge)
  obtain ⟨h1, h2, h3, h4'⟩ := hT_cut T₀ (hTsq.trans hT.1)
  have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have hlog_sqrt_pos : 0 < Real.log (Real.sqrt X) := Real.log_pos (Real.lt_sqrt_of_sq_lt (by linarith))
  have hlog_T_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  exact ⟨h4.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hlog_sqrt_pos (Real.log_le_log hsqrt_pos hT.1)) hβ.le),
    mul_le_mul_of_nonneg_left (Real.log_le_log hlog_T_pos (Real.log_le_log (by linarith) hT.2)) hβ.le,
    h1, h2, h3, h4'⟩

lemma X1_alpha0_rpow_le {ω T₀ : ℝ} (hT₀ : 1000 ≤ T₀) (hω_log : ω ≤ Real.log T₀) :
    (Real.exp ω * T₀ / (2 * Real.pi)) ^ (alpha0 T₀) ≤ Real.exp (8 * Real.pi) := by
  have hX₁ : 0 < Real.exp ω * T₀ / (2 * Real.pi) := by positivity
  have hlogT : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hLT : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
  have hhalf := half_log_le_L_T (by linarith : 100 ≤ T₀)
  have hlogX₁ : Real.log (Real.exp ω * T₀ / (2 * Real.pi)) ≤ 2 * Real.log T₀ := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
    have h2pi : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
    linarith
  rw [Real.rpow_def_of_pos hX₁]
  refine Real.exp_le_exp.mpr ?_
  have hα_pos : 0 < alpha0 T₀ := alpha0_pos (by linarith [Real.pi_lt_four])
  have h1 := mul_le_mul_of_nonneg_right hlogX₁ hα_pos.le
  have h2 : 2 * Real.log T₀ * alpha0 T₀ ≤ 8 * Real.pi := by
    unfold alpha0
    rw [mul_div_assoc', div_le_iff₀ hLT]; nlinarith [Real.pi_pos]
  linarith

private lemma seam3_sep_combine_exp {T₀ M₀ C_sep C_w A_Har K_const B_len M_hor E_perf : ℝ}
    (h1000 : 1000 ≤ T₀) (hCsep : 0 < C_sep) (hCw : 0 < C_w) (hAHar : 0 < A_Har) (hKconst : 0 < K_const)
    (hL2_64 : 64 ≤ L_2 T₀) (hL3_1 : 1 ≤ L_3 T₀)
    (hM3 : 3 ≤ M₀) (h2Cr2 : 2 ≤ 2 * C_roof * M₀)
    (hMle : M₀ ≤ (L_2 T₀) ^ (1 / (6 : ℝ))) (hlogM : Real.log M₀ ≤ L_3 T₀)
    (hlog2Cr : Real.log (2 * C_roof * M₀) ≤ L_3 T₀)
    (hu_sm : 2 * (L_2 T₀) ^ (-(1 / 6 : ℝ)) * L_3 T₀ ≤ 1)
    (hbud : Real.log K_const + 2 * (6 + Real.pi + C_w) * (L_2 T₀) ^ (1 / 6 : ℝ) * L_3 T₀ +
      3 * A_Har * (2 * C_roof) ^ 2 * (L_2 T₀) ^ (1 / 3 : ℝ) * (L_3 T₀) ^ 8 + (L_2 T₀) ^ (2 / 3 : ℝ) ≤
      (C_sep / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀)
    (hBlen_nn : 0 ≤ B_len) (hMhor_nn : 0 ≤ M_hor)
    (hBlen : B_len ≤ (L_T T₀) ^ (-(1 : ℝ)) * Real.exp (-C_sep * (L_2 T₀) ^ (5 / 6 : ℝ) * L_3 T₀) * T₀ * L_T T₀)
    (hMhor : M_hor ≤ Real.exp (A_Har * (2 * C_roof * M₀) ^ (2 * (1 + (L_2 T₀) ^ (-(1 / 6 : ℝ)))) *
      (Real.log (2 * C_roof * M₀)) ^ 8) * T₀ * (L_T T₀) ^ (1 + (1 + (L_2 T₀) ^ (-(1 / 6 : ℝ))) ^ 2))
    (hperf_le : E_perf ≤ (K_const / 3) * Real.exp (2 * czWallShiftExp M₀ C_w) *
      (B_len / (T₀ * L_T T₀)) ^ (1 - 1 / (1 + (L_2 T₀) ^ (-(1 / 6 : ℝ)))) *
      (3 * M_hor / (T₀ * (L_T T₀) ^ (1 + (1 + (L_2 T₀) ^ (-(1 / 6 : ℝ)))))) ^ (1 / (1 + (L_2 T₀) ^ (-(1 / 6 : ℝ))))) :
    E_perf ≤ Real.exp (-(C_sep / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀) := by
  set u : ℝ := (L_2 T₀) ^ (-(1 / 6 : ℝ))
  set p : ℝ := 1 + u
  have hT0_pos : 0 < T₀ := by linarith
  have hL2p : 0 < L_2 T₀ := by linarith
  have hL3p : 0 < L_3 T₀ := by linarith
  have hLTp : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hL2p _
  have hu_le_half : u ≤ 1 / 2 := by
    dsimp only [u]; rw [Real.rpow_neg hL2p.le, ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hL2p _) two_pos, one_mul, one_mul]
    have h26 : (2 : ℝ) ^ (6 : ℕ) ≤ L_2 T₀ := by norm_num; linarith
    calc (2 : ℝ) = ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (L_2 T₀) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h26 (by norm_num)
  have hp1 : 1 < p := by dsimp only [p]; linarith
  have hp2 : p ≤ 2 := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hp_ne : 1 + u ≠ 0 := by linarith
  have h2CM_pos : 0 < 2 * C_roof * M₀ := by linarith
  have hlen_rat : B_len / (T₀ * L_T T₀) ≤ (L_T T₀) ^ (-(1 : ℝ)) * Real.exp (-C_sep * (L_2 T₀) ^ (5 / 6 : ℝ) * L_3 T₀) := by
    rw [div_le_iff₀ (mul_pos hT0_pos hLTp)]; exact hBlen.trans_eq (by ring)
  have hη_pow : (B_len / (T₀ * L_T T₀)) ^ (1 - 1 / p) ≤
      (L_T T₀) ^ (-(1 - 1 / p)) * Real.exp (-(C_sep / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀) := by
    have h1m_pos : 0 < 1 - 1 / p := by rw [sub_pos, div_lt_one hp_pos]; exact hp1
    have h1 := Real.rpow_le_rpow (div_nonneg hBlen_nn (mul_nonneg hT0_pos.le hLTp.le)) hlen_rat h1m_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg hLTp.le _) (Real.exp_pos _).le,
      ← Real.rpow_mul hLTp.le, ← Real.exp_mul] at h1
    have hexp_le : -C_sep * (L_2 T₀) ^ (5 / 6 : ℝ) * L_3 T₀ * (1 - 1 / p) ≤
        -(C_sep / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀ := by
      have h1m_ge : u / 2 ≤ 1 - 1 / p := by
        have : 1 - 1 / p = u / p := by dsimp only [p]; field_simp [hp_ne]; ring
        rw [this]; exact div_le_div_of_nonneg_left hu_pos.le hp_pos hp2
      have hmul_u : (L_2 T₀) ^ (5 / 6 : ℝ) * u = (L_2 T₀) ^ (2 / 3 : ℝ) := by
        dsimp only [u]; rw [← Real.rpow_add hL2p]; congr 1; norm_num
      have h2 := mul_le_mul_of_nonneg_left h1m_ge (by positivity : 0 ≤ C_sep * (L_2 T₀) ^ (5 / 6 : ℝ) * L_3 T₀)
      have hl : C_sep * (L_2 T₀) ^ (5 / 6 : ℝ) * L_3 T₀ * (u / 2) = (C_sep / 2) * ((L_2 T₀) ^ (5 / 6 : ℝ) * u) * L_3 T₀ := by ring
      rw [hl, hmul_u] at h2; linarith
    refine h1.trans (mul_le_mul (by rw [neg_one_mul]) (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (Real.rpow_nonneg hLTp.le _))
  have hM_pow : (3 * M_hor / (T₀ * (L_T T₀) ^ (1 + p))) ^ (1 / p) ≤
      3 * Real.exp (3 * A_Har * (2 * C_roof) ^ 2 * (L_2 T₀) ^ (1 / 3 : ℝ) * (L_3 T₀) ^ 8) * (L_T T₀) ^ u := by
    have hdiv : 3 * M_hor / (T₀ * (L_T T₀) ^ (1 + p)) ≤
        3 * Real.exp (A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8) * (L_T T₀) ^ (p * u) := by
      rw [div_le_iff₀ (mul_pos hT0_pos (Real.rpow_pos_of_pos hLTp _))]
      have hadd : (L_T T₀) ^ (p * u) * (L_T T₀) ^ (1 + p) = (L_T T₀) ^ (1 + p ^ 2) := by
        rw [← Real.rpow_add hLTp]; congr 1; dsimp only [p]; ring
      calc 3 * M_hor
          ≤ 3 * (Real.exp (A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8) *
              T₀ * (L_T T₀) ^ (1 + p ^ 2)) := mul_le_mul_of_nonneg_left hMhor (by norm_num)
        _ = 3 * Real.exp (A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8) *
              (L_T T₀) ^ (p * u) * (T₀ * (L_T T₀) ^ (1 + p)) := by rw [← hadd]; ring
    have h1 := Real.rpow_le_rpow
      (div_nonneg (mul_nonneg (by norm_num) hMhor_nn) (mul_nonneg hT0_pos.le (Real.rpow_nonneg hLTp.le _)))
      hdiv (div_nonneg zero_le_one hp_pos.le)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hLTp.le _),
      Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.rpow_mul hLTp.le,
      show p * u * (1 / p) = u by field_simp [hp_pos.ne']] at h1
    have h3p : (3 : ℝ) ^ (1 / p) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hp_pos).mpr hp1.le)).trans_eq (Real.rpow_one 3)
    have hA_exp : A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8 * (1 / p) ≤
        3 * A_Har * (2 * C_roof) ^ 2 * (L_2 T₀) ^ (1 / 3 : ℝ) * (L_3 T₀) ^ 8 := by
      have hM2p : (2 * C_roof * M₀) ^ (2 * p) ≤ 3 * (2 * C_roof) ^ 2 * (L_2 T₀) ^ (1 / 3 : ℝ) := by
        rw [show 2 * p = 2 + 2 * u by dsimp only [p]; ring, Real.rpow_add h2CM_pos]
        have h2u : (2 * C_roof * M₀) ^ (2 * u) ≤ 3 := by
          rw [Real.rpow_def_of_pos h2CM_pos]
          have hle1 : Real.log (2 * C_roof * M₀) * (2 * u) ≤ 1 := by
            calc Real.log (2 * C_roof * M₀) * (2 * u) ≤ L_3 T₀ * (2 * u) := mul_le_mul_of_nonneg_right hlog2Cr (by positivity)
              _ = 2 * u * L_3 T₀ := by ring
              _ ≤ 1 := hu_sm
          exact (Real.exp_le_exp.mpr hle1).trans (by linarith [Real.exp_one_lt_d9])
        have hsq : (2 * C_roof * M₀) ^ (2 : ℝ) ≤ (2 * C_roof) ^ 2 * (L_2 T₀) ^ (1 / 3 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have h1 := pow_le_pow_left₀ (by linarith) hMle 2
          rwa [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hL2p.le, show (1 / 6 : ℝ) * (2 : ℕ) = 1 / 3 by norm_num] at h1
        exact (mul_le_mul hsq h2u (Real.rpow_nonneg h2CM_pos.le _) (by positivity)).trans_eq (by ring)
      have hlog2CM_nn : 0 ≤ Real.log (2 * C_roof * M₀) := Real.log_nonneg (by linarith)
      have hlog8 : (Real.log (2 * C_roof * M₀)) ^ 8 ≤ (L_3 T₀) ^ 8 := pow_le_pow_left₀ hlog2CM_nn hlog2Cr 8
      have hinv1 : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1.le
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hM2p hAHar.le) hlog8 (by positivity) (by positivity)
      have hfin : A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8 * (1 / p) ≤
          A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8 :=
        mul_le_of_le_one_right (mul_nonneg (mul_nonneg hAHar.le (Real.rpow_nonneg h2CM_pos.le (2 * p))) (pow_nonneg hlog2CM_nn 8)) hinv1
      calc A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8 * (1 / p)
          ≤ A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8 := hfin
        _ ≤ A_Har * (3 * (2 * C_roof) ^ 2 * (L_2 T₀) ^ (1 / 3 : ℝ)) * (L_3 T₀) ^ 8 := hprod
        _ = 3 * A_Har * (2 * C_roof) ^ 2 * (L_2 T₀) ^ (1 / 3 : ℝ) * (L_3 T₀) ^ 8 := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul h3p (Real.exp_le_exp.mpr hA_exp) (Real.exp_pos _).le (by norm_num)) (Real.rpow_nonneg hLTp.le _))
  have hLT_exc : (L_T T₀) ^ (-(1 - 1 / p)) * (L_T T₀) ^ u ≤ Real.exp ((L_2 T₀) ^ (2 / 3 : ℝ)) := by
    rw [← Real.rpow_add hLTp, Real.rpow_def_of_pos hLTp]
    refine Real.exp_le_exp.mpr ?_
    have hu2p : -(1 - 1 / p) + u = u ^ 2 / p := by dsimp only [p]; field_simp [hp_ne]; ring
    have hexp_le : -(1 - 1 / p) + u ≤ u ^ 2 := by rw [hu2p]; exact div_le_self (sq_nonneg u) hp1.le
    have hlogLT : Real.log (L_T T₀) ≤ L_2 T₀ := Real.log_le_log hLTp (L_T_le_log (by linarith))
    have hu2_L2 : u ^ 2 * L_2 T₀ = (L_2 T₀) ^ (2 / 3 : ℝ) := by
      calc u ^ 2 * L_2 T₀
          = (L_2 T₀) ^ (-(1 / 3 : ℝ)) * (L_2 T₀) ^ (1 : ℝ) := by
              dsimp only [u]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL2p.le, Real.rpow_one]; congr 2; norm_num
        _ = (L_2 T₀) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hL2p]; congr 1; norm_num
    calc Real.log (L_T T₀) * (-(1 - 1 / p) + u) ≤ L_2 T₀ * u ^ 2 :=
          mul_le_mul hlogLT hexp_le (by rw [hu2p]; positivity) hL2p.le
      _ = u ^ 2 * L_2 T₀ := mul_comm _ _
      _ = (L_2 T₀) ^ (2 / 3 : ℝ) := hu2_L2
  have hwall_bd : 2 * czWallShiftExp M₀ C_w ≤ 2 * (6 + Real.pi + C_w) * (L_2 T₀) ^ (1 / 6 : ℝ) * L_3 T₀ := by
    have h1 := czWallShiftExp_le_M0_log hM3 hCw
    have h2 := mul_le_mul hMle hlogM (Real.log_nonneg (by linarith)) (Real.rpow_nonneg hL2p.le _)
    calc 2 * czWallShiftExp M₀ C_w ≤ 2 * ((6 + Real.pi + C_w) * M₀ * Real.log M₀) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (2 * (6 + Real.pi + C_w)) * (M₀ * Real.log M₀) := by ring
      _ ≤ (2 * (6 + Real.pi + C_w)) * ((L_2 T₀) ^ (1 / 6 : ℝ) * L_3 T₀) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * (6 + Real.pi + C_w) * (L_2 T₀) ^ (1 / 6 : ℝ) * L_3 T₀ := by ring
  have hstep := hperf_le.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hη_pow (by positivity)) hM_pow (by positivity) (by positivity))
  have hstep2 : (K_const / 3) * Real.exp (2 * czWallShiftExp M₀ C_w) *
        ((L_T T₀) ^ (-(1 - 1 / p)) * Real.exp (-(C_sep / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀)) *
        (3 * Real.exp (3 * A_Har * (2 * C_roof) ^ 2 * (L_2 T₀) ^ (1 / 3 : ℝ) * (L_3 T₀) ^ 8) * (L_T T₀) ^ u) =
      Real.exp (Real.log K_const + 2 * czWallShiftExp M₀ C_w +
        3 * A_Har * (2 * C_roof) ^ 2 * (L_2 T₀) ^ (1 / 3 : ℝ) * (L_3 T₀) ^ 8 -
        (C_sep / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀) *
        ((L_T T₀) ^ (-(1 - 1 / p)) * (L_T T₀) ^ u) := by
    rw [show -(C_sep / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀ =
        -((C_sep / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀) by ring,
      Real.exp_neg, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hKconst, div_eq_mul_inv]
    ring
  rw [hstep2] at hstep
  have hstep3 := hstep.trans (mul_le_mul_of_nonneg_left hLT_exc (Real.exp_pos _).le)
  rw [← Real.exp_add] at hstep3
  exact hstep3.trans (Real.exp_le_exp.mpr (by linarith))

/-! ## 2. Seam 3A — Separated `785` Thm. 1B Regime (`L_T^{-1} e^{-C_sep L_2^{5/6} L_3}`, 100% Pure `M_hor_subset`) -/

/-- **Seam 3A — Separated CZ-Excised Merged-Clump `perfBoxShellEnergy` Closure (`L_T^{-1} e^{-C_sep L_2^{5/6} L_3}`):**
100% direct from `B22MergedClumps.{horizontal_wall_shift_bound, wall_disk_overlap_le_three,
f153_uniform_growing_C1_bound}` at `M₀ = optimalM0Star (5/2) T₀` and `p = 1 + L_2^{-1/6}` (ZERO
`B_L_cont` or `I_neg_two_point` assumption!), wired end-to-end to `B22TT25Chowla`:
For ANY separated CZ-excised merged-box configuration (`row sum ≤ C_row`, e.g. `≤ 5` for unit-separated
boxes by `unit_separated_row_sum_le`) with `boxes.length ≤ η_e * T₀ * L_T T₀` and
`η_e ≤ (L_T T₀)^{-1} e^{-C_sep L_2^{5/6} L_3}`, the genuine perforated-box shell energy satisfies
`perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤ Real.exp (-(C_sep / 4) * (L_2 T₀)^{2/3} * L_3 T₀) → 0`
and strictly `< shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀`! -/
theorem b22a_merged_clumps_separated_perfBox_bridge (hRH : RiemannHypothesis)
    {C₀ C_hw C_disk C_row : ℝ} (hC₀ : 1 ≤ C₀) (hChw : 0 < C_hw) (hCdisk : 0 < C_disk) (hCrow : 1 ≤ C_row) :
    ∃ β c' C' C_sep X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_sep ∧ 16 ≤ X₁ ∧
      (∀ {X : ℝ}, X₁ ≤ X →
        ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
            let M₀ : ℝ := optimalM0Star (5 / 2) T₀
            (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ ∧
            (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
            ∀ {η_e : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox} {ancLo ancHi : Fin boxes.length → ℂ},
              0 ≤ η_e → η_e ≤ (L_T T₀) ^ (-(1 : ℝ)) * Real.exp (-C_sep * (L_2 T₀) ^ (5 / 6 : ℝ) * L_3 T₀) →
              (boxes.length : ℝ) ≤ η_e * T₀ * L_T T₀ →
              boxes.Pairwise (fun A B => A.u_hi < B.u_lo) →
              (∀ j : Fin boxes.length,
                ∑ k : Fin boxes.length, (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤ C_row) →
              (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                B.α = alpha0 T₀ ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                1 ≤ unfoldedWidth T₀ B.u_lo B.u_hi ∧ boxAmp B ≤ C_hw * horWallAmp B ∧
                (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
                  (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T₀) (u + alpha0 T₀)).toFinset,
                    Real.pi / ((M₀ + 1) * L_T T₀) ≤ |u - ρ.im|) ∧
                  (∀ r : ℝ, alpha0 T₀ ≤ r → r ≤ 2 * T₀ + 1 →
                    (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T₀)))) →
              (∀ j, ancLo j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹) →
              (∀ j, ancHi j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ B_L T₀ C₀ (2 * C_roof * M₀)) ∧
                |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T₀ ∧
                ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
                  C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) →
              perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
                Real.exp (-(C_sep / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀) ∧
              perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
              perfBoxShellEnergySmooth θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_sep / 4) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T)) atTop (𝓝 0) := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, htt⟩ := tt25_sharp_shell_diag_bounds
  obtain ⟨X_ω, hXω, hω_mem⟩ := tt25_omega_s3 hβ
  obtain ⟨A_Har, T_har, hAHar, hThar, hUnif⟩ := f153_uniform_growing_C1_bound hRH (K_max := 2) (by norm_num)
  obtain ⟨C_w, hCw, hhor_shift⟩ := cz_box_horWallAmp_shift_bound hRH
  obtain ⟨_, C_sep_1B, _, _, _, hCsep1B, _, _, _, _⟩ := thm1B_f153_zero_power_loss_merged_clumps hRH hC₀
  set C_sep : ℝ := max C_sep_1B 4
  have hCsep : 0 < C_sep := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set K_const : ℝ := (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (Real.exp (8 * Real.pi) + 1) ^ 2 *
    C_row * C_hw ^ 2 * (16 * Real.pi ^ 2 * C_disk ^ 2) * 3
  have hKconst_pos : 0 < K_const := by positivity
  have hCroof_pos : 0 < C_roof := by unfold C_roof; positivity
  -- Asymptotic budget: all positive exponents are `≤ (C_sep / 4) * L_2^{2/3} * L_3` eventually
  have hev_T : ∀ᶠ T : ℝ in atTop,
      T_har ≤ T ∧ 1000 ≤ T ∧ Real.exp 1 ≤ L_2 T ∧ 64 ≤ L_2 T ∧ 1 ≤ L_3 T ∧
      3 ≤ optimalM0Star (5 / 2) T ∧ 2 ≤ 2 * C_roof * optimalM0Star (5 / 2) T ∧
      2 * C_roof * optimalM0Star (5 / 2) T ≤ L_2 T / 4 ∧
      optimalM0Star (5 / 2) T ≤ (L_2 T) ^ (1 / (6 : ℝ)) ∧
      Real.log (optimalM0Star (5 / 2) T) ≤ L_3 T ∧
      Real.log (2 * C_roof * optimalM0Star (5 / 2) T) ≤ L_3 T ∧
      2 * (L_2 T) ^ (-(1 / 6 : ℝ)) * L_3 T ≤ 1 ∧
      Real.log K_const + 2 * (6 + Real.pi + C_w) * (L_2 T) ^ (1 / 6 : ℝ) * L_3 T +
        3 * A_Har * (2 * C_roof) ^ 2 * (L_2 T) ^ (1 / 3 : ℝ) * (L_3 T) ^ 8 + (L_2 T) ^ (2 / 3 : ℝ) ≤
        (C_sep / 4) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T ∧
      Real.exp (-(C_sep / 4) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T) < 1 / 6 := by
    have hM := eventually_optimalM0_range (p := 5 / 2) (by norm_num)
    have hdom1 := eventually_L3_pow_le_L2_rpow_s3 (α := 1 / 6) (β := 1) (c := 1 / 2) (by norm_num) (by norm_num)
    have hdom2 := eventually_L3_pow_le_L2_rpow_s3 (α := 1 / 3) (β := 7) (c := C_sep / (48 * A_Har * (2 * C_roof) ^ 2)) (by norm_num) (by positivity)
    have hdom3 := eventually_L3_pow_le_L2_rpow_s3 (α := 1 / 2) (β := 0) (c := C_sep / (32 * (6 + Real.pi + C_w))) (by norm_num) (by positivity)
    have hL2_big := tendsto_L2_s3.eventually (eventually_ge_atTop (max 64 (max (Real.exp 1) ((16 * (|Real.log K_const| + 1) / C_sep) ^ 2))))
    have hL3_big := tendsto_L3_s3.eventually (eventually_ge_atTop (max (16 / C_sep) (max 4 (2 * |Real.log (2 * C_roof)| + 4))))
    filter_upwards [eventually_ge_atTop T_har, eventually_ge_atTop (1000 : ℝ), hM, hdom1, hdom2, hdom3, hL2_big, hL3_big] with
      T hT1 hT2 hMr hd1 hd2 hd3 hL2b hL3b
    have hL2_64 : 64 ≤ L_2 T := le_trans (le_max_left _ _) hL2b
    have hL2_e : Real.exp 1 ≤ L_2 T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2b
    have hL2p : 0 < L_2 T := by linarith
    have hL3_4 : 4 ≤ L_3 T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL3b
    have hL3_1 : 1 ≤ L_3 T := by linarith
    have hL3_16 : 16 / C_sep ≤ L_3 T := le_trans (le_max_left _ _) hL3b
    have h2p6 : 2 * (5 / 2 : ℝ) + 1 = 6 := by norm_num
    rw [h2p6] at hMr
    have hlog2Cr : Real.log (2 * C_roof * optimalM0Star (5 / 2) T) ≤ L_3 T := by
      have h1 : Real.log (2 * C_roof * optimalM0Star (5 / 2) T) =
          Real.log (2 * C_roof) + Real.log (optimalM0Star (5 / 2) T) :=
        Real.log_mul (by positivity) (by linarith [hMr.1])
      have h2 : Real.log (optimalM0Star (5 / 2) T) ≤ (1 / 6) * L_3 T := by
        calc Real.log (optimalM0Star (5 / 2) T) ≤ Real.log ((L_2 T) ^ (1 / (6 : ℝ))) := Real.log_le_log (by linarith [hMr.1]) hMr.2.2.2.1
          _ = (1 / 6) * L_3 T := by rw [Real.log_rpow hL2p]; rfl
      have h3 : 2 * |Real.log (2 * C_roof)| + 4 ≤ L_3 T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL3b
      linarith [le_abs_self (Real.log (2 * C_roof))]
    have hu_small : 2 * (L_2 T) ^ (-(1 / 6 : ℝ)) * L_3 T ≤ 1 := by
      rw [Real.rpow_one] at hd1
      rw [Real.rpow_neg hL2p.le, mul_assoc, ← div_eq_inv_mul, mul_div_assoc', div_le_one (Real.rpow_pos_of_pos hL2p _)]
      linarith
    have hbud1 : Real.log K_const ≤ (C_sep / 16) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T := by
      have hL2_ge : (16 * (|Real.log K_const| + 1) / C_sep) ^ 2 ≤ L_2 T :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2b
      have hrt : 16 * (|Real.log K_const| + 1) / C_sep ≤ (L_2 T) ^ (2 / 3 : ℝ) := by
        have h1 : 16 * (|Real.log K_const| + 1) / C_sep ≤ Real.sqrt (L_2 T) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * (|Real.log K_const| + 1) / C_sep)]
          exact Real.sqrt_le_sqrt hL2_ge
        have h2 : Real.sqrt (L_2 T) ≤ (L_2 T) ^ (2 / 3 : ℝ) := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h1.trans h2
      have h3 : |Real.log K_const| + 1 ≤ (C_sep / 16) * (L_2 T) ^ (2 / 3 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ C_sep / 16)
        have hcancel : (C_sep / 16) * (16 * (|Real.log K_const| + 1) / C_sep) = |Real.log K_const| + 1 := by
          field_simp [hCsep.ne']
        linarith
      have h4 : (C_sep / 16) * (L_2 T) ^ (2 / 3 : ℝ) ≤ (C_sep / 16) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T :=
        le_mul_of_one_le_right (by positivity) hL3_1
      linarith [le_abs_self (Real.log K_const)]
    have hbud2 : 2 * (6 + Real.pi + C_w) * (L_2 T) ^ (1 / 6 : ℝ) * L_3 T ≤ (C_sep / 16) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T := by
      rw [Real.rpow_zero] at hd3
      have h1 : 2 * (6 + Real.pi + C_w) ≤ (C_sep / 16) * (L_2 T) ^ (1 / 2 : ℝ) := by
        have hstep := mul_le_mul_of_nonneg_left hd3 (by positivity : 0 ≤ 2 * (6 + Real.pi + C_w))
        have hcancel : 2 * (6 + Real.pi + C_w) * (C_sep / (32 * (6 + Real.pi + C_w))) = C_sep / 16 := by
          field_simp [(by positivity : 6 + Real.pi + C_w ≠ 0)]; ring
        rw [mul_one, ← mul_assoc, hcancel] at hstep; exact hstep
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_nonneg hL2p.le (1 / 6 : ℝ)) (by linarith : 0 ≤ L_3 T))
      have hadd : (L_2 T) ^ (1 / 2 : ℝ) * (L_2 T) ^ (1 / 6 : ℝ) = (L_2 T) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hL2p]; congr 1; norm_num
      calc 2 * (6 + Real.pi + C_w) * (L_2 T) ^ (1 / 6 : ℝ) * L_3 T
          = 2 * (6 + Real.pi + C_w) * ((L_2 T) ^ (1 / 6 : ℝ) * L_3 T) := by ring
        _ ≤ (C_sep / 16) * (L_2 T) ^ (1 / 2 : ℝ) * ((L_2 T) ^ (1 / 6 : ℝ) * L_3 T) := h2
        _ = (C_sep / 16) * ((L_2 T) ^ (1 / 2 : ℝ) * (L_2 T) ^ (1 / 6 : ℝ)) * L_3 T := by ring
        _ = (C_sep / 16) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T := by rw [hadd]
    have hbud3 : 3 * A_Har * (2 * C_roof) ^ 2 * (L_2 T) ^ (1 / 3 : ℝ) * (L_3 T) ^ 8 ≤ (C_sep / 16) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T := by
      have h1 : 3 * A_Har * (2 * C_roof) ^ 2 * (L_3 T) ^ 7 ≤ (C_sep / 16) * (L_2 T) ^ (1 / 3 : ℝ) := by
        have hstep := mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ 3 * A_Har * (2 * C_roof) ^ 2)
        have hcancel : 3 * A_Har * (2 * C_roof) ^ 2 * (C_sep / (48 * A_Har * (2 * C_roof) ^ 2)) = C_sep / 16 := by
          field_simp [hAHar.ne', hCroof_pos.ne']; ring
        rw [show (L_3 T) ^ (7 : ℝ) = (L_3 T) ^ (7 : ℕ) from Real.rpow_natCast _ 7, ← mul_assoc, hcancel] at hstep
        exact hstep
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_nonneg hL2p.le (1 / 3 : ℝ)) (by linarith : 0 ≤ L_3 T))
      have hadd : (L_2 T) ^ (1 / 3 : ℝ) * (L_2 T) ^ (1 / 3 : ℝ) = (L_2 T) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hL2p]; congr 1; norm_num
      have hL38 : (L_3 T) ^ 7 * L_3 T = (L_3 T) ^ 8 := by ring
      calc 3 * A_Har * (2 * C_roof) ^ 2 * (L_2 T) ^ (1 / 3 : ℝ) * (L_3 T) ^ 8
          = 3 * A_Har * (2 * C_roof) ^ 2 * (L_3 T) ^ 7 * ((L_2 T) ^ (1 / 3 : ℝ) * L_3 T) := by rw [← hL38]; ring
        _ ≤ (C_sep / 16) * (L_2 T) ^ (1 / 3 : ℝ) * ((L_2 T) ^ (1 / 3 : ℝ) * L_3 T) := h2
        _ = (C_sep / 16) * ((L_2 T) ^ (1 / 3 : ℝ) * (L_2 T) ^ (1 / 3 : ℝ)) * L_3 T := by ring
        _ = (C_sep / 16) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T := by rw [hadd]
    have hbud4 : (L_2 T) ^ (2 / 3 : ℝ) ≤ (C_sep / 16) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T := by
      have h1 : 1 ≤ (C_sep / 16) * L_3 T := by
        have := mul_le_mul_of_nonneg_left hL3_16 (by positivity : 0 ≤ C_sep / 16)
        rwa [show (C_sep / 16) * (16 / C_sep) = 1 by field_simp [hCsep.ne']] at this
      have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL2p.le (2 / 3 : ℝ))
      linarith
    have hlt6 : Real.exp (-(C_sep / 4) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T) < 1 / 6 := by
      have hge4 : 4 ≤ (C_sep / 4) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T := by
        have h1 : 1 ≤ (L_2 T) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith [show 4 ≤ C_sep from le_max_right _ _]
      calc Real.exp (-(C_sep / 4) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T)
          ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
        _ < 1 / 6 := by
            rw [Real.exp_neg, ← one_div, one_div_lt_one_div (Real.exp_pos 4) (by norm_num)]
            calc (6 : ℝ) < (2 : ℝ) ^ 4 := by norm_num
              _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    exact ⟨hT1, hT2, hL2_e, hL2_64, hL3_1, hMr.1, hMr.2.1, hMr.2.2.1, hMr.2.2.2.1, hMr.2.2.2.2,
      hlog2Cr, hu_small, by linarith, hlt6⟩
  rw [Filter.eventually_atTop] at hev_T
  obtain ⟨T_cut, hT_cut⟩ := hev_T
  refine ⟨β, c', C', C_sep, max (max X₀ X_ω) ((max 1 T_cut) ^ 2), hβ, hc', hC', hCsep,
    le_trans hX₀ (le_trans (le_max_left _ _) (le_max_left _ _)), fun {X} hX_ge => ?_, ?_⟩
  · have hX0 : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge
    have hXω' : X_ω ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge
    obtain ⟨E_tt, hEm, hEs, hElog, hE_bd⟩ := htt hX0
    refine ⟨E_tt, hEm, hEs, hElog, fun {T₀} hT₀ => ?_⟩
    obtain ⟨hω4, hω_hi, hω_log, _, _, h1000⟩ := hω_mem hXω' hT₀.1
    have hsh_all := hE_bd hT₀ (ω := β * L_2 T₀) ⟨by linarith, hω_hi⟩
    have hTcut : T_cut ≤ T₀ := by
      have h1 : (max 1 T_cut) ^ 2 ≤ X := le_trans (le_max_right _ _) hX_ge
      have h2 : max 1 T_cut ≤ Real.sqrt X := by
        rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left 1 T_cut))]; exact Real.sqrt_le_sqrt h1
      exact le_trans (le_max_right 1 T_cut) (h2.trans hT₀.1.1)
    obtain ⟨hTharT, _, hL2_e, hL2_64, hL3_1, hM3, h2Cr2, h2CrHi, hMle, hlogM, hlog2Cr, hu_sm, hbud, hlt6⟩ :=
      hT_cut T₀ hTcut
    refine ⟨hsh_all.1, hsh_all.2.2, fun {η_e θ boxes ancLo ancHi} hη0 hη_le hlen hpair hrow hbox hancLo hancHi => ?_⟩
    set M₀ : ℝ := optimalM0Star (5 / 2) T₀
    set u : ℝ := (L_2 T₀) ^ (-(1 / 6 : ℝ))
    set p : ℝ := 1 + u
    have hL2p : 0 < L_2 T₀ := by linarith
    have hL3p : 0 < L_3 T₀ := by linarith
    have hLTp : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hL2p _
    have hu_le_half : u ≤ 1 / 2 := by
      dsimp only [u]; rw [Real.rpow_neg hL2p.le, ← one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hL2p _) two_pos, one_mul, one_mul]
      have h26 : (2 : ℝ) ^ (6 : ℕ) ≤ L_2 T₀ := by norm_num; linarith
      calc (2 : ℝ) = ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (L_2 T₀) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h26 (by norm_num)
    have hp1 : 1 < p := by dsimp only [p]; linarith
    have hp2 : p ≤ 2 := by dsimp only [p]; linarith
    have hMhor := (hUnif hTharT (k := p) (by linarith) hp2 hC₀ h2Cr2 h2CrHi).1
    have hhor_all : ∀ B ∈ boxes, horWallAmp B ≤ alpha0 T₀ * Real.exp (czWallShiftExp M₀ C_w) *
        (‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ +
         ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹) := fun B hB =>
      hhor_shift h1000 (by linarith) (hbox B hB).1.1 (hbox B hB).2.2.1 (hbox B hB).2.2.2.1
        (hbox B hB).2.2.2.2.1 (hbox B hB).2.2.2.2.2.2.2
    have hhold := cz_boxes_horWall_diag_holder_bound h1000 hCdisk.le hp1
      (fun B hB => (hbox B hB).2.2.2.2.2.1) hpair (fun B hB => (hbox B hB).1.1) hhor_all hancLo hancHi
    have hc2 : 2 ≤ Real.exp (β * L_2 T₀) :=
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by linarith))
    have hquad_en := perfBoxShellEnergy_fixed_omega_quad_bound hRH hc2 (by linarith)
      (fun B hB => ⟨(hbox B hB).1, (hbox B hB).2.1⟩)
    have hX1_le := X1_alpha0_rpow_le h1000 hω_log
    have hsep_sum := separated_boxes_quad_sum_le_diag hrow
    have hamp_sq : ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 ≤
        C_hw ^ 2 * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      have hB := hbox (boxes.get j) (List.get_mem _ _)
      exact (pow_le_pow_left₀ (boxAmp_nonneg hB.1.1).2.2 hB.2.2.2.2.2.2.1 2).trans_eq (by ring)
    have hperf_le : perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
        (K_const / 3) * Real.exp (2 * czWallShiftExp M₀ C_w) *
          ((boxes.length : ℝ) / (T₀ * L_T T₀)) ^ (1 - 1 / p) *
          (3 * M_hor_subset p T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (1 + p))) ^ (1 / p) := by
      have hpull : perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
          (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (Real.exp (8 * Real.pi) + 1) ^ 2 *
            C_row * C_hw ^ 2 * ((1 / T₀) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2) := by
        have hsum_le : ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
              (((Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi)) ^ (boxes.get j).α + 1) *
               ((Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi)) ^ (boxes.get k).α + 1) *
                (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
                (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤
            (Real.exp (8 * Real.pi) + 1) ^ 2 * (C_row * (C_hw ^ 2 * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2)) := by
          have h1 : ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
                (((Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi)) ^ (boxes.get j).α + 1) *
                 ((Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi)) ^ (boxes.get k).α + 1) *
                  (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
                  (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤
              (Real.exp (8 * Real.pi) + 1) ^ 2 * ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
                (boxAmp (boxes.get j) * boxAmp (boxes.get k)) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
            have hj := hbox (boxes.get j) (List.get_mem _ _)
            have hk := hbox (boxes.get k) (List.get_mem _ _)
            rw [hj.2.2.1, hk.2.2.1, ← sq, mul_div_assoc]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (add_le_add hX1_le le_rfl) 2)
              (div_nonneg (mul_nonneg (boxAmp_nonneg hj.1.1).2.2 (boxAmp_nonneg hk.1.1).2.2) (by positivity))
          exact h1.trans (mul_le_mul_of_nonneg_left (hsep_sum.trans (mul_le_mul_of_nonneg_left hamp_sq (by linarith))) (sq_nonneg _))
        dsimp only at hquad_en
        have hstep1 := hquad_en.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
        have hpref1 : 2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / (Real.pi * T₀) =
            (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (1 / T₀) := by
          field_simp [Real.pi_pos.ne', (by linarith : T₀ ≠ 0)]
        exact hstep1.trans_eq (by rw [hpref1]; ring)
      exact (hpull.trans (mul_le_mul_of_nonneg_left hhold (by positivity))).trans_eq (by dsimp only [K_const]; ring)
    have hfin_le : perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes ≤
        Real.exp (-(C_sep / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * L_3 T₀) :=
      seam3_sep_combine_exp h1000 hCsep hCw hAHar hKconst_pos hL2_64 hL3_1 hM3 h2Cr2 hMle hlogM hlog2Cr hu_sm hbud
        (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
        (hlen.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_le (by linarith [h1000])) hLTp.le))
        hMhor hperf_le
    have hX1_pos : 0 < Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi) := by positivity
    have hcont := continuous_perfBoxSum hRH (X₁ := Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi))
      (X₂ := 2 * (Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi))) hX1_pos (by linarith only [hX1_pos])
      fun B hB => ⟨(hbox B hB).1.1, by linarith only [(hbox B hB).1.2.1, h1000], (hbox B hB).2.1⟩
    have hsm_le := perfBoxShellEnergySmooth_le_two_mul (c₀ := Real.exp (β * L_2 T₀))
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1000) h1000) hcont
    have hlt_sixth : perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes < 1 / 6 := hfin_le.trans_lt hlt6
    exact ⟨hfin_le, hlt_sixth.trans_le hsh_all.2.2,
      (hsm_le.trans_lt (by linarith only [hlt_sixth])).trans_le hsh_all.1⟩
  · have htop : Tendsto (fun T : ℝ => (C_sep / 4) * (L_2 T) ^ (2 / 3 : ℝ) * L_3 T) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_L2_s3 |>.const_mul_atTop (by positivity)).atTop_mul_atTop₀
        tendsto_L3_s3
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).congr fun T => by dsimp only [Function.comp_apply]; congr 1; ring


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `b22a_merged_clumps_separated_perfBox_bridge` instantiates cleanly under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    ∃ β c' C' C_sep X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_sep ∧ 16 ≤ X₁ := by
  obtain ⟨β, c', C', Cs, X₁, h1, h2, h3, h4, h5, _⟩ :=
    b22a_merged_clumps_separated_perfBox_bridge hRH (C₀ := 200) (C_hw := 2) (C_disk := 2) (C_row := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨β, c', C', Cs, X₁, h1, h2, h3, h4, h5⟩

end ZeroHardGapAH.PerfBoxBridges
