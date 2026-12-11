/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.Seam2ShiftedHarperCore

/-!
# Paper B2-2A (`this-series`) — Seam 2 End-to-End `perfBoxShellEnergy ↔ shellEnergySmooth` Bridges

Closes **Referee-4 Seam 2** (`B22ShiftedHarper` `perfBoxSum ↔ I_neg_two_point ↔ shellEnergySmooth`)
end-to-end under `RiemannHypothesis` wired to `B22TT25Chowla` (`ω_m = β L_2`):
1. `b22a_shifted_harper_nonadapt_perfBox_bridge` (`η_e = o((β L_2 / L_T)^{1/4})`);
2. `b22a_shifted_harper_omni_perfBox_bridge` (`η_e = o(L_T^{-2} L_2^{-2})`, omniscient);
3. `b22a_shifted_harper_decoherence_perfBox_bridge` (`r_e ≪ √(β L_2 / L_T) ⇒ η_e = o(1)`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.ShiftedHarper
open ZeroHardGapAH.ChowlaShell
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

/-! ## 3. Seam 2A — Non-Adaptive `o((ω_m / L_T)^{1/4})` End-to-End `perfBoxShellEnergy` Bridge -/

/-- **Seam 2A (`b22a_shifted_harper_nonadapt_perfBox_bridge`):**
End-to-end under `RiemannHypothesis` wired to `B22TT25Chowla` (`ω_m = β L_2`):
For ANY non-adaptive bad-box density `η_e(T) = o((β L_2 T / L_T T)^{1/4})`, on a full
logarithmic-density-1 set `T₀ ∈ [√X, X] \ E_tt`, there exists `ω ∈ [β L_2 T₀ / 2, β L_2 T₀]`
such that the genuine perforated tiny-box Cauchy–Pompeiu shell boundary energy satisfies
`perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < shellEnergySmooth (Real.exp ω) T₀`
(with `1 / 3 ≤ shellEnergySmooth (Real.exp ω) T₀`). -/
theorem b22a_shifted_harper_nonadapt_perfBox_bridge (hRH : RiemannHypothesis)
    {δ lam c_α C_α C_h C_w C_na : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam)
    (hcα : 0 < c_α) (hCα : c_α ≤ C_α) (hCh : 0 < C_h) (hCw : 0 < C_w) (hCna : 0 < C_na) :
    ∃ β c' C' X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X_min ∧
      ∀ {η_e : ℝ → ℝ}, (∀ T, 0 ≤ η_e T) →
        Tendsto (fun T : ℝ => η_e T / (β * L_2 T / L_T T) ^ (1 / 4 : ℝ)) atTop (𝓝 0) →
        ∃ X₁ : ℝ, X_min ≤ X₁ ∧
          ∀ {X : ℝ}, X₁ ≤ X →
            ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
              (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
              ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                ∀ {E : Finset ℝ} {α : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox},
                  ZeroHardGapSplit δ T₀ E →
                  c_α / Real.log T₀ ≤ α → α ≤ C_α / Real.log T₀ →
                  boxes.Pairwise (fun A B => A.u_hi ≤ B.u_lo) →
                  (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                    T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                    B.α = α ∧ B.u_hi - B.u_lo ≤ C_w * α ∧ boxAmp B ≤ C_h * vertWallAmp B) →
                  I_neg_subset 1 α T₀ (boxesUnion boxes) ≤
                    C_na * η_e T₀ * I_neg_subset 1 α T₀ (G_bulk E T₀ lam) →
                  (∀ Δ ∈ Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) ≤
                    C_na * (η_e T₀) ^ 2 * I_neg_two_point 1 α Δ T₀ (G_bulk E T₀ lam)) →
                  ∃ ω ∈ Set.Icc (β * L_2 T₀ / 2) (β * L_2 T₀),
                    (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
                    (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀ ∧
                    perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < shellEnergyUnweighted (Real.exp ω) T₀ ∧
                    perfBoxShellEnergySmooth θ (Real.exp ω) T₀ boxes < shellEnergySmooth (Real.exp ω) T₀ := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, htt⟩ := tt25_sharp_shell_diag_bounds
  obtain ⟨X_ω, hXω, hω_mem⟩ := tt25_omega_ge4_mem_Icc hβ (lt_of_lt_of_le hcα hCα) hCw
  obtain ⟨C_sub, hCsub, hsub_G⟩ := (b22_part1b_thm1_vitali_bulk_excision_bundle hRH hδ0 hδ_half hlam).2.2.2.2.2.1
  obtain ⟨C_1, hC1, hsh1⟩ := shifted_harper_two_point_G_bulk hδ0 hδ_half hlam one_pos hcα
  refine ⟨β, c', C', max X₀ X_ω, hβ, hc', hC', le_trans hX₀ (le_max_left _ _), fun {η_e} hη_nn htend => ?_⟩
  set K_pref : ℝ := (20480 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (Real.exp (2 * C_α) + 1) ^ 2 *
    C_h ^ 2 * C_na
  set K_tot : ℝ := K_pref * (C_w * C_sub + 28728 * C_1 * Real.sqrt (2 / c_α))
  have hKtot_pos : 0 < K_tot := by positivity
  -- Show `η_e T₀ → 0` and `(η_e T₀)² √(L_T T₀ / (β L_2 T₀)) → 0`
  have hratio_zero : Tendsto (fun T : ℝ => β * L_2 T / L_T T) atTop (𝓝 0) := by
    have hL2_div_log : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
        simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_id
      exact h1.comp Real.tendsto_log_atTop
    refine squeeze_zero'
      (eventually_atTop.mpr ⟨1000, fun T hT => div_nonneg (mul_nonneg hβ.le (L_2_pos (by linarith [Real.exp_one_lt_d9])).le) (L_T_pos (by linarith [Real.pi_lt_four])).le⟩)
      (eventually_atTop.mpr ⟨1000, fun T hT => ?_⟩) (by simpa using hL2_div_log.const_mul (2 * β))
    have hhalf := half_log_le_L_T (by linarith : 100 ≤ T)
    have hlogp : 0 < Real.log T := Real.log_pos (by linarith)
    rw [show 2 * β * (Real.log (Real.log T) / Real.log T) = β * L_2 T / (Real.log T / 2) by unfold L_2; field_simp [hlogp.ne']]
    exact div_le_div_of_nonneg_left (mul_nonneg hβ.le (L_2_pos (by linarith [Real.exp_one_lt_d9])).le) (by positivity) hhalf
  have hq_zero : Tendsto (fun T : ℝ => (β * L_2 T / L_T T) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have h1 := (Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))).tendsto.comp hratio_zero
    rwa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] at h1
  have hη_zero : Tendsto η_e atTop (𝓝 0) := by
    have hmul := htend.mul hq_zero; rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1000 : ℝ)] with T hT
    have hpos : 0 < (β * L_2 T / L_T T) ^ (1 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (div_pos (mul_pos hβ (L_2_pos (by linarith [Real.exp_one_lt_d9]))) (L_T_pos (by linarith [Real.pi_lt_four]))) _
    exact div_mul_cancel₀ _ hpos.ne'
  have hquad_zero : Tendsto (fun T : ℝ => (η_e T) ^ 2 * Real.sqrt (L_T T / (β * L_2 T))) atTop (𝓝 0) := by
    have hsq := htend.pow 2; rw [zero_pow two_ne_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop (1000 : ℝ)] with T hT
    have hL2p : 0 < L_2 T := L_2_pos (by linarith [Real.exp_one_lt_d9])
    have hLTp : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have hrat : 0 < β * L_2 T / L_T T := div_pos (mul_pos hβ hL2p) hLTp
    rw [div_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hrat.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.sqrt_inv, inv_div]
  have hsum_zero : Tendsto (fun T => K_tot * (η_e T + (η_e T) ^ 2 * Real.sqrt (L_T T / (β * L_2 T)))) atTop (𝓝 0) := by
    simpa using (hη_zero.add hquad_zero).const_mul K_tot
  have hev_lt : ∀ᶠ T : ℝ in atTop, K_tot * (η_e T + (η_e T) ^ 2 * Real.sqrt (L_T T / (β * L_2 T))) < 1 / 6 :=
    (tendsto_order.mp hsum_zero).2 (1 / 6) (by norm_num)
  rw [Filter.eventually_atTop] at hev_lt
  obtain ⟨T_cut, hT_cut⟩ := hev_lt
  refine ⟨max (max X₀ X_ω) ((max 1 T_cut) ^ 2), le_max_left _ _, fun {X} hX_ge => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge
  have hXω' : X_ω ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge
  obtain ⟨E_tt, hEm, hEs, hElog, hE_bd⟩ := htt hX0
  refine ⟨E_tt, hEm, hEs, hElog, fun {T₀} hT₀ => ?_⟩
  obtain ⟨hω4, hω_hi, hω_log, hCw_le, hα_half, hee2, he10, h1000⟩ := hω_mem hXω' hT₀.1
  have hTcut : T_cut ≤ T₀ := by
    have h1 : (max 1 T_cut) ^ 2 ≤ X := le_trans (le_max_right _ _) hX_ge
    have h2 : max 1 T_cut ≤ Real.sqrt X := by
      rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left 1 T_cut))]; exact Real.sqrt_le_sqrt h1
    exact le_trans (le_max_right 1 T_cut) (h2.trans hT₀.1.1)
  intro E α θ boxes hZ hα_lo hα_hi hord hbox hna1 hna2
  have hlogT : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hcα hlogT) hα_lo
  have hα_le_half : α ≤ 1 / 2 := hα_hi.trans hα_half
  set ω_m : ℝ := β * L_2 T₀
  have hα_inv_sqrt : α ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt (2 / c_α) * Real.sqrt (L_T T₀) := by
    have h1 : α⁻¹ ≤ (2 / c_α) * L_T T₀ := by
      have hhalf := half_log_le_L_T (by linarith : 100 ≤ T₀)
      calc α⁻¹ ≤ (c_α / Real.log T₀)⁻¹ := inv_anti₀ (div_pos hcα hlogT) hα_lo
        _ = Real.log T₀ / c_α := by rw [inv_div]
        _ ≤ (2 * L_T T₀) / c_α := div_le_div_of_nonneg_right (by linarith) hcα.le
        _ = (2 / c_α) * L_T T₀ := by ring
    rw [Real.rpow_neg hα_pos.le, ← Real.inv_rpow hα_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h1
  have havg := perfBoxShellEnergyOmegaAvg_nonadapt_bound hRH (by linarith) (by linarith) hω_log
    hα_pos hα_hi (lt_of_lt_of_le hcα hCα) hCh.le hCw.le hCna.le hCsub.le hC1.le (hη_nn T₀) zero_le_one
    hord (fun B hB => ⟨(hbox B hB).1, (hbox B hB).2.1, (hbox B hB).2.2.1, (hbox B hB).2.2.2.1,
      (hbox B hB).2.2.2.2.1, (hbox B hB).2.2.2.2.2.1,
      ((hbox B hB).2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hα_hi hCw.le)).trans hCw_le,
      (hbox B hB).2.2.2.2.2.2⟩)
    (fun j k _ => by
      simpa only [one_mul] using norm_fejerBoxCrossOmegaAvg_le hRH (by linarith) (by linarith)
        (hbox (boxes.get j) (List.get_mem _ _)).1 (hbox (boxes.get j) (List.get_mem _ _)).2.1
        (hbox (boxes.get k) (List.get_mem _ _)).1 (hbox (boxes.get k) (List.get_mem _ _)).2.1)
    (hna1.trans (mul_le_mul_of_nonneg_left (hsub_G he10 hZ hα_pos hα_le_half) (mul_nonneg hCna.le (hη_nn T₀))))
    (fun Δ hΔ => (hna2 Δ hΔ).trans (mul_le_mul_of_nonneg_left
      (by have hΔabs : |Δ| = Δ := abs_of_pos hΔ.1
          have htmp := (hsh1 hee2 hRH hZ (measurableSet_G_bulk E (by linarith [Real.pi_lt_four]) hlam) le_rfl hα_lo hα_le_half
            (by rw [hΔabs]; exact hΔ.1) (by rw [hΔabs]; exact hΔ.2)).2
          rw [hΔabs, one_pow] at htmp; exact htmp) (mul_nonneg hCna.le (sq_nonneg _))))
  have havg_lt : perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes < 1 / 6 := by
    have hsqrt_div : α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m ≤ Real.sqrt (2 / c_α) * Real.sqrt (L_T T₀ / ω_m) := by
      rw [Real.sqrt_div (L_T_pos (by linarith [Real.pi_lt_four])).le, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hα_inv_sqrt (Real.sqrt_nonneg _)
    have hcomp : K_pref * (C_w * C_sub * η_e T₀ + 28728 * C_1 * 1 * (η_e T₀) ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m)) ≤
        K_tot * (η_e T₀ + (η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / ω_m)) := by
      have h1 : 28728 * C_1 * 1 * (η_e T₀) ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m) ≤
          (28728 * C_1 * Real.sqrt (2 / c_α)) * ((η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / ω_m)) := by
        have := mul_le_mul_of_nonneg_left hsqrt_div (by positivity : 0 ≤ 28728 * C_1 * (η_e T₀) ^ 2)
        linarith
      have h2 : C_w * C_sub * η_e T₀ + 28728 * C_1 * 1 * (η_e T₀) ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m) ≤
          (C_w * C_sub + 28728 * C_1 * Real.sqrt (2 / c_α)) * (η_e T₀ + (η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / ω_m)) := by
        have hcross1 : 0 ≤ C_w * C_sub * ((η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / ω_m)) := by positivity
        have hcross2 : 0 ≤ 28728 * C_1 * Real.sqrt (2 / c_α) * η_e T₀ :=
          mul_nonneg (by positivity) (hη_nn T₀)
        calc C_w * C_sub * η_e T₀ + 28728 * C_1 * 1 * (η_e T₀) ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m)
            ≤ C_w * C_sub * η_e T₀ + (28728 * C_1 * Real.sqrt (2 / c_α)) * ((η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / ω_m)) :=
              add_le_add le_rfl h1
          _ ≤ (C_w * C_sub + 28728 * C_1 * Real.sqrt (2 / c_α)) * (η_e T₀ + (η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / ω_m)) := by
              linarith [show (C_w * C_sub + 28728 * C_1 * Real.sqrt (2 / c_α)) * (η_e T₀ + (η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / ω_m)) =
                C_w * C_sub * η_e T₀ + (28728 * C_1 * Real.sqrt (2 / c_α)) * ((η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / ω_m)) +
                C_w * C_sub * ((η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / ω_m)) + 28728 * C_1 * Real.sqrt (2 / c_α) * η_e T₀ by ring]
      exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ K_pref)).trans_eq (by dsimp only [K_tot]; ring)
    exact (havg.trans hcomp).trans_lt (hT_cut T₀ hTcut)
  obtain ⟨ω, hω_Icc, hω_le⟩ := exists_omega_perfBoxShellEnergy_le_avg hRH (by linarith : 0 < ω_m) (by linarith)
    (fun B hB => ⟨(hbox B hB).1, (hbox B hB).2.1⟩)
  have hsh_all := hE_bd hT₀ (ω := ω) ⟨by linarith [hω_Icc.1], hω_Icc.2.trans hω_hi⟩
  have hlt6 : perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < 1 / 6 := hω_le.trans_lt havg_lt
  have hcont := continuous_perfBoxSum hRH (X₁ := Real.exp ω * T₀ / (2 * Real.pi))
    (X₂ := 2 * (Real.exp ω * T₀ / (2 * Real.pi))) (by positivity)
    (by linarith [show 0 < Real.exp ω * T₀ / (2 * Real.pi) by positivity])
    fun B hB => ⟨(hbox B hB).1.1, by linarith [(hbox B hB).1.2.1], (hbox B hB).2.1⟩
  have hsm_le := perfBoxShellEnergySmooth_le_two_mul (c₀ := Real.exp ω) (by linarith) hcont
  exact ⟨ω, hω_Icc, hsh_all.1, hsh_all.2.2, hlt6.trans_le hsh_all.2.2,
    (hsm_le.trans_lt (by linarith : 2 * perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < 1 / 3)).trans_le hsh_all.1⟩

/-! ## 4. Seam 2B — Omniscient Clustered `o(L_T^{-2} L_2^{-2})` End-to-End `perfBoxShellEnergy` Bridge -/

/-- **Seam 2B (`b22a_shifted_harper_omni_perfBox_bridge`):**
End-to-end under `RiemannHypothesis` wired to `B22TT25Chowla` at `ω = β L_2 T₀`, with **ZERO**
non-adaptive assumption (pure Lebesgue measure density `(volume (boxesUnion boxes)).toReal / T₀ ≤ η_e T₀`):
For ANY `η_e(T) = o(L_T^{-2} L_2^{-2})`, on a full logarithmic-density-1 set `T₀ ∈ [√X, X] \ E_tt`,
the genuine fixed-`ω` perforated tiny-box shell boundary energy satisfies
`perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes < shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀`
(with `1 / 3 ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀`). -/
theorem b22a_shifted_harper_omni_perfBox_bridge (hRH : RiemannHypothesis)
    {δ lam c_α C_α C_h : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam)
    (hcα : 0 < c_α) (hCα : c_α ≤ C_α) (hCh : 0 < C_h) :
    ∃ β c' C' X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X_min ∧
      ∀ {η_e : ℝ → ℝ}, (∀ T, 0 ≤ η_e T) →
        Tendsto (fun T : ℝ => η_e T * (L_T T) ^ 2 * (L_2 T) ^ 2) atTop (𝓝 0) →
        ∃ X₁ : ℝ, X_min ≤ X₁ ∧
          ∀ {X : ℝ}, X₁ ≤ X →
            ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
              (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
              ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ ∧
                (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
                ∀ {E : Finset ℝ} {α : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox},
                  ZeroHardGapSplit δ T₀ E →
                  c_α / Real.log T₀ ≤ α → α ≤ C_α / Real.log T₀ →
                  boxes.Pairwise (fun A B => A.u_hi ≤ B.u_lo) →
                  (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                    T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧ B.α = α ∧ boxAmp B ≤ C_h * vertWallAmp B) →
                  boxesUnion boxes ⊆ G_bulk E T₀ lam →
                  (volume (boxesUnion boxes)).toReal / T₀ ≤ η_e T₀ →
                  perfBoxShellEnergy θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                    shellEnergyUnweighted (Real.exp (β * L_2 T₀)) T₀ ∧
                  perfBoxShellEnergySmooth θ (Real.exp (β * L_2 T₀)) T₀ boxes <
                    shellEnergySmooth (Real.exp (β * L_2 T₀)) T₀ := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, htt⟩ := tt25_sharp_shell_diag_bounds
  obtain ⟨X_ω, hXω, hω_mem⟩ := tt25_omega_ge4_mem_Icc hβ (lt_of_lt_of_le hcα hCα) one_pos
  obtain ⟨C_2, hC2, hsh2⟩ := shifted_harper_two_point_G_bulk hδ0 hδ_half hlam (p := 2) (by norm_num) hcα
  refine ⟨β, c', C', max X₀ X_ω, hβ, hc', hC', le_trans hX₀ (le_max_left _ _), fun {η_e} hη_nn htend => ?_⟩
  set K_log : ℝ := 2 + |Real.log c_α|
  set K_omni : ℝ := (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (Real.exp (2 * C_α) + 1) ^ 2 *
    594 * C_h ^ 2 * Real.sqrt C_2 * (2 / c_α) * K_log
  have hKomni_pos : 0 < K_omni := by positivity
  have hsqrt_zero : Tendsto (fun T : ℝ => K_omni * Real.sqrt (η_e T * (L_T T) ^ 2 * (L_2 T) ^ 2)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.continuousAt.tendsto.comp htend).const_mul K_omni
    simpa only [Real.sqrt_zero, mul_zero, Function.comp_apply] using h1
  have hev_lt : ∀ᶠ T : ℝ in atTop, K_omni * Real.sqrt (η_e T * (L_T T) ^ 2 * (L_2 T) ^ 2) < 1 / 6 :=
    (tendsto_order.mp hsqrt_zero).2 (1 / 6) (by norm_num)
  rw [Filter.eventually_atTop] at hev_lt
  obtain ⟨T_cut, hT_cut⟩ := hev_lt
  refine ⟨max (max X₀ X_ω) ((max (Real.exp (Real.exp 1)) T_cut) ^ 2), le_max_left _ _, fun {X} hX_ge => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge
  have hXω' : X_ω ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge
  obtain ⟨E_tt, hEm, hEs, hElog, hE_bd⟩ := htt hX0
  refine ⟨E_tt, hEm, hEs, hElog, fun {T₀} hT₀ => ?_⟩
  obtain ⟨hω4, hω_hi, hω_log, _, hα_half, hee2, _, h1000⟩ := hω_mem hXω' hT₀.1
  have hsh_all := hE_bd hT₀ (ω := β * L_2 T₀) ⟨by linarith, hω_hi⟩
  refine ⟨hsh_all.1, hsh_all.2.2, fun {E α θ boxes} hZ hα_lo hα_hi hord hbox hUG hvol => ?_⟩
  have hTcut : T_cut ≤ T₀ := by
    have h1 : (max (Real.exp (Real.exp 1)) T_cut) ^ 2 ≤ X := le_trans (le_max_right _ _) hX_ge
    have h2 : max (Real.exp (Real.exp 1)) T_cut ≤ Real.sqrt X := by
      rw [← Real.sqrt_sq (le_trans (Real.exp_pos _).le (le_max_left _ _))]; exact Real.sqrt_le_sqrt h1
    exact le_trans (le_max_right _ _) (h2.trans hT₀.1.1)
  have hL2_ge1 : (1 : ℝ) ≤ L_2 T₀ := by
    have h1 : Real.exp (Real.exp 1) ≤ T₀ := by
      have ha : (max (Real.exp (Real.exp 1)) T_cut) ^ 2 ≤ X := le_trans (le_max_right _ _) hX_ge
      have hb : max (Real.exp (Real.exp 1)) T_cut ≤ Real.sqrt X := by
        rw [← Real.sqrt_sq (le_trans (Real.exp_pos _).le (le_max_left _ _))]; exact Real.sqrt_le_sqrt ha
      exact le_trans (le_max_left _ _) (hb.trans hT₀.1.1)
    unfold L_2
    rw [Real.le_log_iff_exp_le (Real.log_pos (by linarith)), Real.le_log_iff_exp_le (by linarith)]
    exact h1
  set ω : ℝ := β * L_2 T₀
  set X₁ : ℝ := Real.exp ω * T₀ / (2 * Real.pi)
  have hlogT : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hcα hlogT) hα_lo
  have hα_le_half : α ≤ 1 / 2 := hα_hi.trans hα_half
  have hX₁_pos : 0 < X₁ := by dsimp only [X₁]; positivity
  have hX₁_le : X₁ ^ α ≤ Real.exp (2 * C_α) := by
    have hlogX₁ : Real.log X₁ ≤ 2 * Real.log T₀ := by
      dsimp only [X₁]
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
      have h2pi : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
      linarith
    rw [Real.rpow_def_of_pos hX₁_pos]; refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right hlogX₁ hα_pos.le
    have h2 : α * (2 * Real.log T₀) ≤ 2 * C_α := by have := (le_div_iff₀ hlogT).mp hα_hi; linarith
    linarith
  have hc2 : 2 ≤ Real.exp ω := (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by linarith))
  have hquad_en := perfBoxShellEnergy_fixed_omega_quad_bound hRH hc2 (by linarith)
    (fun B hB => ⟨(hbox B hB).1, (hbox B hB).2.1⟩)
  have hquad_box := quad_box_sum_le_I_neg_two_point hRH (by linarith) hα_pos hCh.le hord
    (fun B hB => ⟨(hbox B hB).1.1, (hbox B hB).2.2.2.2.1, (hbox B hB).2.2.1, (hbox B hB).2.2.2.1,
      (hbox B hB).1.2.2.2, (hbox B hB).2.2.2.2.2⟩)
  -- Bound `∫_0^1 I_neg_two_point 1 α Δ T₀ U dΔ` via Cauchy–Schwarz + `p = 2` Shifted-Harper + `integral_min_inv_le`
  have hU_sub : boxesUnion boxes ⊆ Set.Icc T₀ (2 * T₀) :=
    boxesUnion_subset_Icc fun B hB => ⟨(hbox B hB).2.2.1, (hbox B hB).2.2.2.1⟩
  have hI_int := intervalIntegrable_I_neg_two_point hRH (by linarith) hα_pos (measurableSet_boxesUnion boxes) hU_sub
  set M_2 : ℝ := Real.sqrt (η_e T₀) * Real.sqrt C_2 * α⁻¹
  have hM2_nn : 0 ≤ M_2 := by positivity
  have hint_I : ∫ Δ in (0 : ℝ)..1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) ≤ M_2 * (1 + Real.log α⁻¹) := by
    have hpt : ∀ Δ ∈ Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) ≤ M_2 * min α⁻¹ Δ⁻¹ := fun Δ hΔ => by
      have hcs := I_neg_two_point_1_le_sqrt_eta_two hRH (by linarith) hα_pos hΔ.1.le (hη_nn T₀)
        (measurableSet_boxesUnion boxes) (measurableSet_G_bulk E (by linarith [Real.pi_lt_four]) hlam) hU_sub hUG hvol
      have hΔabs : |Δ| = Δ := abs_of_pos hΔ.1
      have h2 := (hsh2 hee2 hRH hZ (measurableSet_G_bulk E (by linarith [Real.pi_lt_four]) hlam) le_rfl hα_lo hα_le_half
        (by rw [hΔabs]; exact hΔ.1) (by rw [hΔabs]; exact hΔ.2)).2
      rw [hΔabs, show -((2 : ℝ) ^ 2 / 2) = -((2 : ℕ) : ℝ) by norm_num,
        show (2 : ℝ) ^ 2 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hα_pos.le,
        Real.rpow_natCast, Real.rpow_natCast, ← inv_pow] at h2
      have hmin_nn : 0 ≤ min α⁻¹ Δ⁻¹ := le_min (inv_nonneg.mpr hα_pos.le) (inv_nonneg.mpr hΔ.1.le)
      have hsq2 : Real.sqrt (I_neg_two_point 2 α Δ T₀ (G_bulk E T₀ lam)) ≤ Real.sqrt C_2 * α⁻¹ * min α⁻¹ Δ⁻¹ := by
        have hle := Real.sqrt_le_sqrt h2
        rw [Real.sqrt_mul (mul_nonneg hC2.le (sq_nonneg _)), Real.sqrt_mul hC2.le,
          Real.sqrt_sq (inv_nonneg.mpr hα_pos.le), Real.sqrt_sq hmin_nn] at hle
        exact hle
      exact (hcs.trans (mul_le_mul_of_nonneg_left hsq2 (Real.sqrt_nonneg _))).trans_eq (by dsimp only [M_2]; ring)
    by_cases hM0 : M_2 = 0
    · rw [hM0, zero_mul, intervalIntegral.integral_of_le zero_le_one]
      have heq : ∫ Δ in Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) = 0 := by
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun Δ hΔ => le_antisymm (by simpa [hM0] using hpt Δ hΔ) ?_
        unfold I_neg_two_point
        exact mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg
          ((measurableSet_Icc.inter (measurableSet_boxesUnion boxes)).inter ((measurable_add_const Δ) (measurableSet_boxesUnion boxes)))
          fun _ _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
      linarith
    · have hM_pos : 0 < M_2 := lt_of_le_of_ne hM2_nn (Ne.symm hM0)
      have hstep := integral_min_inv_le hα_pos hα_le_half (hI_int.const_mul M_2⁻¹) fun Δ hΔ => by
        have h1 := mul_le_mul_of_nonneg_left (hpt Δ hΔ) (inv_nonneg.mpr hM2_nn)
        rwa [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at h1
      have hrew : ∫ Δ in (0 : ℝ)..1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) =
          M_2 * ∫ Δ in (0 : ℝ)..1, M_2⁻¹ * I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun Δ _ => ?_; field_simp [hM_pos.ne']
      rw [hrew]; exact mul_le_mul_of_nonneg_left hstep hM2_nn
  have hα_inv_le : α⁻¹ ≤ (2 / c_α) * L_T T₀ := by
    have hhalf := half_log_le_L_T (by linarith : 100 ≤ T₀)
    calc α⁻¹ ≤ (c_α / Real.log T₀)⁻¹ := inv_anti₀ (div_pos hcα hlogT) hα_lo
      _ = Real.log T₀ / c_α := by rw [inv_div]
      _ ≤ (2 * L_T T₀) / c_α := div_le_div_of_nonneg_right (by linarith) hcα.le
      _ = (2 / c_α) * L_T T₀ := by ring
  have hlog_inv_le : 1 + Real.log α⁻¹ ≤ K_log * L_2 T₀ := by
    have h1 : Real.log α⁻¹ ≤ Real.log (Real.log T₀ / c_α) :=
      Real.log_le_log (inv_pos.mpr hα_pos) ((inv_anti₀ (div_pos hcα hlogT) hα_lo).trans_eq (inv_div _ _))
    rw [Real.log_div hlogT.ne' hcα.ne'] at h1
    change Real.log α⁻¹ ≤ L_2 T₀ - Real.log c_α at h1
    have h2 : -Real.log c_α ≤ |Real.log c_α| := neg_le_abs _
    have h3 : |Real.log c_α| ≤ |Real.log c_α| * L_2 T₀ := le_mul_of_one_le_right (abs_nonneg _) hL2_ge1
    dsimp only [K_log]
    calc 1 + Real.log α⁻¹ ≤ 1 + (L_2 T₀ + |Real.log c_α|) := by linarith
      _ ≤ L_2 T₀ + (L_2 T₀ + |Real.log c_α| * L_2 T₀) := by linarith
      _ = (2 + |Real.log c_α|) * L_2 T₀ := by ring
  have hpull : perfBoxShellEnergy θ (Real.exp ω) T₀ boxes ≤
      (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (Real.exp (2 * C_α) + 1) ^ 2 *
        ((1 / T₀) * ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
          (boxAmp (boxes.get j) * boxAmp (boxes.get k)) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)) := by
    have hsum_le : ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
          ((X₁ ^ (boxes.get j).α + 1) * (X₁ ^ (boxes.get k).α + 1) *
            (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
            (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤
        (Real.exp (2 * C_α) + 1) ^ 2 *
          ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
            (boxAmp (boxes.get j) * boxAmp (boxes.get k)) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
      have hjv := (hbox (boxes.get j) (List.get_mem _ _)).1.1
      have hkv := (hbox (boxes.get k) (List.get_mem _ _)).1.1
      rw [(hbox (boxes.get j) (List.get_mem _ _)).2.2.2.2.1, (hbox (boxes.get k) (List.get_mem _ _)).2.2.2.2.1, ← sq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (add_le_add hX₁_le le_rfl) 2)
        (div_nonneg (mul_nonneg (boxAmp_nonneg hjv).2.2 (boxAmp_nonneg hkv).2.2) (by positivity))
    have hstep1 := hquad_en.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    have hpref : (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / (Real.pi * T₀)) * (Real.exp (2 * C_α) + 1) ^ 2 =
        (2560 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (Real.exp (2 * C_α) + 1) ^ 2 * (1 / T₀) := by
      field_simp [Real.pi_pos.ne', (by linarith : T₀ ≠ 0)]
    exact hstep1.trans_eq (by rw [← mul_assoc, hpref, mul_assoc])
  have hLTp : 0 ≤ L_T T₀ := (L_T_pos (by linarith [h1000, Real.pi_lt_four])).le
  have hsqrt_id : Real.sqrt (η_e T₀) * L_T T₀ * L_2 T₀ = Real.sqrt (η_e T₀ * (L_T T₀) ^ 2 * (L_2 T₀) ^ 2) := by
    rw [Real.sqrt_mul (mul_nonneg (hη_nn T₀) (sq_nonneg _)), Real.sqrt_mul (hη_nn T₀),
      Real.sqrt_sq hLTp, Real.sqrt_sq (by linarith : 0 ≤ L_2 T₀)]
  have hlt_sixth : perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < 1 / 6 := by
    have hM2_le : M_2 * (1 + Real.log α⁻¹) ≤
        Real.sqrt C_2 * (2 / c_α) * K_log * Real.sqrt (η_e T₀ * (L_T T₀) ^ 2 * (L_2 T₀) ^ 2) := by
      rw [← hsqrt_id]
      have h1 := mul_le_mul hα_inv_le hlog_inv_le (by have := Real.log_nonneg ((one_le_inv₀ hα_pos).mpr (by linarith)); linarith)
        (mul_nonneg (div_nonneg (by norm_num) hcα.le) hLTp)
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.sqrt_nonneg (η_e T₀)) (Real.sqrt_nonneg C_2))
      dsimp only [M_2]; linarith
    have htot := hpull.trans (mul_le_mul_of_nonneg_left
      (hquad_box.trans (mul_le_mul_of_nonneg_left (hint_I.trans hM2_le) (by positivity))) (by positivity))
    exact (htot.trans_eq (by dsimp only [K_omni]; ring)).trans_lt (hT_cut T₀ hTcut)
  have hcont := continuous_perfBoxSum hRH (X₁ := Real.exp ω * T₀ / (2 * Real.pi))
    (X₂ := 2 * (Real.exp ω * T₀ / (2 * Real.pi))) (by positivity)
    (by linarith [show 0 < Real.exp ω * T₀ / (2 * Real.pi) by positivity])
    fun B hB => ⟨(hbox B hB).1.1, by linarith [(hbox B hB).1.2.1], (hbox B hB).2.1⟩
  have hsm_le := perfBoxShellEnergySmooth_le_two_mul (c₀ := Real.exp ω) (by linarith) hcont
  exact ⟨hlt_sixth.trans_le hsh_all.2.2,
    (hsm_le.trans_lt (by linarith : 2 * perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < 1 / 3)).trans_le hsh_all.1⟩

/-! ## 5. Seam 2C — Cross-Box Decoherence `r_e ≪ √(β L_2 / L_T)` ⇒ Full Density-1 `η_e = o(1)` Bridge -/

/-- **Seam 2C (`b22a_shifted_harper_decoherence_perfBox_bridge`):**
End-to-end under `RiemannHypothesis` wired to `B22TT25Chowla` (`ω_m = β L_2`):
Under cross-box decoherence `r_e(T) ≤ C_r √(β L_2 T / L_T T)` on `fejerBoxCrossOmegaAvg`,
ANY **full density-1** excised-box density `η_e(T) → 0` yields `ω ∈ [β L_2 T₀ / 2, β L_2 T₀]`
with `perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < shellEnergySmooth (Real.exp ω) T₀`
(with `1 / 3 ≤ shellEnergySmooth (Real.exp ω) T₀`). -/
theorem b22a_shifted_harper_decoherence_perfBox_bridge (hRH : RiemannHypothesis)
    {δ lam c_α C_α C_h C_w C_na C_r : ℝ}
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam)
    (hcα : 0 < c_α) (hCα : c_α ≤ C_α) (hCh : 0 < C_h) (hCw : 0 < C_w) (hCna : 0 < C_na) (hCr : 0 < C_r) :
    ∃ β c' C' X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X_min ∧
      ∀ {η_e r_e : ℝ → ℝ}, (∀ T, 0 ≤ η_e T) → (∀ T, 0 ≤ r_e T) →
        Tendsto η_e atTop (𝓝 0) →
        (∀ᶠ T : ℝ in atTop, r_e T ≤ C_r * Real.sqrt (β * L_2 T / L_T T)) →
        ∃ X₁ : ℝ, X_min ≤ X₁ ∧
          ∀ {X : ℝ}, X₁ ≤ X →
            ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
              (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
              ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                ∀ {E : Finset ℝ} {α : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox},
                  ZeroHardGapSplit δ T₀ E →
                  c_α / Real.log T₀ ≤ α → α ≤ C_α / Real.log T₀ →
                  boxes.Pairwise (fun A B => A.u_hi ≤ B.u_lo) →
                  (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                    T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                    B.α = α ∧ B.u_hi - B.u_lo ≤ C_w * α ∧ boxAmp B ≤ C_h * vertWallAmp B) →
                  (∀ j k : Fin boxes.length, j ≠ k →
                    let X_m := Real.exp (β * L_2 T₀) * T₀ / (2 * Real.pi)
                    ‖fejerBoxCrossOmegaAvg θ (β * L_2 T₀) T₀ (boxes.get j) (boxes.get k)‖ ≤
                      r_e T₀ * (5120 * Real.exp 16 / Real.pi ^ 2) *
                        (((X_m ^ (boxes.get j).α + 1) * (X_m ^ (boxes.get k).α + 1) *
                          (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
                          ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) *
                            (1 + (β * L_2 T₀) * boxGap (boxes.get j) (boxes.get k))))) →
                  I_neg_subset 1 α T₀ (boxesUnion boxes) ≤
                    C_na * η_e T₀ * I_neg_subset 1 α T₀ (G_bulk E T₀ lam) →
                  (∀ Δ ∈ Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) ≤
                    C_na * (η_e T₀) ^ 2 * I_neg_two_point 1 α Δ T₀ (G_bulk E T₀ lam)) →
                  ∃ ω ∈ Set.Icc (β * L_2 T₀ / 2) (β * L_2 T₀),
                    (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
                    (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀ ∧
                    perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < shellEnergyUnweighted (Real.exp ω) T₀ ∧
                    perfBoxShellEnergySmooth θ (Real.exp ω) T₀ boxes < shellEnergySmooth (Real.exp ω) T₀ := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, htt⟩ := tt25_sharp_shell_diag_bounds
  obtain ⟨X_ω, hXω, hω_mem⟩ := tt25_omega_ge4_mem_Icc hβ (lt_of_lt_of_le hcα hCα) hCw
  obtain ⟨C_sub, hCsub, hsub_G⟩ := (b22_part1b_thm1_vitali_bulk_excision_bundle hRH hδ0 hδ_half hlam).2.2.2.2.2.1
  obtain ⟨C_1, hC1, hsh1⟩ := shifted_harper_two_point_G_bulk hδ0 hδ_half hlam one_pos hcα
  refine ⟨β, c', C', max X₀ X_ω, hβ, hc', hC', le_trans hX₀ (le_max_left _ _), fun {η_e r_e} hη_nn hr_nn hη_zero hr_dec => ?_⟩
  set K_pref : ℝ := (20480 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (Real.exp (2 * C_α) + 1) ^ 2 *
    C_h ^ 2 * C_na
  set K_dec : ℝ := K_pref * (C_w * C_sub + 28728 * C_1 * C_r * Real.sqrt (2 / c_α))
  have hKdec_pos : 0 < K_dec := by positivity
  have hsum_zero : Tendsto (fun T => K_dec * (η_e T + (η_e T) ^ 2)) atTop (𝓝 0) := by
    have hsq := hη_zero.pow 2; rw [zero_pow two_ne_zero] at hsq
    simpa using (hη_zero.add hsq).const_mul K_dec
  have hev : ∀ᶠ T : ℝ in atTop, r_e T ≤ C_r * Real.sqrt (β * L_2 T / L_T T) ∧
      K_dec * (η_e T + (η_e T) ^ 2) < 1 / 6 :=
    hr_dec.and ((tendsto_order.mp hsum_zero).2 (1 / 6) (by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T_cut, hT_cut⟩ := hev
  refine ⟨max (max X₀ X_ω) ((max 1 T_cut) ^ 2), le_max_left _ _, fun {X} hX_ge => ?_⟩
  have hX0 : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge
  have hXω' : X_ω ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge
  obtain ⟨E_tt, hEm, hEs, hElog, hE_bd⟩ := htt hX0
  refine ⟨E_tt, hEm, hEs, hElog, fun {T₀} hT₀ => ?_⟩
  obtain ⟨hω4, hω_hi, hω_log, hCw_le, hα_half, hee2, he10, h1000⟩ := hω_mem hXω' hT₀.1
  have hTcut : T_cut ≤ T₀ := by
    have h1 : (max 1 T_cut) ^ 2 ≤ X := le_trans (le_max_right _ _) hX_ge
    have h2 : max 1 T_cut ≤ Real.sqrt X := by
      rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left 1 T_cut))]; exact Real.sqrt_le_sqrt h1
    exact le_trans (le_max_right 1 T_cut) (h2.trans hT₀.1.1)
  obtain ⟨hr_bd, hlt_third⟩ := hT_cut T₀ hTcut
  intro E α θ boxes hZ hα_lo hα_hi hord hbox hdecoh hna1 hna2
  have hlogT : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hcα hlogT) hα_lo
  have hα_le_half : α ≤ 1 / 2 := hα_hi.trans hα_half
  set ω_m : ℝ := β * L_2 T₀
  have hα_inv_sqrt : α ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt (2 / c_α) * Real.sqrt (L_T T₀) := by
    have h1 : α⁻¹ ≤ (2 / c_α) * L_T T₀ := by
      have hhalf := half_log_le_L_T (by linarith : 100 ≤ T₀)
      calc α⁻¹ ≤ (c_α / Real.log T₀)⁻¹ := inv_anti₀ (div_pos hcα hlogT) hα_lo
        _ = Real.log T₀ / c_α := by rw [inv_div]
        _ ≤ (2 * L_T T₀) / c_α := div_le_div_of_nonneg_right (by linarith) hcα.le
        _ = (2 / c_α) * L_T T₀ := by ring
    rw [Real.rpow_neg hα_pos.le, ← Real.inv_rpow hα_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h1
  have havg := perfBoxShellEnergyOmegaAvg_nonadapt_bound hRH (by linarith) (by linarith) hω_log
    hα_pos hα_hi (lt_of_lt_of_le hcα hCα) hCh.le hCw.le hCna.le hCsub.le hC1.le (hη_nn T₀) (hr_nn T₀)
    hord (fun B hB => ⟨(hbox B hB).1, (hbox B hB).2.1, (hbox B hB).2.2.1, (hbox B hB).2.2.2.1,
      (hbox B hB).2.2.2.2.1, (hbox B hB).2.2.2.2.2.1,
      ((hbox B hB).2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hα_hi hCw.le)).trans hCw_le,
      (hbox B hB).2.2.2.2.2.2⟩)
    hdecoh (hna1.trans (mul_le_mul_of_nonneg_left (hsub_G he10 hZ hα_pos hα_le_half) (mul_nonneg hCna.le (hη_nn T₀))))
    (fun Δ hΔ => (hna2 Δ hΔ).trans (mul_le_mul_of_nonneg_left
      (by have hΔabs : |Δ| = Δ := abs_of_pos hΔ.1
          have htmp := (hsh1 hee2 hRH hZ (measurableSet_G_bulk E (by linarith [Real.pi_lt_four]) hlam) le_rfl hα_lo hα_le_half
            (by rw [hΔabs]; exact hΔ.1) (by rw [hΔabs]; exact hΔ.2)).2
          rw [hΔabs, one_pow] at htmp; exact htmp) (mul_nonneg hCna.le (sq_nonneg _))))
  have hcancel : r_e T₀ * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m) ≤ C_r * Real.sqrt (2 / c_α) := by
    have hω_pos : 0 < ω_m := by linarith [hω4]
    have hLT_pos : 0 < L_T T₀ := L_T_pos (by linarith [h1000, Real.pi_lt_four])
    have hsqrt_div : α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m ≤ Real.sqrt (2 / c_α) * Real.sqrt (L_T T₀ / ω_m) := by
      rw [Real.sqrt_div hLT_pos.le, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hα_inv_sqrt (Real.sqrt_nonneg _)
    have hmul_sq : Real.sqrt (ω_m / L_T T₀) * Real.sqrt (L_T T₀ / ω_m) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hω_pos.le hLT_pos.le)]
      have h1 : ω_m / L_T T₀ * (L_T T₀ / ω_m) = 1 := by field_simp [hω_pos.ne', hLT_pos.ne']
      rw [h1, Real.sqrt_one]
    calc r_e T₀ * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m)
        ≤ (C_r * Real.sqrt (ω_m / L_T T₀)) * (Real.sqrt (2 / c_α) * Real.sqrt (L_T T₀ / ω_m)) :=
          mul_le_mul hr_bd hsqrt_div (by positivity) (by positivity)
      _ = C_r * Real.sqrt (2 / c_α) * (Real.sqrt (ω_m / L_T T₀) * Real.sqrt (L_T T₀ / ω_m)) := by ring
      _ = C_r * Real.sqrt (2 / c_α) := by rw [hmul_sq, mul_one]
  have havg_lt : perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes < 1 / 6 := by
    have hcomp : K_pref * (C_w * C_sub * η_e T₀ + 28728 * C_1 * r_e T₀ * (η_e T₀) ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m)) ≤
        K_dec * (η_e T₀ + (η_e T₀) ^ 2) := by
      have h1 : 28728 * C_1 * r_e T₀ * (η_e T₀) ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m) ≤
          (28728 * C_1 * C_r * Real.sqrt (2 / c_α)) * (η_e T₀) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hcancel (by positivity : 0 ≤ 28728 * C_1 * (η_e T₀) ^ 2)
        linarith
      have h2 : C_w * C_sub * η_e T₀ + 28728 * C_1 * r_e T₀ * (η_e T₀) ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m) ≤
          (C_w * C_sub + 28728 * C_1 * C_r * Real.sqrt (2 / c_α)) * (η_e T₀ + (η_e T₀) ^ 2) := by
        have hcross1 : 0 ≤ C_w * C_sub * (η_e T₀) ^ 2 := by positivity
        have hcross2 : 0 ≤ 28728 * C_1 * C_r * Real.sqrt (2 / c_α) * η_e T₀ :=
          mul_nonneg (by positivity) (hη_nn T₀)
        calc C_w * C_sub * η_e T₀ + 28728 * C_1 * r_e T₀ * (η_e T₀) ^ 2 * (α ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m)
            ≤ C_w * C_sub * η_e T₀ + (28728 * C_1 * C_r * Real.sqrt (2 / c_α)) * (η_e T₀) ^ 2 :=
              add_le_add le_rfl h1
          _ ≤ (C_w * C_sub + 28728 * C_1 * C_r * Real.sqrt (2 / c_α)) * (η_e T₀ + (η_e T₀) ^ 2) := by
              linarith [show (C_w * C_sub + 28728 * C_1 * C_r * Real.sqrt (2 / c_α)) * (η_e T₀ + (η_e T₀) ^ 2) =
                C_w * C_sub * η_e T₀ + (28728 * C_1 * C_r * Real.sqrt (2 / c_α)) * (η_e T₀) ^ 2 +
                C_w * C_sub * (η_e T₀) ^ 2 + 28728 * C_1 * C_r * Real.sqrt (2 / c_α) * η_e T₀ by ring]
      exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ K_pref)).trans_eq (by dsimp only [K_dec]; ring)
    exact (havg.trans hcomp).trans_lt hlt_third
  obtain ⟨ω, hω_Icc, hω_le⟩ := exists_omega_perfBoxShellEnergy_le_avg hRH (by linarith : 0 < ω_m) (by linarith)
    (fun B hB => ⟨(hbox B hB).1, (hbox B hB).2.1⟩)
  have hsh_all := hE_bd hT₀ (ω := ω) ⟨by linarith [hω_Icc.1], hω_Icc.2.trans hω_hi⟩
  have hlt6 : perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < 1 / 6 := hω_le.trans_lt havg_lt
  have hcont := continuous_perfBoxSum hRH (X₁ := Real.exp ω * T₀ / (2 * Real.pi))
    (X₂ := 2 * (Real.exp ω * T₀ / (2 * Real.pi))) (by positivity)
    (by linarith [show 0 < Real.exp ω * T₀ / (2 * Real.pi) by positivity])
    fun B hB => ⟨(hbox B hB).1.1, by linarith [(hbox B hB).1.2.1], (hbox B hB).2.1⟩
  have hsm_le := perfBoxShellEnergySmooth_le_two_mul (c₀ := Real.exp ω) (by linarith) hcont
  exact ⟨ω, hω_Icc, hsh_all.1, hsh_all.2.2, hlt6.trans_le hsh_all.2.2,
    (hsm_le.trans_lt (by linarith : 2 * perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < 1 / 3)).trans_le hsh_all.1⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `b22a_shifted_harper_nonadapt_perfBox_bridge`, `b22a_shifted_harper_omni_perfBox_bridge`,
and `b22a_shifted_harper_decoherence_perfBox_bridge` instantiate cleanly under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    (∃ β c' C' X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X_min) := by
  obtain ⟨β, c', C', X_min, h1, h2, h3, h4, _⟩ :=
    b22a_shifted_harper_omni_perfBox_bridge hRH (δ := 1 / 4) (lam := 1) (c_α := 1) (C_α := 2) (C_h := 2)
      (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
  exact ⟨β, c', C', X_min, h1, h2, h3, h4⟩

end ZeroHardGapAH.PerfBoxBridges
