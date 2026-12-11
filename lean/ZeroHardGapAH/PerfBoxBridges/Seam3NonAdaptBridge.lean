/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.Seam3SeparatedBridge

/-!
# Paper B2-2A (`this-series`) — Seam 3C Non-Adaptive CZ-Excised `perfBoxShellEnergy` Bridge

Closes the non-adaptive `785` Thm. 1B regime (`L_T^{-1/4} e^{-C_na L_2^{2/3} L_3^2}`) end-to-end
on BOTH `M_hor_subset 1` diagonal energy AND full `ω`-averaged `perfBoxShellEnergy < shellEnergySmooth`.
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

private lemma measurableSet_B_L_cont (hRH : RiemannHypothesis) {T₀ : ℝ}
    (h16 : Real.exp 16 ≤ T₀) (h1000 : 1000 ≤ T₀) (C₁ : ℝ) :
    MeasurableSet (B_L_cont T₀ C₁) := by
  have hα₀ : 0 < alpha0 T₀ := alpha0_pos (by linarith [Real.pi_lt_four])
  have hLT8 : 8 ≤ L_T T₀ := by
    have h1 := half_log_le_L_T (by linarith : 100 ≤ T₀)
    have h2 : 16 ≤ Real.log T₀ := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) h16
    linarith
  have hsum_q : (1 + (1 / 4 : ℝ)) * alpha0 T₀ ≤ 3 / 2 := by
    unfold alpha0; rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith [Real.pi_lt_four]
  let g : ℝ → Zeta23.zetaZeroConfig.carrier → ℝ → ℝ := fun b ρ u =>
    (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      ((1 / 2 : ℝ) * Real.log ((((1 + b) * alpha0 T₀) ^ 2 + (u - (ρ : ℂ).im) ^ 2) /
        ((alpha0 T₀) ^ 2 + (u - (ρ : ℂ).im) ^ 2)))
  have hg_nn : ∀ {b : ℝ}, 0 < b → ∀ ρ u, 0 ≤ g b ρ u := fun {b} hb ρ u => by
    dsimp only [g]
    refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg ?_))
    rw [one_le_div (by positivity)]
    have h1 : (alpha0 T₀) ^ 2 ≤ ((1 + b) * alpha0 T₀) ^ 2 :=
      pow_le_pow_left₀ hα₀.le (by nlinarith) 2
    linarith
  have hg_summ : ∀ {b : ℝ}, 1 ≤ b → ∀ u ∈ Set.Icc T₀ (2 * T₀), Summable (fun ρ => g b ρ u) := fun {b} hb u hu => by
    have hbase : Summable (fun ρ => g (1 / 4) ρ u) := by
      simpa [g] using (hadamard_shift_ratio_exact hRH h1000 (b := 1 / 4) (by norm_num) hsum_q
        (ρ₀ := ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) (by simpa using hu.1)).1
    set N : ℕ := Nat.ceil (((1 + b) ^ 2 - 1) / (9 / 16)) + 1
    refine Summable.of_nonneg_of_le (fun ρ => hg_nn (by linarith) ρ u) (fun ρ => ?_) (hbase.mul_left (N : ℝ))
    dsimp only [g]
    have hN_ge : (1 + b) ^ 2 - 1 ≤ (N : ℝ) * (9 / 16) := by
      have h1 : ((1 + b) ^ 2 - 1) / (9 / 16) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 9 / 16)
      rwa [div_mul_cancel₀ _ (by norm_num)] at h2
    set x : ℝ := (alpha0 T₀) ^ 2 / ((alpha0 T₀) ^ 2 + (u - (ρ : ℂ).im) ^ 2)
    have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
    have hden_ne : (alpha0 T₀) ^ 2 + (u - (ρ : ℂ).im) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hrew : ∀ c : ℝ, (((1 + c) * alpha0 T₀) ^ 2 + (u - (ρ : ℂ).im) ^ 2) /
        ((alpha0 T₀) ^ 2 + (u - (ρ : ℂ).im) ^ 2) = 1 + ((1 + c) ^ 2 - 1) * x := fun c => by
      dsimp only [x]; field_simp [hden_ne]; ring
    have hlog_le : Real.log (1 + ((1 + b) ^ 2 - 1) * x) ≤ (N : ℝ) * Real.log (1 + (9 / 16) * x) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by nlinarith) hx_nn)) ?_
      have hbern : 1 + (N : ℝ) * ((9 / 16) * x) ≤ (1 + (9 / 16) * x) ^ N :=
        one_add_mul_le_pow (by linarith [hx_nn]) N
      have hstep : ((1 + b) ^ 2 - 1) * x ≤ (N : ℝ) * ((9 / 16) * x) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN_ge hx_nn
      linarith
    rw [hrew b, hrew (1 / 4), show (1 + (1 / 4 : ℝ)) ^ 2 - 1 = 9 / 16 by norm_num]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (Nat.cast_nonneg (Zeta23.zeroMult (ρ : ℂ)))
    exact hmul.trans_eq (by ring)
  have heq : B_L_cont T₀ C₁ = Set.Icc T₀ (2 * T₀) ∩
      ⋂ b : ℝ, ⋂ (_ : 1 ≤ b), ⋂ (_ : b ≤ (3 / (4 * Real.pi)) * L_T T₀),
        ⋂ s : Finset Zeta23.zetaZeroConfig.carrier, {u : ℝ | ∑ ρ ∈ s, g b ρ u ≤ (C₁ + Real.pi) * b} := by
    ext u
    simp only [B_L_cont, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hu, hH⟩
      refine ⟨hu, fun b hb1 hbu s => ?_⟩
      have hb_pos : 0 < b := by linarith
      have hle : H_shift T₀ b (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≤ C₁ * b :=
        (div_le_iff₀ hb_pos).mp (hH b hb1 hbu)
      have hts : ∑' ρ, g b ρ u ≤ (C₁ + Real.pi) * b := by
        have hEq : H_shift T₀ b (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) = (∑' ρ, g b ρ u) - Real.pi * b := by
          unfold H_shift; simp [g]
        linarith
      exact ((hg_summ hb1 u hu).sum_le_tsum s fun ρ _ => hg_nn hb_pos ρ u).trans hts
    · rintro ⟨hu, hall⟩
      refine ⟨hu, fun b hb1 hbu => ?_⟩
      have hb_pos : 0 < b := by linarith
      rw [div_le_iff₀ hb_pos]
      have hts : ∑' ρ, g b ρ u ≤ (C₁ + Real.pi) * b :=
        le_of_tendsto (hg_summ hb1 u hu).hasSum (Eventually.of_forall fun s => hall b hb1 hbu s)
      have hEq : H_shift T₀ b (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) = (∑' ρ, g b ρ u) - Real.pi * b := by
        unfold H_shift; simp [g]
      linarith
  rw [heq]
  refine IsClosed.measurableSet (isClosed_Icc.inter (isClosed_iInter fun b => isClosed_iInter fun hb1 =>
    isClosed_iInter fun _ => isClosed_iInter fun s => isClosed_le ?_ continuous_const))
  refine Finset.induction_on s (by simp only [Finset.sum_empty]; exact continuous_const) fun ρ t hρt ih => ?_
  have hterm : Continuous (fun u : ℝ => g b ρ u) := by
    dsimp only [g]
    have hnum_pos : ∀ u : ℝ, 0 < ((1 + b) * alpha0 T₀) ^ 2 + (u - (ρ : ℂ).im) ^ 2 := fun u =>
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (mul_pos (by linarith) hα₀)) (sq_nonneg _)
    have hden_pos : ∀ u : ℝ, 0 < (alpha0 T₀) ^ 2 + (u - (ρ : ℂ).im) ^ 2 := fun u =>
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hα₀) (sq_nonneg _)
    refine continuous_const.mul (continuous_const.mul
      (Continuous.log ?_ fun u => ne_of_gt (div_pos (hnum_pos u) (hden_pos u))))
    exact (continuous_const.add ((continuous_id.sub continuous_const).pow 2)).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2)) fun u => ne_of_gt (hden_pos u)
  have hsum_eq : (fun u : ℝ => ∑ a ∈ insert ρ t, g b a u) = fun u => g b ρ u + ∑ a ∈ t, g b a u := by
    ext u; exact Finset.sum_insert hρt
  rw [hsum_eq]; exact hterm.add ih

/-! ## 4. Seam 3C — Non-Adaptive `785` Thm. 1B Regime (`L_T^{-1/4} e^{-C_na L_2^{2/3} L_3^2}`) -/

/-- **Seam 3C — Non-Adaptive CZ-Excised Merged-Clump `perfBoxShellEnergy` Closure (`L_T^{-1/4} e^{-C_na L_2^{2/3} L_3^2}`):**
Bridges BOTH:
1. Direct `M_hor_subset 1` CZ horizontal-wall energy at `M₀ = optimalM0Star 1 T₀` via
   `cz_boxes_horWall_l2p_le_M_hor_subset` (`p = 1`) + `thm1B_f153_zero_power_loss_merged_clumps`;
2. Full `ω`-averaged `perfBoxShellEnergy θ (Real.exp ω) T₀ boxes ≤ Real.exp (-(C_na / 4) * L_2^{2/3} L_3^2) → 0 < shellEnergySmooth (Real.exp ω) T₀`
   for a witness `ω ∈ [β L_2 T₀ / 2, β L_2 T₀]` via `perfBoxShellEnergyOmegaAvg_kernel_bound` +
   `omega_box_sum_le_I_neg_two_point` + `shifted_harper_two_point_B_L_cont` (`p = 1`)! -/
theorem b22a_merged_clumps_nonadapt_perfBox_bridge (hRH : RiemannHypothesis)
    {C₀ C₁ C_hw C_hv C_disk C_na_s C_na_b : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 0 ≤ C₁) (hChw : 0 < C_hw) (hChv : 0 < C_hv)
    (hCdisk : 0 < C_disk) (hCnas : 0 < C_na_s) (hCnab : 0 < C_na_b) :
    ∃ β c' C' C_na X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_na ∧ 16 ≤ X₁ ∧
      (∀ {X : ℝ}, X₁ ≤ X →
        ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
            let M₀ : ℝ := optimalM0Star 1 T₀
            ∀ {η_e : ℝ} {θ : ℝ → ℝ} {boxes : List ExcisedBox} {ancLo ancHi : Fin boxes.length → ℂ},
              0 ≤ η_e → η_e ≤ (L_T T₀) ^ (-(1 / 4 : ℝ)) * Real.exp (-C_na * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) →
              boxes.Pairwise (fun A B => A.u_hi < B.u_lo) →
              (∀ B ∈ boxes, ValidShellBox T₀ B ∧ ContinuousOn θ (Set.Icc B.u_lo B.u_hi) ∧
                B.α = alpha0 T₀ ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
                1 ≤ unfoldedWidth T₀ B.u_lo B.u_hi ∧
                B.u_hi - B.u_lo ≤ 1 / (β * L_2 T₀) ∧
                boxAmp B ≤ C_hw * horWallAmp B ∧
                boxAmp B ≤ C_hv * Real.exp (czWallShiftExp M₀ (Classical.choose (cz_box_horWallAmp_shift_bound hRH))) * vertWallAmp B ∧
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
              M_hor_subset 1 T₀ (alpha0 T₀) {ρ : ℂ | ∃ j : Fin boxes.length, ρ = ancLo j ∨ ρ = ancHi j} ≤
                C_na_s * η_e * M_hor_subset 1 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) →
              (∀ Δ ∈ Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 (alpha0 T₀) Δ T₀ (boxesUnion boxes) ≤
                C_na_b * η_e ^ 2 * I_neg_two_point 1 (alpha0 T₀) Δ T₀ (B_L_cont T₀ C₁)) →
              ∃ ω ∈ Set.Icc (β * L_2 T₀ / 2) (β * L_2 T₀),
                (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
                (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀ ∧
                perfBoxShellEnergy θ (Real.exp ω) T₀ boxes ≤
                  Real.exp (-(C_na / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) ∧
                perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < shellEnergyUnweighted (Real.exp ω) T₀ ∧
                perfBoxShellEnergySmooth θ (Real.exp ω) T₀ boxes < shellEnergySmooth (Real.exp ω) T₀) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_na / 4) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ))) atTop (𝓝 0) := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, htt⟩ := tt25_sharp_shell_diag_bounds
  obtain ⟨X_ω, hXω, hω_mem⟩ := tt25_omega_s3 hβ
  obtain ⟨_, _, C_na, T_1B, _, _, hCna, hT1B, h1B, _⟩ := thm1B_f153_zero_power_loss_merged_clumps hRH hC₀
  obtain ⟨C_1, hC1, hsh1⟩ := shifted_harper_two_point_B_L_cont (p := 1) one_pos hC₁
  set C_w : ℝ := Classical.choose (cz_box_horWallAmp_shift_bound hRH)
  have hCw_spec := Classical.choose_spec (cz_box_horWallAmp_shift_bound hRH)
  have hCw : 0 < C_w := hCw_spec.1
  set K_pref : ℝ := (20480 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (Real.exp (8 * Real.pi) + 1) ^ 2
  set K_tot : ℝ := K_pref * (C_hw ^ 2 * C_na_s * (48 * Real.pi ^ 2 * C_disk ^ 2) +
    28728 * C_hv ^ 2 * C_na_b * C_1 * (1 / Real.sqrt (2 * Real.pi)))
  have hKtot_pos : 0 < K_tot := by positivity
  have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL3_top : Tendsto L_3 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hev_T : ∀ᶠ T : ℝ in atTop,
      T_1B ≤ T ∧ 1000 ≤ T ∧ Real.exp 16 ≤ T ∧ 1 ≤ L_2 T ∧ 1 ≤ L_3 T ∧
      3 ≤ optimalM0Star 1 T ∧ optimalM0Star 1 T ≤ (L_2 T) ^ (1 / (3 : ℝ)) ∧
      Real.log (optimalM0Star 1 T) ≤ L_3 T ∧
      Real.log (K_tot + 1) + 2 * (6 + Real.pi + C_w) * (L_2 T) ^ (1 / 3 : ℝ) * L_3 T ≤
        (C_na / 4) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ) ∧
      Real.exp (-(C_na / 4) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) < 1 / 6 := by
    have hM := eventually_optimalM0_range (p := 1) one_pos
    have hL2_big := hL2_top.eventually (eventually_ge_atTop (max (Real.exp 1)
      (max ((16 * (6 + Real.pi + C_w) / C_na) ^ 3) ((8 * (|Real.log (K_tot + 1)| + 16) / C_na) ^ 2))))
    filter_upwards [eventually_ge_atTop T_1B, eventually_ge_atTop (1000 : ℝ), eventually_ge_atTop (Real.exp 16),
      hM, hL2_big, hL3_top.eventually (eventually_ge_atTop (1 : ℝ))] with T hT1 hT2 h16 hMr hL2b hL3_1
    have hL2_1 : 1 ≤ L_2 T := le_trans (by linarith [Real.exp_one_gt_d9]) (le_trans (le_max_left _ _) hL2b)
    have hL2p : 0 < L_2 T := by linarith
    have h2p3 : 2 * (1 : ℝ) + 1 = 3 := by norm_num
    rw [h2p3] at hMr
    have hL3_sq : L_3 T ≤ (L_3 T) ^ (2 : ℝ) := by
      calc L_3 T = (L_3 T) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (L_3 T) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL3_1 (by norm_num)
    have hL3_sq1 : 1 ≤ (L_3 T) ^ (2 : ℝ) := Real.one_le_rpow hL3_1 (by norm_num)
    have hbud1 : Real.log (K_tot + 1) ≤ (C_na / 8) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ) := by
      have hsq : (8 * (|Real.log (K_tot + 1)| + 16) / C_na) ^ 2 ≤ L_2 T :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2b
      have hrt : 8 * (|Real.log (K_tot + 1)| + 16) / C_na ≤ (L_2 T) ^ (2 / 3 : ℝ) :=
        ((Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)).trans
          (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL2_1 (by norm_num))
      have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ C_na / 8)
      have hcan : (C_na / 8) * (8 * (|Real.log (K_tot + 1)| + 16) / C_na) = |Real.log (K_tot + 1)| + 16 := by field_simp [hCna.ne']
      have hstep : (C_na / 8) * (L_2 T) ^ (2 / 3 : ℝ) ≤ (C_na / 8) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ) :=
        le_mul_of_one_le_right (by positivity) hL3_sq1
      linarith [le_abs_self (Real.log (K_tot + 1))]
    have hbud2 : 2 * (6 + Real.pi + C_w) * (L_2 T) ^ (1 / 3 : ℝ) * L_3 T ≤
        (C_na / 8) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ) := by
      have hcub : (16 * (6 + Real.pi + C_w) / C_na) ^ (3 : ℕ) ≤ L_2 T :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2b
      have hrt : 16 * (6 + Real.pi + C_w) / C_na ≤ (L_2 T) ^ (1 / 3 : ℝ) := by
        have h1 : (16 * (6 + Real.pi + C_w) / C_na) = ((16 * (6 + Real.pi + C_w) / C_na) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [h1]; exact Real.rpow_le_rpow (by positivity) hcub (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ C_na / 8)
      have hcan : (C_na / 8) * (16 * (6 + Real.pi + C_w) / C_na) = 2 * (6 + Real.pi + C_w) := by field_simp [hCna.ne']; ring
      rw [hcan] at hmul
      have h2 : 2 * (6 + Real.pi + C_w) * (L_2 T) ^ (1 / 3 : ℝ) ≤ (C_na / 8) * (L_2 T) ^ (2 / 3 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hL2p.le (1 / 3 : ℝ))
        have ha : (L_2 T) ^ (1 / 3 : ℝ) * (L_2 T) ^ (1 / 3 : ℝ) = (L_2 T) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hL2p]; congr 1; norm_num
        calc 2 * (6 + Real.pi + C_w) * (L_2 T) ^ (1 / 3 : ℝ)
            ≤ (C_na / 8) * (L_2 T) ^ (1 / 3 : ℝ) * (L_2 T) ^ (1 / 3 : ℝ) := hm
          _ = (C_na / 8) * ((L_2 T) ^ (1 / 3 : ℝ) * (L_2 T) ^ (1 / 3 : ℝ)) := by ring
          _ = (C_na / 8) * (L_2 T) ^ (2 / 3 : ℝ) := by rw [ha]
      exact mul_le_mul h2 hL3_sq (by linarith) (by positivity)
    have hlt6 : Real.exp (-(C_na / 4) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) < 1 / 6 := by
      have hge4 : 4 ≤ (C_na / 4) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ) := by
        have hsq : (8 * (|Real.log (K_tot + 1)| + 16) / C_na) ^ 2 ≤ L_2 T :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2b
        have hrt : 8 * (|Real.log (K_tot + 1)| + 16) / C_na ≤ (L_2 T) ^ (2 / 3 : ℝ) :=
          ((Real.sqrt_sq (by positivity : 0 ≤ 8 * (|Real.log (K_tot + 1)| + 16) / C_na)).symm.trans_le (Real.sqrt_le_sqrt hsq)).trans
            (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL2_1 (by norm_num))
        have hmul := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ C_na / 8)
        have hcan : (C_na / 8) * (8 * (|Real.log (K_tot + 1)| + 16) / C_na) = |Real.log (K_tot + 1)| + 16 := by field_simp [hCna.ne']
        have hstep : (C_na / 8) * (L_2 T) ^ (2 / 3 : ℝ) ≤ (C_na / 8) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ) :=
          le_mul_of_one_le_right (by positivity) hL3_sq1
        linarith [abs_nonneg (Real.log (K_tot + 1))]
      calc Real.exp (-(C_na / 4) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ))
          ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
        _ < 1 / 6 := by
            rw [Real.exp_neg, ← one_div, one_div_lt_one_div (Real.exp_pos 4) (by norm_num)]
            calc (6 : ℝ) < (2 : ℝ) ^ 4 := by norm_num
              _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
              _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    exact ⟨hT1, hT2, h16, hL2_1, hL3_1, hMr.1, hMr.2.2.2.1, hMr.2.2.2.2, by linarith, hlt6⟩
  rw [Filter.eventually_atTop] at hev_T
  obtain ⟨T_cut, hT_cut⟩ := hev_T
  refine ⟨β, c', C', C_na, max (max X₀ X_ω) ((max 1 T_cut) ^ 2), hβ, hc', hC', hCna,
    le_trans hX₀ (le_trans (le_max_left _ _) (le_max_left _ _)), fun {X} hX_ge => ?_, ?_⟩
  · have hX0 : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge
    have hXω' : X_ω ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge
    obtain ⟨E_tt, hEm, hEs, hElog, hE_bd⟩ := htt hX0
    refine ⟨E_tt, hEm, hEs, hElog, fun {T₀} hT₀ => ?_⟩
    obtain ⟨hω4, hω_hi, hω_log, _, _, h1000⟩ := hω_mem hXω' hT₀.1
    have hTcut : T_cut ≤ T₀ := by
      have h1 : (max 1 T_cut) ^ 2 ≤ X := le_trans (le_max_right _ _) hX_ge
      have h2 : max 1 T_cut ≤ Real.sqrt X := by
        rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left 1 T_cut))]; exact Real.sqrt_le_sqrt h1
      exact le_trans (le_max_right 1 T_cut) (h2.trans hT₀.1.1)
    obtain ⟨hT1BT, _, h16T, hL2_1, hL3_1, hM3, hMle, hlogM, hbud, hlt6⟩ := hT_cut T₀ hTcut
    dsimp only
    intro η_e θ boxes ancLo ancHi hη0 hη_le hpair hbox hancLo hancHi hanc_na htwo_na
    set M₀ : ℝ := optimalM0Star 1 T₀
    set ω_m : ℝ := β * L_2 T₀
    have hLTp : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
    have hα₀ : 0 < alpha0 T₀ := alpha0_pos (by linarith [Real.pi_lt_four])
    have hX1_le := X1_alpha0_rpow_le h1000 hω_log
    have hker := perfBoxShellEnergyOmegaAvg_kernel_bound hRH (by linarith : 2 ≤ ω_m) (by linarith) zero_le_one
      (fun B hB => ⟨(hbox B hB).1, (hbox B hB).2.1⟩)
      (fun j k _ => by
        simpa only [one_mul] using norm_fejerBoxCrossOmegaAvg_le hRH (by linarith) (by linarith)
          (hbox (boxes.get j) (List.get_mem _ _)).1 (hbox (boxes.get j) (List.get_mem _ _)).2.1
          (hbox (boxes.get k) (List.get_mem _ _)).1 (hbox (boxes.get k) (List.get_mem _ _)).2.1)
    -- Derive diagonal horizontal-wall bound directly from `cz_box_horWallAmp_shift_bound` + `cz_boxes_horWall_l2p_le_M_hor_subset_set (p = 1)`
    have hdiag_na : (1 / T₀) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2 ≤
        C_na_s * η_e * (16 * Real.pi ^ 2 * C_disk ^ 2 * Real.exp (2 * czWallShiftExp M₀ C_w)) *
          (3 * M_hor_subset 1 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (2 : ℝ))) := by
      set S_anc : Set ℂ := {ρ : ℂ | ∃ j : Fin boxes.length, ρ = ancLo j ∨ ρ = ancHi j}
      have hhor_all : ∀ B ∈ boxes, horWallAmp B ≤ alpha0 T₀ * Real.exp (czWallShiftExp M₀ C_w) *
          (‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ +
           ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹) := fun B hB =>
        hCw_spec.2 h1000 (by linarith) (hbox B hB).1.1 (hbox B hB).2.2.1 (hbox B hB).2.2.2.1
          (hbox B hB).2.2.2.2.1 (hbox B hB).2.2.2.2.2.2.2.2.2
      have hancLo_S : ∀ j, ancLo j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ S_anc) ∧
          |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T₀ ∧
          ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
            C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹ := fun j =>
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hancLo j).1).1, ⟨j, Or.inl rfl⟩⟩, (hancLo j).2.1, (hancLo j).2.2⟩
      have hancHi_S : ∀ j, ancHi j ∈ (zerosFinset T₀).filter (fun ρ => ρ ∈ S_anc) ∧
          |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T₀ ∧
          ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
            C_disk * ‖riemannZeta (((1 / 2 + alpha0 T₀ : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹ := fun j =>
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hancHi j).1).1, ⟨j, Or.inr rfl⟩⟩, (hancHi j).2.1, (hancHi j).2.2⟩
      have hl2 := cz_boxes_horWall_l2p_le_M_hor_subset_set (p := 1) (A := S_anc) (ancLo := ancLo) (ancHi := ancHi)
        h1000 hCdisk.le le_rfl (fun B hB => (hbox B hB).2.2.2.2.2.1) hpair (fun B hB => (hbox B hB).1.1) hhor_all
        (by convert hancLo_S) (by convert hancHi_S)
      have hsq_eq : ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2 =
          ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ (2 * (1 : ℝ)) :=
        Finset.sum_congr rfl fun j _ => by rw [show 2 * (1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hfac_eq : (2 * C_disk * alpha0 T₀ * Real.exp (czWallShiftExp M₀ C_w)) ^ (2 * (1 : ℝ)) =
          (16 * Real.pi ^ 2 * C_disk ^ 2 * Real.exp (2 * czWallShiftExp M₀ C_w)) / (L_T T₀) ^ 2 := by
        rw [show 2 * (1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        unfold alpha0
        rw [mul_pow, mul_pow, mul_pow, div_pow, ← Real.exp_nat_mul]; push_cast; ring
      rw [← hsq_eq, hfac_eq] at hl2
      have h1 := mul_le_mul_of_nonneg_left (hl2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hanc_na (by norm_num)) (by positivity))) (by positivity : 0 ≤ 1 / T₀)
      exact h1.trans_eq (by
        rw [show (L_T T₀) ^ (2 : ℝ) = (L_T T₀) ^ 2 by rw [← Real.rpow_natCast]; norm_num]
        field_simp [(by linarith only [h1000] : T₀ ≠ 0), hLTp.ne'])
    -- Diagonal bound directly from `M_hor_subset 1` (`thm1B`)
    have h1Bn := (h1B hT1BT).2.2.2.2.1
    have hper_ge1 : (1 : ℝ) ≤ Real.exp (4 * Real.pi * L_2 T₀ / (M₀ * Real.log M₀)) :=
      Real.one_le_exp (div_nonneg (by positivity) (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))))
    have hM1_nn : 0 ≤ M_hor_subset 1 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hM1_bd : M_hor_subset 1 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (2 : ℝ)) ≤
        Real.exp ((C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) := by
      rw [div_le_iff₀ (mul_pos (by linarith) (Real.rpow_pos_of_pos hLTp _))]
      exact ((le_mul_of_one_le_left hM1_nn hper_ge1).trans h1Bn).trans_eq (by ring)
    have hLT_ge1 : (1 : ℝ) ≤ L_T T₀ := by
      have := half_log_le_L_T (by linarith : 100 ≤ T₀)
      have hlog16 : 16 ≤ Real.log T₀ := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 16) h16T
      linarith
    have hη_exp : η_e ≤ Real.exp (-C_na * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) :=
      hη_le.trans (mul_le_of_le_one_left (Real.exp_pos _).le (by
        rw [Real.rpow_neg hLTp.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hLT_ge1 (by norm_num))))
    have hdiag_bd : (1 / T₀) * ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 ≤
        C_hw ^ 2 * C_na_s * (48 * Real.pi ^ 2 * C_disk ^ 2) * Real.exp (2 * czWallShiftExp M₀ C_w) *
          Real.exp (-(C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) := by
      have hamp_sq : ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 ≤
          C_hw ^ 2 * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
        have hB := hbox (boxes.get j) (List.get_mem _ _)
        exact (pow_le_pow_left₀ (boxAmp_nonneg hB.1.1).2.2 hB.2.2.2.2.2.2.2.1 2).trans_eq (by ring)
      have h1 : (1 / T₀) * ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 ≤
          C_hw ^ 2 * ((1 / T₀) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2) :=
        (mul_le_mul_of_nonneg_left hamp_sq (by positivity : 0 ≤ 1 / T₀)).trans_eq (by ring)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hdiag_na (sq_nonneg C_hw))
      have hprod : η_e * (M_hor_subset 1 T₀ (alpha0 T₀) (B_L T₀ C₀ (2 * C_roof * M₀)) / (T₀ * (L_T T₀) ^ (2 : ℝ))) ≤
          Real.exp (-(C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) := by
        calc _ ≤ Real.exp (-C_na * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) *
              Real.exp ((C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) :=
              mul_le_mul hη_exp hM1_bd (div_nonneg hM1_nn (by positivity)) (Real.exp_pos _).le
          _ = Real.exp (-(C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
      have h3 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ C_hw ^ 2 * C_na_s * (48 * Real.pi ^ 2 * C_disk ^ 2) * Real.exp (2 * czWallShiftExp M₀ C_w))
      exact h2.trans (h3.trans_eq' (by ring))
    -- Off-diagonal bound via `omega_box_sum_le_I_neg_two_point` + `shifted_harper_two_point_B_L_cont` (`p = 1`)
    have hoff_bd : (1 / T₀) * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
          (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
            ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k))) ≤
        28728 * C_hv ^ 2 * C_na_b * C_1 * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (2 * czWallShiftExp M₀ C_w) *
          Real.exp (-(C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) := by
      set C_h : ℝ := C_hv * Real.exp (czWallShiftExp M₀ C_w)
      have ho := omega_box_sum_le_I_neg_two_point hRH (by linarith) (by linarith : 2 ≤ ω_m) hα₀ (by positivity)
        (hpair.imp fun h => h.le)
        (fun B hB => ⟨(hbox B hB).1.1, (hbox B hB).2.2.1, (hbox B hB).2.2.2.1, (hbox B hB).2.2.2.2.1,
          (hbox B hB).2.2.2.2.2.2.1, (hbox B hB).2.2.2.2.2.2.2.2.1⟩)
      have hU_sub : boxesUnion boxes ⊆ Set.Icc T₀ (2 * T₀) :=
        boxesUnion_subset_Icc fun B hB => ⟨(hbox B hB).2.2.2.1, (hbox B hB).2.2.2.2.1⟩
      have hI_int := intervalIntegrable_I_neg_two_point hRH (by linarith) hα₀ (measurableSet_boxesUnion boxes) hU_sub
      set M : ℝ := C_na_b * η_e ^ 2 * C_1 * (alpha0 T₀) ^ (-(1 / 2 : ℝ))
      have hM_nn : 0 ≤ M := by positivity
      have h_int_bd : ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * I_neg_two_point 1 (alpha0 T₀) Δ T₀ (boxesUnion boxes) ≤
          M * (4 / Real.sqrt ω_m) := by
        have hpt : ∀ Δ ∈ Set.Ioc (0 : ℝ) 1, I_neg_two_point 1 (alpha0 T₀) Δ T₀ (boxesUnion boxes) ≤ M * (min (alpha0 T₀)⁻¹ Δ⁻¹) ^ (1 / 2 : ℝ) := fun Δ hΔ => by
          have hΔabs : |Δ| = Δ := abs_of_pos hΔ.1
          have hsh := (hsh1 h16T hRH (measurableSet_B_L_cont hRH h16T h1000 C₁) le_rfl (by rw [hΔabs]; exact hΔ.1) (by rw [hΔabs]; exact hΔ.2)).2
          rw [hΔabs, show -((1 : ℝ) ^ 2 / 2) = -(1 / 2 : ℝ) by norm_num, show (1 : ℝ) ^ 2 / 2 = 1 / 2 by norm_num] at hsh
          exact ((htwo_na Δ hΔ).trans (mul_le_mul_of_nonneg_left hsh (by positivity))).trans_eq (by dsimp only [M]; ring)
        by_cases hM0 : M = 0
        · rw [hM0, zero_mul, intervalIntegral.integral_of_le zero_le_one]
          have heq : ∫ Δ in Set.Ioc (0 : ℝ) 1, (1 / (1 + ω_m * Δ)) * I_neg_two_point 1 (alpha0 T₀) Δ T₀ (boxesUnion boxes) = 0 := by
            refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun Δ hΔ => ?_
            have hI0 : I_neg_two_point 1 (alpha0 T₀) Δ T₀ (boxesUnion boxes) = 0 := le_antisymm (by simpa [hM0] using hpt Δ hΔ) (by
              unfold I_neg_two_point; exact mul_nonneg (by positivity) (MeasureTheory.setIntegral_nonneg
                ((measurableSet_Icc.inter (measurableSet_boxesUnion boxes)).inter ((measurable_add_const Δ) (measurableSet_boxesUnion boxes)))
                fun _ _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)))
            rw [hI0, mul_zero]
          linarith
        · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
          have hstep := integral_omega_inv_sqrt_le (by linarith : 2 ≤ ω_m) hα₀ (hI_int.const_mul M⁻¹) fun Δ hΔ => by
            have h1 := mul_le_mul_of_nonneg_left (hpt Δ hΔ) (inv_nonneg.mpr hM_nn)
            rwa [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at h1
          have hrew : ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * I_neg_two_point 1 (alpha0 T₀) Δ T₀ (boxesUnion boxes) =
              M * ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * (M⁻¹ * I_neg_two_point 1 (alpha0 T₀) Δ T₀ (boxesUnion boxes)) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun Δ _ => ?_; field_simp [hM_pos.ne']
          rw [hrew]; exact mul_le_mul_of_nonneg_left hstep hM_nn
      have hη2_LT : η_e ^ 2 * ((alpha0 T₀) ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m) ≤
          (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) := by
        have hη2 := pow_le_pow_left₀ hη0 hη_le 2
        rw [mul_pow, ← Real.rpow_natCast ((L_T T₀) ^ _) 2, ← Real.rpow_mul hLTp.le, ← Real.exp_nat_mul,
          show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num] at hη2
        have hα_sqrt : (alpha0 T₀) ^ (-(1 / 2 : ℝ)) = (1 / Real.sqrt (2 * Real.pi)) * (L_T T₀) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_neg hα₀.le, ← Real.inv_rpow hα₀.le]
          unfold alpha0
          rw [inv_div, Real.div_rpow hLTp.le (by positivity), ← Real.sqrt_eq_rpow (2 * Real.pi)]; ring
        have hω_ge1 : 1 ≤ Real.sqrt ω_m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hdiv_le : (alpha0 T₀) ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m ≤ (1 / Real.sqrt (2 * Real.pi)) * (L_T T₀) ^ (1 / 2 : ℝ) := by
          rw [hα_sqrt]; exact div_le_self (by positivity) hω_ge1
        have hmul := mul_le_mul hη2 hdiv_le (by positivity) (by positivity)
        have hcan : (L_T T₀) ^ (-(1 / 2 : ℝ)) * (L_T T₀) ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hLTp, neg_add_cancel, Real.rpow_zero]
        have hexp_le : Real.exp ((2 : ℕ) * (-C_na * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ))) ≤
            Real.exp (-(C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) := by
          have hP : 0 ≤ C_na * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ) :=
            mul_nonneg (mul_nonneg hCna.le (Real.rpow_nonneg (by linarith : 0 ≤ L_2 T₀) _))
              (Real.rpow_nonneg (by linarith : 0 ≤ L_3 T₀) _)
          exact Real.exp_le_exp.mpr (by push_cast; linarith)
        calc η_e ^ 2 * ((alpha0 T₀) ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m)
            ≤ ((L_T T₀) ^ (-(1 / 2 : ℝ)) * Real.exp ((2 : ℕ) * (-C_na * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)))) *
                ((1 / Real.sqrt (2 * Real.pi)) * (L_T T₀) ^ (1 / 2 : ℝ)) := hmul
          _ = (1 / Real.sqrt (2 * Real.pi)) * ((L_T T₀) ^ (-(1 / 2 : ℝ)) * (L_T T₀) ^ (1 / 2 : ℝ)) *
                Real.exp ((2 : ℕ) * (-C_na * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ))) := by ring
          _ = (1 / Real.sqrt (2 * Real.pi)) * Real.exp ((2 : ℕ) * (-C_na * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ))) := by
                rw [hcan, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have hCh2 : C_h ^ 2 = C_hv ^ 2 * Real.exp (2 * czWallShiftExp M₀ C_w) := by
        dsimp only [C_h]; rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      have h1 := ho.trans (mul_le_mul_of_nonneg_left h_int_bd (by positivity))
      rw [hCh2] at h1
      have h2 := mul_le_mul_of_nonneg_left hη2_LT (by positivity : 0 ≤ 28728 * C_hv ^ 2 * C_na_b * C_1 * Real.exp (2 * czWallShiftExp M₀ C_w))
      calc (1 / T₀) * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
              (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
                ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))
          ≤ 7182 * (C_hv ^ 2 * Real.exp (2 * czWallShiftExp M₀ C_w)) * (M * (4 / Real.sqrt ω_m)) := h1
        _ = 28728 * C_hv ^ 2 * C_na_b * C_1 * Real.exp (2 * czWallShiftExp M₀ C_w) *
              (η_e ^ 2 * ((alpha0 T₀) ^ (-(1 / 2 : ℝ)) / Real.sqrt ω_m)) := by dsimp only [M]; ring
        _ ≤ 28728 * C_hv ^ 2 * C_na_b * C_1 * Real.exp (2 * czWallShiftExp M₀ C_w) *
              ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ))) := h2
        _ = 28728 * C_hv ^ 2 * C_na_b * C_1 * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (2 * czWallShiftExp M₀ C_w) *
              Real.exp (-(C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) := by ring
    -- Combine diagonal + off-diagonal inside `perfBoxShellEnergyOmegaAvg`
    have havg_bd : perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes ≤
        Real.exp (-(C_na / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) := by
      have hwall_bd : 2 * czWallShiftExp M₀ C_w ≤ 2 * (6 + Real.pi + C_w) * (L_2 T₀) ^ (1 / 3 : ℝ) * L_3 T₀ := by
        have h1 := czWallShiftExp_le_M0_log hM3 hCw
        have h2 := mul_le_mul hMle hlogM (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)
        calc 2 * czWallShiftExp M₀ C_w ≤ 2 * ((6 + Real.pi + C_w) * M₀ * Real.log M₀) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = (2 * (6 + Real.pi + C_w)) * (M₀ * Real.log M₀) := by ring
          _ ≤ (2 * (6 + Real.pi + C_w)) * ((L_2 T₀) ^ (1 / 3 : ℝ) * L_3 T₀) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * (6 + Real.pi + C_w) * (L_2 T₀) ^ (1 / 3 : ℝ) * L_3 T₀ := by ring
      have hpull : perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes ≤
          K_pref * ((1 / T₀) * ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 +
            (1 / T₀) * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
              (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
                ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))) := by
        have hfac : ((Real.exp ω_m * T₀ / (2 * Real.pi)) ^ (alpha0 T₀) + 1) ^ 2 ≤ (Real.exp (8 * Real.pi) + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (add_le_add hX1_le le_rfl) 2
        have hd_p : (1 / T₀) * ∑ j : Fin boxes.length,
              ((Real.exp ω_m * T₀ / (2 * Real.pi)) ^ (boxes.get j).α + 1) ^ 2 * (boxAmp (boxes.get j)) ^ 2 ≤
            (Real.exp (8 * Real.pi) + 1) ^ 2 * ((1 / T₀) * ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2) := by
          rw [mul_left_comm ((Real.exp (8 * Real.pi) + 1) ^ 2) (1 / T₀)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
          rw [(hbox (boxes.get j) (List.get_mem _ _)).2.2.1]; exact mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
        have ho_p : (1 / T₀) * (1 * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
              (((Real.exp ω_m * T₀ / (2 * Real.pi)) ^ (boxes.get j).α + 1) *
               ((Real.exp ω_m * T₀ / (2 * Real.pi)) ^ (boxes.get k).α + 1) *
                (boxAmp (boxes.get j) * boxAmp (boxes.get k))) /
                ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))) ≤
            (Real.exp (8 * Real.pi) + 1) ^ 2 * ((1 / T₀) * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
              (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
                ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))) := by
          rw [one_mul, mul_left_comm ((Real.exp (8 * Real.pi) + 1) ^ 2) (1 / T₀)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
          have hj := hbox (boxes.get j) (List.get_mem _ _)
          have hk := hbox (boxes.get k) (List.get_mem _ _)
          rw [hj.2.2.1, hk.2.2.1, ← sq, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hfac
            (div_nonneg (mul_nonneg (boxAmp_nonneg hj.1.1).2.2 (boxAmp_nonneg hk.1.1).2.2)
              (mul_nonneg (by positivity) (add_nonneg zero_le_one (mul_nonneg (by linarith) (boxGap_nonneg _ _)))))
        dsimp only at hker
        have hpref1 : 20480 * Real.exp (33 / 2 : ℝ) * Real.log 2 / (Real.pi * T₀) =
            (20480 * Real.exp (33 / 2 : ℝ) * Real.log 2 / Real.pi) * (1 / T₀) := by
          field_simp [Real.pi_pos.ne', (by linarith : T₀ ≠ 0)]
        rw [hpref1, mul_assoc] at hker
        refine hker.trans ?_
        rw [mul_add]
        exact (mul_le_mul_of_nonneg_left (add_le_add hd_p ho_p) (by positivity)).trans_eq (by dsimp only [K_pref]; ring)
      have hcomb : perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes ≤
          K_tot * Real.exp (2 * czWallShiftExp M₀ C_w) *
            Real.exp (-(C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) :=
        hpull.trans ((mul_le_mul_of_nonneg_left (add_le_add hdiag_bd hoff_bd) (by positivity)).trans_eq (by dsimp only [K_tot]; ring))
      calc perfBoxShellEnergyOmegaAvg θ ω_m T₀ boxes
          ≤ Real.exp (Real.log (K_tot + 1)) * Real.exp (2 * czWallShiftExp M₀ C_w) *
              Real.exp (-(C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) := by
            rw [Real.exp_log (by positivity)]
            exact hcomb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le) (Real.exp_pos _).le)
        _ = Real.exp (Real.log (K_tot + 1) + 2 * czWallShiftExp M₀ C_w -
              (C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) := by
            rw [show -(C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ) =
                -((C_na / 2) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) by ring,
              Real.exp_neg, Real.exp_sub, Real.exp_add, div_eq_mul_inv]
            ring
        _ ≤ Real.exp (-(C_na / 4) * (L_2 T₀) ^ (2 / 3 : ℝ) * (L_3 T₀) ^ (2 : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith only [hbud, hwall_bd])
    obtain ⟨ω, hω_Icc, hω_le⟩ := exists_omega_perfBoxShellEnergy_le_avg hRH (by linarith only [hω4] : 0 < ω_m)
      (by linarith only [h1000]) (fun B hB => ⟨(hbox B hB).1, (hbox B hB).2.1⟩)
    have hsh_all := hE_bd hT₀ (ω := ω) ⟨by linarith only [hω_Icc.1, hω4], hω_Icc.2.trans hω_hi⟩
    have hfin := hω_le.trans havg_bd
    have hX1_pos : 0 < Real.exp ω * T₀ / (2 * Real.pi) := by positivity
    have hcont := continuous_perfBoxSum hRH (X₁ := Real.exp ω * T₀ / (2 * Real.pi))
      (X₂ := 2 * (Real.exp ω * T₀ / (2 * Real.pi))) hX1_pos (by linarith only [hX1_pos])
      fun B hB => ⟨(hbox B hB).1.1, by linarith only [(hbox B hB).1.2.1, h1000], (hbox B hB).2.1⟩
    have hsm_le := perfBoxShellEnergySmooth_le_two_mul (c₀ := Real.exp ω)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1000) h1000) hcont
    have hlt_sixth : perfBoxShellEnergy θ (Real.exp ω) T₀ boxes < 1 / 6 := hfin.trans_lt hlt6
    exact ⟨ω, hω_Icc, hsh_all.1, hsh_all.2.2, hfin, hlt_sixth.trans_le hsh_all.2.2,
      (hsm_le.trans_lt (by linarith only [hlt_sixth])).trans_le hsh_all.1⟩
  · have htop : Tendsto (fun T : ℝ => (C_na / 4) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hL2_top |>.const_mul_atTop (by positivity)).atTop_mul_atTop₀
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp hL3_top)
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).congr fun T => by dsimp only [Function.comp_apply]; congr 1; ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `b22a_merged_clumps_nonadapt_perfBox_bridge` instantiates cleanly under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    ∃ β c' C' C_na X₁ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_na ∧ 16 ≤ X₁ := by
  obtain ⟨β, c', C', Cn, X₁, h1, h2, h3, h4, h5, _⟩ :=
    b22a_merged_clumps_nonadapt_perfBox_bridge hRH (C₀ := 200) (C₁ := 4) (C_hw := 2) (C_hv := 2)
      (C_disk := 2) (C_na_s := 2) (C_na_b := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨β, c', C', Cn, X₁, h1, h2, h3, h4, h5⟩

end ZeroHardGapAH.PerfBoxBridges
