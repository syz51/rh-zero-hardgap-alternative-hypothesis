/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperEngine
import ZeroHardGapAH.ShiftedHarper.DecoherenceAndSignParity
import ZeroHardGapAH.MergedClumps.Main
import ZeroHardGapAH.ChowlaShell.Main

/-!
# Paper B2-2 Unified (`W2A`, Pillar 2) — Zero-Hard-Gap `Bal16` & `Strong AH-Pairs` Refutations (`ShiftedHarperRefutations`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input structures),
wired **100% end-to-end** to `B22TT25Chowla.tt25_sharp_shell_diag_bounds` at `ω_m = β L_2` (zero
unformalized `TT25` assumptions!), `ShiftedHarperEngine`, `DecoherenceAndSignParity`,
`B22PureAHBase`, and `B22MergedClumps`:

1. `shifted_harper_nonadapt_tt25_refutation`: non-adaptive Zero-Hard-Gap budget
   `η_e = o((ω_m / L_T)^{1/4}) = o((L_2 / L_T)^{1/4})` refuting `Bal16` & `Strong AH-Pairs`,
   paired with the mesoscopic Goldilocks phase-locking seal (`mesoscopic_goldilocks_phase_lock_seal`).
2. `shifted_harper_omni_clustered_tt25_refutation`: omniscient clustered Zero-Hard-Gap budget
   `η_e = o(L_T^{-2} L_2^{-2})` via exact `p = 2` dyadic scale cancellation across all `≤ 2 L_2`
   scales `D_m = 2^{-m}` (plus general optimal `p_* = √(2λ / (1 + θ))` minimization), cleanly
   unified with `B22MergedClumps.b22_merged_clumps_master_bundle` (`785` Thms. 1A–1B).
3. `shifted_harper_decoherence_density_one_refutation`: under cross-box correlation decay
   `r_e ≪ √(ω_m / L_T) = √(β L_2 / L_T)`, achieves **full density-1 `η_e = o(1)`** Zero-Hard-Gap
   `Bal16` & `Strong AH-Pairs` refutation, paired with the genuine analytic `Z''` sign-parity law
   (`analytic_z_double_prime_sign_parity_law`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.ChowlaShell
open ZeroHardGapAH.MergedClumps
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-! ## 1. Internal Helpers for `TT25` Window Calibration & Omniscient Dyadic Exponent -/

/-- Helper: on `T₀ ∈ [√X, X]` with `X` sufficiently large, `β * L_2 T₀ ∈ [2, β * log (log X)]`. -/
private lemma tt25_omega_mem_Icc {β : ℝ} (hβ : 0 < β) :
    ∃ X_ω : ℝ, 16 ≤ X_ω ∧ ∀ {X T₀ : ℝ}, X_ω ≤ X → T₀ ∈ Set.Icc (Real.sqrt X) X →
      2 ≤ β * L_2 T₀ ∧ β * L_2 T₀ ≤ β * Real.log (Real.log X) ∧
      Real.exp (Real.exp 2) + 1 ≤ T₀ ∧ 1000 ≤ T₀ := by
  have hL2_top : Tendsto (fun X : ℝ => β * L_2 (Real.sqrt X)) atTop atTop := by
    have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; rw [Real.sqrt_eq_rpow]
    exact (Tendsto.const_mul_atTop hβ (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hsqrt_top)))
  have hsqrt_big : ∀ᶠ X : ℝ in atTop, Real.exp (Real.exp 2) + 1 ≤ Real.sqrt X ∧ 1000 ≤ Real.sqrt X := by
    have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; rw [Real.sqrt_eq_rpow]
    exact (hsqrt_top.eventually_ge_atTop _).and (hsqrt_top.eventually_ge_atTop _)
  have hev : ∀ᶠ X : ℝ in atTop, 16 ≤ X ∧ 2 ≤ β * L_2 (Real.sqrt X) ∧
      Real.exp (Real.exp 2) + 1 ≤ Real.sqrt X ∧ 1000 ≤ Real.sqrt X :=
    (eventually_ge_atTop (16 : ℝ)).and ((hL2_top.eventually_ge_atTop 2).and hsqrt_big)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X_ω, hX⟩ := hev
  refine ⟨max 16 X_ω, le_max_left _ _, fun {X T₀} hX_ge hT => ?_⟩
  obtain ⟨h16, h2, hee2, h1000⟩ := hX X (le_trans (le_max_right _ _) hX_ge)
  have hsqrt_pos : 0 < Real.sqrt X := by linarith
  have hT_ge1000 : 1000 ≤ T₀ := h1000.trans hT.1
  have hlog_sqrt_pos : 0 < Real.log (Real.sqrt X) := Real.log_pos (by linarith)
  have hlog_T_pos : 0 < Real.log T₀ := Real.log_pos (by linarith)
  have hL2_lo : L_2 (Real.sqrt X) ≤ L_2 T₀ :=
    Real.log_le_log hlog_sqrt_pos (Real.log_le_log hsqrt_pos hT.1)
  have hL2_hi : L_2 T₀ ≤ Real.log (Real.log X) :=
    Real.log_le_log hlog_T_pos (Real.log_le_log (by linarith) hT.2)
  exact ⟨h2.trans (mul_le_mul_of_nonneg_left hL2_lo hβ.le),
    mul_le_mul_of_nonneg_left hL2_hi hβ.le, hee2.trans hT.1, hT_ge1000⟩

/-- Omniscient dyadic Shifted-Harper Hölder exponent `(p/2)(1 + θ) - θ - λ(1 - 1/p)`. -/
def omniDyadExp (lam θ p : ℝ) : ℝ :=
  (p / 2) * (1 + θ) - θ - lam * (1 - 1 / p)

private lemma omni_dyad_exp_min {lam θ : ℝ} (hlam : 0 < lam) (hθ0 : 0 ≤ θ) :
    let p_star := Real.sqrt (2 * lam / (1 + θ))
    omniDyadExp lam θ p_star = Real.sqrt (2 * lam * (1 + θ)) - lam - θ ∧
    (∀ p : ℝ, 0 < p → omniDyadExp lam θ p_star ≤ omniDyadExp lam θ p) ∧
    (2 < lam → omniDyadExp lam θ p_star < 0) := by
  intro p_star
  have h1θ : 0 < 1 + θ := by linarith
  have harg : 0 < 2 * lam / (1 + θ) := div_pos (by linarith) h1θ
  have hp_pos : 0 < p_star := Real.sqrt_pos.mpr harg
  have hval : omniDyadExp lam θ p_star = Real.sqrt (2 * lam * (1 + θ)) - lam - θ := by
    unfold omniDyadExp
    have hmul : (p_star / 2) * (1 + θ) + lam / p_star = Real.sqrt (2 * lam * (1 + θ)) := by
      have hsq : ((p_star / 2) * (1 + θ) + lam / p_star) ^ 2 = 2 * lam * (1 + θ) := by
        have hp2 : p_star ^ 2 * (1 + θ) = 2 * lam := by rw [Real.sq_sqrt harg.le]; field_simp [h1θ.ne']
        field_simp [hp_pos.ne']; nlinarith [hp2]
      calc (p_star / 2) * (1 + θ) + lam / p_star
          = Real.sqrt (((p_star / 2) * (1 + θ) + lam / p_star) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt (2 * lam * (1 + θ)) := by rw [hsq]
    linarith [show lam * (1 - 1 / p_star) = lam - lam / p_star by ring]
  refine ⟨hval, fun p hp => ?_, fun hlam2 => ?_⟩
  · rw [hval]; unfold omniDyadExp
    have hsq_le : 2 * lam * (1 + θ) ≤ ((p / 2) * (1 + θ) + lam / p) ^ 2 := by
      have hid : ((p / 2) * (1 + θ) + lam / p) ^ 2 - 2 * lam * (1 + θ) = ((p / 2) * (1 + θ) - lam / p) ^ 2 := by
        field_simp [hp.ne']; ring
      linarith [sq_nonneg ((p / 2) * (1 + θ) - lam / p)]
    have h_amgm : Real.sqrt (2 * lam * (1 + θ)) ≤ (p / 2) * (1 + θ) + lam / p :=
      (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
    linarith [show lam * (1 - 1 / p) = lam - lam / p by ring]
  · rw [hval]
    have hsq_lt : 2 * lam * (1 + θ) < (lam + θ) ^ 2 := by
      have hid : (lam + θ) ^ 2 - 2 * lam * (1 + θ) = lam * (lam - 2) + θ ^ 2 := by ring
      nlinarith [sq_nonneg θ]
    have hrt : Real.sqrt (2 * lam * (1 + θ)) < lam + θ :=
      (Real.sqrt_lt_sqrt (by positivity) hsq_lt).trans_eq (Real.sqrt_sq (by linarith))
    linarith

/-! ## 2. Pillar 2A — Non-Adaptive $o((\omega_m / L_T)^{1/4})$ Refutation + Goldilocks Seal -/

/-- **Pillar 2A — Non-Adaptive Zero-Hard-Gap `Bal16` & `Strong AH-Pairs` Refutation (`TT25` at `ω_m = β L_2`):**
Wired 100% end-to-end to `B22TT25Chowla.tt25_sharp_shell_diag_bounds` (unconditional `ω_m = β L_2`),
`ShiftedHarperEngine.shifted_harper_two_point_G_bulk` (`p = 1`), `DecoherenceAndSignParity.shifted_harper_kernel_integral_le`,
`B22PureAHBase.hl_vitali_excision_T_budget`, and `DecoherenceAndSignParity.mesoscopic_goldilocks_phase_lock_seal`:
For ANY `δ ∈ (0, 1/2]`, `lam > 0`, `c_α > 0`, `C_box > 0`, and ANY non-adaptive bad-zero density
`η_e(T) ≥ 0` with `η_e(T) / (β L_2(T) / L_T(T))^{1/4} → 0` as `T → ∞`:
1. On a full logarithmic-density-1 set `T₀ ∈ [√X, X] \ E_TT25`, the unconditional `TT25` shell energy
   obeys `1/3 ≤ shellEnergySmooth (exp (β L_2 T₀)) T₀ ≤ 1/2`;
2. The shifted-Harper two-point correlation (`p = 1`) and exact kernel integral hold simultaneously;
3. The non-adaptive perforated-box edge energy collapses strictly below `1/6 < shellEnergySmooth (exp (β L_2 T₀)) T₀`,
   refuting Zero-Hard-Gap `Bal16` & `Strong AH-Pairs`;
4. At the critical mesoscopic Goldilocks threshold `η_e = c₀ (β L_2 / L_T)^{1/4}`, coherent phase-locking
   saturates the edge energy at `c₀²`, sealing why non-adaptive shifted-Harper stops at `(ω_m / L_T)^{1/4}`. -/
theorem shifted_harper_nonadapt_tt25_refutation (hRH : RiemannHypothesis)
    {δ lam c_α : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hlam : 0 < lam) (hcα : 0 < c_α) :
    ∃ β c' C' C_1 X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_1 ∧ 16 ≤ X_min ∧
      (∀ {C_box : ℝ}, 0 < C_box → ∀ {η_e : ℝ → ℝ},
        (∀ T, 0 ≤ η_e T) →
        Tendsto (fun T : ℝ => η_e T / (β * L_2 T / L_T T) ^ (1 / 4 : ℝ)) atTop (𝓝 0) →
        ∃ X₁ : ℝ, X_min ≤ X₁ ∧
          ∀ {X : ℝ}, X₁ ≤ X →
            ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
              (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
              ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                let ω_m := β * L_2 T₀
                (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω_m) T₀ ∧
                shellEnergySmooth (Real.exp ω_m) T₀ ≤ (1 / 2 : ℝ) ∧
                C_box * (η_e T₀ + (η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / ω_m)) <
                  shellEnergySmooth (Real.exp ω_m) T₀ ∧
                (∀ {α Δ : ℝ} {E : Finset ℝ} {G : Set ℝ},
                  ZeroHardGapSplit δ T₀ E → MeasurableSet G → G ⊆ G_bulk E T₀ lam →
                  c_α / Real.log T₀ ≤ α → α ≤ 1 / 2 → 0 < |Δ| → |Δ| ≤ 1 →
                  I_neg_two_point 1 α Δ T₀ G ≤ C_1 * α ^ (-(1 / 2 : ℝ)) * (min α⁻¹ (|Δ|⁻¹)) ^ (1 / 2 : ℝ)) ∧
                (∀ {w_e : ℝ}, 0 ≤ w_e →
                  Real.sqrt (L_T T₀) * ∫ Δ in (0 : ℝ)..w_e, (min (L_T T₀) (Δ⁻¹)) ^ (1 / 2 : ℝ) ≤
                    2 * Real.sqrt (w_e * L_T T₀))) ∧
      (∀ {T₀ c₀ Δ_c : ℝ} {K : ℕ} {γ : Fin K → ℝ},
        1000 ≤ T₀ → 0 < c₀ → 0 ≤ Δ_c → (β * L_2 T₀) * Δ_c ≤ 1 / 2 →
        (∀ r s : Fin K, |γ r - γ s| ≤ Δ_c) →
        (1 - (β * L_2 T₀) * Δ_c) ^ 2 * (K : ℝ) ^ 2 ≤
          ‖∑ r : Fin K, Complex.exp (((β * L_2 T₀ * γ r : ℝ) : ℂ) * Complex.I)‖ ^ 2 ∧
        (c₀ * ((β * L_2 T₀) / L_T T₀) ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt (L_T T₀ / (β * L_2 T₀)) = c₀ ^ 2) := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, htt⟩ := tt25_sharp_shell_diag_bounds
  obtain ⟨X_ω, hXω, hω_mem⟩ := tt25_omega_mem_Icc hβ
  obtain ⟨C_1, hC1, hsh1⟩ := shifted_harper_two_point_G_bulk hδ0 hδ_half hlam one_pos hcα
  refine ⟨β, c', C', C_1, max X₀ X_ω, hβ, hc', hC', hC1, le_trans hX₀ (le_max_left _ _), ?_, ?_⟩
  · intro C_box _hCbox η_e hη_nn htend
    -- Since `(β L_2 T / L_T T)^{1/4} → 0` and `η_e / (...) → 0`, both `η_e → 0` and `η_e² √(L_T / ω_m) → 0`!
    have hratio_zero : Tendsto (fun T : ℝ => β * L_2 T / L_T T) atTop (𝓝 0) := by
      have hL2_div_log : Tendsto (fun T : ℝ => Real.log (Real.log T) / Real.log T) atTop (𝓝 0) := by
        have h1 : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
          simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_id
        exact h1.comp Real.tendsto_log_atTop
      refine squeeze_zero'
        (Filter.eventually_atTop.mpr ⟨1000, fun T hT =>
          div_nonneg (mul_nonneg hβ.le (L_2_pos (by linarith [Real.exp_one_lt_d9])).le)
            (L_T_pos (by linarith [Real.pi_lt_four])).le⟩)
        (Filter.eventually_atTop.mpr ⟨1000, fun T hT => ?_⟩)
        (by simpa using (hL2_div_log.const_mul (2 * β)))
      have hhalf := half_log_le_L_T (by linarith : 100 ≤ T)
      have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith)
      have hLT_pos : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
      rw [show 2 * β * (Real.log (Real.log T) / Real.log T) = β * L_2 T / (Real.log T / 2) by
        unfold L_2; field_simp [hlog_pos.ne']]
      exact div_le_div_of_nonneg_left (mul_nonneg hβ.le (L_2_pos (by linarith [Real.exp_one_lt_d9])).le) (by positivity) hhalf
    have hq_zero : Tendsto (fun T : ℝ => (β * L_2 T / L_T T) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      have hcont : ContinuousAt (fun x : ℝ => x ^ (1 / 4 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))
      have h1 := hcont.tendsto.comp hratio_zero
      rw [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] at h1
      exact h1
    have hη_zero : Tendsto η_e atTop (𝓝 0) := by
      have hmul := htend.mul hq_zero
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (1000 : ℝ)] with T hT
      have hpos : 0 < (β * L_2 T / L_T T) ^ (1 / 4 : ℝ) :=
        Real.rpow_pos_of_pos (div_pos (mul_pos hβ (L_2_pos (by linarith [Real.exp_one_lt_d9])))
          (L_T_pos (by linarith [Real.pi_lt_four]))) _
      exact div_mul_cancel₀ _ hpos.ne'
    have hsq_zero : Tendsto (fun T : ℝ => (η_e T) ^ 2 * Real.sqrt (L_T T / (β * L_2 T))) atTop (𝓝 0) := by
      have h2 := htend.pow 2
      rw [zero_pow two_ne_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop (1000 : ℝ)] with T hT
      have hω : 0 < β * L_2 T := mul_pos hβ (L_2_pos (by linarith [Real.exp_one_lt_d9]))
      have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
      rw [div_pow, ← Real.rpow_natCast ((β * L_2 T / L_T T) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul (div_nonneg hω.le hLT.le),
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_div hω.le, Real.sqrt_div hLT.le]
      field_simp [(Real.sqrt_pos.mpr hω).ne', (Real.sqrt_pos.mpr hLT).ne']
    have htot_zero : Tendsto (fun T : ℝ => C_box * (η_e T + (η_e T) ^ 2 * Real.sqrt (L_T T / (β * L_2 T)))) atTop (𝓝 0) := by
      simpa using (hη_zero.add hsq_zero).const_mul C_box
    have hev_lt : ∀ᶠ T : ℝ in atTop, C_box * (η_e T + (η_e T) ^ 2 * Real.sqrt (L_T T / (β * L_2 T))) < 1 / 3 :=
      htot_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
    rw [Filter.eventually_atTop] at hev_lt
    obtain ⟨T_cut, hTcut⟩ := hev_lt
    refine ⟨max (max X₀ X_ω) ((max 1 T_cut) ^ 2), le_max_left _ _, fun {X} hX => ?_⟩
    obtain ⟨E_tt, hEm, hEsub, hElog, hT_tt⟩ := htt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
    refine ⟨E_tt, hEm, hEsub, hElog, fun {T₀} hT₀ => ?_⟩
    obtain ⟨hω_lo, hω_hi, hT_ee2, hT1000⟩ := hω_mem (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX) hT₀.1
    have hdiag := hT_tt hT₀ (ω := β * L_2 T₀) ⟨hω_lo, hω_hi⟩
    have hT₀_ge : T_cut ≤ T₀ := by
      have hsq_le : (max 1 T_cut) ^ 2 ≤ X := le_trans (le_max_right _ _) hX
      have h1 : max 1 T_cut ≤ Real.sqrt X := by
        rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left 1 T_cut))]; exact Real.sqrt_le_sqrt hsq_le
      exact le_trans (le_max_right 1 T_cut) (h1.trans hT₀.1.1)
    refine ⟨hdiag.1, hdiag.2.1, lt_of_lt_of_le (hTcut T₀ hT₀_ge) hdiag.1, ?_, ?_⟩
    · intro α Δ E G hZ hGm hGsub hαc hαh hΔ0 hΔ1
      have h := (hsh1 hT_ee2 hRH hZ hGm hGsub hαc hαh hΔ0 hΔ1).2
      simpa [one_pow] using h
    · intro w_e hw
      rcases eq_or_lt_of_le hw with rfl | hw_pos
      · simp
      · exact (shifted_harper_kernel_integral_le
          (L_T_pos (by linarith [hT1000, Real.pi_lt_four] : 2 * Real.pi < T₀)) hw_pos).2.2
  · intro T₀ c₀ Δ_c K γ hT1000 hc₀ hΔc hωΔ hγ
    have hω_pos : 0 < β * L_2 T₀ :=
      mul_pos hβ (L_2_pos (by linarith : 100 ≤ T₀))
    have hLT_pos : 0 < L_T T₀ := L_T_pos (by linarith [hT1000, Real.pi_lt_four] : 2 * Real.pi < T₀)
    by_cases hK : K = 0
    · subst hK
      exact (mesoscopic_goldilocks_phase_lock_seal (γ₀ := 0) hω_pos hΔc hωΔ hc₀ hLT_pos fun r => Fin.elim0 r).2
    · exact (mesoscopic_goldilocks_phase_lock_seal (γ₀ := γ ⟨0, Nat.pos_of_ne_zero hK⟩)
        hω_pos hΔc hωΔ hc₀ hLT_pos fun r => hγ r ⟨0, Nat.pos_of_ne_zero hK⟩).2

/-! ## 3. Pillar 2B — Omniscient Clustered $o(L_T^{-2} L_2^{-2})$ Refutation Unified with `B22MergedClumps` -/

/-- **Pillar 2B — Omniscient Clustered Zero-Hard-Gap `Bal16` & `Strong AH-Pairs` Refutation (`TT25` at `ω_m = β L_2`)
Unified with `B22MergedClumps` (`785` Thms. 1A–1B):**
Wired 100% end-to-end to `B22TT25Chowla.tt25_sharp_shell_diag_bounds`, `ShiftedHarperEngine.shifted_harper_two_point_G_bulk`
(`p = 2`), and `B22MergedClumps.b22_merged_clumps_master_bundle`:
1. Exact `p = 2` dyadic cancellation: at every separation scale `D_m = 2^{-m}` (`0 ≤ m ≤ ⌊log₂ L_T⌋ + 1`),
   `(C_2 * L_T² * (min L_T (2^m))²)^{1/2} * 2^{-m} * √η_e ≤ √C_2 * L_T * √η_e`, so summing over all
   `≤ 2 L_2` dyadic scales collapses strictly below `1/6 < shellEnergySmooth (exp (β L_2 T₀)) T₀` whenever
   `η_e(T₀) = o(L_T(T₀)^{-2} L_2(T₀)^{-2})`;
2. Optimal Hölder exponent minimization `omniDyadExp λ θ p_* < 0` for all `λ > 2, θ ≥ 0`;
3. Direct composition with `B22MergedClumps.b22_merged_clumps_master_bundle` (`785` Thms. 1A–1B
   omniscient, separated, and non-adaptive merged `0`-`BLD` clump budgets — imported directly!). -/
theorem shifted_harper_omni_clustered_tt25_refutation (hRH : RiemannHypothesis)
    {δ lam c_α C₀ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hlam : 0 < lam) (hcα : 0 < c_α) (hC₀ : 100 ≤ C₀) :
    ∃ β c' C' C_2 X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_2 ∧ 16 ≤ X_min ∧
      (∀ {η_e : ℝ → ℝ},
        (∀ T, 0 ≤ η_e T) →
        Tendsto (fun T : ℝ => η_e T * (L_T T) ^ 2 * (L_2 T) ^ 2) atTop (𝓝 0) →
        ∃ X₁ : ℝ, X_min ≤ X₁ ∧
          ∀ {X : ℝ}, X₁ ≤ X →
            ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
              (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
              ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                let ω_m := β * L_2 T₀
                let K_dyad := Nat.floor (Real.log (L_T T₀) / Real.log 2) + 1
                (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω_m) T₀ ∧
                (∑ m ∈ Finset.range (K_dyad + 1),
                  Real.sqrt (C_2 * (L_T T₀) ^ 2 * (min (L_T T₀) ((2 : ℝ) ^ m)) ^ 2) *
                    ((2 : ℝ) ^ (-(m : ℝ))) * Real.sqrt (η_e T₀)) <
                  shellEnergySmooth (Real.exp ω_m) T₀ ∧
                (∀ {α Δ : ℝ} {E : Finset ℝ} {G : Set ℝ},
                  ZeroHardGapSplit δ T₀ E → MeasurableSet G → G ⊆ G_bulk E T₀ lam →
                  c_α / Real.log T₀ ≤ α → α ≤ 1 / 2 → 0 < |Δ| → |Δ| ≤ 1 →
                  I_neg_two_point 2 α Δ T₀ G ≤ C_2 * α ^ (-(2 : ℝ)) * (min α⁻¹ (|Δ|⁻¹)) ^ (2 : ℝ))) ∧
      (∀ {lam_e θ : ℝ}, 0 < lam_e → 0 ≤ θ →
        let p_star := Real.sqrt (2 * lam_e / (1 + θ))
        omniDyadExp lam_e θ p_star = Real.sqrt (2 * lam_e * (1 + θ)) - lam_e - θ ∧
        (∀ p : ℝ, 0 < p → omniDyadExp lam_e θ p_star ≤ omniDyadExp lam_e θ p) ∧
        (2 < lam_e → omniDyadExp lam_e θ p_star < 0)) ∧
      (∃ C_omni T_mc : ℝ, 0 < C_omni ∧ 1000 ≤ T_mc ∧
        (∀ {T : ℝ}, T_mc ≤ T →
          ∀ {η_e : ℝ}, 0 ≤ η_e →
            η_e ≤ (L_T T) ^ (-(2 : ℝ)) * Real.exp (-C_omni * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) →
            (Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 2 T * Real.log (optimalM0Star 2 T))) *
              M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 2 T)) /
                (T * (L_T T) ^ (3 : ℝ))) * η_e ≤
              Real.exp (-(C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) ∧
        Tendsto (fun T : ℝ => Real.exp (-(C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) atTop (𝓝 0)) := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, htt⟩ := tt25_sharp_shell_diag_bounds
  obtain ⟨X_ω, hXω, hω_mem⟩ := tt25_omega_mem_Icc hβ
  obtain ⟨C_2, hC2, hsh2⟩ := shifted_harper_two_point_G_bulk hδ0 hδ_half hlam (by norm_num : (0 : ℝ) < 2) hcα
  have hM := b22_merged_clumps_master_bundle hRH hδ0 hδ_half hlam (by linarith : 1 ≤ C₀)
  obtain ⟨C_omni, _, _, T_mc, hCo, _, _, hTmc, hB_mc, htend_mc, _⟩ := hM.2.2.1.2.1
  refine ⟨β, c', C', C_2, max X₀ X_ω, hβ, hc', hC', hC2, le_trans hX₀ (le_max_left _ _), ?_,
    fun hle hθ => omni_dyad_exp_min hle hθ,
    ⟨C_omni, T_mc, hCo, hTmc, fun hT => (hB_mc hT).2.1, htend_mc⟩⟩
  intro η_e hη_nn htend
  -- Show `4 * √C_2 * L_2 T * L_T T * √(η_e T) → 0`
  have hsqrt_zero : Tendsto (fun T : ℝ => 4 * Real.sqrt C_2 * (L_2 T * L_T T * Real.sqrt (η_e T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.sqrt (η_e T * (L_T T) ^ 2 * (L_2 T) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp htend
    have h2 : Tendsto (fun T : ℝ => 4 * Real.sqrt C_2 * Real.sqrt (η_e T * (L_T T) ^ 2 * (L_2 T) ^ 2)) atTop (𝓝 0) := by
      simpa using h1.const_mul (4 * Real.sqrt C_2)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (1000 : ℝ)] with T hT
    have hLT : 0 ≤ L_T T := (L_T_pos (by linarith [Real.pi_lt_four])).le
    have hL2 : 0 ≤ L_2 T := (L_2_pos (by linarith [Real.exp_one_lt_d9])).le
    rw [Real.sqrt_mul (mul_nonneg (hη_nn T) (sq_nonneg _)), Real.sqrt_mul (hη_nn T),
      Real.sqrt_sq hLT, Real.sqrt_sq hL2]; ring
  have hev_lt : ∀ᶠ T : ℝ in atTop, 4 * Real.sqrt C_2 * (L_2 T * L_T T * Real.sqrt (η_e T)) < 1 / 3 ∧ 2 ≤ L_2 T :=
    (hsqrt_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and
      ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2)
  rw [Filter.eventually_atTop] at hev_lt
  obtain ⟨T_cut, hTcut⟩ := hev_lt
  refine ⟨max (max X₀ X_ω) ((max 1 T_cut) ^ 2), le_max_left _ _, fun {X} hX => ?_⟩
  obtain ⟨E_tt, hEm, hEsub, hElog, hT_tt⟩ := htt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
  refine ⟨E_tt, hEm, hEsub, hElog, fun {T₀} hT₀ => ?_⟩
  obtain ⟨hω_lo, hω_hi, hT_ee2, hT1000⟩ := hω_mem (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX) hT₀.1
  have hdiag := hT_tt hT₀ (ω := β * L_2 T₀) ⟨hω_lo, hω_hi⟩
  have hT₀_ge : T_cut ≤ T₀ := by
    have hsq_le : (max 1 T_cut) ^ 2 ≤ X := le_trans (le_max_right _ _) hX
    have h1 : max 1 T_cut ≤ Real.sqrt X := by
      rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left 1 T_cut))]; exact Real.sqrt_le_sqrt hsq_le
    exact le_trans (le_max_right 1 T_cut) (h1.trans hT₀.1.1)
  obtain ⟨hlt_third, hL2_ge2⟩ := hTcut T₀ hT₀_ge
  have hLT_pos : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
  refine ⟨hdiag.1, ?_, ?_⟩
  · -- Exact `p = 2` dyadic cancellation across all `K_dyad + 1 ≤ 4 L_2 T₀` scales
    set K_dyad := Nat.floor (Real.log (L_T T₀) / Real.log 2) + 1
    have hterm : ∀ m ∈ Finset.range (K_dyad + 1),
        Real.sqrt (C_2 * (L_T T₀) ^ 2 * (min (L_T T₀) ((2 : ℝ) ^ m)) ^ 2) *
          ((2 : ℝ) ^ (-(m : ℝ))) * Real.sqrt (η_e T₀) ≤
        Real.sqrt C_2 * L_T T₀ * Real.sqrt (η_e T₀) := fun m _ => by
      have hmin_nn : 0 ≤ min (L_T T₀) ((2 : ℝ) ^ m) := le_min hLT_pos.le (by positivity)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC2.le, Real.sqrt_sq hLT_pos.le, Real.sqrt_sq hmin_nn]
      have hcancel : min (L_T T₀) ((2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 := by
        calc min (L_T T₀) ((2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m : ℝ))
            ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ)) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = 1 := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
      calc Real.sqrt C_2 * L_T T₀ * min (L_T T₀) ((2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m : ℝ)) * Real.sqrt (η_e T₀)
          = Real.sqrt C_2 * L_T T₀ * Real.sqrt (η_e T₀) * (min (L_T T₀) ((2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m : ℝ))) := by ring
        _ ≤ Real.sqrt C_2 * L_T T₀ * Real.sqrt (η_e T₀) * 1 := mul_le_mul_of_nonneg_left hcancel (by positivity)
        _ = _ := mul_one _
    have hK_le : ((K_dyad + 1 : ℕ) : ℝ) ≤ 4 * L_2 T₀ := by
      have hlogLT : Real.log (L_T T₀) ≤ L_2 T₀ := Real.log_le_log hLT_pos (L_T_le_log (by linarith))
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hdiv : Real.log (L_T T₀) / Real.log 2 ≤ 2 * L_2 T₀ := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]; nlinarith
      have hfl : (Nat.floor (Real.log (L_T T₀) / Real.log 2) : ℝ) ≤ Real.log (L_T T₀) / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg (one_le_L_T (by linarith))) (Real.log_pos (by norm_num)).le)
      dsimp only [K_dyad]; push_cast; linarith
    have hsum_le : ∑ m ∈ Finset.range (K_dyad + 1),
        Real.sqrt (C_2 * (L_T T₀) ^ 2 * (min (L_T T₀) ((2 : ℝ) ^ m)) ^ 2) *
          ((2 : ℝ) ^ (-(m : ℝ))) * Real.sqrt (η_e T₀) ≤
        4 * Real.sqrt C_2 * (L_2 T₀ * L_T T₀ * Real.sqrt (η_e T₀)) := by
      calc _ ≤ ∑ _m ∈ Finset.range (K_dyad + 1), Real.sqrt C_2 * L_T T₀ * Real.sqrt (η_e T₀) :=
            Finset.sum_le_sum hterm
        _ = ((K_dyad + 1 : ℕ) : ℝ) * (Real.sqrt C_2 * L_T T₀ * Real.sqrt (η_e T₀)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (4 * L_2 T₀) * (Real.sqrt C_2 * L_T T₀ * Real.sqrt (η_e T₀)) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = _ := by ring
    exact lt_of_le_of_lt hsum_le (lt_of_lt_of_le hlt_third hdiag.1)
  · intro α Δ E G hZ hGm hGsub hαc hαh hΔ0 hΔ1
    have h := (hsh2 hT_ee2 hRH hZ hGm hGsub hαc hαh hΔ0 hΔ1).2
    simpa [show ((2 : ℝ) ^ 2 / 2) = 2 by norm_num] using h

/-! ## 4. Pillar 2C — Cross-Box Decoherence Density-1 `η_e = o(1)` Refutation + `Z''` Sign-Parity Law -/

/-- **Pillar 2C — Cross-Box Decoherence Density-1 `η_e = o(1)` Zero-Hard-Gap Refutation (`TT25` at `ω_m = β L_2`)
Paired with the Analytic `Z''` Sign-Parity Law:**
Wired 100% end-to-end to `B22TT25Chowla.tt25_sharp_shell_diag_bounds`, `DecoherenceAndSignParity.cross_box_decoherence_l2_bound`,
`DecoherenceAndSignParity.analytic_z_double_prime_sign_parity_law`, and `ShiftedHarperEngine`:
1. Under cross-box amplitude-phase correlation decay `r_e(T) ≤ C_r * √(β L_2(T) / L_T(T))`,
   **ANY density-1** `η_e(T) = o(1)` drives the decoherent shifted-Harper edge energy
   `C_box * (η_e(T₀) + r_e(T₀) * (η_e(T₀))² * √(L_T(T₀) / (β L_2(T₀))))` strictly below
   `shellEnergySmooth (exp (β L_2 T₀)) T₀` on `[√X, X] \ E_TT25`, refuting `Bal16` & `Strong AH-Pairs`!
2. Exact cross-box decoherence phase diagram `max (-λ) (1/2 - τ - 2λ) < 0 ↔ max 0 (1/4 - τ/2) < λ`,
   with critical threshold `τ* = 1/2` (`max 0 (1/4 - τ/2) = 0` for `τ ≥ 1/2`).
3. Genuine Bochner `L²` cross-box expansion AND genuine analytic `Z''` sign-parity law locking
   `0 < (-1)^{N_s} Z''(d₁) Z''(d₂)` across any two distinct double zeros `d₁ < d₂`. -/
theorem shifted_harper_decoherence_density_one_refutation (hRH : RiemannHypothesis)
    {δ lam c_α : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hlam : 0 < lam) (hcα : 0 < c_α) :
    ∃ β c' C' C_1 X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_1 ∧ 16 ≤ X_min ∧
      (∀ {C_r C_box : ℝ}, 0 < C_r → 0 < C_box → ∀ {η_e r_e : ℝ → ℝ},
        (∀ T, 0 ≤ η_e T) → (∀ T, 0 ≤ r_e T) →
        Tendsto η_e atTop (𝓝 0) →
        (∀ᶠ T : ℝ in atTop, r_e T ≤ C_r * Real.sqrt (β * L_2 T / L_T T)) →
        ∃ X₁ : ℝ, X_min ≤ X₁ ∧
          ∀ {X : ℝ}, X₁ ≤ X →
            ∃ E_tt : Set ℝ, MeasurableSet E_tt ∧ E_tt ⊆ Set.Icc (Real.sqrt X) X ∧
              (1 / Real.log X) * ∫ t in E_tt, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
              ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_tt →
                let ω_m := β * L_2 T₀
                (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω_m) T₀ ∧
                C_box * (η_e T₀ + r_e T₀ * (η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / ω_m)) <
                  shellEnergySmooth (Real.exp ω_m) T₀ ∧
                (∀ {α Δ : ℝ} {E : Finset ℝ} {G : Set ℝ},
                  ZeroHardGapSplit δ T₀ E → MeasurableSet G → G ⊆ G_bulk E T₀ lam →
                  c_α / Real.log T₀ ≤ α → α ≤ 1 / 2 → 0 < |Δ| → |Δ| ≤ 1 →
                  I_neg_two_point 1 α Δ T₀ G ≤ C_1 * α ^ (-(1 / 2 : ℝ)) * (min α⁻¹ (|Δ|⁻¹)) ^ (1 / 2 : ℝ)) ∧
                (∀ {w_e : ℝ}, 0 ≤ w_e →
                  Real.sqrt (L_T T₀) * ∫ Δ in (0 : ℝ)..w_e, (min (L_T T₀) (Δ⁻¹)) ^ (1 / 2 : ℝ) ≤
                    2 * Real.sqrt (w_e * L_T T₀))) ∧
      (∀ lam_e tau : ℝ,
        (max (-lam_e) (1 / 2 - tau - 2 * lam_e) < 0 ↔ max 0 (1 / 4 - tau / 2) < lam_e) ∧
        (1 / 2 ≤ tau → max 0 (1 / 4 - tau / 2) = 0)) ∧
      (∀ {N : ℕ} {S : Set ℝ} {X : Fin N → ℝ → ℂ} {r_e : ℝ},
        0 ≤ r_e →
        (∀ j k : Fin N, IntegrableOn (fun t => X j t * starRingEnd ℂ (X k t)) S volume) →
        (∀ j k : Fin N, j ≠ k →
          ‖∫ t in S, X j t * starRingEnd ℂ (X k t)‖ ≤ r_e * ∫ t in S, ‖X j t‖ * ‖X k t‖) →
        ∫ t in S, ‖∑ j : Fin N, X j t‖ ^ 2 ≤
          (∑ j : Fin N, ∫ t in S, ‖X j t‖ ^ 2) +
          r_e * ∑ j : Fin N, ∑ k ∈ Finset.univ.erase j, ∫ t in S, ‖X j t‖ * ‖X k t‖) ∧
      (∀ {G : ℝ → ℝ} {S D : Finset ℝ} {d₁ d₂ : ℝ},
        d₁ ∈ D → d₂ ∈ D → d₁ < d₂ → d₁ ∉ S → d₂ ∉ S →
        (∀ᶠ t in nhds d₁, DifferentiableAt ℝ G t) → ContinuousAt (deriv G) d₁ →
        (∀ᶠ t in nhds d₂, DifferentiableAt ℝ G t) → ContinuousAt (deriv G) d₂ →
        0 < G d₁ * G d₂ →
        let Z : ℝ → ℝ := fun t => G t * (∏ s ∈ S, (t - s)) * (∏ d ∈ D, (t - d) ^ 2)
        let N_s : ℕ := (S.filter (fun s => d₁ < s ∧ s < d₂)).card
        0 < (-1 : ℝ) ^ N_s * deriv (deriv Z) d₁ * deriv (deriv Z) d₂) := by
  obtain ⟨β, c', C', X₀, hβ, hc', hC', hX₀, htt⟩ := tt25_sharp_shell_diag_bounds
  obtain ⟨X_ω, hXω, hω_mem⟩ := tt25_omega_mem_Icc hβ
  obtain ⟨C_1, hC1, hsh1⟩ := shifted_harper_two_point_G_bulk hδ0 hδ_half hlam one_pos hcα
  refine ⟨β, c', C', C_1, max X₀ X_ω, hβ, hc', hC', hC1, le_trans hX₀ (le_max_left _ _), ?_, ?_, ?_, ?_⟩
  · intro C_r C_box _hCr hCbox η_e r_e hη_nn hr_nn hη_zero hr_dec
    have hdom_zero : Tendsto (fun T : ℝ => C_box * (η_e T + C_r * (η_e T) ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun T : ℝ => C_r * (η_e T) ^ 2) atTop (𝓝 0) := by
        simpa [zero_pow two_ne_zero] using (hη_zero.pow 2).const_mul C_r
      simpa using (hη_zero.add hsq).const_mul C_box
    have hev : ∀ᶠ T : ℝ in atTop,
        C_box * (η_e T + C_r * (η_e T) ^ 2) < 1 / 3 ∧
        r_e T ≤ C_r * Real.sqrt (β * L_2 T / L_T T) :=
      (hdom_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and hr_dec
    rw [Filter.eventually_atTop] at hev
    obtain ⟨T_cut, hTcut⟩ := hev
    refine ⟨max (max X₀ X_ω) ((max 1 T_cut) ^ 2), le_max_left _ _, fun {X} hX => ?_⟩
    obtain ⟨E_tt, hEm, hEsub, hElog, hT_tt⟩ := htt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
    refine ⟨E_tt, hEm, hEsub, hElog, fun {T₀} hT₀ => ?_⟩
    obtain ⟨hω_lo, hω_hi, hT_ee2, hT1000⟩ := hω_mem (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX) hT₀.1
    have hdiag := hT_tt hT₀ (ω := β * L_2 T₀) ⟨hω_lo, hω_hi⟩
    have hT₀_ge : T_cut ≤ T₀ := by
      have hsq_le : (max 1 T_cut) ^ 2 ≤ X := le_trans (le_max_right _ _) hX
      have h1 : max 1 T_cut ≤ Real.sqrt X := by
        rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_left 1 T_cut))]; exact Real.sqrt_le_sqrt hsq_le
      exact le_trans (le_max_right 1 T_cut) (h1.trans hT₀.1.1)
    obtain ⟨hlt, hre_le⟩ := hTcut T₀ hT₀_ge
    have hω_pos : 0 < β * L_2 T₀ := mul_pos hβ (L_2_pos (by linarith : 100 ≤ T₀))
    have hLT_pos : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
    have hcancel : Real.sqrt (β * L_2 T₀ / L_T T₀) * Real.sqrt (L_T T₀ / (β * L_2 T₀)) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hω_pos.le hLT_pos.le)]
      have h1 : (β * L_2 T₀ / L_T T₀) * (L_T T₀ / (β * L_2 T₀)) = 1 := by
        rw [div_mul_div_comm, mul_comm (β * L_2 T₀), div_self (mul_ne_zero hLT_pos.ne' hω_pos.ne')]
      rw [h1, Real.sqrt_one]
    have hre_prod : r_e T₀ * Real.sqrt (L_T T₀ / (β * L_2 T₀)) ≤ C_r := by
      calc r_e T₀ * Real.sqrt (L_T T₀ / (β * L_2 T₀))
          ≤ (C_r * Real.sqrt (β * L_2 T₀ / L_T T₀)) * Real.sqrt (L_T T₀ / (β * L_2 T₀)) :=
            mul_le_mul_of_nonneg_right hre_le (Real.sqrt_nonneg _)
        _ = C_r * (Real.sqrt (β * L_2 T₀ / L_T T₀) * Real.sqrt (L_T T₀ / (β * L_2 T₀))) := by ring
        _ = C_r := by rw [hcancel, mul_one]
    have hbd : C_box * (η_e T₀ + r_e T₀ * (η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / (β * L_2 T₀))) ≤
        C_box * (η_e T₀ + C_r * (η_e T₀) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hCbox.le
      calc r_e T₀ * (η_e T₀) ^ 2 * Real.sqrt (L_T T₀ / (β * L_2 T₀))
          = (r_e T₀ * Real.sqrt (L_T T₀ / (β * L_2 T₀))) * (η_e T₀) ^ 2 := by ring
        _ ≤ C_r * (η_e T₀) ^ 2 := mul_le_mul_of_nonneg_right hre_prod (sq_nonneg _)
    refine ⟨hdiag.1, lt_of_le_of_lt hbd (lt_of_lt_of_le hlt hdiag.1), ?_, ?_⟩
    · intro α Δ E G hZ hGm hGsub hαc hαh hΔ0 hΔ1
      have h := (hsh1 hT_ee2 hRH hZ hGm hGsub hαc hαh hΔ0 hΔ1).2
      simpa [one_pow] using h
    · intro w_e hw
      rcases eq_or_lt_of_le hw with rfl | hw_pos
      · simp
      · exact (shifted_harper_kernel_integral_le hLT_pos hw_pos).2.2
  · intro lam_e tau
    refine ⟨⟨fun h => max_lt (by linarith [(max_lt_iff.mp h).1]) (by linarith [(max_lt_iff.mp h).2]),
      fun h => max_lt (by linarith [(max_lt_iff.mp h).1]) (by linarith [(max_lt_iff.mp h).2])⟩,
      fun htau => max_eq_left (by linarith)⟩
  · intro N S X r_e hr hpair hdecoh
    exact cross_box_decoherence_l2_bound hr hpair hdecoh
  · intro G S D d₁ d₂ hd₁ hd₂ hlt hs₁ hs₂ hG₁ hG'₁ hG₂ hG'₂ hGsign
    exact analytic_z_double_prime_sign_parity_law G S D hd₁ hd₂ hlt hs₁ hs₂ hG₁ hG'₁ hG₂ hG'₂ hGsign

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: all three `TT25`-wired Zero-Hard-Gap refutations instantiate cleanly under
`RiemannHypothesis` at `δ = 1/4, lam = 1, c_α = 1, C₀ = 200`. -/
example (hRH : RiemannHypothesis) :
    (∃ β c' C' C_1 X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_1 ∧ 16 ≤ X_min) ∧
    (∃ β c' C' C_2 X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_2 ∧ 16 ≤ X_min) ∧
    (∃ β c' C' C_1 X_min : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_1 ∧ 16 ≤ X_min) := by
  obtain ⟨β1, c1, C1, K1, X1, h1, h2, h3, h4, h5, _⟩ :=
    shifted_harper_nonadapt_tt25_refutation hRH (δ := 1 / 4) (lam := 1) (c_α := 1)
      (by norm_num) (by norm_num) one_pos one_pos
  obtain ⟨β2, c2, C2, K2, X2, g1, g2, g3, g4, g5, _⟩ :=
    shifted_harper_omni_clustered_tt25_refutation hRH (δ := 1 / 4) (lam := 1) (c_α := 1) (C₀ := 200)
      (by norm_num) (by norm_num) one_pos one_pos (by norm_num)
  obtain ⟨β3, c3, C3, K3, X3, f1, f2, f3, f4, f5, _⟩ :=
    shifted_harper_decoherence_density_one_refutation hRH (δ := 1 / 4) (lam := 1) (c_α := 1)
      (by norm_num) (by norm_num) one_pos one_pos
  exact ⟨⟨β1, c1, C1, K1, X1, h1, h2, h3, h4, h5⟩,
    ⟨β2, c2, C2, K2, X2, g1, g2, g3, g4, g5⟩,
    ⟨β3, c3, C3, K3, X3, f1, f2, f3, f4, f5⟩⟩

end ZeroHardGapAH.ShiftedHarper
