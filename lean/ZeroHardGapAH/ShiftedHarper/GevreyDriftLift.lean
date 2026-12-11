/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ShiftedHarper.GevreyExtension
import ZeroHardGapAH.ChowlaShell.Main
import ZeroHardGapAH.PureAHBase.Main

/-!
# Paper B2-2 Unified (`W2A`, Pillar 4B) — Zero-Hard-Gap Gevrey-`G^σ` Drift Lift (`GevreyDriftLift`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input structures),
wired **100% end-to-end** to `B22TT25Chowla.tt25_sharp_shell_diag_bounds` at `ω_m = β L_2` and
`B22PureAHBase.zero_hardgap_submicroscopic_I_neg_on_G` via `GevreyExtension`:
proves `gevrey_zero_hardgap_tt25_drift_lift` for any Gevrey index `σ > 1` and drift schedule
`ψ(T) = o(L_2(T) / (log L_2(T))^σ)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open ZeroHardGapAH.ChowlaShell
open ZeroHardGapAH.PureAHBase
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-! ## 4. Zero-Hard-Gap Gevrey-`G^σ` Drift Lift Wired End-to-End to `B22TT25Chowla` (`ω_m = β L_2`) -/

set_option maxHeartbeats 600000 in
/-- **Zero-Hard-Gap Gevrey-`G^σ` Drift Lift (`gevrey_zero_hardgap_tt25_drift_lift`):**
Wired **100% end-to-end** to `B22TT25Chowla.tt25_sharp_shell_diag_bounds` at `ω_m = β L_2` and
`B22PureAHBase.zero_hardgap_submicroscopic_I_neg_on_G`:
For ANY Gevrey index `σ > 1`, ANY `δ ∈ (0, 1/2]`, `lam > 0`, `δ_b ≥ 1`, and ANY drift schedule
`ψ : ℝ → ℝ` with `0 < ψ T` and `ψ(T) = o(L_2(T) / (log L_2(T))^σ)` (i.e.,
`Tendsto (fun T => ψ T * (L_3 T) ^ σ / L_2 T) atTop (𝓝 0)`), there exist `β, c', C', C_sub > 0`
and `X₀ ≥ 16` such that for ALL `X ≥ X₀`, outside one measurable set `E_exc ⊆ [√X, X]` of log
density `≤ C' (log X)^{-c'}`, at `ω_m = β log log X` and every `T₀ ∈ [√X, X] \ E_exc`:
1. **(Unconditional `TT25` shell floor & ceiling):** `1/3 ≤ shellEnergySmooth (e^{ω_m}) T₀ ≤ 1/2`;
2. **(Zero-Hard-Gap bulk `I_{-1}`):** for every `ZeroHardGapSplit δ T₀ E`,
   `I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_sub / α` for all `α ∈ (0, 1/2]`;
3. **(Optimal Gevrey order `k ≥ 1` & capped strip width `c_L' = min (1/2) (gevreyStripWidth σ (ψ T₀) k)`):**
   - Domain & Gevrey compliance: `0 < c_L' ≤ 1/2` (admissible for `I_neg_subset`) and `c_L' ≤ gevreyStripWidth σ (ψ T₀) k` (admissible for `gevrey_strip_nonblowup_and_dbar_bound`);
   - Tiny-box containment: `α_j := 2π δ_b / L_T T₀ < c_L'` (every excised box sits strictly inside `[1/2 - c_L', 1/2 + c_L']`);
   - Simultaneous `∂̄` + shifted-edge Gevrey energy bound (including the full `(1 + e^{4π})` amplitude cap from `gevrey_strip_nonblowup_and_dbar_bound`) strictly below the `TT25` shell floor:
     `(4π e^{4π} * (k + 1)^σ * (k!)^{σ - 1} * (ψ T₀)^{k + 1} * √C_sub * (3 k! / ω_m^{k + 1/2}) + (1 + e^{4π}) * √(C_sub / c_L') * exp(-ω_m * c_L')) ^ 2 < shellEnergySmooth (e^{ω_m}) T₀`. -/
theorem gevrey_zero_hardgap_tt25_drift_lift (hRH : RiemannHypothesis)
    {σ δ lam δ_b : ℝ} (hσ : 1 < σ) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hlam : 0 < lam) (hδb : 1 ≤ δ_b)
    {ψ : ℝ → ℝ} (hψ_pos : ∀ T : ℝ, 16 ≤ T → 0 < ψ T)
    (hψ_o : Tendsto (fun T : ℝ => ψ T * (L_3 T) ^ σ / L_2 T) atTop (𝓝 0)) :
    ∃ β c' C' C_sub X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_sub ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E_exc : Set ℝ, MeasurableSet E_exc ∧ E_exc ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E_exc, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E_exc →
            let ω_m : ℝ := β * Real.log (Real.log X)
            (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω_m) T₀ ∧
            shellEnergySmooth (Real.exp ω_m) T₀ ≤ (1 / 2 : ℝ) ∧
            (∀ {E : Finset ℝ} {α : ℝ}, ZeroHardGapSplit δ T₀ E → 0 < α → α ≤ 1 / 2 →
              I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_sub / α) ∧
            ∃ k : ℕ, 1 ≤ k ∧
              let c_Lp : ℝ := min (1 / 2) (gevreyStripWidth σ (ψ T₀) k)
              0 < c_Lp ∧
              c_Lp ≤ 1 / 2 ∧
              c_Lp ≤ gevreyStripWidth σ (ψ T₀) k ∧
              2 * Real.pi * δ_b / L_T T₀ < c_Lp ∧
              (4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
                  ((Nat.factorial k : ℝ) ^ (σ - 1)) * (ψ T₀) ^ (k + 1) * Real.sqrt C_sub *
                  (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2)) +
                (1 + Real.exp (4 * Real.pi)) * Real.sqrt (C_sub / c_Lp) * Real.exp (-(ω_m * c_Lp))) ^ 2 <
                shellEnergySmooth (Real.exp ω_m) T₀ := by
  obtain ⟨β, c', C', X_tt, hβ, hc', hC', hXtt, htt⟩ := tt25_sharp_shell_diag_bounds
  obtain ⟨C_sub, hCsub, hsub⟩ := (b22_pure_ah_base_master_bundle hRH hδ0 hδ_half hlam).2.1.1
  -- Set target ratio `ε_req` small enough that at `k = ⌊(ω_m / (8 e² ψ))^{1/σ}⌋₊`:
  -- both the `∂̄` term and the `(1 + e^{4π})`-amplified shifted-edge term are `≤ 1/4`.
  set M_amp : ℝ := 1 + Real.exp (4 * Real.pi)
  have hMamp_ge1 : 1 ≤ M_amp := by dsimp only [M_amp]; linarith [Real.exp_pos (4 * Real.pi)]
  have hMamp_pos : 0 < M_amp := lt_of_lt_of_le zero_lt_one hMamp_ge1
  set A_c : ℝ := 12 * Real.pi * Real.exp (4 * Real.pi) * Real.sqrt C_sub * (2 : ℝ) ^ σ
  have hAc_pos : 0 < A_c := by positivity
  set K_fac : ℝ := max 10 (4 * Real.log (A_c + C_sub + 100) + 4 * Real.log M_amp + 4 * |Real.log β| + 4 * σ + 40)
  have hKf_ge10 : 10 ≤ K_fac := le_max_left _ _
  set ε_req : ℝ := β / (2 * (8 * (Real.exp 1) ^ 2) * (2 * K_fac) ^ σ)
  have hε_pos : 0 < ε_req := by positivity
  have hev_ψ : ∀ᶠ T in atTop, ψ T * (L_3 T) ^ σ / L_2 T ≤ ε_req := by
    have h := (Metric.tendsto_atTop.mp hψ_o) ε_req hε_pos
    rcases h with ⟨T_ψ, hT_ψ⟩
    filter_upwards [eventually_ge_atTop T_ψ] with T hT
    have h1 := hT_ψ T hT
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans h1.le
  rw [Filter.eventually_atTop] at hev_ψ
  obtain ⟨T_ψ, hTψ⟩ := hev_ψ
  -- Choose `X₀` large enough so `√X ≥ max T_ψ (exp 10) ...`, `ω_m ≥ 2`, `K_fac + L_3 ≤ ω_m / 2`, and `2π δ_b / L_T < c_L'`
  set L2_cut : ℝ := max (max 100 ((4 * (K_fac + 4) / β + 100) ^ 2))
    (max (4 / β) ((2 * Real.pi * δ_b * (2 * Real.exp 1) * β + 100) ^ 2))
  set T_floor : ℝ := max (max T_ψ (Real.exp 10)) (Real.exp (Real.exp L2_cut))
  set X₀ : ℝ := max X_tt (max 16 (T_floor ^ 2))
  have hX0_ge16 : 16 ≤ X₀ := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨β, c', C', C_sub, X₀, hβ, hc', hC', hCsub, hX0_ge16, fun {X} hX => ?_⟩
  obtain ⟨E_exc, hEm, hEs, hEd, hEp⟩ := htt ((le_max_left _ _).trans hX)
  refine ⟨E_exc, hEm, hEs, hEd, fun {T₀} hT₀ => ?_⟩
  set ω_m : ℝ := β * Real.log (Real.log X)
  have hT_fl : T_floor ≤ T₀ := by
    have hsq : T_floor ^ 2 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
    have hTfl_nn : 0 ≤ T_floor := le_trans (Real.exp_pos 10).le ((le_max_right _ _).trans (le_max_left _ _))
    have hrt : T_floor ≤ Real.sqrt X := by
      rw [← Real.sqrt_sq hTfl_nn]; exact Real.sqrt_le_sqrt hsq
    exact hrt.trans hT₀.1.1
  have hT_e10 : Real.exp 10 ≤ T₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hT_fl
  have hT_ψ_le : T_ψ ≤ T₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hT_fl
  have hT_ee : Real.exp (Real.exp L2_cut) ≤ T₀ := (le_max_right _ _).trans hT_fl
  have hT_ge16 : 16 ≤ T₀ := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h10 : (16 : ℝ) ≤ Real.exp 10 := by
      calc (16 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    exact h10.trans hT_e10
  have hX_ge_T : T₀ ≤ X := hT₀.1.2
  have hlogT_ge : Real.exp L2_cut ≤ Real.log T₀ := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_ee
  have hL2_ge : L2_cut ≤ L_2 T₀ := by
    unfold L_2; simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogT_ge
  have hL2_100 : 100 ≤ L_2 T₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL2_ge
  have hL3_ge2 : 2 ≤ L_3 T₀ := by
    unfold L_3
    have he2 : Real.exp 2 ≤ 100 := by
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith [Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (he2.trans hL2_100)
  -- Compare `log (log X)` and `L_2 T₀`: since `√X ≤ T₀ ≤ X`, `L_2 T₀ ≤ log(log X) ≤ L_2 T₀ + log 2 ≤ 2 L_2 T₀`!
  have hlogX_ge : Real.log T₀ ≤ Real.log X := Real.log_le_log (by linarith) hX_ge_T
  have hlogX_le : Real.log X ≤ 2 * Real.log T₀ := by
    have h1 : Real.log (Real.sqrt X) ≤ Real.log T₀ := Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hT₀.1.1
    rw [Real.log_sqrt (by linarith)] at h1; linarith
  have hL2X_ge : L_2 T₀ ≤ Real.log (Real.log X) := by
    unfold L_2; exact Real.log_le_log (by linarith [Real.exp_pos L2_cut]) hlogX_ge
  have hL2X_le : Real.log (Real.log X) ≤ 2 * L_2 T₀ := by
    unfold L_2
    have h1 := Real.log_le_log (by linarith [Real.exp_pos L2_cut]) hlogX_le
    rw [Real.log_mul (by norm_num) (by linarith [Real.exp_pos L2_cut])] at h1
    linarith [Real.log_two_lt_d9, hL2_100]
  have hω_ge2 : 2 ≤ ω_m := by
    have h4β : 4 / β ≤ L_2 T₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL2_ge
    dsimp only [ω_m]
    have h1 : β * (4 / β) ≤ β * Real.log (Real.log X) :=
      mul_le_mul_of_nonneg_left (h4β.trans hL2X_ge) hβ.le
    rw [mul_div_cancel₀ _ hβ.ne'] at h1; linarith
  have hω_mem : ω_m ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) := ⟨hω_ge2, le_rfl⟩
  obtain ⟨hE_lo, hE_hi, _⟩ := hEp hT₀ hω_mem
  refine ⟨hE_lo, hE_hi, fun hZ hα0 hα_half => hsub hT_e10 hZ hα0 hα_half, ?_⟩
  -- Choose `k = ⌊(ω_m / (8 e² ψ(T₀)))^{1/σ}⌋₊`
  have hψ0 : 0 < ψ T₀ := hψ_pos T₀ hT_ge16
  have hω_pos : 0 < ω_m := by linarith
  have hψ_bd := hTψ T₀ hT_ψ_le
  set u_k : ℝ := (ω_m / (8 * (Real.exp 1) ^ 2 * ψ T₀)) ^ (1 / σ)
  have hu_ge : 2 * K_fac * L_3 T₀ ≤ u_k := by
    have h1 : (2 * K_fac * L_3 T₀) ^ σ ≤ ω_m / (8 * (Real.exp 1) ^ 2 * ψ T₀) := by
      rw [Real.mul_rpow (by positivity) (by linarith)]
      have h2 : ψ T₀ * (L_3 T₀) ^ σ ≤ ε_req * L_2 T₀ := (div_le_iff₀ (by linarith : 0 < L_2 T₀)).mp hψ_bd
      have h3 : (2 * K_fac) ^ σ * (8 * (Real.exp 1) ^ 2) * ε_req = β / 2 := by
        dsimp only [ε_req]; field_simp [hβ.ne', (by positivity : (2 * K_fac) ^ σ ≠ 0), (Real.exp_pos 1).ne']
      rw [le_div_iff₀ (by positivity)]
      have h4 : (2 * K_fac) ^ σ * (L_3 T₀) ^ σ * (8 * (Real.exp 1) ^ 2 * ψ T₀) =
          (2 * K_fac) ^ σ * (8 * (Real.exp 1) ^ 2) * (ψ T₀ * (L_3 T₀) ^ σ) := by ring
      rw [h4]
      calc (2 * K_fac) ^ σ * (8 * (Real.exp 1) ^ 2) * (ψ T₀ * (L_3 T₀) ^ σ)
          ≤ (2 * K_fac) ^ σ * (8 * (Real.exp 1) ^ 2) * (ε_req * L_2 T₀) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (β / 2) * L_2 T₀ := by rw [← mul_assoc, h3]
        _ ≤ ω_m := by dsimp only [ω_m]; nlinarith [hβ, hL2X_ge]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / σ)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith : σ ≠ 0), Real.rpow_one] at h2
    exact h2
  set k : ℕ := ⌊u_k⌋₊
  have hk_r_ge : K_fac * L_3 T₀ ≤ (k : ℝ) := by
    have hlt : u_k < (k : ℝ) + 1 := Nat.lt_floor_add_one u_k
    have hK2 : 1 ≤ K_fac * L_3 T₀ := by nlinarith [hKf_ge10, hL3_ge2]
    linarith
  have hk_ge20 : (20 : ℝ) ≤ (k : ℝ) := by nlinarith [hKf_ge10, hL3_ge2]
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hk_r_le : (k : ℝ) ≤ u_k := Nat.floor_le (by positivity)
  have hk_pow_le : (k : ℝ) ^ σ * ψ T₀ ≤ ω_m / (8 * (Real.exp 1) ^ 2) := by
    have h1 : (k : ℝ) ^ σ ≤ ω_m / (8 * (Real.exp 1) ^ 2 * ψ T₀) := by
      calc (k : ℝ) ^ σ ≤ u_k ^ σ := Real.rpow_le_rpow (Nat.cast_nonneg _) hk_r_le (by linarith)
        _ = ω_m / (8 * (Real.exp 1) ^ 2 * ψ T₀) := by
            dsimp only [u_k]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- Compute capped strip width `c_L' = min (1/2) (2 e k^{σ - 1} ψ)⁻¹`
  set c_Lp0 : ℝ := gevreyStripWidth σ (ψ T₀) k
  have hcLp0_pos : 0 < c_Lp0 := by unfold c_Lp0 gevreyStripWidth; positivity
  set c_Lp : ℝ := min (1 / 2) c_Lp0
  have hcLp_pos : 0 < c_Lp := lt_min (by norm_num) hcLp0_pos
  have hcLp_half : c_Lp ≤ 1 / 2 := min_le_left _ _
  have hcLp_le_raw : c_Lp ≤ c_Lp0 := min_le_right _ _
  -- Verify `4 e k ≤ ω_m * c_Lp0`
  have hωc0_ge : 4 * Real.exp 1 * (k : ℝ) ≤ ω_m * c_Lp0 := by
    unfold c_Lp0 gevreyStripWidth
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hkσ : (k : ℝ) * (k : ℝ) ^ (σ - 1) = (k : ℝ) ^ σ := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      calc (k : ℝ) * (k : ℝ) ^ (σ - 1)
          = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (σ - 1) := by rw [Real.rpow_one]
        _ = (k : ℝ) ^ (1 + (σ - 1)) := (Real.rpow_add hkpos 1 (σ - 1)).symm
        _ = (k : ℝ) ^ σ := by ring_nf
    have hrew : 4 * Real.exp 1 * (k : ℝ) * (2 * Real.exp 1 * (k : ℝ) ^ (σ - 1) * ψ T₀) =
        8 * (Real.exp 1) ^ 2 * ((k : ℝ) ^ σ * ψ T₀) := by
      calc 4 * Real.exp 1 * (k : ℝ) * (2 * Real.exp 1 * (k : ℝ) ^ (σ - 1) * ψ T₀)
          = 8 * (Real.exp 1) ^ 2 * (((k : ℝ) * (k : ℝ) ^ (σ - 1)) * ψ T₀) := by ring
        _ = 8 * (Real.exp 1) ^ 2 * ((k : ℝ) ^ σ * ψ T₀) := by rw [hkσ]
    rw [hrew]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (Real.exp 1) ^ 2)).mp hk_pow_le
    linarith
  -- Also `c_L'⁻¹ ≤ ω_m` (both `2 ≤ ω_m` and `c_Lp0⁻¹ ≤ ω_m`)
  have hcLp0_inv_le : c_Lp0⁻¹ ≤ ω_m := by
    have h1 : 1 ≤ 4 * Real.exp 1 * (k : ℝ) := by nlinarith [Real.exp_one_gt_d9, hk_ge20]
    have h2 : 1 ≤ ω_m * c_Lp0 := h1.trans hωc0_ge
    rw [inv_eq_one_div, div_le_iff₀ hcLp0_pos]
    exact h2
  have hcLp_inv_le : c_Lp⁻¹ ≤ ω_m := by
    dsimp only [c_Lp]
    rcases le_total (1 / 2 : ℝ) c_Lp0 with hle | hle
    · rw [min_eq_left hle]; norm_num; exact hω_ge2
    · rw [min_eq_right hle]; exact hcLp0_inv_le
  -- 1. Tiny-box containment `2π δ_b / L_T T₀ < c_L'`
  have hbox_cont : 2 * Real.pi * δ_b / L_T T₀ < c_Lp := by
    have hLT_pos : 0 < L_T T₀ := L_T_pos (by linarith [Real.pi_lt_four])
    have hLT_ge : (L_2 T₀) ^ 2 / 4 ≤ L_T T₀ := by
      have hT100 : (100 : ℝ) ≤ T₀ := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 : (100 : ℝ) ≤ Real.exp 10 := by
          calc (100 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 10
            _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        exact h10.trans hT_e10
      have hlogT : Real.exp (L_2 T₀) = Real.log T₀ := Real.exp_log (by linarith [Real.exp_pos L2_cut])
      have hpow2 := Real.pow_div_factorial_le_exp (L_2 T₀) (by linarith) 2
      have hfac2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hfac2, hlogT] at hpow2
      linarith [half_log_le_L_T hT100]
    have hω_le_2β : ω_m ≤ 2 * β * L_2 T₀ := by
      dsimp only [ω_m]
      calc β * Real.log (Real.log X) ≤ β * (2 * L_2 T₀) := mul_le_mul_of_nonneg_left hL2X_le hβ.le
        _ = 2 * β * L_2 T₀ := by ring
    have hprod_lt : 2 * Real.pi * δ_b * ω_m < L_T T₀ := by
      have hL2_big : (2 * Real.pi * δ_b * (2 * Real.exp 1) * β + 100) ^ 2 ≤ L_2 T₀ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hL2_ge
      have h1 : 8 * (2 * Real.pi * δ_b * β) < L_2 T₀ := by
        have hX_pos : 0 < 2 * Real.pi * δ_b * (2 * Real.exp 1) * β := by positivity
        have hbase : 100 ≤ 2 * Real.pi * δ_b * (2 * Real.exp 1) * β + 100 := by linarith
        have hsq : 100 * (2 * Real.pi * δ_b * (2 * Real.exp 1) * β + 100) ≤
            (2 * Real.pi * δ_b * (2 * Real.exp 1) * β + 100) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hbase (by linarith)
        have he4 : (4 : ℝ) ≤ 2 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp : 0 < 2 * Real.pi * δ_b * β := by positivity
        have hmul2 : 400 * (2 * Real.pi * δ_b * β) ≤ 100 * (2 * Real.pi * δ_b * (2 * Real.exp 1) * β) := by
          calc 400 * (2 * Real.pi * δ_b * β) = 100 * (2 * Real.pi * δ_b * β) * 4 := by ring
            _ ≤ 100 * (2 * Real.pi * δ_b * β) * (2 * Real.exp 1) := mul_le_mul_of_nonneg_left he4 (by positivity)
            _ = 100 * (2 * Real.pi * δ_b * (2 * Real.exp 1) * β) := by ring
        have h2 : 8 * (2 * Real.pi * δ_b * β) < 100 * (2 * Real.pi * δ_b * (2 * Real.exp 1) * β + 100) := by
          linarith
        exact lt_of_lt_of_le h2 (hsq.trans hL2_big)
      calc 2 * Real.pi * δ_b * ω_m
          ≤ 2 * Real.pi * δ_b * (2 * β * L_2 T₀) := mul_le_mul_of_nonneg_left hω_le_2β (by positivity)
        _ = (8 * (2 * Real.pi * δ_b * β)) * (L_2 T₀ / 4) := by ring
        _ < L_2 T₀ * (L_2 T₀ / 4) := mul_lt_mul_of_pos_right h1 (by linarith [hL2_100])
        _ = (L_2 T₀) ^ 2 / 4 := by ring
        _ ≤ L_T T₀ := hLT_ge
    calc 2 * Real.pi * δ_b / L_T T₀ < ω_m⁻¹ := by
          rw [inv_eq_one_div, div_lt_div_iff₀ hLT_pos hω_pos]
          linarith
      _ ≤ c_Lp := by rw [← inv_inv c_Lp]; exact inv_anti₀ (inv_pos.mpr hcLp_pos) hcLp_inv_le
  -- 2. Bound the two terms inside `(...)^2` each by `1/4`, so `(1/4 + 1/4)^2 = 1/4 < 1/3 ≤ E_shell`!
  have hterm1 : 4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
      ((Nat.factorial k : ℝ) ^ (σ - 1)) * (ψ T₀) ^ (k + 1) * Real.sqrt C_sub *
      (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2)) ≤ 1 / 4 := by
    have hfac_comb : ((Nat.factorial k : ℝ) ^ (σ - 1)) * (Nat.factorial k : ℝ) =
        (Nat.factorial k : ℝ) ^ σ := by
      have hfp : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      conv_rhs => rw [show σ = (σ - 1) + 1 by ring]
      rw [Real.rpow_add hfp, Real.rpow_one]
    have hfac_le : (Nat.factorial k : ℝ) ^ σ ≤ ((k : ℝ) ^ σ) ^ k := by
      have h1 : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      calc (Nat.factorial k : ℝ) ^ σ ≤ ((k : ℝ) ^ k) ^ σ := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by linarith)
        _ = ((k : ℝ) ^ σ) ^ k := by
            rw [← Real.rpow_natCast (k : ℝ), ← Real.rpow_mul (by linarith),
              ← Real.rpow_natCast ((k : ℝ) ^ σ), ← Real.rpow_mul (by linarith), mul_comm]
    have hkp1 : ((k + 1 : ℝ) ^ σ) ≤ (2 : ℝ) ^ σ * (k : ℝ) ^ σ := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have hω_rpow : ω_m ^ ((k : ℝ) + 1 / 2) = ω_m ^ k * Real.sqrt ω_m := by
      rw [Real.rpow_add hω_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hω_ge1 : 1 ≤ Real.sqrt ω_m := by rw [Real.le_sqrt zero_le_one hω_pos.le]; linarith
    have hψ_le_ω : (k : ℝ) ^ σ * ψ T₀ / ω_m ≤ 1 / 8 := by
      have he2 : (1 : ℝ) ≤ (Real.exp 1) ^ 2 := by
        have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact one_le_pow₀ h1
      have hdiv : ω_m / (8 * (Real.exp 1) ^ 2) ≤ ω_m / 8 :=
        div_le_div_of_nonneg_left hω_pos.le (by norm_num) (by linarith)
      rw [div_le_iff₀ hω_pos]
      exact hk_pow_le.trans (hdiv.trans_eq (by ring))
    have hmain_rat : ((k : ℝ) ^ σ) ^ (k + 1) * (ψ T₀) ^ (k + 1) / ω_m ^ ((k : ℝ) + 1 / 2) ≤
        ω_m * (1 / 8 : ℝ) ^ (k + 1) := by
      rw [hω_rpow, ← mul_pow]
      have hpow_le : ((k : ℝ) ^ σ * ψ T₀) ^ (k + 1) ≤ (ω_m / 8) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) (by rw [le_div_iff₀ (by norm_num)]; linarith [(div_le_iff₀ hω_pos).mp hψ_le_ω]) _
      calc ((k : ℝ) ^ σ * ψ T₀) ^ (k + 1) / (ω_m ^ k * Real.sqrt ω_m)
          ≤ (ω_m / 8) ^ (k + 1) / (ω_m ^ k * 1) := by
            gcongr
        _ = ω_m * (1 / 8 : ℝ) ^ (k + 1) := by
            have hωk : ω_m ^ k ≠ 0 := pow_ne_zero k hω_pos.ne'
            rw [mul_one, div_pow, div_pow, one_pow, pow_succ]
            field_simp [hωk]
    have hstep : 4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
        ((Nat.factorial k : ℝ) ^ (σ - 1)) * (ψ T₀) ^ (k + 1) * Real.sqrt C_sub *
        (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2)) ≤
        A_c * ω_m * (1 / 8 : ℝ) ^ (k + 1) := by
      have hrew : 4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
          ((Nat.factorial k : ℝ) ^ (σ - 1)) * (ψ T₀) ^ (k + 1) * Real.sqrt C_sub *
          (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2)) =
          12 * Real.pi * Real.exp (4 * Real.pi) * Real.sqrt C_sub * ((k + 1 : ℝ) ^ σ) *
            ((((Nat.factorial k : ℝ) ^ (σ - 1)) * (Nat.factorial k : ℝ)) * (ψ T₀) ^ (k + 1) / ω_m ^ ((k : ℝ) + 1 / 2)) := by ring
      rw [hrew, hfac_comb]
      calc 12 * Real.pi * Real.exp (4 * Real.pi) * Real.sqrt C_sub * ((k + 1 : ℝ) ^ σ) *
            ((Nat.factorial k : ℝ) ^ σ * (ψ T₀) ^ (k + 1) / ω_m ^ ((k : ℝ) + 1 / 2))
          ≤ 12 * Real.pi * Real.exp (4 * Real.pi) * Real.sqrt C_sub * ((2 : ℝ) ^ σ * (k : ℝ) ^ σ) *
            (((k : ℝ) ^ σ) ^ k * (ψ T₀) ^ (k + 1) / ω_m ^ ((k : ℝ) + 1 / 2)) := by gcongr
        _ = A_c * (((k : ℝ) ^ σ) ^ (k + 1) * (ψ T₀) ^ (k + 1) / ω_m ^ ((k : ℝ) + 1 / 2)) := by
            dsimp only [A_c]; rw [pow_succ]; ring
        _ ≤ A_c * (ω_m * (1 / 8 : ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_left hmain_rat hAc_pos.le
        _ = A_c * ω_m * (1 / 8 : ℝ) ^ (k + 1) := by ring
    refine hstep.trans ?_
    -- Show `A_c * ω_m * (1/8)^{k+1} ≤ 1/4`, i.e., `4 * A_c * ω_m ≤ 8^{k+1}`
    have h8k : 4 * A_c * ω_m ≤ (8 : ℝ) ^ (k + 1) := by
      have hω_le : ω_m ≤ 2 * β * L_2 T₀ := by
        dsimp only [ω_m]
        calc β * Real.log (Real.log X) ≤ β * (2 * L_2 T₀) := mul_le_mul_of_nonneg_left hL2X_le hβ.le
          _ = 2 * β * L_2 T₀ := by ring
      have hlog_ub : Real.log (4 * A_c * ω_m) ≤ (k : ℝ) := by
        have h1 : 4 * A_c * ω_m ≤ (A_c + C_sub + 100) * (8 * β * L_2 T₀) := by
          calc 4 * A_c * ω_m ≤ 4 * (A_c + C_sub + 100) * (2 * β * L_2 T₀) := by
                have hA : A_c ≤ A_c + C_sub + 100 := by linarith
                exact mul_le_mul (by linarith) hω_le hω_pos.le (by positivity)
            _ = (A_c + C_sub + 100) * (8 * β * L_2 T₀) := by ring
        have h2 := Real.log_le_log (by positivity) h1
        conv_rhs at h2 =>
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by linarith : L_2 T₀ ≠ 0),
            Real.log_mul (by norm_num) hβ.ne']
        have hlog8 : Real.log 8 ≤ 3 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
        have hKf : 4 * Real.log (A_c + C_sub + 100) + 4 * Real.log M_amp + 4 * |Real.log β| + 4 * σ + 40 ≤ K_fac := le_max_right _ _
        have hlogA_nn : 0 ≤ Real.log (A_c + C_sub + 100) := Real.log_nonneg (by linarith)
        have hlogM_nn : 0 ≤ Real.log M_amp := Real.log_nonneg hMamp_ge1
        have hlogβ_le : Real.log β ≤ |Real.log β| := le_abs_self _
        have hL3_eq : Real.log (L_2 T₀) = L_3 T₀ := rfl
        rw [hL3_eq] at h2
        have hKf_le_k : K_fac + L_3 T₀ ≤ (k : ℝ) := by
          have h1 : K_fac * 2 ≤ K_fac * L_3 T₀ := mul_le_mul_of_nonneg_left hL3_ge2 (by linarith)
          have h2' : 10 * L_3 T₀ ≤ K_fac * L_3 T₀ := mul_le_mul_of_nonneg_right hKf_ge10 (by linarith)
          linarith
        linarith
      have hle_exp : 4 * A_c * ω_m ≤ Real.exp (k : ℝ) := by
        calc 4 * A_c * ω_m = Real.exp (Real.log (4 * A_c * ω_m)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (k : ℝ) := Real.exp_le_exp.mpr hlog_ub
      have hexp_le8 : Real.exp (k : ℝ) ≤ (8 : ℝ) ^ (k + 1) := by
        have he1 : Real.exp 1 ≤ 8 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ (8 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le he1 k
          _ ≤ (8 : ℝ) ^ (k + 1) := by
              rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by norm_num) k) (by norm_num)
      exact hle_exp.trans hexp_le8
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hterm2 : M_amp * Real.sqrt (C_sub / c_Lp) * Real.exp (-(ω_m * c_Lp)) ≤ 1 / 4 := by
    have hω_le : ω_m ≤ 2 * β * L_2 T₀ := by
      dsimp only [ω_m]
      calc β * Real.log (Real.log X) ≤ β * (2 * L_2 T₀) := mul_le_mul_of_nonneg_left hL2X_le hβ.le
        _ = 2 * β * L_2 T₀ := by ring
    have hsq_le : Real.sqrt (C_sub / c_Lp) ≤ C_sub * ω_m + 1 := by
      have h1 : C_sub / c_Lp ≤ C_sub * ω_m := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hcLp_inv_le hCsub.le
      calc Real.sqrt (C_sub / c_Lp) ≤ Real.sqrt (C_sub * ω_m) := Real.sqrt_le_sqrt h1
        _ ≤ C_sub * ω_m + 1 := by
            have hnn : 0 ≤ C_sub * ω_m := by positivity
            have hsq := Real.sq_sqrt hnn
            have hs_nn := Real.sqrt_nonneg (C_sub * ω_m)
            have hdif : 0 ≤ (Real.sqrt (C_sub * ω_m) - 1) ^ 2 := sq_nonneg _
            have hsq_id : (Real.sqrt (C_sub * ω_m) - 1) ^ 2 = C_sub * ω_m - 2 * Real.sqrt (C_sub * ω_m) + 1 := by
              ring_nf; rw [Real.sq_sqrt hnn]; ring
            linarith [hsq_id, hdif, hs_nn]
    have h4_le : 4 * M_amp * (C_sub * ω_m + 1) ≤ Real.exp (ω_m * c_Lp) := by
      have h1 : 4 * M_amp * (C_sub * ω_m + 1) ≤ (A_c + C_sub + 100) * M_amp * (8 * β * L_2 T₀) := by
        have hβL2 : 2 ≤ β * L_2 T₀ := by
          have h4β : 4 / β ≤ L_2 T₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hL2_ge
          have := mul_le_mul_of_nonneg_left h4β hβ.le
          rw [mul_div_cancel₀ _ hβ.ne'] at this; linarith
        have h1a : 4 * C_sub * ω_m ≤ C_sub * (8 * β * L_2 T₀) := by
          calc 4 * C_sub * ω_m ≤ 4 * C_sub * (2 * β * L_2 T₀) := mul_le_mul_of_nonneg_left hω_le (by positivity)
            _ = C_sub * (8 * β * L_2 T₀) := by ring
        have h1b : (4 : ℝ) ≤ 100 * (8 * β * L_2 T₀) := by linarith
        have h1c : 0 ≤ A_c * (8 * β * L_2 T₀) := by positivity
        have hcore : 4 * (C_sub * ω_m + 1) ≤ (A_c + C_sub + 100) * (8 * β * L_2 T₀) := by linarith
        calc 4 * M_amp * (C_sub * ω_m + 1) = M_amp * (4 * (C_sub * ω_m + 1)) := by ring
          _ ≤ M_amp * ((A_c + C_sub + 100) * (8 * β * L_2 T₀)) := mul_le_mul_of_nonneg_left hcore hMamp_pos.le
          _ = (A_c + C_sub + 100) * M_amp * (8 * β * L_2 T₀) := by ring
      have hlog_ub : Real.log (4 * M_amp * (C_sub * ω_m + 1)) ≤ K_fac + L_3 T₀ := by
        have h2 := Real.log_le_log (by positivity) h1
        conv_rhs at h2 =>
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) hMamp_pos.ne',
            Real.log_mul (by positivity) (by linarith : L_2 T₀ ≠ 0),
            Real.log_mul (by norm_num) hβ.ne']
        have hlog8 : Real.log 8 ≤ 3 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
        have hKf : 4 * Real.log (A_c + C_sub + 100) + 4 * Real.log M_amp + 4 * |Real.log β| + 4 * σ + 40 ≤ K_fac := le_max_right _ _
        have hlogA_nn : 0 ≤ Real.log (A_c + C_sub + 100) := Real.log_nonneg (by linarith)
        have hlogM_nn : 0 ≤ Real.log M_amp := Real.log_nonneg hMamp_ge1
        have hlogβ_le : Real.log β ≤ |Real.log β| := le_abs_self _
        have hL3_eq : Real.log (L_2 T₀) = L_3 T₀ := rfl
        rw [hL3_eq] at h2
        linarith
      have hKfL3_le_ωc : K_fac + L_3 T₀ ≤ ω_m * c_Lp := by
        dsimp only [c_Lp]
        rcases le_total (1 / 2 : ℝ) c_Lp0 with hle | hle
        · rw [min_eq_left hle]
          have hL2_sq : (4 * (K_fac + 4) / β + 100) ^ 2 ≤ L_2 T₀ :=
            ((le_max_right _ _).trans (le_max_left _ _)).trans hL2_ge
          have hrt_ge : 4 * (K_fac + 4) / β + 100 ≤ Real.sqrt (L_2 T₀) := by
            have hnn : 0 ≤ 4 * (K_fac + 4) / β + 100 := by positivity
            rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hL2_sq
          have hL3_le_2rt : L_3 T₀ ≤ 2 * Real.sqrt (L_2 T₀) := by
            have hpos : 0 < Real.sqrt (L_2 T₀) := Real.sqrt_pos.mpr (by linarith [hL2_100])
            have hlog_rt : Real.log (Real.sqrt (L_2 T₀)) ≤ Real.sqrt (L_2 T₀) := by
              linarith [Real.log_le_sub_one_of_pos hpos]
            have hL3_eq : L_3 T₀ = 2 * Real.log (Real.sqrt (L_2 T₀)) := by
              unfold L_3; rw [Real.log_sqrt (by linarith [hL2_100])]; ring
            linarith
          have hω_ge_βL2 : β * L_2 T₀ ≤ ω_m := by
            dsimp only [ω_m]; exact mul_le_mul_of_nonneg_left hL2X_ge hβ.le
          have hrt_ge1 : 1 ≤ Real.sqrt (L_2 T₀) := by
            have h1 : (1 : ℝ) ≤ L_2 T₀ := by linarith [hL2_100]
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
          have hstep : 2 * (K_fac + 4) * Real.sqrt (L_2 T₀) ≤ (β / 2) * L_2 T₀ := by
            have hbase : 4 * (K_fac + 4) / β ≤ Real.sqrt (L_2 T₀) := by linarith
            have hmul := mul_le_mul_of_nonneg_right hbase (Real.sqrt_nonneg (L_2 T₀))
            rw [Real.mul_self_sqrt (by linarith [hL2_100])] at hmul
            have hβmul := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ β / 2)
            have hrew : (β / 2) * (4 * (K_fac + 4) / β * Real.sqrt (L_2 T₀)) =
                2 * (K_fac + 4) * Real.sqrt (L_2 T₀) := by field_simp [hβ.ne']; ring
            rw [hrew] at hβmul; exact hβmul
          have hK_le : K_fac + 2 * Real.sqrt (L_2 T₀) ≤ 2 * (K_fac + 4) * Real.sqrt (L_2 T₀) := by
            have h1 : K_fac * 1 ≤ K_fac * Real.sqrt (L_2 T₀) := mul_le_mul_of_nonneg_left hrt_ge1 (by linarith)
            linarith
          have hhalf : (β / 2) * L_2 T₀ ≤ ω_m * (1 / 2) := by linarith
          linarith
        · rw [min_eq_right hle]
          have hKf_le_k : K_fac + L_3 T₀ ≤ (k : ℝ) := by
            have h1' : K_fac * 2 ≤ K_fac * L_3 T₀ := mul_le_mul_of_nonneg_left hL3_ge2 (by linarith)
            have h2' : 10 * L_3 T₀ ≤ K_fac * L_3 T₀ := mul_le_mul_of_nonneg_right hKf_ge10 (by linarith)
            linarith
          have h4e : (1 : ℝ) ≤ 4 * Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          exact hKf_le_k.trans ((le_mul_of_one_le_left (Nat.cast_nonneg k) h4e).trans hωc0_ge)
      have hpos4 : 0 < 4 * M_amp * (C_sub * ω_m + 1) :=
        mul_pos (mul_pos (by norm_num) hMamp_pos) (add_pos_of_nonneg_of_pos (mul_nonneg hCsub.le hω_pos.le) one_pos)
      calc 4 * M_amp * (C_sub * ω_m + 1) = Real.exp (Real.log (4 * M_amp * (C_sub * ω_m + 1))) := (Real.exp_log hpos4).symm
        _ ≤ Real.exp (ω_m * c_Lp) := Real.exp_le_exp.mpr (hlog_ub.trans hKfL3_le_ωc)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hMsq : M_amp * Real.sqrt (C_sub / c_Lp) ≤ M_amp * (C_sub * ω_m + 1) :=
      mul_le_mul_of_nonneg_left hsq_le hMamp_pos.le
    linarith only [hMsq, h4_le]
  refine ⟨k, hk1, hcLp_pos, hcLp_half, hcLp_le_raw, hbox_cont, ?_⟩
  have hsum_le : (4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
      ((Nat.factorial k : ℝ) ^ (σ - 1)) * (ψ T₀) ^ (k + 1) * Real.sqrt C_sub *
      (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2)) +
      (1 + Real.exp (4 * Real.pi)) * Real.sqrt (C_sub / c_Lp) * Real.exp (-(ω_m * c_Lp))) ≤ 1 / 2 :=
    (add_le_add hterm1 hterm2).trans (by norm_num)
  have hsum_nn : 0 ≤ 4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
      ((Nat.factorial k : ℝ) ^ (σ - 1)) * (ψ T₀) ^ (k + 1) * Real.sqrt C_sub *
      (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2)) +
      (1 + Real.exp (4 * Real.pi)) * Real.sqrt (C_sub / c_Lp) * Real.exp (-(ω_m * c_Lp)) := by positivity
  have hsq : (4 * Real.pi * Real.exp (4 * Real.pi) * ((k + 1 : ℝ) ^ σ) *
      ((Nat.factorial k : ℝ) ^ (σ - 1)) * (ψ T₀) ^ (k + 1) * Real.sqrt C_sub *
      (3 * (Nat.factorial k : ℝ) / ω_m ^ ((k : ℝ) + 1 / 2)) +
      (1 + Real.exp (4 * Real.pi)) * Real.sqrt (C_sub / c_Lp) * Real.exp (-(ω_m * c_Lp))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hsum_nn hsum_le 2
  exact lt_of_le_of_lt hsq (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) ^ 2 < 1 / 3) hE_lo)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: exact boundary match `gevreyPhaseExt 2 (fun _ => 0) 0 0 = 1`, half-integer
Gamma bound at `k = 1, ω = 2, c_L' = 1`, and Zero-Hard-Gap Gevrey-`G^2` drift lift at
`ψ(T) = 1`. -/
example (hRH : RiemannHypothesis) :
    gevreyPhaseExt 2 (fun _ => 0) 0 0 = 1 ∧
    (∫ α in (0 : ℝ)..(1 : ℝ), α ^ ((1 : ℝ) - 1 / 2) * Real.exp (-(2 * α)) ≤
      3 * (Nat.factorial 1 : ℝ) / (2 : ℝ) ^ ((1 : ℝ) + 1 / 2)) ∧
    (∃ β c' C' C_sub X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 0 < C_sub ∧ 16 ≤ X₀) := by
  have hG := gevrey_zero_hardgap_tt25_drift_lift hRH (σ := 2) (δ := 1 / 4) (lam := 1 / 2) (δ_b := 1)
    (ψ := fun _ => 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun _ _ => one_pos) ?_
  · obtain ⟨β, c', C', C_sub, X₀, h1, h2, h3, h4, h5, _⟩ := hG
    refine ⟨?_, gevrey_half_gamma_integral_le (k := 1) le_rfl (by norm_num) one_pos,
      ⟨β, c', C', C_sub, X₀, h1, h2, h3, h4, h5⟩⟩
    have hbd := (gevrey_theta_dbar_exact 2 (fun _ => 0) 0 0 fun j _ => by
      have h0 : ∀ m : ℕ, iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
        intro m; induction m with
        | zero => rfl
        | succ n ih => rw [iteratedDeriv_succ, ih]; ext; simp
      rw [h0 j]; exact differentiableAt_const _).1
    simpa using hbd
  · -- Show `1 * (L_3 T)^2 / L_2 T → 0`
    have hL2_top : Tendsto L_2 atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hsub : Tendsto (fun u : ℝ => (Real.log u) ^ (2 : ℝ) / u) atTop (𝓝 0) := by
      have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
      have h2 := h1.tendsto_div_nhds_zero
      have hsq : Tendsto (fun u : ℝ => (Real.log u / u ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 (0 ^ 2)) :=
        h2.pow 2
      simp only [zero_pow two_ne_zero] at hsq
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      rw [div_pow, ← Real.rpow_natCast (Real.log u), ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (by linarith)]
      norm_num
    exact (hsub.comp hL2_top).congr fun T => by simp [L_3]

end ZeroHardGapAH.ShiftedHarper
