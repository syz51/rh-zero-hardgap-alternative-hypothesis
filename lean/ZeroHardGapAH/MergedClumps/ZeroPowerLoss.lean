/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import ZeroHardGapAH.MergedClumps.AdicBinsAndFixedM0
import ZeroHardGapAH.MergedClumps.UniformGrowingHarper
import ZeroHardGapAH.ParityLipschitz.Main
import ZeroHardGapAH.PureAHBase.Main
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (`785` Thm. 1B) — `companion`-Fused Zero Power Loss & Chowla-Free Strict Pure `AH` Closure

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. **`gammaStar`, `optimalM0Star` & `f153_minimax_LP3_LP4_LP5_LP10`:**
   Exact minimax LP optimality `min_{a ≥ 0} max(2 p a, 1 - a) = 2 p / (2 p + 1) = gammaStar p`,
   yielding `LP3 = 2/3` (`p = 1`), `LP4 = 3/4` (`p = 3/2`), `LP5 = 4/5` (`p = 2`), and
   separated `5/6` (`p = 5/2`), plus the exact algebraic match
   `8 - 18 p / (2 p + 1) = 9 / (2 p + 1) - 1 = (8 - 2 p) / (2 p + 1)`.
2. **`thm1B_f153_zero_power_loss_merged_clumps`:**
   Substitutes the genuinely growing `M₀^*(T) = L_2^{1/(2p+1)} L_3^{-9/(2p+1)}` directly into
   `f153_uniform_growing_C1_bound` (zero quantifier gap!) to balance
   `log K_Har^*(M₀; p) ≤ A_Har (2 C_roof M₀)^{2p} (log(2 C_roof M₀))^8` against Perron cost
   `4π L_2 / (M₀ log M₀)`, closing arbitrary merged `0`-`BLD` clumps with **ZERO power loss**:
   - Omni clustered (`p = 2`): `L_T^{-2} exp(-C L_2^{4/5} L_3^{4/5})`;
   - Separated (`p = 5/2`): `L_T^{-1} exp(-C L_2^{5/6} L_3)`;
   - Non-adaptive (`p = 1`): `L_T^{-1/4} exp(-C L_2^{2/3} L_3^2)`.
3. **`chowla_free_strict_pure_ah_merged_clump_closure`:**
   Composes `thm1B_f153_zero_power_loss_merged_clumps` with `B22ParityAndLipschitz.Main` (`814`)
   and `B22PureAHBase.Main` (`813`) for the **100% Chowla-free / `TT25`-free Strict Pure `AH`
   merged-clump closure**.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset Filter Topology
open MultiscaleBulk.Bulk
open MultiscaleBulk.OptHarper
open ZeroHardGapAH.ParityLipschitz
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.MergedClumps

noncomputable section

/-! ## 1. Minimax Exponent `gammaStar(p) = 2p / (2p + 1)` & Growing `M₀^*(p, T)` -/

/-- Optimal `companion` minimax exponent `γ^*(p) = 2p / (2p + 1)`. -/
def gammaStar (p : ℝ) : ℝ :=
  2 * p / (2 * p + 1)

/-- Optimal growing CZ threshold `M₀^*(p, T) = L_2(T)^{1 / (2p + 1)} * L_3(T)^{-9 / (2p + 1)}`. -/
def optimalM0Star (p T : ℝ) : ℝ :=
  (L_2 T) ^ (1 / (2 * p + 1)) * (L_3 T) ^ (-(9 / (2 * p + 1)))

/-- **Minimax LP Optimality (`LP3`–`LP5`, `5/6`, & Exact `L_3`-Exponent Identity):**
1. For every `p > 0` and `a ≥ 0`, `gammaStar p ≤ max (2 * p * a) (1 - a)` with equality at
   `a = 1 / (2 * p + 1)`;
2. Exact values: `gammaStar 1 = 2/3`, `gammaStar (3/2) = 3/4`, `gammaStar 2 = 4/5`,
   `gammaStar (5/2) = 5/6`;
3. Exact `L_3`-exponent balance: for every `p > 0`,
   `8 - 18 * p / (2 * p + 1) = (8 - 2 * p) / (2 * p + 1)` and
   `9 / (2 * p + 1) - 1 = (8 - 2 * p) / (2 * p + 1)`. -/
theorem f153_minimax_LP3_LP4_LP5_LP10 :
    (∀ {p a : ℝ}, 0 < p → 0 ≤ a →
      gammaStar p ≤ max (2 * p * a) (1 - a)) ∧
    (∀ {p : ℝ}, 0 < p →
      max (2 * p * (1 / (2 * p + 1))) (1 - 1 / (2 * p + 1)) = gammaStar p) ∧
    (gammaStar 1 = 2 / 3 ∧ gammaStar (3 / 2) = 3 / 4 ∧
      gammaStar 2 = 4 / 5 ∧ gammaStar (5 / 2) = 5 / 6) ∧
    (∀ {p : ℝ}, 0 < p →
      8 - 18 * p / (2 * p + 1) = (8 - 2 * p) / (2 * p + 1) ∧
      9 / (2 * p + 1) - 1 = (8 - 2 * p) / (2 * p + 1)) := by
  refine ⟨fun {p a} hp _ => ?_, fun {p} hp => ?_, ?_, fun {p} hp => ?_⟩
  · unfold gammaStar
    by_cases h : a ≤ 1 / (2 * p + 1)
    · refine le_trans ?_ (le_max_right _ _)
      have h1 : 1 - 1 / (2 * p + 1) = 2 * p / (2 * p + 1) := by field_simp [(by linarith : 2 * p + 1 ≠ 0)]; ring
      linarith
    · push Not at h
      refine le_trans ?_ (le_max_left _ _)
      have h1 : 2 * p * (1 / (2 * p + 1)) = 2 * p / (2 * p + 1) := by ring
      nlinarith
  · unfold gammaStar
    have h1 : 2 * p * (1 / (2 * p + 1)) = 2 * p / (2 * p + 1) := by ring
    have h2 : 1 - 1 / (2 * p + 1) = 2 * p / (2 * p + 1) := by field_simp [(by linarith : 2 * p + 1 ≠ 0)]; ring
    rw [h1, h2, max_self]
  · unfold gammaStar; norm_num
  · constructor <;> (field_simp [(by linarith : 2 * p + 1 ≠ 0)]; ring)

/-! ## 2. Exact Growing-`M₀^*(p, T)` Balance Engine -/

private lemma tendsto_L2_local : Tendsto L_2 atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_L3_local : Tendsto L_3 atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L2_local

private lemma eventually_L3_pow_le_L2_rpow {α β c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, (L_3 T) ^ β ≤ c * (L_2 T) ^ α := by
  set N : ℕ := max 1 (Nat.ceil β)
  have ht : Tendsto (fun x : ℝ => (Real.log x) ^ N / x ^ α) atTop (𝓝 0) := by
    have hpow1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 N one_ne_zero
    have hsim : (fun y : ℝ => (Real.log y) ^ N / y) = fun y : ℝ => (Real.log y) ^ N / (1 * y + 0) := by
      ext y; ring
    rw [← hsim] at hpow1
    have hsub := hpow1.comp (tendsto_rpow_atTop hα)
    have hconst : Tendsto (fun x : ℝ => (α ^ N)⁻¹ * ((Real.log (x ^ α)) ^ N / (x ^ α)))
        atTop (𝓝 ((α ^ N)⁻¹ * 0)) := tendsto_const_nhds.mul hsub
    rw [mul_zero] at hconst
    refine hconst.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_rpow hx, mul_pow]
    have hαN : α ^ N ≠ 0 := pow_ne_zero N hα.ne'
    field_simp [hαN]
  filter_upwards [tendsto_L2_local.eventually ((tendsto_order.mp ht).2 c hc),
    tendsto_L2_local.eventually (Filter.eventually_gt_atTop (Real.exp 1))] with T hlt hL2
  have hL2_pos : 0 < L_2 T := lt_trans (Real.exp_pos 1) hL2
  have hL3_ge1 : (1 : ℝ) ≤ L_3 T := by
    unfold L_3; rw [Real.le_log_iff_exp_le hL2_pos]; exact hL2.le
  have hβ_le : β ≤ (N : ℝ) := by
    dsimp only [N]
    exact (Nat.le_ceil β).trans (by exact_mod_cast le_max_right 1 (Nat.ceil β))
  have h1 : (L_3 T) ^ β ≤ (L_3 T) ^ N := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL3_ge1 hβ_le
  have h2 : (L_3 T) ^ N ≤ c * (L_2 T) ^ α := (div_le_iff₀ (Real.rpow_pos_of_pos hL2_pos α)).mp hlt.le
  exact h1.trans h2

/-- Balance lemma at a single `p ∈ [1/2, 5/2]`: both the `companion` Harper exponent and the Perron
cost at `M₀^* = optimalM0Star p T` are `O((L_2 T)^{gammaStar p} * (L_3 T)^{(8 - 2p)/(2p + 1)})`. -/
private lemma optimal_M0_star_balance {p A_Har B_per : ℝ} (hp1 : (1 / 2 : ℝ) ≤ p) (_hp2 : p ≤ 5 / 2)
    (hA : 0 < A_Har) (hB : 0 < B_per) :
    ∃ C_bal T_b : ℝ, 0 < C_bal ∧ 1000 ≤ T_b ∧
      ∀ T : ℝ, T_b ≤ T →
        let M₀ : ℝ := optimalM0Star p T
        2 ≤ 2 * C_roof * M₀ ∧
        2 * C_roof * M₀ ≤ L_2 T / 4 ∧
        Real.exp 1 ≤ M₀ ∧
        A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8 +
          B_per * L_2 T / (M₀ * Real.log M₀) ≤
          C_bal * (L_2 T) ^ (gammaStar p) * (L_3 T) ^ ((8 - 2 * p) / (2 * p + 1)) := by
  have h2p1_pos : 0 < 2 * p + 1 := by linarith
  have hCroof_pos : 0 < C_roof := by unfold C_roof; positivity
  set C_har : ℝ := A_Har * (2 * C_roof) ^ (2 * p)
  set C_per : ℝ := B_per * (4 * p + 2)
  set C_bal : ℝ := C_har + C_per
  have hCbal_pos : 0 < C_bal := by positivity
  -- Need: (1) `M₀ ≥ exp 1`, (2) `2 C_roof M₀ ≤ L_2 T / 4`, (3) `L_3 T / (4p + 2) ≤ log M₀`
  -- Since `log M₀ = (1/(2p+1)) L_3 - (9/(2p+1)) log L_3`, (3) holds when `18 log L_3 ≤ L_3`!
  have hev_M_lo : ∀ᶠ T in atTop, Real.exp 1 ≤ optimalM0Star p T := by
    have h := eventually_L3_pow_le_L2_rpow (α := 1 / (2 * p + 1)) (β := 9 / (2 * p + 1))
      (c := (Real.exp 1)⁻¹) (by positivity) (by positivity)
    filter_upwards [h, tendsto_L3_local.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with T hT hL3
    unfold optimalM0Star
    rw [Real.rpow_neg hL3.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL3 _)]
    have hmul := mul_le_mul_of_nonneg_left hT (Real.exp_pos 1).le
    rwa [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos 1).ne', one_mul] at hmul
  have hev_M_hi : ∀ᶠ T in atTop, 2 * C_roof * optimalM0Star p T ≤ L_2 T / 4 := by
    have hα : 0 < 1 - 1 / (2 * p + 1) := by
      have : 1 / (2 * p + 1) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    have h := eventually_L3_pow_le_L2_rpow (α := 1 - 1 / (2 * p + 1)) (β := 0)
      (c := 1 / (8 * C_roof)) hα (by positivity)
    filter_upwards [h, tendsto_L2_local.eventually (Filter.eventually_gt_atTop (1 : ℝ)),
      tendsto_L3_local.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with T hT hL2 hL3
    have hL2_pos : 0 < L_2 T := by linarith
    have hL3_neg : (L_3 T) ^ (-(9 / (2 * p + 1))) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL3 (by positivity))
    have h1' : (8 * C_roof) * (L_2 T) ^ (1 / (2 * p + 1)) ≤ L_2 T := by
      rw [Real.rpow_zero] at hT
      have h2 : (8 * C_roof) ≤ (L_2 T) ^ (1 - 1 / (2 * p + 1)) := by
        have := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 8 * C_roof)
        rwa [mul_one, ← mul_assoc, mul_one_div_cancel (by positivity : 8 * C_roof ≠ 0), one_mul] at this
      calc (8 * C_roof) * (L_2 T) ^ (1 / (2 * p + 1))
          ≤ (L_2 T) ^ (1 - 1 / (2 * p + 1)) * (L_2 T) ^ (1 / (2 * p + 1)) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL2_pos.le _)
        _ = (L_2 T) ^ ((1 - 1 / (2 * p + 1)) + 1 / (2 * p + 1)) := (Real.rpow_add hL2_pos _ _).symm
        _ = L_2 T := by ring_nf; exact Real.rpow_one _
    unfold optimalM0Star
    have hM_le : (L_2 T) ^ (1 / (2 * p + 1)) * (L_3 T) ^ (-(9 / (2 * p + 1))) ≤ (L_2 T) ^ (1 / (2 * p + 1)) :=
      mul_le_of_le_one_right (Real.rpow_nonneg hL2_pos.le _) hL3_neg
    have h8 : 8 * C_roof * ((L_2 T) ^ (1 / (2 * p + 1)) * (L_3 T) ^ (-(9 / (2 * p + 1)))) ≤ L_2 T := by
      nlinarith only [h1', hM_le, hCroof_pos]
    linarith only [h8]
  have hev_logM : ∀ᶠ T in atTop, L_3 T / (4 * p + 2) ≤ Real.log (optimalM0Star p T) := by
    have h : ∀ᶠ x : ℝ in atTop, Real.log x ≤ (1 / 18) * x := by
      have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      filter_upwards [(tendsto_order.mp ht).2 (1 / 18) (by norm_num),
        Filter.eventually_gt_atTop (0 : ℝ)] with x hlt hx
      have h1 : Real.log x / x < 1 / 18 := by simpa [pow_one] using hlt
      exact ((div_lt_iff₀ hx).mp h1).le
    filter_upwards [tendsto_L3_local.eventually h, tendsto_L2_local.eventually (Filter.eventually_gt_atTop (1 : ℝ)),
      tendsto_L3_local.eventually (Filter.eventually_gt_atTop (1 : ℝ))] with T h18 hL2 hL3
    have hL2_pos : 0 < L_2 T := by linarith
    have hL3_pos : 0 < L_3 T := by linarith
    unfold optimalM0Star
    rw [Real.log_mul (Real.rpow_pos_of_pos hL2_pos _).ne' (Real.rpow_pos_of_pos hL3_pos _).ne',
        Real.log_rpow hL2_pos, Real.log_rpow hL3_pos]
    change L_3 T / (4 * p + 2) ≤ 1 / (2 * p + 1) * L_3 T + -(9 / (2 * p + 1)) * Real.log (L_3 T)
    have h9 : (9 / (2 * p + 1)) * Real.log (L_3 T) ≤ (1 / (4 * p + 2)) * L_3 T := by
      have h1 := mul_le_mul_of_nonneg_left h18 (by positivity : 0 ≤ 9 / (2 * p + 1))
      have h2 : 9 / (2 * p + 1) * ((1 / 18) * L_3 T) = (1 / (4 * p + 2)) * L_3 T := by
        field_simp [h2p1_pos.ne', (by linarith : 4 * p + 2 ≠ 0)]; ring
      linarith
    have hsplit : 1 / (2 * p + 1) * L_3 T - (1 / (4 * p + 2)) * L_3 T = L_3 T / (4 * p + 2) := by
      field_simp [h2p1_pos.ne', (by linarith : 4 * p + 2 ≠ 0)]; ring
    linarith
  have hev_all := (Filter.eventually_ge_atTop (1000 : ℝ)).and
    ((tendsto_L2_local.eventually (Filter.eventually_gt_atTop (Real.exp 1))).and
      (hev_M_lo.and (hev_M_hi.and hev_logM)))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨T_b, hTb⟩ := hev_all
  refine ⟨C_bal, T_b, hCbal_pos, (hTb T_b le_rfl).1, fun T hT => ?_⟩
  obtain ⟨_, hL2_e, hM_lo, hM_hi, hlogM⟩ := hTb T hT
  intro M₀
  have hL2_pos : 0 < L_2 T := lt_trans (Real.exp_pos 1) hL2_e
  have hL3_ge1 : (1 : ℝ) ≤ L_3 T := by unfold L_3; rw [Real.le_log_iff_exp_le hL2_pos]; exact hL2_e.le
  have hL3_pos : 0 < L_3 T := by linarith
  have hM_pos : 0 < M₀ := lt_of_lt_of_le (Real.exp_pos 1) hM_lo
  have h2CM_ge2 : 2 ≤ 2 * C_roof * M₀ := by
    have hC3 : (3 : ℝ) < C_roof := by unfold C_roof; linarith [Real.pi_gt_three]
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  refine ⟨h2CM_ge2, hM_hi, hM_lo, ?_⟩
  -- Term 1: Harper term
  have hlog2CM_le : Real.log (2 * C_roof * M₀) ≤ L_3 T := by
    unfold L_3; exact Real.log_le_log (by positivity) (by linarith)
  have hterm1 : A_Har * (2 * C_roof * M₀) ^ (2 * p) * (Real.log (2 * C_roof * M₀)) ^ 8 ≤
      C_har * (L_2 T) ^ (gammaStar p) * (L_3 T) ^ ((8 - 2 * p) / (2 * p + 1)) := by
    have hM_2p : M₀ ^ (2 * p) = (L_2 T) ^ (gammaStar p) * (L_3 T) ^ (-(18 * p / (2 * p + 1))) := by
      dsimp only [M₀, optimalM0Star, gammaStar]
      rw [Real.mul_rpow (Real.rpow_nonneg hL2_pos.le _) (Real.rpow_nonneg hL3_pos.le _),
          ← Real.rpow_mul hL2_pos.le, ← Real.rpow_mul hL3_pos.le]
      congr 2 <;> ring
    have hlog8 : (Real.log (2 * C_roof * M₀)) ^ 8 ≤ (L_3 T) ^ (8 : ℝ) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2CM_le 8
    have h2CM_pow : (2 * C_roof * M₀) ^ (2 * p) = (2 * C_roof) ^ (2 * p) * M₀ ^ (2 * p) :=
      Real.mul_rpow (by positivity) hM_pos.le
    rw [h2CM_pow, hM_2p]
    have hcomb_L3 : (L_3 T) ^ (-(18 * p / (2 * p + 1))) * (L_3 T) ^ (8 : ℝ) =
        (L_3 T) ^ ((8 - 2 * p) / (2 * p + 1)) := by
      rw [← Real.rpow_add hL3_pos]; congr 1
      have := (f153_minimax_LP3_LP4_LP5_LP10.2.2.2 (by linarith : 0 < p)).1
      linarith
    calc A_Har * ((2 * C_roof) ^ (2 * p) * ((L_2 T) ^ (gammaStar p) * (L_3 T) ^ (-(18 * p / (2 * p + 1))))) *
            (Real.log (2 * C_roof * M₀)) ^ 8
        ≤ A_Har * ((2 * C_roof) ^ (2 * p) * ((L_2 T) ^ (gammaStar p) * (L_3 T) ^ (-(18 * p / (2 * p + 1))))) *
            (L_3 T) ^ (8 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog8 (by positivity)
      _ = C_har * (L_2 T) ^ (gammaStar p) * ((L_3 T) ^ (-(18 * p / (2 * p + 1))) * (L_3 T) ^ (8 : ℝ)) := by
          dsimp only [C_har]; ring
      _ = C_har * (L_2 T) ^ (gammaStar p) * (L_3 T) ^ ((8 - 2 * p) / (2 * p + 1)) := by rw [hcomb_L3]
  -- Term 2: Perron term
  have hterm2 : B_per * L_2 T / (M₀ * Real.log M₀) ≤
      C_per * (L_2 T) ^ (gammaStar p) * (L_3 T) ^ ((8 - 2 * p) / (2 * p + 1)) := by
    have hlogM_pos : 0 < Real.log M₀ := lt_of_lt_of_le (by positivity) hlogM
    have h1 : B_per * L_2 T / (M₀ * Real.log M₀) ≤ B_per * L_2 T / (M₀ * (L_3 T / (4 * p + 2))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hlogM hM_pos.le)
    have h2 : B_per * L_2 T / (M₀ * (L_3 T / (4 * p + 2))) =
        C_per * (L_2 T / (L_2 T) ^ (1 / (2 * p + 1))) *
          ((L_3 T) ^ (9 / (2 * p + 1)) / L_3 T) := by
      dsimp only [C_per, M₀, optimalM0Star]
      rw [Real.rpow_neg hL3_pos.le]
      have hL2r : (L_2 T) ^ (1 / (2 * p + 1)) ≠ 0 := (Real.rpow_pos_of_pos hL2_pos _).ne'
      have hL3r : (L_3 T) ^ (9 / (2 * p + 1)) ≠ 0 := (Real.rpow_pos_of_pos hL3_pos _).ne'
      field_simp [hL2r, hL3r, hL3_pos.ne', (by linarith : 4 * p + 2 ≠ 0)]
    have hL2_div : L_2 T / (L_2 T) ^ (1 / (2 * p + 1)) = (L_2 T) ^ (gammaStar p) := by
      rw [show L_2 T / (L_2 T) ^ (1 / (2 * p + 1)) = (L_2 T) ^ (1 : ℝ) / (L_2 T) ^ (1 / (2 * p + 1)) by rw [Real.rpow_one]]
      rw [← Real.rpow_sub hL2_pos]; congr 1
      unfold gammaStar; field_simp [h2p1_pos.ne']; ring
    have hL3_div : (L_3 T) ^ (9 / (2 * p + 1)) / L_3 T = (L_3 T) ^ ((8 - 2 * p) / (2 * p + 1)) := by
      rw [show (L_3 T) ^ (9 / (2 * p + 1)) / L_3 T = (L_3 T) ^ (9 / (2 * p + 1)) / (L_3 T) ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_sub hL3_pos]; congr 1
      exact (f153_minimax_LP3_LP4_LP5_LP10.2.2.2 (by linarith : 0 < p)).2
    rw [h2, hL2_div, hL3_div] at h1
    linarith
  dsimp only [C_bal]; linarith

/-! ## 3. Headline `785` Theorem 1B: `companion`-Fused Zero Power Loss (All 3 Regimes) -/

/-- **Headline `785` Theorem 1B (`companion`-Fused Zero Power Loss Across All 3 Regimes):**
Under `RiemannHypothesis`, for every `C₀ ≥ 1`, there exist `C_omni, C_sep, C_na > 0` and `T₀ ≥ 1000`
such that for ALL `T ≥ T₀`, the **fused Perron × `companion` Harper product**
`exp(4π L_2 T / (M₀^* log M₀^*)) * M_hor_subset p T (alpha0 T) (B_L T C₀ (2 C_roof M₀^*))`
satisfies exact zero-power-loss closure across all three regimes (nothing discarded):
1. **Omni Clustered (`p = 2`, `M₀^* = optimalM0Star 2 T`, `γ^* = 4/5`):**
   - `exp(4π L_2 / (M₀^* log M₀^*)) * M_hor_subset 2 ≤ exp((C_omni / 2) * L_2^{4/5} * L_3^{4/5}) * T * L_T^5`,
   - For any `0 ≤ η_e ≤ L_T^{-2} * exp(-C_omni * L_2^{4/5} * L_3^{4/5})`,
     `(exp(4π L_2 / (M₀^* log M₀^*)) * M_hor_subset 2 / (T * L_T^3)) * η_e ≤ exp(-(C_omni / 2) * L_2^{4/5} * L_3^{4/5}) → 0`;
2. **Separated (`p = 5/2`, `M₀^* = optimalM0Star (5/2) T`, `γ^* = 5/6`):**
   - `exp(4π L_2 / (M₀^* log M₀^*)) * M_hor_subset (5/2) ≤ exp((C_sep / 2) * L_2^{5/6} * L_3) * T * L_T^{29/4}`,
   - For any `0 ≤ η_e ≤ L_T^{-1} * exp(-C_sep * L_2^{5/6} * L_3)`,
     `(exp(4π L_2 / (M₀^* log M₀^*)) * M_hor_subset (5/2) / (T * L_T^{25/4})) * η_e ≤ exp(-(C_sep / 2) * L_2^{5/6} * L_3) → 0`;
3. **Non-Adaptive (`p = 1`, `M₀^* = optimalM0Star 1 T`, `γ^* = 2/3`):**
   - `exp(4π L_2 / (M₀^* log M₀^*)) * M_hor_subset 1 ≤ exp((C_na / 2) * L_2^{2/3} * L_3^2) * T * L_T^2`,
   - For any `0 ≤ η_e ≤ L_T^{-1/4} * exp(-C_na * L_2^{2/3} * L_3^2)`,
     `(exp(4π L_2 / (M₀^* log M₀^*)) * M_hor_subset 1 / (T * L_T^{7/4})) * η_e ≤ exp(-(C_na / 2) * L_2^{2/3} * L_3^2) → 0`. -/
theorem thm1B_f153_zero_power_loss_merged_clumps (hRH : RiemannHypothesis) {C₀ : ℝ}
    (hC₀ : 1 ≤ C₀) :
    ∃ C_omni C_sep C_na T₀ : ℝ, 0 < C_omni ∧ 0 < C_sep ∧ 0 < C_na ∧ 1000 ≤ T₀ ∧
      (∀ {T : ℝ}, T₀ ≤ T →
        -- 1. Omni clustered (`p = 2`, `L_T^{-2} exp(-C L_2^{4/5} L_3^{4/5})`)
        Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 2 T * Real.log (optimalM0Star 2 T))) *
          M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 2 T)) ≤
          Real.exp ((C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) * T * (L_T T) ^ (5 : ℝ) ∧
        (∀ {η_e : ℝ}, 0 ≤ η_e →
          η_e ≤ (L_T T) ^ (-(2 : ℝ)) * Real.exp (-C_omni * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) →
          (Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 2 T * Real.log (optimalM0Star 2 T))) *
            M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 2 T)) /
              (T * (L_T T) ^ (3 : ℝ))) * η_e ≤
            Real.exp (-(C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) ∧
        -- 2. Separated (`p = 5/2`, `L_T^{-1} exp(-C L_2^{5/6} L_3)`)
        Real.exp (4 * Real.pi * L_2 T / (optimalM0Star (5 / 2) T * Real.log (optimalM0Star (5 / 2) T))) *
          M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star (5 / 2) T)) ≤
          Real.exp ((C_sep / 2) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T) * T * (L_T T) ^ (29 / 4 : ℝ) ∧
        (∀ {η_e : ℝ}, 0 ≤ η_e →
          η_e ≤ (L_T T) ^ (-(1 : ℝ)) * Real.exp (-C_sep * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T) →
          (Real.exp (4 * Real.pi * L_2 T / (optimalM0Star (5 / 2) T * Real.log (optimalM0Star (5 / 2) T))) *
            M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star (5 / 2) T)) /
              (T * (L_T T) ^ (25 / 4 : ℝ))) * η_e ≤
            Real.exp (-(C_sep / 2) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T)) ∧
        -- 3. Non-adaptive (`p = 1`, `L_T^{-1/4} exp(-C L_2^{2/3} L_3^2)`)
        Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 1 T * Real.log (optimalM0Star 1 T))) *
          M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 1 T)) ≤
          Real.exp ((C_na / 2) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) * T * (L_T T) ^ (2 : ℝ) ∧
        (∀ {η_e : ℝ}, 0 ≤ η_e →
          η_e ≤ (L_T T) ^ (-(1 / 4 : ℝ)) * Real.exp (-C_na * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) →
          (Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 1 T * Real.log (optimalM0Star 1 T))) *
            M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 1 T)) /
              (T * (L_T T) ^ (7 / 4 : ℝ))) * η_e ≤
            Real.exp (-(C_na / 2) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)))) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_sep / 2) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T)) atTop (𝓝 0) ∧
      Tendsto (fun T : ℝ => Real.exp (-(C_na / 2) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ))) atTop (𝓝 0) := by
  obtain ⟨A_Har, T_har, hAHar, hThar, hUnif⟩ := f153_uniform_growing_C1_bound hRH (K_max := 5 / 2) (by norm_num)
  obtain ⟨C_o, T_o, hCo, hTo, hbal_o⟩ := optimal_M0_star_balance (p := 2) (A_Har := A_Har) (B_per := 4 * Real.pi)
    (by norm_num) (by norm_num) hAHar (by positivity)
  obtain ⟨C_s, T_s, hCs, hTs, hbal_s⟩ := optimal_M0_star_balance (p := 5 / 2) (A_Har := A_Har) (B_per := 4 * Real.pi)
    (by norm_num) (by norm_num) hAHar (by positivity)
  obtain ⟨C_n, T_n, hCn, hTn, hbal_n⟩ := optimal_M0_star_balance (p := 1) (A_Har := A_Har) (B_per := 4 * Real.pi)
    (by norm_num) (by norm_num) hAHar (by positivity)
  set T₀ : ℝ := max (max T_har (max T_o (max T_s T_n))) (Real.exp (Real.exp (Real.exp 1)))
  have hT₀_1000 : 1000 ≤ T₀ := le_trans hThar (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨2 * C_o, 2 * C_s, 2 * C_n, T₀, by positivity, by positivity, by positivity, hT₀_1000, ?_, ?_, ?_, ?_⟩
  · intro T hT
    have hT_har : T_har ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have hT_o : T_o ≤ T := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hT
    have hT_s : T_s ≤ T := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hT
    have hT_n : T_n ≤ T := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hT
    have hTpos : 0 < T := by linarith
    have hLT : 0 < L_T T := L_T_pos (by linarith [Real.pi_lt_four])
    have hL2_e : Real.exp 1 ≤ L_2 T := by
      unfold L_2
      have h1 : Real.exp (Real.exp (Real.exp 1)) ≤ T := le_trans (le_max_right _ _) hT
      have h2 : Real.exp (Real.exp 1) ≤ Real.log T := by
        rw [← Real.log_exp (Real.exp (Real.exp 1))]; exact Real.log_le_log (Real.exp_pos _) h1
      rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) h2
    have hL2_pos : 0 < L_2 T := lt_of_lt_of_le (Real.exp_pos 1) hL2_e
    have hL3_ge1 : (1 : ℝ) ≤ L_3 T := by unfold L_3; rw [Real.le_log_iff_exp_le hL2_pos]; exact hL2_e
    -- Helper: fuse `exp(P) * M ≤ exp(E) * T * L_T^α_m` given `M ≤ exp(H) * T * L_T^α_m` and `H + P ≤ E`
    have hfuse : ∀ {M H P E α_m : ℝ}, M ≤ Real.exp H * T * (L_T T) ^ α_m → H + P ≤ E →
        Real.exp P * M ≤ Real.exp E * T * (L_T T) ^ α_m := fun {M H P E α_m} hM hHP => by
      have h1 := mul_le_mul_of_nonneg_left hM (Real.exp_pos P).le
      have h2 : Real.exp P * (Real.exp H * T * (L_T T) ^ α_m) = Real.exp (H + P) * T * (L_T T) ^ α_m := by
        rw [Real.exp_add]; ring
      exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr hHP) hTpos.le) (Real.rpow_nonneg hLT.le α_m))
    -- Helper: coupled zero-power-loss cancellation directly from fused Perron × Harper bound
    have hcouple : ∀ {F E α_m θ η : ℝ}, F ≤ Real.exp E * T * (L_T T) ^ α_m →
        0 ≤ η → η ≤ (L_T T) ^ (-θ) * Real.exp (-2 * E) →
        (F / (T * (L_T T) ^ (α_m - θ))) * η ≤ Real.exp (-E) := fun {F E α_m θ η} hF hη0 hη => by
      have hden_pos : 0 < T * (L_T T) ^ (α_m - θ) := mul_pos hTpos (Real.rpow_pos_of_pos hLT _)
      have hdiv : F / (T * (L_T T) ^ (α_m - θ)) ≤ (L_T T) ^ θ * Real.exp E := by
        rw [div_le_iff₀ hden_pos]
        have hadd : (L_T T) ^ θ * (L_T T) ^ (α_m - θ) = (L_T T) ^ α_m := by
          rw [← Real.rpow_add hLT]; congr 1; ring
        calc F ≤ Real.exp E * T * (L_T T) ^ α_m := hF
          _ = Real.exp E * T * ((L_T T) ^ θ * (L_T T) ^ (α_m - θ)) := by rw [hadd]
          _ = (L_T T) ^ θ * Real.exp E * (T * (L_T T) ^ (α_m - θ)) := by ring
      have hmul := (mul_le_mul_of_nonneg_right hdiv hη0).trans
        (mul_le_mul_of_nonneg_left hη (mul_nonneg (Real.rpow_nonneg hLT.le θ) (Real.exp_pos E).le))
      calc (F / (T * (L_T T) ^ (α_m - θ))) * η
          ≤ (L_T T) ^ θ * Real.exp E * ((L_T T) ^ (-θ) * Real.exp (-2 * E)) := hmul
        _ = ((L_T T) ^ θ * (L_T T) ^ (-θ)) * (Real.exp E * Real.exp (-2 * E)) := by ring
        _ = Real.exp (-E) := by
            rw [← Real.rpow_add hLT, add_neg_cancel, Real.rpow_zero, one_mul, ← Real.exp_add]
            congr 1; ring
    -- Omni (`p = 2`)
    obtain ⟨ho_lo, ho_hi, _, ho_bal⟩ := hbal_o T hT_o
    have hMo := (hUnif hT_har (k := 2) (by norm_num) (by norm_num) hC₀ ho_lo ho_hi).1
    have h5 : (L_T T) ^ (1 + (2 : ℝ) ^ 2) = (L_T T) ^ (5 : ℝ) := by norm_num
    rw [h5] at hMo
    have ho_sum : A_Har * (2 * C_roof * optimalM0Star 2 T) ^ (2 * (2 : ℝ)) *
        (Real.log (2 * C_roof * optimalM0Star 2 T)) ^ 8 +
        4 * Real.pi * L_2 T / (optimalM0Star 2 T * Real.log (optimalM0Star 2 T)) ≤
        C_o * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ) := by
      have hg : gammaStar 2 = 4 / 5 := f153_minimax_LP3_LP4_LP5_LP10.2.2.1.2.2.1
      have hβ : (8 - 2 * (2 : ℝ)) / (2 * 2 + 1) = 4 / 5 := by norm_num
      rwa [hg, hβ] at ho_bal
    have hMo_fin : Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 2 T * Real.log (optimalM0Star 2 T))) *
        M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 2 T)) ≤
        Real.exp ((2 * C_o / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) * T * (L_T T) ^ (5 : ℝ) := by
      rw [show (2 * C_o / 2) = C_o by ring]; exact hfuse hMo ho_sum
    -- Separated (`p = 5/2`)
    obtain ⟨hs_lo, hs_hi, _, hs_bal⟩ := hbal_s T hT_s
    have hMs := (hUnif hT_har (k := 5 / 2) (by norm_num) le_rfl hC₀ hs_lo hs_hi).1
    have h29 : (L_T T) ^ (1 + (5 / 2 : ℝ) ^ 2) = (L_T T) ^ (29 / 4 : ℝ) := by norm_num
    rw [h29] at hMs
    have hs_sum : A_Har * (2 * C_roof * optimalM0Star (5 / 2) T) ^ (2 * (5 / 2 : ℝ)) *
        (Real.log (2 * C_roof * optimalM0Star (5 / 2) T)) ^ 8 +
        4 * Real.pi * L_2 T / (optimalM0Star (5 / 2) T * Real.log (optimalM0Star (5 / 2) T)) ≤
        C_s * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T := by
      have hg : gammaStar (5 / 2) = 5 / 6 := f153_minimax_LP3_LP4_LP5_LP10.2.2.1.2.2.2
      have hβ : (8 - 2 * (5 / 2 : ℝ)) / (2 * (5 / 2) + 1) = 1 / 2 := by norm_num
      rw [hg, hβ] at hs_bal
      have hL3_half : (L_3 T) ^ (1 / 2 : ℝ) ≤ L_3 T := by
        calc (L_3 T) ^ (1 / 2 : ℝ) ≤ (L_3 T) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL3_ge1 (by norm_num)
          _ = L_3 T := Real.rpow_one _
      exact hs_bal.trans (mul_le_mul_of_nonneg_left hL3_half (mul_nonneg hCs.le (Real.rpow_nonneg hL2_pos.le (5 / 6 : ℝ))))
    have hMs_fin : Real.exp (4 * Real.pi * L_2 T / (optimalM0Star (5 / 2) T * Real.log (optimalM0Star (5 / 2) T))) *
        M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star (5 / 2) T)) ≤
        Real.exp ((2 * C_s / 2) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T) * T * (L_T T) ^ (29 / 4 : ℝ) := by
      rw [show (2 * C_s / 2) = C_s by ring]; exact hfuse hMs hs_sum
    -- Non-adaptive (`p = 1`)
    obtain ⟨hn_lo, hn_hi, _, hn_bal⟩ := hbal_n T hT_n
    have hMn := (hUnif hT_har (k := 1) (by norm_num) (by norm_num) hC₀ hn_lo hn_hi).1
    have h2 : (L_T T) ^ (1 + (1 : ℝ) ^ 2) = (L_T T) ^ (2 : ℝ) := by norm_num
    rw [h2] at hMn
    have hn_sum : A_Har * (2 * C_roof * optimalM0Star 1 T) ^ (2 * (1 : ℝ)) *
        (Real.log (2 * C_roof * optimalM0Star 1 T)) ^ 8 +
        4 * Real.pi * L_2 T / (optimalM0Star 1 T * Real.log (optimalM0Star 1 T)) ≤
        C_n * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ) := by
      have hg : gammaStar 1 = 2 / 3 := f153_minimax_LP3_LP4_LP5_LP10.2.2.1.1
      have hβ : (8 - 2 * (1 : ℝ)) / (2 * 1 + 1) = 2 := by norm_num
      rwa [hg, hβ] at hn_bal
    have hMn_fin : Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 1 T * Real.log (optimalM0Star 1 T))) *
        M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 1 T)) ≤
        Real.exp ((2 * C_n / 2) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) * T * (L_T T) ^ (2 : ℝ) := by
      rw [show (2 * C_n / 2) = C_n by ring]; exact hfuse hMn hn_sum
    refine ⟨hMo_fin, fun {η} hη0 hη => ?_, hMs_fin, fun {η} hη0 hη => ?_, hMn_fin, fun {η} hη0 hη => ?_⟩
    · have hMo' : Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 2 T * Real.log (optimalM0Star 2 T))) *
          M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 2 T)) ≤
          Real.exp (C_o * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) * T * (L_T T) ^ (5 : ℝ) := by
        simpa only [show 2 * C_o / 2 = C_o by ring] using hMo_fin
      have hc := hcouple (α_m := 5) (θ := 2) (E := C_o * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ))
        hMo' hη0
        (by simpa only [show -2 * (C_o * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) =
            -(2 * C_o) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ) by ring] using hη)
      simpa only [show (5 : ℝ) - 2 = 3 by norm_num, show -(2 * C_o / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ) =
        -(C_o * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) by ring] using hc
    · have hMs' : Real.exp (4 * Real.pi * L_2 T / (optimalM0Star (5 / 2) T * Real.log (optimalM0Star (5 / 2) T))) *
          M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star (5 / 2) T)) ≤
          Real.exp (C_s * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T) * T * (L_T T) ^ (29 / 4 : ℝ) := by
        simpa only [show 2 * C_s / 2 = C_s by ring] using hMs_fin
      have hc := hcouple (α_m := 29 / 4) (θ := 1) (E := C_s * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T)
        hMs' hη0
        (by simpa only [show -2 * (C_s * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T) =
            -(2 * C_s) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T by ring] using hη)
      simpa only [show (29 / 4 : ℝ) - 1 = 25 / 4 by norm_num, show -(2 * C_s / 2) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T =
        -(C_s * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T) by ring] using hc
    · have hMn' : Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 1 T * Real.log (optimalM0Star 1 T))) *
          M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 1 T)) ≤
          Real.exp (C_n * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) * T * (L_T T) ^ (2 : ℝ) := by
        simpa only [show 2 * C_n / 2 = C_n by ring] using hMn_fin
      have hc := hcouple (α_m := 2) (θ := 1 / 4) (E := C_n * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ))
        hMn' hη0
        (by simpa only [show -2 * (C_n * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) =
            -(2 * C_n) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ) by ring] using hη)
      simpa only [show (2 : ℝ) - 1 / 4 = 7 / 4 by norm_num, show -(2 * C_n / 2) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ) =
        -(C_n * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) by ring] using hc
  -- Three `Tendsto ... atTop (𝓝 0)` limits
  · have htop : Tendsto (fun T : ℝ => (2 * C_o / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_L2_local |>.const_mul_atTop (by positivity)).atTop_mul_atTop₀
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_L3_local)
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).congr fun T => by
      dsimp only [Function.comp_apply]; congr 1; ring
  · have htop : Tendsto (fun T : ℝ => (2 * C_s / 2) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 6)).comp tendsto_L2_local |>.const_mul_atTop (by positivity)).atTop_mul_atTop₀
        tendsto_L3_local
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).congr fun T => by
      dsimp only [Function.comp_apply]; congr 1; ring
  · have htop : Tendsto (fun T : ℝ => (2 * C_n / 2) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_L2_local |>.const_mul_atTop (by positivity)).atTop_mul_atTop₀
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp tendsto_L3_local)
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).congr fun T => by
      dsimp only [Function.comp_apply]; congr 1; ring

/-! ## 4. 100% Chowla-Free / `TT25`-Free Strict Pure `AH` Merged-Clump Closure (`785` Thm. 1B + `814` + `813`) -/

/-- **100% Chowla-Free / `TT25`-Free Strict Pure `AH` Merged-Clump Closure (`785` Thm. 1B + `814` + `813`):**
Assembles four pure-Mathlib components under `RiemannHypothesis` (zero Chowla, zero `TT25`,
zero spacing/simplicity/`BLD` hypotheses):
1. **Roof-to-`B_L` Envelope Bridge (`C₁ = 2 C_roof M₀`):** for any `BLD(M₀)` point outside merged
   clumps and shift height `b ≥ C_rf / π`, the negative Stirling drift `-π b` absorbs the far-zero
   constant `C_rf`, yielding `H_roof_shift T a_J b u / b ≤ 2 * C_roof * M₀` (exact `B_L` parameter);
2. **Fused Perron × `companion` Harper Zero-Power-Loss Bounds (`785` Thm. 1B):** omni, separated, and
   non-adaptive bounds on `exp(4π L_2 / (M₀^* log M₀^*)) * M_hor_subset p T (alpha0 T) (B_L T C₀ (2 C_roof M₀^*))`;
3. **Surviving-Bulk Sub-Microscopic Excision (`B22PureAHBase`):** `I_{-1}(α; G_bulk E T₀ lam) ≤ C_sub / α`;
4. **100% Chowla-Free / `TT25`-Free `c_L = 2` Strict Pure `AH` Refutation (`B22ParityAndLipschitz`):**
   `C_toep_cL2 < M_sqf` and refutation of `H * mobiusShortVariance X H ≤ C_toep_cL2 + ε`. -/
theorem chowla_free_strict_pure_ah_merged_clump_closure (hRH : RiemannHypothesis)
    {δ lam C₀ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hlam : 0 < lam) (hC₀ : 1 ≤ C₀) :
    -- (1) Roof-to-`B_L` envelope bridge (`H_roof_shift / b ≤ 2 C_roof M₀` for `b ≥ C_rf / π`)
    (∃ C_rf : ℝ, 0 < C_rf ∧
      ∀ {T M₀ a_J b u : ℝ}, 1000 ≤ T → 1 ≤ M₀ → 1 ≤ a_J → C_rf / Real.pi ≤ b →
        T ≤ u → u ≤ 2 * T → (a_J + b) * alpha0 T ≤ 3 / 2 →
        (∀ x : ℝ, 0 < x → x ≤ (2 * T + 1) / (a_J * alpha0 T) →
          (Zeta23.Ncount (u - x * (a_J * alpha0 T)) (u + x * (a_J * alpha0 T)) : ℝ) ≤
            4 * M₀ * a_J * max 1 x) →
        H_roof_shift T a_J b u / b ≤ 2 * C_roof * M₀) ∧
    -- (2) Fused Perron × `companion` Harper zero-power-loss bounds across all 3 regimes (`785` Thm. 1B)
    (∃ C_omni C_sep C_na T₀ : ℝ, 0 < C_omni ∧ 0 < C_sep ∧ 0 < C_na ∧ 1000 ≤ T₀ ∧
      ∀ {T : ℝ}, T₀ ≤ T →
        Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 2 T * Real.log (optimalM0Star 2 T))) *
          M_hor_subset 2 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 2 T)) ≤
          Real.exp ((C_omni / 2) * (L_2 T) ^ (4 / 5 : ℝ) * (L_3 T) ^ (4 / 5 : ℝ)) * T * (L_T T) ^ (5 : ℝ) ∧
        Real.exp (4 * Real.pi * L_2 T / (optimalM0Star (5 / 2) T * Real.log (optimalM0Star (5 / 2) T))) *
          M_hor_subset (5 / 2) T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star (5 / 2) T)) ≤
          Real.exp ((C_sep / 2) * (L_2 T) ^ (5 / 6 : ℝ) * L_3 T) * T * (L_T T) ^ (29 / 4 : ℝ) ∧
        Real.exp (4 * Real.pi * L_2 T / (optimalM0Star 1 T * Real.log (optimalM0Star 1 T))) *
          M_hor_subset 1 T (alpha0 T) (B_L T C₀ (2 * C_roof * optimalM0Star 1 T)) ≤
          Real.exp ((C_na / 2) * (L_2 T) ^ (2 / 3 : ℝ) * (L_3 T) ^ (2 : ℝ)) * T * (L_T T) ^ (2 : ℝ)) ∧
    -- (3) Surviving-bulk sub-microscopic `I_{-1}(α; G(λ)) ≪ α⁻¹` down to `α → 0⁺` (`B22PureAHBase`)
    (∃ C_sub : ℝ, 0 < C_sub ∧
      ∀ {T₀ α : ℝ} {E : Finset ℝ}, Real.exp 10 ≤ T₀ →
        ZeroHardGapSplit δ T₀ E → 0 < α → α ≤ 1 / 2 →
        I_neg_subset 1 α T₀ (G_bulk E T₀ lam) ≤ C_sub / α) ∧
    -- (4) 100% Chowla-free / `TT25`-free `c_L = 2` Strict Pure `AH` refutation (`B22ParityAndLipschitz`)
    (0 < C_toep_cL2 ∧ C_toep_cL2 < M_sqf ∧
      (∀ {H : ℕ}, Squarefree H → 1 ≤ H →
        (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          (H : ℝ) * mobiusShortVariance X H ≤ C_toep_cL2 + ε) → False) ∧
      (∀ {H : ℕ}, Squarefree H → 1 ≤ H →
        ∃ X_star : ℕ, ∀ X : ℕ, X_star ≤ X →
          (C_toep_cL2 + M_sqf) / 2 ≤ (H : ℝ) * mobiusShortVariance X H)) := by
  obtain ⟨C_rf, hCrf, hrf⟩ := roof_ibp_hadamard_bound
  have hbridge : ∃ C_rf : ℝ, 0 < C_rf ∧
      ∀ {T M₀ a_J b u : ℝ}, 1000 ≤ T → 1 ≤ M₀ → 1 ≤ a_J → C_rf / Real.pi ≤ b →
        T ≤ u → u ≤ 2 * T → (a_J + b) * alpha0 T ≤ 3 / 2 →
        (∀ x : ℝ, 0 < x → x ≤ (2 * T + 1) / (a_J * alpha0 T) →
          (Zeta23.Ncount (u - x * (a_J * alpha0 T)) (u + x * (a_J * alpha0 T)) : ℝ) ≤
            4 * M₀ * a_J * max 1 x) →
        H_roof_shift T a_J b u / b ≤ 2 * C_roof * M₀ := by
    refine ⟨C_rf, hCrf, fun {T M₀ a_J b u} hT hM hA hb hu1 hu2 h32 hN => ?_⟩
    have hb_pos : 0 < b := lt_of_lt_of_le (div_pos hCrf Real.pi_pos) hb
    have hpi_b : C_rf ≤ Real.pi * b := by
      have := (div_le_iff₀ Real.pi_pos).mp hb; linarith
    have h1 := (hrf hT hM hA hb_pos hu1 hu2 h32 hN).1
    rw [div_le_iff₀ hb_pos]; linarith
  obtain ⟨C_omni, C_sep, C_na, T₀, hCo, hCs, hCn, hT₀, hreg, _⟩ :=
    thm1B_f153_zero_power_loss_merged_clumps hRH hC₀
  have hbulk := (b22_part1b_thm1_vitali_bulk_excision_bundle hRH hδ0 hδ_half hlam).2.2.2.2.2.1
  have hpar := b22_parity_and_lipschitz_master_bundle.2.1
  exact ⟨hbridge,
    ⟨C_omni, C_sep, C_na, T₀, hCo, hCs, hCn, hT₀, fun hT =>
      ⟨(hreg hT).1, (hreg hT).2.2.1, (hreg hT).2.2.2.2.1⟩⟩,
    hbulk, hpar⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `gammaStar 2 = 4/5`, `gammaStar (5/2) = 5/6`, `gammaStar 1 = 2/3`,
and `chowla_free_strict_pure_ah_merged_clump_closure` at `δ = 1/4, lam = 1, C₀ = 200` under RH. -/
example (hRH : RiemannHypothesis) :
    gammaStar 1 = 2 / 3 ∧ gammaStar 2 = 4 / 5 ∧ gammaStar (5 / 2) = 5 / 6 ∧
    (0 < C_toep_cL2 ∧ C_toep_cL2 < M_sqf) := by
  have hpar := (chowla_free_strict_pure_ah_merged_clump_closure hRH (δ := 1 / 4) (lam := 1) (C₀ := 200)
    (by norm_num) (by norm_num) one_pos (by norm_num)).2.2.2
  exact ⟨f153_minimax_LP3_LP4_LP5_LP10.2.2.1.1,
         f153_minimax_LP3_LP4_LP5_LP10.2.2.1.2.2.1,
         f153_minimax_LP3_LP4_LP5_LP10.2.2.1.2.2.2,
         hpar.1, hpar.2.1⟩

end ZeroHardGapAH.MergedClumps
