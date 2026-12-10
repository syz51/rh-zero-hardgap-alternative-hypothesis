/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Main.HeadlineTheorems
import Mathlib.Tactic

/-!
# companion v1.1.0 — Subcritical `0 < k < 1/2` Continuous & Discrete Horizontal Moments (`SubcriticalMoments`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms) proof of **Corollary 1.4**:
for every `c > 0`, there exists **`T_3(c) ≥ 100` strictly independent of `k`**, such that for
every `k ∈ (0, 1/2)`, there exists `C_3(c, k) > 0` such that under `RiemannHypothesis`,
uniformly for all `T ≥ T_3(c)` and all `c / log T ≤ δ ≤ 1/2`:
1. **Continuous:**
   `(1 / T) * ∫ t in T..(2 * T), ‖ζ(1/2 + δ + i t)‖ ^ (-(2 * k)) ≤ C_3 * δ ^ (-(k ^ 2))`
2. **Discrete horizontal (multiplicity-weighted, zero simplicity/spacing hypotheses):**
   `∑_{T < γ ≤ 2T} m(ρ) * ‖ζ(1/2 + δ + i γ)‖ ^ (-(2 * k)) ≤ C_3 * T * log T * δ ^ (-(k ^ 2))`
3. **Weighted discrete horizontal (Gonek/HLZ analogue):**
   `δ ^ (2 * k) * ∑_{T < γ ≤ 2T} m(ρ) * ‖ζ(1/2 + δ + i γ)‖ ^ (-(2 * k)) ≤ C_3 * T * log T * δ ^ (2 * k - k ^ 2)`

Proved directly from Theorem 1.2 (`f141_theorem1_micro_window_{cont,disc}`), Corollary 1.3
(`f141_corollary2_endpoint_kappa_half_{cont,disc}`), and Riemann–von Mangoldt (`Ncount` bounds)
via a 3-region pointwise decomposition and an elementary integer Gaussian sum bound
`L_δ^{-1/2} ∑_m exp(-(V_m - k L_δ)^2 / L_δ) ≤ (log 2)^{-1/2} + √π`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1
open MicroWindow.Core
open MicroWindow.SeamC
open MicroWindow.LargeLambda

namespace MicroWindow.Main

noncomputable section

/-! ## 1. Algebraic Identities & Elementary Integer Gaussian Sum Bound -/

/-- Exact subcritical algebraic identities:
1. Gaussian exponent completion `2 k V - V² / L = k² L - (V - k L)² / L`,
2. Region-3 exponent slack `1/2 - k - 1/4 = (k - 1/2)² - k²`,
3. Gonek/HLZ discrete scaling exponent `1 - (2 k - k²) = (k - 1)²`. -/
lemma subcritical_algebraic_identities (k V L : ℝ) (hL : 0 < L) :
    (2 * k * V - V ^ 2 / L = k ^ 2 * L - (V - k * L) ^ 2 / L) ∧
    ((1 / 2 : ℝ) - k - (1 / 4 : ℝ) = (k - 1 / 2) ^ 2 - k ^ 2) ∧
    (1 - (2 * k - k ^ 2) = (k - 1) ^ 2) := by
  refine ⟨?_, by ring, by ring⟩
  field_simp [hL.ne']
  ring

private lemma gaussian_antitone_on_nonneg {L x y : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-y ^ 2 / L) ≤ Real.exp (-x ^ 2 / L) :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) hL.le)

private lemma gaussian_monotone_on_nonpos {L x y : ℝ} (hL : 0 < L) (hxy : x ≤ y) (hy : y ≤ 0) :
    Real.exp (-x ^ 2 / L) ≤ Real.exp (-y ^ 2 / L) :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) hL.le)

private lemma gaussian_continuous (L : ℝ) : Continuous (fun u : ℝ => Real.exp (-u ^ 2 / L)) :=
  Real.continuous_exp.comp ((continuous_pow 2).neg.div_const L)

private lemma gaussian_sum_left_le_integral {L x : ℝ} (hL : 0 < L) :
    ∀ n : ℕ, x + (n : ℝ) ≤ 0 →
      ∑ j ∈ Finset.range n, Real.exp (-(x + (j : ℝ)) ^ 2 / L) ≤
        ∫ u in x..(x + (n : ℝ)), Real.exp (-u ^ 2 / L) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ m ih =>
    intro hle
    have hm_le : x + (m : ℝ) ≤ 0 := by push_cast at hle; linarith
    rw [Finset.sum_range_succ]
    have hstep : Real.exp (-(x + (m : ℝ)) ^ 2 / L) ≤
        ∫ u in (x + (m : ℝ))..(x + ((m + 1 : ℕ) : ℝ)), Real.exp (-u ^ 2 / L) := by
      have hcast : x + ((m + 1 : ℕ) : ℝ) = (x + (m : ℝ)) + 1 := by push_cast; ring
      rw [hcast]
      have hconst : Real.exp (-(x + (m : ℝ)) ^ 2 / L) =
          ∫ _u in (x + (m : ℝ))..((x + (m : ℝ)) + 1), Real.exp (-(x + (m : ℝ)) ^ 2 / L) := by
        simp [intervalIntegral.integral_const]
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((gaussian_continuous L).intervalIntegrable _ _) fun u hu => ?_
      exact gaussian_monotone_on_nonpos hL hu.1 (by linarith [hu.2, hcast, hle])
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((gaussian_continuous L).intervalIntegrable (μ := volume) x (x + (m : ℝ)))
      ((gaussian_continuous L).intervalIntegrable (μ := volume) (x + (m : ℝ)) (x + ((m + 1 : ℕ) : ℝ)))
    rw [← hadj]
    exact add_le_add (ih hm_le) hstep

private lemma gaussian_sum_right_le_integral {L y : ℝ} (hL : 0 < L) (hy : 0 ≤ y) :
    ∀ n : ℕ,
      ∑ j ∈ Finset.range n, Real.exp (-(y + (j : ℝ) + 1) ^ 2 / L) ≤
        ∫ u in y..(y + (n : ℝ)), Real.exp (-u ^ 2 / L) := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : Real.exp (-(y + (m : ℝ) + 1) ^ 2 / L) ≤
        ∫ u in (y + (m : ℝ))..(y + ((m + 1 : ℕ) : ℝ)), Real.exp (-u ^ 2 / L) := by
      have hcast : y + ((m + 1 : ℕ) : ℝ) = y + (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hconst : Real.exp (-(y + (m : ℝ) + 1) ^ 2 / L) =
          ∫ _u in (y + (m : ℝ))..(y + (m : ℝ) + 1), Real.exp (-(y + (m : ℝ) + 1) ^ 2 / L) := by
        simp [intervalIntegral.integral_const]
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((gaussian_continuous L).intervalIntegrable _ _) fun u hu => ?_
      exact gaussian_antitone_on_nonneg hL (by linarith [hu.1, hy, Nat.cast_nonneg (α := ℝ) m]) hu.2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((gaussian_continuous L).intervalIntegrable (μ := volume) y (y + (m : ℝ)))
      ((gaussian_continuous L).intervalIntegrable (μ := volume) (y + (m : ℝ)) (y + ((m + 1 : ℕ) : ℝ)))
    rw [← hadj]
    exact add_le_add ih hstep

private lemma gaussian_middle_two_le_one_add_integral {L x₀ : ℝ} (hL : 0 < L) :
    Real.exp (-x₀ ^ 2 / L) + Real.exp (-(x₀ + 1) ^ 2 / L) ≤
      1 + ∫ u in x₀..(x₀ + 1), Real.exp (-u ^ 2 / L) := by
  set g : ℝ → ℝ := fun u => Real.exp (-u ^ 2 / L)
  have hmax : max (g x₀) (g (x₀ + 1)) ≤ 1 := by
    refine max_le ?_ ?_
    · dsimp only [g]; rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hL.le
    · dsimp only [g]; rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hL.le
  have hmin : min (g x₀) (g (x₀ + 1)) ≤ ∫ u in x₀..(x₀ + 1), g u := by
    have hconst : min (g x₀) (g (x₀ + 1)) = ∫ _u in x₀..(x₀ + 1), min (g x₀) (g (x₀ + 1)) := by
      simp [intervalIntegral.integral_const]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((gaussian_continuous L).intervalIntegrable _ _) fun u hu => ?_
    rcases le_total u 0 with hu0 | hu0
    · exact (min_le_left _ _).trans (gaussian_monotone_on_nonpos hL hu.1 hu0)
    · exact (min_le_right _ _).trans (gaussian_antitone_on_nonneg hL hu0 hu.2)
  have hadd : g x₀ + g (x₀ + 1) = max (g x₀) (g (x₀ + 1)) + min (g x₀) (g (x₀ + 1)) := by
    rcases le_total (g x₀) (g (x₀ + 1)) with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]
  linarith

/-- **Elementary Integer Gaussian Sum Bound:**
For every `L > 0`, every shift `a ∈ ℝ`, and every `M : ℕ`:
`∑ m ∈ Finset.range M, exp(-(a + m)² / L) ≤ 1 + √(π * L)`. -/
lemma integer_gaussian_sum_le {L : ℝ} (hL : 0 < L) (a : ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range M, Real.exp (-(a + (m : ℝ)) ^ 2 / L) ≤ 1 + Real.sqrt (Real.pi * L) := by
  set m₀ : ℤ := ⌊-a⌋
  have hx₀_le : a + (m₀ : ℝ) ≤ 0 := by linarith [Int.floor_le (-a)]
  have hx₁_pos : 0 < a + (m₀ : ℝ) + 1 := by linarith [Int.lt_floor_add_one (-a)]
  set A : ℤ := min 0 m₀
  set B : ℤ := max (M : ℤ) (m₀ + 1)
  have hA_le_0 : A ≤ 0 := min_le_left _ _
  have hA_le_m₀ : A ≤ m₀ := min_le_right _ _
  have hm₀1_le_B : m₀ + 1 ≤ B := le_max_right _ _
  set nL : ℕ := (m₀ - A).toNat
  set nR : ℕ := (B - (m₀ + 1)).toNat
  set offset : ℕ := (-A).toNat
  have hnL_cast : (nL : ℝ) = (m₀ : ℝ) - (A : ℝ) := by
    have : (nL : ℤ) = m₀ - A := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hnR_cast : (nR : ℝ) = (B : ℝ) - ((m₀ : ℝ) + 1) := by
    have : (nR : ℤ) = B - (m₀ + 1) := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hoff_cast : (offset : ℝ) = -(A : ℝ) := by
    have : (offset : ℤ) = -A := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  set x : ℝ := a + (A : ℝ)
  have hsub : ∑ m ∈ Finset.range M, Real.exp (-(a + (m : ℝ)) ^ 2 / L) ≤
      ∑ j ∈ Finset.range (nL + 2 + nR), Real.exp (-(x + (j : ℝ)) ^ 2 / L) := by
    have hshift : ∑ m ∈ Finset.range M, Real.exp (-(a + (m : ℝ)) ^ 2 / L) =
        ∑ j ∈ (Finset.range M).image (fun m => offset + m), Real.exp (-(x + (j : ℝ)) ^ 2 / L) := by
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hx_add : x + ((offset + m : ℕ) : ℝ) = a + (m : ℝ) := by
        dsimp only [x]; push_cast; linarith
      rw [hx_add]
    rw [hshift]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (Real.exp_pos _).le)
    intro j hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    have hm_lt : m < M := Finset.mem_range.mp hm
    have hM_le_B : (M : ℤ) ≤ B := le_max_left _ _
    have h1 : (offset : ℤ) = -A := Int.toNat_of_nonneg (by omega)
    have h2 : (nL : ℤ) = m₀ - A := Int.toNat_of_nonneg (by omega)
    have h3 : (nR : ℤ) = B - (m₀ + 1) := Int.toNat_of_nonneg (by omega)
    exact Finset.mem_range.mpr (by omega)
  have hsplit : ∑ j ∈ Finset.range (nL + 2 + nR), Real.exp (-(x + (j : ℝ)) ^ 2 / L) =
      (∑ j ∈ Finset.range nL, Real.exp (-(x + (j : ℝ)) ^ 2 / L)) +
      (Real.exp (-(x + (nL : ℝ)) ^ 2 / L) + Real.exp (-((x + (nL : ℝ)) + 1) ^ 2 / L)) +
      (∑ j ∈ Finset.range nR, Real.exp (-((x + (nL : ℝ) + 1) + (j : ℝ) + 1) ^ 2 / L)) := by
    rw [Finset.sum_range_add _ (nL + 2) nR, Finset.sum_range_add _ nL 2]
    have h2 : ∑ j ∈ Finset.range 2, Real.exp (-(x + ((nL + j : ℕ) : ℝ)) ^ 2 / L) =
        Real.exp (-(x + (nL : ℝ)) ^ 2 / L) + Real.exp (-((x + (nL : ℝ)) + 1) ^ 2 / L) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one]
      ring_nf
    have hR : ∑ j ∈ Finset.range nR, Real.exp (-(x + ((nL + 2 + j : ℕ) : ℝ)) ^ 2 / L) =
        ∑ j ∈ Finset.range nR, Real.exp (-((x + (nL : ℝ) + 1) + (j : ℝ) + 1) ^ 2 / L) :=
      Finset.sum_congr rfl fun j _ => by
        congr 2; push_cast; ring
    rw [h2, hR]
  have hx_nL : x + (nL : ℝ) = a + (m₀ : ℝ) := by dsimp only [x]; linarith
  have hI_L : ∑ j ∈ Finset.range nL, Real.exp (-(x + (j : ℝ)) ^ 2 / L) ≤
      ∫ u in x..(x + (nL : ℝ)), Real.exp (-u ^ 2 / L) :=
    gaussian_sum_left_le_integral hL nL (by linarith)
  have hI_M : Real.exp (-(x + (nL : ℝ)) ^ 2 / L) + Real.exp (-((x + (nL : ℝ)) + 1) ^ 2 / L) ≤
      1 + ∫ u in (x + (nL : ℝ))..((x + (nL : ℝ)) + 1), Real.exp (-u ^ 2 / L) :=
    gaussian_middle_two_le_one_add_integral hL
  have hI_R : ∑ j ∈ Finset.range nR, Real.exp (-((x + (nL : ℝ) + 1) + (j : ℝ) + 1) ^ 2 / L) ≤
      ∫ u in (x + (nL : ℝ) + 1)..((x + (nL : ℝ) + 1) + (nR : ℝ)), Real.exp (-u ^ 2 / L) :=
    gaussian_sum_right_le_integral hL (by linarith) nR
  have hcomb :
      (∫ u in x..(x + (nL : ℝ)), Real.exp (-u ^ 2 / L)) +
      (∫ u in (x + (nL : ℝ))..((x + (nL : ℝ)) + 1), Real.exp (-u ^ 2 / L)) +
      (∫ u in (x + (nL : ℝ) + 1)..((x + (nL : ℝ) + 1) + (nR : ℝ)), Real.exp (-u ^ 2 / L)) =
      ∫ u in x..((x + (nL : ℝ) + 1) + (nR : ℝ)), Real.exp (-u ^ 2 / L) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((gaussian_continuous L).intervalIntegrable (μ := volume) x (x + (nL : ℝ)))
      ((gaussian_continuous L).intervalIntegrable (μ := volume) (x + (nL : ℝ)) ((x + (nL : ℝ)) + 1))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((gaussian_continuous L).intervalIntegrable (μ := volume) x ((x + (nL : ℝ)) + 1))
      ((gaussian_continuous L).intervalIntegrable (μ := volume) ((x + (nL : ℝ)) + 1) ((x + (nL : ℝ) + 1) + (nR : ℝ)))
    rw [h1, h2]
  have hfull : ∫ u in x..((x + (nL : ℝ) + 1) + (nR : ℝ)), Real.exp (-u ^ 2 / L) ≤ Real.sqrt (Real.pi * L) := by
    have hrew : (fun u : ℝ => Real.exp (-u ^ 2 / L)) = fun u : ℝ => Real.exp (-(1 / L) * u ^ 2) := by
      ext u; congr 1; ring
    rw [hrew, intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) nL, Nat.cast_nonneg (α := ℝ) nR])]
    calc ∫ u in Set.Ioc x ((x + (nL : ℝ) + 1) + (nR : ℝ)), Real.exp (-(1 / L) * u ^ 2)
        ≤ ∫ u : ℝ, Real.exp (-(1 / L) * u ^ 2) :=
          setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / L))
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ = Real.sqrt (Real.pi / (1 / L)) := integral_gaussian (1 / L)
      _ = Real.sqrt (Real.pi * L) := by rw [one_div, div_inv_eq_mul]
  linarith [hsub, hsplit, hI_L, hI_M, hI_R, hcomb, hfull]

/-- Rescaled unit-step Gaussian sum bound on `[(k/2) L_δ, (1/2) L_δ]` for `0 < δ ≤ 1/2`:
`L_δ^{-1/2} ∑_{m=0}^N exp(-(V_m - k L_δ)² / L_δ) ≤ (log 2)^{-1/2} + √π`. -/
lemma subcritical_unit_step_gaussian_sum_le {k δ : ℝ} (hδ_pos : 0 < δ) (hδ_ub : δ ≤ 1 / 2) (N : ℕ) :
    (L_delta δ) ^ (-(1 / 2 : ℝ)) *
        ∑ m ∈ Finset.range (N + 1), Real.exp (-((k / 2 * L_delta δ + (m : ℝ)) - k * L_delta δ) ^ 2 / L_delta δ) ≤
      (Real.log 2) ^ (-(1 / 2 : ℝ)) + Real.sqrt Real.pi := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_ge : Real.log 2 ≤ L_delta δ := Real.log_le_log (by norm_num) ((le_div_iff₀ hδ_pos).mpr (by linarith))
  have hL_pos : 0 < L_delta δ := lt_of_lt_of_le hlog2_pos hL_ge
  have hsum_le : ∑ m ∈ Finset.range (N + 1),
      Real.exp (-((k / 2 * L_delta δ + (m : ℝ)) - k * L_delta δ) ^ 2 / L_delta δ) ≤ 1 + Real.sqrt (Real.pi * L_delta δ) :=
    (Finset.sum_congr rfl fun _ _ => by congr 2; ring).le.trans (integer_gaussian_sum_le hL_pos (-(k / 2) * L_delta δ) (N + 1))
  have hL_inv_le : (L_delta δ) ^ (-(1 / 2 : ℝ)) ≤ (Real.log 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hL_pos.le, Real.rpow_neg hlog2_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlog2_pos _) (Real.rpow_le_rpow hlog2_pos.le hL_ge (by norm_num))
  have hsqrt_cancel : (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.pi * L_delta δ) = Real.sqrt Real.pi := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow (L_delta δ), mul_left_comm, ← Real.rpow_add hL_pos]; norm_num
  have h1 := mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hL_pos.le (-(1 / 2 : ℝ)))
  linarith [h1, hL_inv_le, hsqrt_cancel,
    show (L_delta δ) ^ (-(1 / 2 : ℝ)) * (1 + Real.sqrt (Real.pi * L_delta δ)) =
      (L_delta δ) ^ (-(1 / 2 : ℝ)) + (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.pi * L_delta δ) by ring]

/-! ## 2. Shared Three-Region Decomposition & Region-2 Bound -/

private lemma exp_mul_L_delta_eq_rpow {α δ : ℝ} (hδ_pos : 0 < δ) :
    Real.exp (α * L_delta δ) = δ ^ (-α) := by
  unfold L_delta
  rw [mul_comm, ← Real.rpow_def_of_pos (one_div_pos.mpr hδ_pos),
    one_div, Real.inv_rpow hδ_pos.le, ← Real.rpow_neg hδ_pos.le]

/-- **3-Region Pointwise Majorization:**
For every `k ∈ (0, 1/2)`, `0 < δ ≤ 1/2`, and every real `w`, with
`N = ⌊(1/2 - k/2) L_δ⌋₊` and `V_m = (k/2) L_δ + m`:
`exp(2 k w) ≤ δ^{-k²} + ∑_{m=0}^N exp(2 k) exp(2 k V_m) 1_{V_m < w} + δ^{1/2 - k} exp(w)`. -/
lemma subcritical_pointwise_three_region {k δ w : ℝ}
    (hk_pos : 0 < k) (hk_lt : k < 1 / 2) (hδ_pos : 0 < δ) (hδ_ub : δ ≤ 1 / 2) :
    Real.exp (2 * k * w) ≤
      δ ^ (-(k ^ 2)) +
      (∑ m ∈ Finset.range (⌊(1 / 2 - k / 2) * L_delta δ⌋₊ + 1),
        if (k / 2) * L_delta δ + (m : ℝ) < w then
          Real.exp (2 * k) * Real.exp (2 * k * ((k / 2) * L_delta δ + (m : ℝ)))
        else 0) +
      δ ^ ((1 / 2 : ℝ) - k) * Real.exp w := by
  set L : ℝ := L_delta δ
  set N : ℕ := ⌊(1 / 2 - k / 2) * L⌋₊
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (N + 1),
      (if (k / 2) * L + (m : ℝ) < w then
        Real.exp (2 * k) * Real.exp (2 * k * ((k / 2) * L + (m : ℝ)))
      else 0) :=
    Finset.sum_nonneg fun m _ => by split_ifs <;> positivity
  have hterm1_nn : 0 ≤ δ ^ (-(k ^ 2)) := Real.rpow_nonneg hδ_pos.le _
  have hterm3_nn : 0 ≤ δ ^ ((1 / 2 : ℝ) - k) * Real.exp w := by positivity
  by_cases h1 : w ≤ (k / 2) * L
  · have hreg1 : Real.exp (2 * k * w) ≤ δ ^ (-(k ^ 2)) := by
      rw [← exp_mul_L_delta_eq_rpow hδ_pos]
      exact Real.exp_le_exp.mpr (by nlinarith)
    linarith
  · push Not at h1
    by_cases h2 : w ≤ (1 / 2 : ℝ) * L
    · set d : ℝ := w - (k / 2) * L
      have hd_pos : 0 < d := by dsimp only [d]; linarith
      have hd_le : d ≤ (1 / 2 - k / 2) * L := by dsimp only [d]; linarith
      set n : ℕ := ⌈d⌉₊
      have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hd_pos).ne'
      set m₀ : ℕ := n - 1
      have hm₀_cast : (m₀ : ℝ) + 1 = (n : ℝ) := by
        have : m₀ + 1 = n := Nat.sub_add_cancel hn_pos
        exact_mod_cast this
      have hm₀_lt_d : (m₀ : ℝ) < d := by
        by_contra hge; push Not at hge
        have hceil_le : n ≤ m₀ := Nat.ceil_le.mpr hge
        omega
      have hd_le_m₀1 : d ≤ (m₀ : ℝ) + 1 := by rw [hm₀_cast]; exact Nat.le_ceil d
      have hm₀_mem : m₀ ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hm₀_lt_d.le.trans hd_le)))
      have hVm₀_lt : (k / 2) * L + (m₀ : ℝ) < w := by dsimp only [d] at hm₀_lt_d; linarith
      have hw_le_Vm₀1 : w ≤ (k / 2) * L + (m₀ : ℝ) + 1 := by dsimp only [d] at hd_le_m₀1; linarith
      have hsingle : Real.exp (2 * k * w) ≤
          if (k / 2) * L + (m₀ : ℝ) < w then
            Real.exp (2 * k) * Real.exp (2 * k * ((k / 2) * L + (m₀ : ℝ)))
          else 0 := by
        simp only [hVm₀_lt, ↓reduceIte, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hle_sum := Finset.single_le_sum (s := Finset.range (N + 1))
        (f := fun (m : ℕ) => if (k / 2) * L + (m : ℝ) < w then
          Real.exp (2 * k) * Real.exp (2 * k * ((k / 2) * L + (m : ℝ))) else 0)
        (fun m _ => by split_ifs <;> positivity) hm₀_mem
      linarith
    · push Not at h2
      have hreg3 : Real.exp (2 * k * w) ≤ δ ^ ((1 / 2 : ℝ) - k) * Real.exp w := by
        have hδ_eq : δ ^ ((1 / 2 : ℝ) - k) = Real.exp (-((1 / 2 : ℝ) - k) * L) := by
          have := exp_mul_L_delta_eq_rpow (α := -((1 / 2 : ℝ) - k)) hδ_pos
          simpa using this.symm
        rw [hδ_eq, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      linarith

/-- Shared Region-2 bound for any tail probability `P : Set ℝ → ℝ` obeying Corollary 1.3 at `κ₀ = k / 2`. -/
private lemma subcritical_region2_sum_le {k δ C_2 : ℝ} (hk_lt : k < 1 / 2)
    (hδ_pos : 0 < δ) (hδ_ub : δ ≤ 1 / 2) (hC2 : 0 < C_2)
    (P : Set ℝ → ℝ)
    (hP_bd : ∀ V : ℝ, (k / 2) * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
      P {t | V < W_delta δ t} ≤ C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ)) :
    ∑ m ∈ Finset.range (⌊(1 / 2 - k / 2) * L_delta δ⌋₊ + 1),
        Real.exp (2 * k) * Real.exp (2 * k * ((k / 2) * L_delta δ + (m : ℝ))) *
          P {t | (k / 2) * L_delta δ + (m : ℝ) < W_delta δ t} ≤
      C_2 * Real.exp (2 * k) * ((Real.log 2) ^ (-(1 / 2 : ℝ)) + Real.sqrt Real.pi) * δ ^ (-(k ^ 2)) := by
  set N : ℕ := ⌊(1 / 2 - k / 2) * L_delta δ⌋₊
  set V : ℕ → ℝ := fun m => (k / 2) * L_delta δ + (m : ℝ)
  have hL_pos : 0 < L_delta δ := Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
  have hterm : ∀ m ∈ Finset.range (N + 1),
      Real.exp (2 * k) * Real.exp (2 * k * V m) * P {t | V m < W_delta δ t} ≤
        (C_2 * Real.exp (2 * k) * δ ^ (-(k ^ 2))) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(V m - k * L_delta δ) ^ 2 / L_delta δ)) := fun m hm => by
    have hm_le_R : (m : ℝ) ≤ (1 / 2 - k / 2) * L_delta δ :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans (Nat.floor_le (by nlinarith))
    have hP := hP_bd (V m) (by dsimp only [V]; linarith [Nat.cast_nonneg (α := ℝ) m]) (by dsimp only [V]; linarith)
    have halg := (subcritical_algebraic_identities k (V m) (L_delta δ) hL_pos).1
    have hexp_eq : Real.exp (2 * k * V m) * Real.exp (-(V m) ^ 2 / L_delta δ) =
        δ ^ (-(k ^ 2)) * Real.exp (-(V m - k * L_delta δ) ^ 2 / L_delta δ) := by
      rw [← Real.exp_add, show 2 * k * V m + -(V m) ^ 2 / L_delta δ = 2 * k * V m - (V m) ^ 2 / L_delta δ by ring,
        halg, sub_eq_add_neg, Real.exp_add, neg_div, exp_mul_L_delta_eq_rpow hδ_pos]
    calc Real.exp (2 * k) * Real.exp (2 * k * V m) * P {t | V m < W_delta δ t}
        ≤ Real.exp (2 * k) * Real.exp (2 * k * V m) *
            (C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(V m) ^ 2 / L_delta δ)) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = C_2 * Real.exp (2 * k) * (L_delta δ) ^ (-(1 / 2 : ℝ)) *
            (Real.exp (2 * k * V m) * Real.exp (-(V m) ^ 2 / L_delta δ)) := by ring
      _ = (C_2 * Real.exp (2 * k) * δ ^ (-(k ^ 2))) *
            ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(V m - k * L_delta δ) ^ 2 / L_delta δ)) := by rw [hexp_eq]; ring
  calc ∑ m ∈ Finset.range (N + 1), Real.exp (2 * k) * Real.exp (2 * k * V m) * P {t | V m < W_delta δ t}
      ≤ (C_2 * Real.exp (2 * k) * δ ^ (-(k ^ 2))) *
          ((L_delta δ) ^ (-(1 / 2 : ℝ)) *
            ∑ m ∈ Finset.range (N + 1), Real.exp (-(V m - k * L_delta δ) ^ 2 / L_delta δ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (C_2 * Real.exp (2 * k) * δ ^ (-(k ^ 2))) * ((Real.log 2) ^ (-(1 / 2 : ℝ)) + Real.sqrt Real.pi) :=
        mul_le_mul_of_nonneg_left (subcritical_unit_step_gaussian_sum_le hδ_pos hδ_ub N) (by positivity)
    _ = C_2 * Real.exp (2 * k) * ((Real.log 2) ^ (-(1 / 2 : ℝ)) + Real.sqrt Real.pi) * δ ^ (-(k ^ 2)) := by ring

private lemma rpow_region3_le {k δ : ℝ} (hδ_pos : 0 < δ) (hδ_ub : δ ≤ 1 / 2) :
    δ ^ ((1 / 2 : ℝ) - k) * δ ^ (-(1 / 4 : ℝ)) ≤ δ ^ (-(k ^ 2)) := by
  rw [← Real.rpow_add hδ_pos]
  have hexp : (1 / 2 : ℝ) - k + -(1 / 4 : ℝ) = (k - 1 / 2) ^ 2 + -(k ^ 2) := by ring
  rw [hexp, Real.rpow_add hδ_pos]
  calc δ ^ ((k - 1 / 2) ^ 2) * δ ^ (-(k ^ 2))
      ≤ 1 * δ ^ (-(k ^ 2)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_one hδ_pos.le (by linarith) (sq_nonneg _))
          (Real.rpow_nonneg hδ_pos.le _)
    _ = δ ^ (-(k ^ 2)) := one_mul _

private lemma zeta_ne_zero_right_of_half {δ t : ℝ} (hRH : RiemannHypothesis) (hδ : 0 < δ) :
    riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro h0
  by_cases hre1 : 1 / 2 + δ < 1
  · have hnt : Zeta23.IsNontrivialZero (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      ⟨h0, by simp; linarith, by simp; linarith⟩
    have hre := riemannHypothesis_imp_nontrivialZero_re_half hRH _ hnt
    simp at hre; linarith
  · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))

private lemma exp_W_delta_eq_inv {δ t : ℝ} (hRH : RiemannHypothesis) (hδ : 0 < δ) :
    Real.exp (W_delta δ t) = ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ :=
  Real.exp_log (inv_pos.mpr (norm_pos_iff.mpr (zeta_ne_zero_right_of_half hRH hδ)))

private lemma norm_zeta_rpow_eq_exp_W_delta {k δ t : ℝ} (hRH : RiemannHypothesis) (hδ : 0 < δ) :
    ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) =
      Real.exp (2 * k * W_delta δ t) := by
  have hpos : 0 < ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (zeta_ne_zero_right_of_half hRH hδ)
  rw [Real.rpow_def_of_pos hpos, W_delta_eq_neg_log]; congr 1; ring

private lemma sum_zeroMult_eq_Ncount (T : ℝ) :
    ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) =
      (Zeta23.Ncount T (2 * T) : ℝ) := by
  unfold Zeta23.Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]
  push_cast; rfl

private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) {S : Set ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    IntegrableOn (fun t => ∑ i ∈ s, f i t) S volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {S : Set ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    ∫ t in S, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in S, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_aux s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-! ## 3. Corollary 1.4 — Subcritical `0 < k < 1/2` Continuous & Discrete Horizontal Moments -/

/-- **Corollary 1.4(1) (Subcritical `0 < k < 1/2` Continuous Negative Moment):**
Under `RiemannHypothesis`, for every `c > 0`, there exists **`T_3(c) ≥ 100` strictly independent
of `k`**, such that for every `k ∈ (0, 1/2)`, there exists `C_3(c, k) > 0` such that uniformly
for all `T ≥ T_3` and all `c / log T ≤ δ ≤ 1/2`:
`(1 / T) * ∫ t in T..(2 * T), ‖ζ(1/2 + δ + i t)‖ ^ (-(2 * k)) ≤ C_3 * δ ^ (-(k ^ 2))`. -/
theorem f141_corollary4_subcritical_cont {c : ℝ} (hc : 0 < c) :
    ∃ T_3 : ℝ, (100 : ℝ) ≤ T_3 ∧
      ∀ {k : ℝ}, 0 < k → k < 1 / 2 → ∃ C_3 : ℝ, 0 < C_3 ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T_3 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          (1 / T) * ∫ t in T..(2 * T),
              ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
            C_3 * δ ^ (-(k ^ 2))) := by
  obtain ⟨C_1, T_1, hC1, hT1, hthm1⟩ := f141_theorem1_micro_window_cont hc
  obtain ⟨T_2, hT2, hcor2⟩ := f141_corollary2_endpoint_kappa_half_cont hc
  set T_3 : ℝ := max T_1 T_2
  refine ⟨T_3, hT1.trans (le_max_left _ _), fun {k} hk_pos hk_lt => ?_⟩
  obtain ⟨C_2, hC2, hcor2_k⟩ := hcor2 (κ₀ := k / 2) (by linarith) (by linarith)
  set G : ℝ := (Real.log 2) ^ (-(1 / 2 : ℝ)) + Real.sqrt Real.pi
  set C_3 : ℝ := 1 + C_2 * Real.exp (2 * k) * G + C_1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hG_pos : 0 < G := by dsimp only [G]; positivity
  refine ⟨C_3, by dsimp only [C_3]; positivity, fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  have hT1_le : T_1 ≤ T := (le_max_left _ _).trans hT
  have hT2_le : T_2 ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := by linarith [hT1.trans hT1_le]
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc (Real.log_pos (by linarith [hT1.trans hT1_le]))) hδ_lo
  set N : ℕ := ⌊(1 / 2 - k / 2) * L_delta δ⌋₊
  set V : ℕ → ℝ := fun m => (k / 2) * L_delta δ + (m : ℝ)
  have hcont_inv : ContinuousOn (fun t : ℝ => ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹)
      (Set.Icc T (2 * T)) :=
    (continuousOn_zeta_line hT_pos).norm.inv₀ fun _ _ => norm_ne_zero_iff.mpr (zeta_ne_zero_right_of_half hRH hδ_pos)
  have hcont_W : ContinuousOn (W_delta δ) (Set.Icc T (2 * T)) :=
    hcont_inv.log fun _ _ => (inv_pos.mpr (norm_pos_iff.mpr (zeta_ne_zero_right_of_half hRH hδ_pos))).ne'
  have hcont_lhs : ContinuousOn (fun t : ℝ => ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)))
      (Set.Icc T (2 * T)) :=
    (continuousOn_zeta_line hT_pos).norm.rpow_const fun _ _ => Or.inl (norm_ne_zero_iff.mpr (zeta_ne_zero_right_of_half hRH hδ_pos))
  let W_ext : ℝ → ℝ := Set.indicator (Set.Icc T (2 * T)) (W_delta δ)
  have hmeas_W : Measurable W_ext := measurable_indicator_of_continuousOn_Icc hcont_W
  let slice : ℕ → ℝ → ℝ := fun m t =>
    Set.indicator {t : ℝ | V m < W_ext t} (fun _ => Real.exp (2 * k) * Real.exp (2 * k * V m)) t
  have hslice_int : ∀ m : ℕ, IntegrableOn (slice m) (Set.Icc T (2 * T)) volume := fun m =>
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator (measurableSet_lt measurable_const hmeas_W)
  have hslice_eval : ∀ m : ℕ,
      (1 / T) * ∫ t in Set.Icc T (2 * T), slice m t =
        Real.exp (2 * k) * Real.exp (2 * k * V m) * P_cont T {t | V m < W_delta δ t} := fun m => by
    have hinter : Set.Icc T (2 * T) ∩ {t : ℝ | V m < W_ext t} =
        {t ∈ Set.Icc T (2 * T) | t ∈ {t : ℝ | V m < W_delta δ t}} := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨ht, hlt⟩ => ⟨ht, by simpa [W_ext, Set.indicator_of_mem ht] using hlt⟩,
        fun ⟨ht, hlt⟩ => ⟨ht, by simpa [W_ext, Set.indicator_of_mem ht] using hlt⟩⟩
    unfold slice P_cont
    rw [setIntegral_indicator (measurableSet_lt measurable_const hmeas_W), setIntegral_const, smul_eq_mul, Measure.real, hinter]; ring
  have hconst_int : IntegrableOn (fun _ : ℝ => δ ^ (-(k ^ 2))) (Set.Icc T (2 * T)) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hsum_int : IntegrableOn (fun t => ∑ m ∈ Finset.range (N + 1), slice m t) (Set.Icc T (2 * T)) volume :=
    integrableOn_finset_sum_aux _ _ fun m _ => hslice_int m
  have hint12 : IntegrableOn (fun t : ℝ => δ ^ (-(k ^ 2)) + ∑ m ∈ Finset.range (N + 1), slice m t)
      (Set.Icc T (2 * T)) volume := hconst_int.add hsum_int
  have hint_le :
      ∫ t in Set.Icc T (2 * T), ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
        ∫ t in Set.Icc T (2 * T), (δ ^ (-(k ^ 2)) + (∑ m ∈ Finset.range (N + 1), slice m t) +
            δ ^ ((1 / 2 : ℝ) - k) * ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) := by
    refine setIntegral_mono_on hcont_lhs.integrableOn_Icc
      (hint12.add (hcont_inv.integrableOn_Icc.const_mul _)) measurableSet_Icc fun t ht => ?_
    rw [norm_zeta_rpow_eq_exp_W_delta hRH hδ_pos]
    have hpt := subcritical_pointwise_three_region (w := W_delta δ t) hk_pos hk_lt hδ_pos hδ_ub
    rw [exp_W_delta_eq_inv hRH hδ_pos] at hpt
    have hsum_eq : (∑ m ∈ Finset.range (N + 1),
          if V m < W_delta δ t then Real.exp (2 * k) * Real.exp (2 * k * V m) else 0) =
        ∑ m ∈ Finset.range (N + 1), slice m t :=
      Finset.sum_congr rfl fun m _ => by
        dsimp only [slice]; rw [Set.indicator_apply]; simp only [Set.mem_ofPred_eq, W_ext, Set.indicator_of_mem ht]
    change Real.exp (2 * k * W_delta δ t) ≤
      δ ^ (-(k ^ 2)) + (∑ m ∈ Finset.range (N + 1), slice m t) +
        δ ^ ((1 / 2 : ℝ) - k) * ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹
    rw [← hsum_eq]; exact hpt
  have hrhs_split :
      (1 / T) * ∫ t in Set.Icc T (2 * T), (δ ^ (-(k ^ 2)) + (∑ m ∈ Finset.range (N + 1), slice m t) +
            δ ^ ((1 / 2 : ℝ) - k) * ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) =
        δ ^ (-(k ^ 2)) +
        (∑ m ∈ Finset.range (N + 1), Real.exp (2 * k) * Real.exp (2 * k * V m) * P_cont T {t | V m < W_delta δ t}) +
        δ ^ ((1 / 2 : ℝ) - k) * I_neg_half δ T := by
    rw [integral_add hint12 (hcont_inv.integrableOn_Icc.const_mul (δ ^ ((1 / 2 : ℝ) - k))),
      integral_add hconst_int hsum_int, setIntegral_finset_sum_aux _ _ (fun m _ => hslice_int m),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, show 2 * T - T = T by ring, ENNReal.toReal_ofReal hT_pos.le,
      mul_add, mul_add, Finset.mul_sum]
    have hI_eq : ∫ t in Set.Icc T (2 * T), ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ =
        ∫ t in T..(2 * T), ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ := by
      rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T), integral_Icc_eq_integral_Ioc]
    rw [show (1 / T) * (T * δ ^ (-(k ^ 2))) = δ ^ (-(k ^ 2)) by field_simp [hT_pos.ne'],
      Finset.sum_congr rfl fun m _ => hslice_eval m,
      show (1 / T) * (δ ^ ((1 / 2 : ℝ) - k) * ∫ t in Set.Icc T (2 * T),
        ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) =
        δ ^ ((1 / 2 : ℝ) - k) * I_neg_half δ T by unfold I_neg_half; rw [hI_eq]; ring]
  have hreg2_le := subcritical_region2_sum_le hk_lt hδ_pos hδ_ub hC2 (P_cont T)
    (fun _V hlo hhi => hcor2_k hRH hT2_le hδ_lo hδ_ub hlo hhi)
  have hreg3_le : δ ^ ((1 / 2 : ℝ) - k) * I_neg_half δ T ≤ C_1 * δ ^ (-(k ^ 2)) :=
    (mul_le_mul_of_nonneg_left (hthm1 hRH hT1_le hδ_lo hδ_ub) (Real.rpow_nonneg hδ_pos.le _)).trans
      ((by ring : δ ^ ((1 / 2 : ℝ) - k) * (C_1 * δ ^ (-(1 / 4 : ℝ))) =
        C_1 * (δ ^ ((1 / 2 : ℝ) - k) * δ ^ (-(1 / 4 : ℝ)))).le.trans
        (mul_le_mul_of_nonneg_left (rpow_region3_le hδ_pos hδ_ub) hC1.le))
  rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T), ← integral_Icc_eq_integral_Ioc]
  have hcomb := (mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ 1 / T)).trans_eq hrhs_split
  linarith [hcomb, hreg2_le, hreg3_le,
    show δ ^ (-(k ^ 2)) + C_2 * Real.exp (2 * k) * G * δ ^ (-(k ^ 2)) + C_1 * δ ^ (-(k ^ 2)) =
      C_3 * δ ^ (-(k ^ 2)) by dsimp only [C_3]; ring]

/-- **Corollary 1.4(2) (Subcritical `0 < k < 1/2` Discrete Horizontal Negative Moment):**
Under `RiemannHypothesis` alone (multiplicity-weighted, zero simplicity or spacing hypotheses),
for every `c > 0`, there exists **`T_3(c) ≥ 100` strictly independent of `k`**, such that for
every `k ∈ (0, 1/2)`, there exists `C_3(c, k) > 0` such that uniformly for all `T ≥ T_3` and all
`c / log T ≤ δ ≤ 1/2`:
`∑_{T < γ ≤ 2T} m(ρ) * ‖ζ(1/2 + δ + i γ)‖ ^ (-(2 * k)) ≤ C_3 * T * log T * δ ^ (-(k ^ 2))`. -/
theorem f141_corollary4_subcritical_disc {c : ℝ} (hc : 0 < c) :
    ∃ T_3 : ℝ, (100 : ℝ) ≤ T_3 ∧
      ∀ {k : ℝ}, 0 < k → k < 1 / 2 → ∃ C_3 : ℝ, 0 < C_3 ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T_3 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
              (Zeta23.zeroMult ρ : ℝ) *
                ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
            C_3 * T * Real.log T * δ ^ (-(k ^ 2))) := by
  obtain ⟨C_1, T_1, hC1, hT1, hthm1⟩ := f141_theorem1_micro_window_disc hc
  obtain ⟨T_2, hT2, hcor2⟩ := f141_corollary2_endpoint_kappa_half_disc hc
  obtain ⟨T_Nlo, _, hNlo⟩ := Ncount_lower_bound_of_RvM
  obtain ⟨T_Nhi, _, hNhi⟩ := LargeLambda.Ncount_upper_bound_of_RvM
  set T_3 : ℝ := max (max T_1 T_2) (max T_Nlo T_Nhi)
  refine ⟨T_3, hT1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun {k} hk_pos hk_lt => ?_⟩
  obtain ⟨C_2, hC2, hcor2_k⟩ := hcor2 (κ₀ := k / 2) (by linarith) (by linarith)
  set G : ℝ := (Real.log 2) ^ (-(1 / 2 : ℝ)) + Real.sqrt Real.pi
  set C_3 : ℝ := 1 + C_2 * Real.exp (2 * k) * G + C_1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hG_pos : 0 < G := by dsimp only [G]; positivity
  refine ⟨C_3, by dsimp only [C_3]; positivity, fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  have hT1_le : T_1 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT2_le : T_2 ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTNlo_le : T_Nlo ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTNhi_le : T_Nhi ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT_pos : 0 < T := by linarith [hT1.trans hT1_le]
  have hlog_pos : 0 < Real.log T := Real.log_pos (by linarith [hT1.trans hT1_le])
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hlog_pos) hδ_lo
  have hN_pos : (0 : ℝ) < (Zeta23.Ncount T (2 * T) : ℝ) :=
    lt_of_lt_of_le (by positivity) (hNlo hTNlo_le)
  have hN_ub : (Zeta23.Ncount T (2 * T) : ℝ) ≤ T * Real.log T := hNhi hTNhi_le
  set N : ℕ := ⌊(1 / 2 - k / 2) * L_delta δ⌋₊
  set V : ℕ → ℝ := fun m => (k / 2) * L_delta δ + (m : ℝ)
  have hsum_le :
      (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) *
          ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
        (Zeta23.Ncount T (2 * T) : ℝ) * δ ^ (-(k ^ 2)) +
        (Zeta23.Ncount T (2 * T) : ℝ) *
          (∑ m ∈ Finset.range (N + 1),
            Real.exp (2 * k) * Real.exp (2 * k * V m) * P_disc T {t | V m < W_delta δ t}) +
        δ ^ ((1 / 2 : ℝ) - k) * M_neg_half_hor T δ := by
    have hpt_sum :
        (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) *
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
          ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
            ((Zeta23.zeroMult ρ : ℝ) * δ ^ (-(k ^ 2)) +
             (∑ m ∈ Finset.range (N + 1), (Zeta23.zeroMult ρ : ℝ) *
                (if V m < W_delta δ ρ.im then Real.exp (2 * k) * Real.exp (2 * k * V m) else 0)) +
             (Zeta23.zeroMult ρ : ℝ) * (δ ^ ((1 / 2 : ℝ) - k) *
                ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹)) := by
      refine Finset.sum_le_sum fun ρ _ => ?_
      rw [norm_zeta_rpow_eq_exp_W_delta hRH hδ_pos]
      have hpt := subcritical_pointwise_three_region (w := W_delta δ ρ.im) hk_pos hk_lt hδ_pos hδ_ub
      rw [exp_W_delta_eq_inv hRH hδ_pos] at hpt
      have hmul := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg (Zeta23.zeroMult ρ))
      rw [mul_add, mul_add, Finset.mul_sum] at hmul; exact hmul
    have ht1 : ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) * δ ^ (-(k ^ 2)) =
        (Zeta23.Ncount T (2 * T) : ℝ) * δ ^ (-(k ^ 2)) := by rw [← Finset.sum_mul, sum_zeroMult_eq_Ncount]
    have ht2 :
        (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, ∑ m ∈ Finset.range (N + 1),
            (Zeta23.zeroMult ρ : ℝ) *
              (if V m < W_delta δ ρ.im then Real.exp (2 * k) * Real.exp (2 * k * V m) else 0)) =
          (Zeta23.Ncount T (2 * T) : ℝ) * ∑ m ∈ Finset.range (N + 1),
              Real.exp (2 * k) * Real.exp (2 * k * V m) * P_disc T {t | V m < W_delta δ t} := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hfilt : (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) *
              (if V m < W_delta δ ρ.im then Real.exp (2 * k) * Real.exp (2 * k * V m) else 0)) =
            (Real.exp (2 * k) * Real.exp (2 * k * V m)) *
              ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset.filter (fun ρ => V m < W_delta δ ρ.im),
                (Zeta23.zeroMult ρ : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hfilt]; unfold P_disc; simp only [Set.mem_ofPred_eq]; field_simp [hN_pos.ne']
    have ht3 :
        (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset, (Zeta23.zeroMult ρ : ℝ) *
            (δ ^ ((1 / 2 : ℝ) - k) * ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖⁻¹)) =
          δ ^ ((1 / 2 : ℝ) - k) * M_neg_half_hor T δ := by
      unfold M_neg_half_hor; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ht1, ht2, ht3] at hpt_sum; exact hpt_sum
  have hreg2_le := subcritical_region2_sum_le hk_lt hδ_pos hδ_ub hC2 (P_disc T)
    (fun _V hlo hhi => hcor2_k hRH hT2_le hδ_lo hδ_ub hlo hhi)
  have hreg3_le : δ ^ ((1 / 2 : ℝ) - k) * M_neg_half_hor T δ ≤ C_1 * T * Real.log T * δ ^ (-(k ^ 2)) :=
    (mul_le_mul_of_nonneg_left (hthm1 hRH hT1_le hδ_lo hδ_ub) (Real.rpow_nonneg hδ_pos.le _)).trans
      ((by ring : δ ^ ((1 / 2 : ℝ) - k) * (C_1 * T * Real.log T * δ ^ (-(1 / 4 : ℝ))) =
        (C_1 * T * Real.log T) * (δ ^ ((1 / 2 : ℝ) - k) * δ ^ (-(1 / 4 : ℝ)))).le.trans
        ((mul_le_mul_of_nonneg_left (rpow_region3_le hδ_pos hδ_ub) (by positivity)).trans_eq (by ring)))
  have h1_le : (Zeta23.Ncount T (2 * T) : ℝ) * δ ^ (-(k ^ 2)) ≤ T * Real.log T * δ ^ (-(k ^ 2)) :=
    mul_le_mul_of_nonneg_right hN_ub (Real.rpow_nonneg hδ_pos.le _)
  have h2_le :
      (Zeta23.Ncount T (2 * T) : ℝ) * (∑ m ∈ Finset.range (N + 1),
          Real.exp (2 * k) * Real.exp (2 * k * V m) * P_disc T {t | V m < W_delta δ t}) ≤
        C_2 * Real.exp (2 * k) * G * T * Real.log T * δ ^ (-(k ^ 2)) :=
    ((mul_le_mul_of_nonneg_left hreg2_le hN_pos.le).trans
      (mul_le_mul_of_nonneg_right hN_ub (by positivity))).trans_eq (by ring)
  linarith [hsum_le, h1_le, h2_le, hreg3_le,
    show T * Real.log T * δ ^ (-(k ^ 2)) + C_2 * Real.exp (2 * k) * G * T * Real.log T * δ ^ (-(k ^ 2)) +
      C_1 * T * Real.log T * δ ^ (-(k ^ 2)) = C_3 * T * Real.log T * δ ^ (-(k ^ 2)) by dsimp only [C_3]; ring]

/-- **Corollary 1.4(3) (Subcritical `0 < k < 1/2` Weighted Discrete Horizontal Moment):**
Under `RiemannHypothesis`, for every `c > 0`, there exists **`T_3(c) ≥ 100` strictly independent
of `k`**, such that for every `k ∈ (0, 1/2)`, there exists `C_3(c, k) > 0` such that uniformly
for all `T ≥ T_3` and all `c / log T ≤ δ ≤ 1/2`:
`δ ^ (2 * k) * ∑_{T < γ ≤ 2T} m(ρ) * ‖ζ(1/2 + δ + i γ)‖ ^ (-(2 * k)) ≤ C_3 * T * log T * δ ^ (2 * k - k ^ 2)`.
At `δ = c / log T`, the right-hand side scales as `T * (log T) ^ ((k - 1) ^ 2)` (matching Gonek/HLZ). -/
theorem f141_corollary4_subcritical_Jhor {c : ℝ} (hc : 0 < c) :
    ∃ T_3 : ℝ, (100 : ℝ) ≤ T_3 ∧
      ∀ {k : ℝ}, 0 < k → k < 1 / 2 → ∃ C_3 : ℝ, 0 < C_3 ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T_3 ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 →
          δ ^ (2 * k) * (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
              (Zeta23.zeroMult ρ : ℝ) *
                ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k))) ≤
            C_3 * T * Real.log T * δ ^ (2 * k - k ^ 2)) := by
  obtain ⟨T_3, hT3, hdisc⟩ := f141_corollary4_subcritical_disc hc
  refine ⟨T_3, hT3, fun {k} hk_pos hk_lt => ?_⟩
  obtain ⟨C_3, hC3, hbd⟩ := hdisc hk_pos hk_lt
  refine ⟨C_3, hC3, fun hRH {T δ} hT hδ_lo hδ_ub => ?_⟩
  have hLT_pos : 0 < L_T T := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lo
  have h1 := mul_le_mul_of_nonneg_left (hbd hRH hT hδ_lo hδ_ub) (Real.rpow_nonneg hδ_pos.le (2 * k))
  have hpow : δ ^ (2 * k) * δ ^ (-(k ^ 2)) = δ ^ (2 * k - k ^ 2) := by
    rw [← Real.rpow_add hδ_pos, sub_eq_add_neg]
  calc δ ^ (2 * k) * (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) *
            ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * k)))
      ≤ δ ^ (2 * k) * (C_3 * T * Real.log T * δ ^ (-(k ^ 2))) := h1
    _ = C_3 * T * Real.log T * (δ ^ (2 * k) * δ ^ (-(k ^ 2))) := by ring
    _ = C_3 * T * Real.log T * δ ^ (2 * k - k ^ 2) := by rw [hpow]

end

/-! ## Concrete Non-Vacuity Witness -/
/-- Non-vacuity witness: Corollary 1.4 (`c = 1, k = 1/4`) + Gonek/HLZ exponent identity. -/
example : (∃ T_3 C_3 : ℝ, (100 : ℝ) ≤ T_3 ∧ 0 < C_3) ∧ (∃ T_3d C_3d : ℝ, (100 : ℝ) ≤ T_3d ∧ 0 < C_3d) ∧
    (∃ T_3j C_3j : ℝ, (100 : ℝ) ≤ T_3j ∧ 0 < C_3j) ∧
    (1 - (2 * (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 2) = ((1 / 4 : ℝ) - 1) ^ 2) := by
  obtain ⟨T_3, hT3, hc⟩ := f141_corollary4_subcritical_cont (c := 1) one_pos
  obtain ⟨C_3, hC3, _⟩ := hc (k := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨T_3d, hT3d, hd⟩ := f141_corollary4_subcritical_disc (c := 1) one_pos
  obtain ⟨C_3d, hC3d, _⟩ := hd (k := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨T_3j, hT3j, hj⟩ := f141_corollary4_subcritical_Jhor (c := 1) one_pos
  obtain ⟨C_3j, hC3j, _⟩ := hj (k := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨⟨T_3, C_3, hT3, hC3⟩, ⟨T_3d, C_3d, hT3d, hC3d⟩, ⟨T_3j, C_3j, hT3j, hC3j⟩,
    (subcritical_algebraic_identities (1 / 4) 1 2 (by norm_num)).2.2⟩

end MicroWindow.Main
