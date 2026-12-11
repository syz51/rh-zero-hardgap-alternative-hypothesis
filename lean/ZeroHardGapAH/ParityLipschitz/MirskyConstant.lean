/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Order
import ZeroHardGapAH.ParityLipschitz.MirskyEulerProduct

set_option autoImplicit false

/-!
# Mirsky Discrepancy Constant `M_sqf = 6/π² - P₂ > 285/1000` & `O(X^{-1/3} log X)` Asymptotics

Pure-Mathlib, 100% `Tao15`-free and `TT25`-free completion of Mirsky (1949):
1. `abs_moebius_inv_sq_sum_sub_six_div_pi_sq_le`: `|∑_{d=1}^Z μ(d)/d² - 6/π²| ≤ 1 / Z` via
   Mathlib's `hasSum_zeta_two` and Dirichlet convolution `μ * ζ = 1`.
2. `mirsky_sqf_pair_asymptotic_error`, `sqf_single_asymptotic_error`, and
   `mirsky_sqf_pair_explicit_cube_root_bound`: quantitative `O(X^{-1/3} log X)` Mirsky (1949)
   2-point correlation theorem for every `Squarefree h`.
3. `mirskyP2_lt_322926` & `M_sqf_gt_285_div_1000`: rigorous kernel-verified lower bound
   `M_sqf = 6 / π² - ∏_p (1 - 2 / p²) > 285 / 1000` (exact value `≈ 0.285293`, zero `native_decide`).
-/

namespace ZeroHardGapAH.ParityLipschitz

open scoped BigOperators Topology
open Finset Filter

/-- Exact Mirsky squarefree-parity discrepancy constant `M_sqf = 6 / π² - P₂`. -/
noncomputable def M_sqf : ℝ := 6 / Real.pi ^ 2 - mirskyP2

/-! ## Section 1: Single-Point Möbius Series Convergence `∑ μ(d)/d² = 6/π²` -/

/-- Single-point Möbius inverse-square convergence `|∑_{d=1}^Z μ(d)/d² - 6/π²| ≤ 1 / Z`. -/
theorem abs_moebius_inv_sq_sum_sub_six_div_pi_sq_le {Z : ℕ} (hZ : 1 ≤ Z) :
    |(∑ d ∈ Finset.Icc 1 Z, (mu d : ℝ) / ((d : ℝ) ^ 2)) - 6 / Real.pi ^ 2| ≤ 1 / (Z : ℝ) := by
  let S_mu : ℕ → ℝ := fun N => ∑ d ∈ Finset.Icc 1 N, (mu d : ℝ) / ((d : ℝ) ^ 2)
  let S_2 : ℕ → ℝ := fun N => ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2)
  have hS2_tendsto : Tendsto S_2 atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have hhas := hasSum_zeta_two.tendsto_sum_nat
    have hshift : ∀ N : ℕ, S_2 N = ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / ((k : ℝ) ^ 2) := by
      intro N
      have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
      rw [h0, zero_add]
    have hfun : S_2 = fun N => ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / ((k : ℝ) ^ 2) := funext hshift
    rw [hfun]
    exact hhas.comp (tendsto_add_atTop_nat 1)
  have hprod_err : ∀ N : ℕ, 1 ≤ N → |S_mu N * S_2 N - 1| ≤ 8 / (Real.sqrt (N : ℝ)) := by
    intro N hN
    have hexp : S_mu N * S_2 N =
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N), (mu p.1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) := by
      unfold S_mu S_2
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    let P_le := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N)
    let P_gt := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ¬ p.1 * p.2 ≤ N)
    have hle_eq_one : ∑ p ∈ P_le, (mu p.1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) = 1 := by
      have hfib : ∑ p ∈ P_le, (mu p.1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) =
          ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ P_le.filter (fun p => p.1 * p.2 = m),
            (mu p.1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)]
        intro p hp
        simp only [P_le, mem_filter, mem_product, mem_Icc] at hp ⊢
        exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
      rw [hfib, Finset.sum_eq_single 1]
      · have hf1 : P_le.filter (fun p => p.1 * p.2 = 1) = {(1, 1)} := by
          ext ⟨a, b⟩
          simp only [P_le, mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, hm⟩; exact mul_eq_one.mp hm
          · rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨⟨le_rfl, hN⟩, ⟨le_rfl, hN⟩⟩, hN⟩, by norm_num⟩
        rw [hf1, Finset.sum_singleton]; simp [mu]
      · intro m hm hm1
        simp only [mem_Icc] at hm
        have hbij : ∑ p ∈ P_le.filter (fun p => p.1 * p.2 = m),
              (mu p.1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) =
            ((∑ x ∈ Nat.divisorsAntidiagonal m,
                ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 : ℤ) : ℝ) /
              ((m : ℝ) ^ 2) := by
          push_cast
          rw [Finset.sum_div]
          refine Finset.sum_bij (fun p _ => p) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [mem_filter, P_le, Nat.mem_divisorsAntidiagonal] at hp ⊢
            exact ⟨hp.2, by omega⟩
          · intro _ _ _ _ h; exact h
          · intro ⟨a, b⟩ hab
            rw [Nat.mem_divisorsAntidiagonal] at hab
            have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hab; omega)
            have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hab; omega)
            have haN : a ≤ N := le_trans (Nat.le_of_dvd (by omega) ⟨b, hab.1.symm⟩) hm.2
            have hbN : b ≤ N := le_trans (Nat.le_of_dvd (by omega) ⟨a, by linarith⟩) hm.2
            refine ⟨(a, b), ?_, rfl⟩
            simp only [P_le, mem_filter, mem_product, mem_Icc]
            exact ⟨⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, hab.1.symm ▸ hm.2⟩, hab.1⟩
          · intro ⟨a, b⟩ hp
            simp only [P_le, mem_filter, mem_product, mem_Icc] at hp
            have hb0 : b ≠ 0 := by omega
            have hmul : (a : ℝ) * (b : ℝ) = (m : ℝ) := by exact_mod_cast hp.2
            have hzeta : ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) b : ℝ) = 1 := by
              simp [ArithmeticFunction.zeta_apply, hb0]
            rw [hzeta, mul_one, ← hmul, mul_pow]
            rfl
        rw [hbij]
        have hconv : (∑ x ∈ Nat.divisorsAntidiagonal m,
              ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
            (1 : ArithmeticFunction ℤ) m := by
          rw [← ArithmeticFunction.mul_apply, ArithmeticFunction.moebius_mul_coe_zeta]
        rw [hconv, ArithmeticFunction.one_apply, ite_eq_right hm1]; simp
      · intro hnot; exact absurd (mem_Icc.mpr ⟨le_rfl, hN⟩) hnot
    rw [hexp, ← Finset.sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ => p.1 * p.2 ≤ N)]
    change |(∑ p ∈ P_le, _) + (∑ p ∈ P_gt, _) - 1| ≤ _
    rw [hle_eq_one, add_sub_cancel_left]
    let K := Nat.sqrt N
    have hK_pos : 1 ≤ K := by
      have : 1 ≤ Nat.sqrt 1 := by norm_num
      exact le_trans this (Nat.sqrt_le_sqrt hN)
    have hPgt_sub : P_gt ⊆
        (Finset.Icc (K + 1) N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Icc (K + 1) N) := by
      intro ⟨a, b⟩ h
      simp only [P_gt, mem_filter, mem_product, mem_Icc, mem_union] at h ⊢
      by_cases ha : a ≤ K
      · refine Or.inr ⟨h.1.1, ⟨?_, h.1.2.2⟩⟩
        by_contra hb
        have hble : b ≤ K := by omega
        have hprod : a * b ≤ K * K := Nat.mul_le_mul ha hble
        have hsq : K * K ≤ N := Nat.sqrt_le N
        omega
      · exact Or.inl ⟨⟨by omega, h.1.1.2⟩, h.1.2⟩
    have hK_bound : (1 : ℝ) / (K : ℝ) ≤ 2 / Real.sqrt (N : ℝ) := by
      have hK1 : Real.sqrt (N : ℝ) < (K : ℝ) + 1 := by
        have hlt : N < (K + 1) * (K + 1) := Nat.lt_succ_sqrt N
        have hR : (N : ℝ) < ((K : ℝ) + 1) ^ 2 := by
          have : (N : ℝ) < (((K + 1) * (K + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
          push_cast at this; nlinarith
        have hnn : 0 ≤ (K : ℝ) + 1 := by positivity
        rw [← Real.sqrt_sq hnn]
        exact Real.sqrt_lt_sqrt (Nat.cast_nonneg N) hR
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      have h2K : Real.sqrt (N : ℝ) ≤ 2 * (K : ℝ) := by linarith
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
      linarith
    calc |∑ p ∈ P_gt, (mu p.1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))|
        ≤ ∑ p ∈ P_gt, (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
          have hden : (0 : ℝ) ≤ ((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2) := by positivity
          rw [abs_div, abs_of_nonneg hden]
          exact div_le_div_of_nonneg_right (abs_mu_le_one p.1) hden
      _ ≤ ∑ p ∈ ((Finset.Icc (K + 1) N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Icc (K + 1) N)),
            (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hPgt_sub (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ (Finset.Icc (K + 1) N ×ˢ Finset.Icc 1 N), (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))) +
          (∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc (K + 1) N), (1 : ℝ) / (((p.1 : ℝ) ^ 2) * ((p.2 : ℝ) ^ 2))) :=
          sum_union_le_add _ _ (fun _ _ => by positivity)
      _ ≤ (1 / (K : ℝ)) * 2 + 2 * (1 / (K : ℝ)) := by
          have hfac : ∀ A B : Finset ℕ,
              ∑ d ∈ (A ×ˢ B), (1 : ℝ) / (((d.1 : ℝ) ^ 2) * ((d.2 : ℝ) ^ 2)) =
              (∑ a ∈ A, (1 : ℝ) / ((a : ℝ) ^ 2)) * (∑ b ∈ B, (1 : ℝ) / ((b : ℝ) ^ 2)) := by
            intro A B; rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          rw [hfac, hfac]
          have h1 := mul_le_mul (sum_inv_sq_tail_le hK_pos N) (sum_inv_sq_le_two N)
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          have h2 := mul_le_mul (sum_inv_sq_le_two N) (sum_inv_sq_tail_le hK_pos N)
            (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
          linarith
      _ = 4 * (1 / (K : ℝ)) := by ring
      _ ≤ 4 * (2 / Real.sqrt (N : ℝ)) := by linarith
      _ = 8 / Real.sqrt (N : ℝ) := by ring
  have hprod_tendsto : Tendsto (fun N => S_mu N * S_2 N) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsqrt_top : Tendsto (fun N : ℕ => 8 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
      have hrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.div_atTop hrt
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hsqrt_top) ε hε
    refine ⟨max 1 N₀, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have h1 := hprod_err N (le_trans (le_max_left 1 N₀) hN)
    have h2 := hN₀ N (le_trans (le_max_right 1 N₀) hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    linarith
  have hSmu_tendsto : Tendsto S_mu atTop (𝓝 (6 / Real.pi ^ 2)) := by
    have hpi2_ne : Real.pi ^ 2 / 6 ≠ 0 := by positivity
    have hdiv := hprod_tendsto.div hS2_tendsto hpi2_ne
    have htarget : (1 : ℝ) / (Real.pi ^ 2 / 6) = 6 / Real.pi ^ 2 := by field_simp [Real.pi_ne_zero]
    rw [htarget] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hS2_pos : 0 < S_2 N := by
      unfold S_2
      have h1mem : 1 ∈ Finset.Icc 1 N := mem_Icc.mpr ⟨le_rfl, hN⟩
      have hle := Finset.single_le_sum (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2))
        (fun _ _ => by positivity) h1mem
      have h1val : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
      linarith
    exact mul_div_cancel_right₀ (S_mu N) hS2_pos.ne'
  have htend_abs : Tendsto (fun N => |S_mu Z - S_mu N|) atTop (𝓝 |S_mu Z - 6 / Real.pi ^ 2|) :=
    (tendsto_const_nhds.sub hSmu_tendsto).abs
  refine le_of_tendsto htend_abs ?_
  filter_upwards [Filter.eventually_ge_atTop Z] with N hZN
  have hsub : Finset.Icc 1 Z ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hZN
  have hdiff : S_mu N - S_mu Z = ∑ d ∈ Finset.Icc (Z + 1) N, (mu d : ℝ) / ((d : ℝ) ^ 2) := by
    unfold S_mu
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    congr 1; ext d; simp only [Finset.mem_sdiff, mem_Icc]; omega
  rw [abs_sub_comm, hdiff]
  calc |∑ d ∈ Finset.Icc (Z + 1) N, (mu d : ℝ) / ((d : ℝ) ^ 2)|
      ≤ ∑ d ∈ Finset.Icc (Z + 1) N, |(mu d : ℝ) / ((d : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc (Z + 1) N, (1 : ℝ) / ((d : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun d _ => ?_
        have hden : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
        rw [abs_div, abs_of_nonneg hden]
        exact div_le_div_of_nonneg_right (abs_mu_le_one d) hden
    _ ≤ 1 / (Z : ℝ) := sum_inv_sq_tail_le hZ N

/-! ## Section 2: Complete Quantitative Mirsky (1949) Theorem & `O(X^{-1/3} log X)` Bound -/

/-- **Complete Finite-`X` Mirsky (1949) Theorem against exact `mirskyP2` (`companion` Thm. 2(1)):**
For every `Squarefree h`, every `X`, and every cutoff `Z ≥ 1`:
`|∑_{n=1}^X μ(n)^2 μ(n+h)^2 - X · P₂| ≤ Z² + (6X + h)/Z + 4 √(X(X+h)) (2 + log Z) / Z`. -/
theorem mirsky_sqf_pair_asymptotic_error {h : ℕ} (hh : Squarefree h) (X : ℕ) {Z : ℕ} (hZ : 1 ≤ Z) :
    |sqfPairSum X h - (X : ℝ) * mirskyP2| ≤
      (Z : ℝ) ^ 2 + (6 * (X : ℝ) + (h : ℝ)) / (Z : ℝ) +
        4 * Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) * (2 + Real.log (Z : ℝ)) / (Z : ℝ) := by
  have h1 := mirsky_sqf_pair_finite_error hh (X := X) hZ
  have h2 := abs_mirskyDoubleSum_sub_mirskyP2_le hZ
  have h3 : |(X : ℝ) * mirskyDoubleSum Z - (X : ℝ) * mirskyP2| ≤ 4 * (X : ℝ) / (Z : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg X)]
    calc (X : ℝ) * |mirskyDoubleSum Z - mirskyP2|
        ≤ (X : ℝ) * (4 / (Z : ℝ)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg X)
      _ = 4 * (X : ℝ) / (Z : ℝ) := by ring
  have htri := abs_add_le (sqfPairSum X h - (X : ℝ) * mirskyDoubleSum Z)
    ((X : ℝ) * mirskyDoubleSum Z - (X : ℝ) * mirskyP2)
  rw [sub_add_sub_cancel] at htri
  have hfrac : (2 * (X : ℝ) + (h : ℝ)) / (Z : ℝ) + 4 * (X : ℝ) / (Z : ℝ) =
      (6 * (X : ℝ) + (h : ℝ)) / (Z : ℝ) := by ring
  linarith

/-- **Complete Single-Point Squarefree Density Error (`|∑_{n=1}^X μ(n)^2 - (6/π²) X| ≤ Z + 2X/Z`):** -/
theorem sqf_single_asymptotic_error (X : ℕ) {Z : ℕ} (hZ : 1 ≤ Z) :
    |(∑ n ∈ Finset.Icc 1 X, sqfInd n) - (X : ℝ) * (6 / Real.pi ^ 2)| ≤
      (Z : ℝ) + 2 * (X : ℝ) / (Z : ℝ) := by
  have h1 := sqf_single_finite_error X hZ
  have h2 := abs_moebius_inv_sq_sum_sub_six_div_pi_sq_le hZ
  have h3 : |(X : ℝ) * (∑ d ∈ Finset.Icc 1 Z, (mu d : ℝ) / ((d : ℝ) ^ 2)) -
      (X : ℝ) * (6 / Real.pi ^ 2)| ≤ (X : ℝ) / (Z : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg X)]
    calc (X : ℝ) * |(∑ d ∈ Finset.Icc 1 Z, (mu d : ℝ) / ((d : ℝ) ^ 2)) - 6 / Real.pi ^ 2|
        ≤ (X : ℝ) * (1 / (Z : ℝ)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg X)
      _ = (X : ℝ) / (Z : ℝ) := by ring
  have htri := abs_add_le
    ((∑ n ∈ Finset.Icc 1 X, sqfInd n) - (X : ℝ) * (∑ d ∈ Finset.Icc 1 Z, (mu d : ℝ) / ((d : ℝ) ^ 2)))
    ((X : ℝ) * (∑ d ∈ Finset.Icc 1 Z, (mu d : ℝ) / ((d : ℝ) ^ 2)) - (X : ℝ) * (6 / Real.pi ^ 2))
  rw [sub_add_sub_cancel] at htri
  have hfrac : (X : ℝ) / (Z : ℝ) + (X : ℝ) / (Z : ℝ) = 2 * (X : ℝ) / (Z : ℝ) := by ring
  linarith

/-- **Explicit `O(X^{-1/3} log X)` Mirsky (1949) 2-Point Density Bound:**
For every `Squarefree h` and every `X ≥ max 8 h`, choosing `Z = ⌊X^{1/3}⌋ ≥ 2` gives
`|sqfPairSum X h / X - mirskyP2| ≤ (39 + 12 log X) * X^{-1/3}`. -/
theorem mirsky_sqf_pair_explicit_cube_root_bound {h : ℕ} (hh : Squarefree h) {X : ℕ}
    (hX8 : 8 ≤ X) (hhX : h ≤ X) :
    |sqfPairSum X h / (X : ℝ) - mirskyP2| ≤
      (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ))) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  set r : ℝ := (X : ℝ) ^ (1 / 3 : ℝ)
  have hr_ge2 : (2 : ℝ) ≤ r := by
    have h8 : (8 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX8
    have h2eq : (2 : ℝ) = (8 : ℝ) ^ (1 / 3 : ℝ) := by
      have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2eq]; exact Real.rpow_le_rpow (by norm_num) h8 (by norm_num)
  set Z : ℕ := Nat.floor r
  have hZ2 : 2 ≤ Z := Nat.le_floor hr_ge2
  have hZ1 : 1 ≤ Z := by omega
  have hZ_le_r : (Z : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hr_lt_Z1 : r < (Z : ℝ) + 1 := Nat.lt_floor_add_one r
  have hZ_ge_half_r : r / 2 ≤ (Z : ℝ) := by
    have hZ_ge2R : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ2
    linarith
  have hZpos : (0 : ℝ) < (Z : ℝ) := by positivity
  have hinvZ : 1 / (Z : ℝ) ≤ 2 * ((X : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have hr_inv : r⁻¹ = (X : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_neg hXpos.le]
    rw [← hr_inv, div_le_iff₀ hZpos]
    have hrpos : 0 < r := by linarith
    have : 2 * r⁻¹ * (Z : ℝ) ≥ 2 * r⁻¹ * (r / 2) := by nlinarith [inv_pos.mpr hrpos]
    have hcancel : 2 * r⁻¹ * (r / 2) = 1 := by field_simp [hrpos.ne']
    linarith
  have hZ2_div_X : (Z : ℝ) ^ 2 / (X : ℝ) ≤ (X : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hr2 : (Z : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith
    have hr2_eq : r ^ 2 / (X : ℝ) = (X : ℝ) ^ (-(1 / 3 : ℝ)) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      have hX1 : (X : ℝ) = (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      conv_lhs => rhs; rw [hX1]
      rw [← Real.rpow_sub hXpos]
      norm_num
    calc (Z : ℝ) ^ 2 / (X : ℝ) ≤ r ^ 2 / (X : ℝ) := div_le_div_of_nonneg_right hr2 hXpos.le
      _ = (X : ℝ) ^ (-(1 / 3 : ℝ)) := hr2_eq
  have hlogZ_le : Real.log (Z : ℝ) ≤ Real.log (X : ℝ) := by
    have hZX : (Z : ℝ) ≤ (X : ℝ) := by
      have hrX : r ≤ (X : ℝ) := by
        dsimp only [r]
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
        calc (X : ℝ) ^ (1 / 3 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          _ = (X : ℝ) := Real.rpow_one _
      linarith
    exact Real.log_le_log hZpos hZX
  have hsqrt_le : Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) / (X : ℝ) ≤ 3 / 2 := by
    have hhR : (h : ℝ) ≤ (X : ℝ) := by exact_mod_cast hhX
    have hsq : (X : ℝ) * ((X : ℝ) + (h : ℝ)) ≤ (3 / 2 * (X : ℝ)) ^ 2 := by nlinarith
    have hrt : Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) ≤ 3 / 2 * (X : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 / 2 * (X : ℝ))]
      exact Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ hXpos]; linarith
  have herr := mirsky_sqf_pair_asymptotic_error hh X hZ1
  have hdiv : |sqfPairSum X h / (X : ℝ) - mirskyP2| ≤
      (Z : ℝ) ^ 2 / (X : ℝ) + (6 + (h : ℝ) / (X : ℝ)) * (1 / (Z : ℝ)) +
        4 * (Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) / (X : ℝ)) *
          (2 + Real.log (Z : ℝ)) * (1 / (Z : ℝ)) := by
    have heq : sqfPairSum X h / (X : ℝ) - mirskyP2 = (sqfPairSum X h - (X : ℝ) * mirskyP2) / (X : ℝ) := by
      field_simp [hXpos.ne']
    rw [heq, abs_div, abs_of_pos hXpos]
    have hsplit : ((Z : ℝ) ^ 2 + (6 * (X : ℝ) + (h : ℝ)) / (Z : ℝ) +
          4 * Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) * (2 + Real.log (Z : ℝ)) / (Z : ℝ)) / (X : ℝ) =
        (Z : ℝ) ^ 2 / (X : ℝ) + (6 + (h : ℝ) / (X : ℝ)) * (1 / (Z : ℝ)) +
          4 * (Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) / (X : ℝ)) *
            (2 + Real.log (Z : ℝ)) * (1 / (Z : ℝ)) := by
      field_simp [hXpos.ne', hZpos.ne']
    rw [← hsplit]
    exact div_le_div_of_nonneg_right herr hXpos.le
  have hh_div : (h : ℝ) / (X : ℝ) ≤ 1 := by rw [div_le_one hXpos]; exact_mod_cast hhX
  have hlogZ_nn : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast hZ1)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := le_trans hlogZ_nn hlogZ_le
  have hterm2 : (6 + (h : ℝ) / (X : ℝ)) * (1 / (Z : ℝ)) ≤ 14 * ((X : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have h1 : (6 + (h : ℝ) / (X : ℝ)) ≤ 7 := by linarith
    have h2 : (6 + (h : ℝ) / (X : ℝ)) * (1 / (Z : ℝ)) ≤ 7 * (2 * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) :=
      mul_le_mul h1 hinvZ (by positivity) (by norm_num)
    linarith
  have hterm3 : 4 * (Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) / (X : ℝ)) *
        (2 + Real.log (Z : ℝ)) * (1 / (Z : ℝ)) ≤
      (24 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ))) := by
    have h1 : 4 * (Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) / (X : ℝ)) ≤ 6 := by linarith
    have h2 : 4 * (Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) / (X : ℝ)) * (2 + Real.log (Z : ℝ)) ≤
        6 * (2 + Real.log (X : ℝ)) :=
      mul_le_mul h1 (by linarith) (by positivity) (by norm_num)
    have h3 : (4 * (Real.sqrt ((X : ℝ) * ((X : ℝ) + (h : ℝ))) / (X : ℝ)) * (2 + Real.log (Z : ℝ))) *
          (1 / (Z : ℝ)) ≤
        (6 * (2 + Real.log (X : ℝ))) * (2 * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) :=
      mul_le_mul h2 hinvZ (by positivity) (by positivity)
    linarith
  linarith

/-! ## Section 3: Certified Numerical Lower Bound `M_sqf > 285 / 1000` -/

/-- Helper: product of `mirskyFactor` over a list of distinct primes bounded by `P` upper-bounds `mirskyP2`. -/
lemma mirskyP2_le_list_prod {L : List ℕ} {P : ℕ}
    (hnd : L.Nodup) (hP : ∀ p ∈ L, Nat.Prime p ∧ p ≤ P) :
    mirskyP2 ≤ (L.map mirskyFactor).prod := by
  have hle := mirskyP2_le_prod_of_primes (S := L.toFinset) (P := P)
    (fun p hp => hP p (List.mem_toFinset.mp hp))
  rwa [List.prod_toFinset mirskyFactor hnd] at hle

/-- Certified upper bound `mirskyP2 < 322926 / 1000000` via the 66 primes `≤ 317`
grouped in 7 rational blocks (100% kernel-verified, zero `native_decide`). -/
theorem mirskyP2_lt_322926 : mirskyP2 < 322926 / 1000000 := by
  let b0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
  let b1 : List ℕ := [31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
  let b2 : List ℕ := [73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
  let b3 : List ℕ := [127, 131, 137, 139, 149, 151, 157, 163, 167, 173]
  let b4 : List ℕ := [179, 181, 191, 193, 197, 199, 211, 223, 227, 229]
  let b5 : List ℕ := [233, 239, 241, 251, 257, 263, 269, 271, 277, 281]
  let b6 : List ℕ := [283, 293, 307, 311, 313, 317]
  let L : List ℕ := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6
  have hnd : L.Nodup := by decide
  have hP : ∀ p ∈ L, Nat.Prime p ∧ p ≤ 317 := by
    intro p hp
    simp only [L, b0, b1, b2, b3, b4, b5, b6, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ((((((hp | hp) | hp) | hp) | hp) | hp) | hp)
    all_goals rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by norm_num⟩
  have hle := mirskyP2_le_list_prod hnd hP
  have hsplit : (L.map mirskyFactor).prod =
      (b0.map mirskyFactor).prod * (b1.map mirskyFactor).prod *
      (b2.map mirskyFactor).prod * (b3.map mirskyFactor).prod *
      (b4.map mirskyFactor).prod * (b5.map mirskyFactor).prod *
      (b6.map mirskyFactor).prod := by
    simp only [L, List.map_append, List.prod_append]
  have hb0 : (b0.map mirskyFactor).prod ≤ 327340 / 1000000 := by
    simp only [b0, mirskyFactor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have hb1 : (b1.map mirskyFactor).prod ≤ 990654 / 1000000 := by
    simp only [b1, mirskyFactor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have hb2 : (b2.map mirskyFactor).prod ≤ 997668 / 1000000 := by
    simp only [b2, mirskyFactor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have hb3 : (b3.map mirskyFactor).prod ≤ 999078 / 1000000 := by
    simp only [b3, mirskyFactor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have hb4 : (b4.map mirskyFactor).prod ≤ 999504 / 1000000 := by
    simp only [b4, mirskyFactor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have hb5 : (b5.map mirskyFactor).prod ≤ 999697 / 1000000 := by
    simp only [b5, mirskyFactor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have hb6 : (b6.map mirskyFactor).prod ≤ 999870 / 1000000 := by
    simp only [b6, mirskyFactor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; norm_num
  have hpos_b : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) → 0 ≤ (l.map mirskyFactor).prod := by
    intro l hl
    refine List.prod_nonneg ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact (mirskyFactor_pos (hl p hp)).le
  have hp0 : 0 ≤ (b0.map mirskyFactor).prod := hpos_b b0 (fun p hp => (hP p (by simp [L, hp])).1)
  have hp1 : 0 ≤ (b1.map mirskyFactor).prod := hpos_b b1 (fun p hp => (hP p (by simp [L, hp])).1)
  have hp2 : 0 ≤ (b2.map mirskyFactor).prod := hpos_b b2 (fun p hp => (hP p (by simp [L, hp])).1)
  have hp3 : 0 ≤ (b3.map mirskyFactor).prod := hpos_b b3 (fun p hp => (hP p (by simp [L, hp])).1)
  have hp4 : 0 ≤ (b4.map mirskyFactor).prod := hpos_b b4 (fun p hp => (hP p (by simp [L, hp])).1)
  have hp5 : 0 ≤ (b5.map mirskyFactor).prod := hpos_b b5 (fun p hp => (hP p (by simp [L, hp])).1)
  have hp6 : 0 ≤ (b6.map mirskyFactor).prod := hpos_b b6 (fun p hp => (hP p (by simp [L, hp])).1)
  have hchain : (L.map mirskyFactor).prod ≤
      (327340 / 1000000 : ℝ) * (990654 / 1000000) * (997668 / 1000000) *
      (999078 / 1000000) * (999504 / 1000000) * (999697 / 1000000) * (999870 / 1000000) := by
    rw [hsplit]
    have h01 := mul_le_mul hb0 hb1 hp1 (by norm_num)
    have h012 := mul_le_mul h01 hb2 hp2 (by norm_num)
    have h0123 := mul_le_mul h012 hb3 hp3 (by norm_num)
    have h01234 := mul_le_mul h0123 hb4 hp4 (by norm_num)
    have h012345 := mul_le_mul h01234 hb5 hp5 (by norm_num)
    exact mul_le_mul h012345 hb6 hp6 (by norm_num)
  have hnum : (327340 / 1000000 : ℝ) * (990654 / 1000000) * (997668 / 1000000) *
      (999078 / 1000000) * (999504 / 1000000) * (999697 / 1000000) * (999870 / 1000000) <
      322926 / 1000000 := by norm_num
  linarith

/-- **Certified Mirsky Squarefree-Parity Discrepancy Floor (`companion` Thm. 2(1)):**
`M_sqf = 6 / π² - ∏_p (1 - 2 / p²) > 285 / 1000` (exact value `≈ 0.285293`). -/
theorem M_sqf_gt_285_div_1000 : (285 / 1000 : ℝ) < M_sqf := by
  unfold M_sqf
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
  have h6pi2 : (6 : ℝ) / (3.141593 : ℝ) ^ 2 < 6 / Real.pi ^ 2 :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hpi2_hi
  have hP2 := mirskyP2_lt_322926
  have hgap : (285 / 1000 : ℝ) + 322926 / 1000000 < 6 / (3.141593 : ℝ) ^ 2 := by norm_num
  linarith

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: certified `M_sqf > 285/1000`, single-point Möbius convergence at `Z = 10`,
and explicit `O(X^{-1/3} log X)` Mirsky bound at `h = 1, X = 64`. -/
example :
    (285 / 1000 : ℝ) < M_sqf
    ∧ |(∑ d ∈ Finset.Icc 1 10, (mu d : ℝ) / ((d : ℝ) ^ 2)) - 6 / Real.pi ^ 2| ≤ 1 / (10 : ℝ)
    ∧ |sqfPairSum 64 1 / (64 : ℝ) - mirskyP2| ≤
        (39 + 12 * Real.log (64 : ℝ)) * ((64 : ℝ) ^ (-(1 / 3 : ℝ))) :=
  ⟨M_sqf_gt_285_div_1000,
   abs_moebius_inv_sq_sum_sub_six_div_pi_sq_le (by norm_num),
   mirsky_sqf_pair_explicit_cube_root_bound squarefree_one (by norm_num) (by norm_num)⟩

end ZeroHardGapAH.ParityLipschitz
