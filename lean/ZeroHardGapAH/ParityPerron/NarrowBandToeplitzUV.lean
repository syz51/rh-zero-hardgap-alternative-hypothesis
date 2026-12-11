/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.ShortSumAndUVTail
import ZeroHardGapAH.ParityLipschitz.ParityToeplitzRefutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Narrow-Band Toeplitz UV Bound & Micro-Band Phase Linearization

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. **Narrow-Band UV Trigonometric Polynomial Bound** (`trig_poly_uv_band_le`, `trig_poly_uv_two_sided_le`):
   Wires directly to `B22ParityAndLipschitz.narrow_band_toeplitz_quadratic_bound` and `hasSum_zeta_two`
   to prove `(1 / (2π)) ∫_{c₀ ≤ |θ| ≤ c₀ + 2π M} (4 / θ²) ‖∑ c_k e^{-i k θ}‖² ≤ (κ⁻² / 3) ∑ ‖c_k‖²`
   whenever `2π κ ≤ c₀` (`0 < κ ≤ 1`).
2. **Micro-Band Dirichlet Polynomial UV Toeplitz Bound** (`micro_band_dirichlet_uv_toeplitz_le`):
   Combines phase linearization `n^{-it} ≈ Y_j^{-it} e^{-i (t/Y_j) k}` on `c₀ Y_j ≤ |t| ≤ (c₀ + 2π M) Y_j`
   with `trig_poly_uv_two_sided_le` and the dyadic Montgomery–Vaughan tail `dirichlet_poly_inv_sq_abs_ge_le`.
3. **Everywhere `∑_j ψ_j(y)² ≤ 1`** (`sum_sq_microBump_le_one`).
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open ZeroHardGapAH.ParityLipschitz
open Foundations.LibANTGL1

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Narrow-Band UV Bound for Finite Trigonometric Polynomials -/

/-- Exact `≤ κ⁻² / 6` one-sided periodized UV bound for `∑_{k < N} c_k e^{-i k θ}` via
`B22ParityAndLipschitz.narrow_band_toeplitz_quadratic_bound`. -/
theorem trig_poly_uv_band_le {N : ℕ} (c : Fin N → ℂ) (M : ℕ)
    {κ c₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hc₀ : 2 * Real.pi * κ ≤ c₀) :
    (1 / (2 * Real.pi)) *
        ∫ θ in c₀..(c₀ + 2 * Real.pi * (M : ℝ)),
          (4 / θ ^ 2) * ‖∑ k : Fin N, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2 ≤
      (1 / (6 * κ ^ 2)) * ∑ k : Fin N, ‖c k‖ ^ 2 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (by positivity) hc₀
  let P : ℝ → ℝ := fun θ => ‖∑ k : Fin N, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  have hP_per : ∀ (m : ℕ) (φ : ℝ), P (c₀ + 2 * Real.pi * (m : ℝ) + φ) = P (c₀ + φ) := by
    intro m φ
    dsimp only [P]
    refine congrArg (fun w : ℂ => ‖w‖ ^ 2) (Finset.sum_congr rfl fun k _ => ?_)
    congr 1
    set z : ℤ := -((k.val * m : ℕ) : ℤ)
    have hexp : -(Complex.I * (k : ℂ) * ((c₀ + 2 * Real.pi * (m : ℝ) + φ : ℝ) : ℂ)) =
        -(Complex.I * (k : ℂ) * ((c₀ + φ : ℝ) : ℂ)) + (z : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [z]; push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Split `∫_{c₀}^{c₀ + 2π M}` into `∑_{m < M} ∫_0^{2π}` by induction on `M`
  have hsplit : ∫ θ in c₀..(c₀ + 2 * Real.pi * (M : ℝ)), (4 / θ ^ 2) * P θ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑ m ∈ Finset.range M, 4 / (c₀ + 2 * Real.pi * (m : ℝ) + φ) ^ 2) * P (c₀ + φ) := by
    induction M with
    | zero => simp
    | succ M ih =>
      have hL : c₀ + 2 * Real.pi * ((M + 1 : ℕ) : ℝ) = c₀ + 2 * Real.pi * (M : ℝ) + 2 * Real.pi := by
        push_cast; ring
      have hint_seg : ∀ (u v : ℝ), c₀ ≤ u → u ≤ v →
          IntervalIntegrable (fun θ => (4 / θ ^ 2) * P θ) volume u v := fun u v hu huv => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le huv]
        refine (continuousOn_const.div (continuous_pow 2).continuousOn fun θ hθ => ?_).mul hP_cont.continuousOn
        exact pow_ne_zero 2 (lt_of_lt_of_le hc₀_pos (hu.trans hθ.1)).ne'
      rw [hL, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_seg c₀ (c₀ + 2 * Real.pi * (M : ℝ)) le_rfl (by linarith [show 0 ≤ 2 * Real.pi * (M : ℝ) by positivity]))
        (hint_seg (c₀ + 2 * Real.pi * (M : ℝ)) (c₀ + 2 * Real.pi * (M : ℝ) + 2 * Real.pi)
          (by linarith [show 0 ≤ 2 * Real.pi * (M : ℝ) by positivity]) (by linarith)), ih]
      have hlast : ∫ θ in (c₀ + 2 * Real.pi * (M : ℝ))..(c₀ + 2 * Real.pi * (M : ℝ) + 2 * Real.pi),
            (4 / θ ^ 2) * P θ =
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (4 / (c₀ + 2 * Real.pi * (M : ℝ) + φ) ^ 2) * P (c₀ + φ) := by
        have hcomp := intervalIntegral.integral_comp_add_left
          (f := fun θ => (4 / θ ^ 2) * P θ) (c₀ + 2 * Real.pi * (M : ℝ)) (a := 0) (b := 2 * Real.pi)
        simp only [add_zero] at hcomp
        rw [← hcomp]
        exact intervalIntegral.integral_congr fun φ _ => by rw [hP_per M φ]
      rw [hlast]
      have hint1 : IntervalIntegrable (fun φ => (∑ m ∈ Finset.range M, 4 / (c₀ + 2 * Real.pi * (m : ℝ) + φ) ^ 2) * P (c₀ + φ))
          volume 0 (2 * Real.pi) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le h2pi.le]
        have hsum_c : ContinuousOn (fun φ => ∑ m ∈ Finset.range M, 4 / (c₀ + 2 * Real.pi * (m : ℝ) + φ) ^ 2)
            (Set.Icc 0 (2 * Real.pi)) := by
          refine Finset.induction_on (Finset.range M) (by simpa using continuousOn_const) fun m s _ ihs => ?_
          have hden : Continuous (fun φ : ℝ => (c₀ + 2 * Real.pi * (m : ℝ) + φ) ^ 2) := by fun_prop
          have hterm : ContinuousOn (fun φ : ℝ => 4 / (c₀ + 2 * Real.pi * (m : ℝ) + φ) ^ 2) (Set.Icc 0 (2 * Real.pi)) :=
            continuousOn_const.div hden.continuousOn fun φ hφ =>
              pow_ne_zero 2 (ne_of_gt (show 0 < c₀ + 2 * Real.pi * (m : ℝ) + φ by
                linarith [hφ.1, show 0 ≤ 2 * Real.pi * (m : ℝ) by positivity]))
          refine (hterm.add ihs).congr fun φ _ => ?_
          simp only [Finset.sum_insert ‹m ∉ s›, Pi.add_apply]
        exact hsum_c.mul (hP_cont.comp (by fun_prop)).continuousOn
      have hint2 : IntervalIntegrable (fun φ => (4 / (c₀ + 2 * Real.pi * (M : ℝ) + φ) ^ 2) * P (c₀ + φ))
          volume 0 (2 * Real.pi) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le h2pi.le]
        have hden : Continuous (fun φ : ℝ => (c₀ + 2 * Real.pi * (M : ℝ) + φ) ^ 2) := by fun_prop
        refine (continuousOn_const.div hden.continuousOn fun φ hφ => ?_).mul
          (hP_cont.comp (by fun_prop)).continuousOn
        exact pow_ne_zero 2 (ne_of_gt (by linarith [hφ.1, show 0 ≤ 2 * Real.pi * (M : ℝ) by positivity]))
      rw [← intervalIntegral.integral_add hint1 hint2]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [Finset.sum_range_succ]; ring
  -- Define globally continuous weight `W φ = ∑_{m < M} 4 / (c₀ + 2π m + max 0 φ)² ≤ 1 / (6 κ²)`!
  let W : ℝ → ℝ := fun φ => ∑ m ∈ Finset.range M, 4 / (c₀ + 2 * Real.pi * (m : ℝ) + max 0 φ) ^ 2
  have hW_cont : Continuous W := by
    dsimp only [W]
    refine Finset.induction_on (Finset.range M) (by simpa using continuous_const) fun m s hms ihs => ?_
    have hden : Continuous (fun φ : ℝ => (c₀ + 2 * Real.pi * (m : ℝ) + max 0 φ) ^ 2) := by fun_prop
    have hterm : Continuous (fun φ : ℝ => 4 / (c₀ + 2 * Real.pi * (m : ℝ) + max 0 φ) ^ 2) :=
      continuous_const.div hden fun φ =>
        pow_ne_zero 2 (ne_of_gt (show 0 < c₀ + 2 * Real.pi * (m : ℝ) + max 0 φ by
          linarith [le_max_left 0 φ, show 0 ≤ 2 * Real.pi * (m : ℝ) by positivity]))
    have heq : (fun φ : ℝ => ∑ m' ∈ insert m s, 4 / (c₀ + 2 * Real.pi * (m' : ℝ) + max 0 φ) ^ 2) =
        (fun φ : ℝ => 4 / (c₀ + 2 * Real.pi * (m : ℝ) + max 0 φ) ^ 2 +
          ∑ m' ∈ s, 4 / (c₀ + 2 * Real.pi * (m' : ℝ) + max 0 φ) ^ 2) := by
      ext φ; exact Finset.sum_insert hms
    rw [heq]; exact hterm.add ihs
  have hW_le : ∀ φ : ℝ, W φ ≤ 1 / (6 * κ ^ 2) := fun φ => by
    have hterm : ∀ m ∈ Finset.range M,
        4 / (c₀ + 2 * Real.pi * (m : ℝ) + max 0 φ) ^ 2 ≤
          (1 / (Real.pi ^ 2 * κ ^ 2)) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := fun m _ => by
      have hden_pos : 0 < 2 * Real.pi * κ * ((m + 1 : ℕ) : ℝ) := by positivity
      have hden_le : 2 * Real.pi * κ * ((m + 1 : ℕ) : ℝ) ≤ c₀ + 2 * Real.pi * (m : ℝ) + max 0 φ := by
        push_cast
        have hm_le : 2 * Real.pi * κ * (m : ℝ) ≤ 2 * Real.pi * (m : ℝ) := by
          have : 0 ≤ 2 * Real.pi * (m : ℝ) := by positivity
          nlinarith
        linarith [le_max_left 0 φ]
      have h1 : 4 / (c₀ + 2 * Real.pi * (m : ℝ) + max 0 φ) ^ 2 ≤
          4 / (2 * Real.pi * κ * ((m + 1 : ℕ) : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hden_pos) (pow_le_pow_left₀ hden_pos.le hden_le 2)
      refine h1.trans (le_of_eq ?_)
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hκ0.ne', hm1]; ring
    have hsum1 : W φ ≤ (1 / (Real.pi ^ 2 * κ ^ 2)) * ∑ m ∈ Finset.range M, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    have hzeta : ∑ m ∈ Finset.range M, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
      have hbij : ∑ m ∈ Finset.range M, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 =
          ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2 := by
        refine Finset.sum_nbij' (fun m => m + 1) (fun n => n - 1) ?_ ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
        · intro n hn; simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
        · intro m _; omega
        · intro n hn; simp only [Finset.mem_Icc] at hn; omega
        · intro m _; rfl
      rw [hbij]
      have hsub := hasSum_zeta_two.summable.sum_le_tsum (Finset.Icc 1 M) (fun _ _ => by positivity)
      rwa [hasSum_zeta_two.tsum_eq] at hsub
    calc W φ ≤ (1 / (Real.pi ^ 2 * κ ^ 2)) * (Real.pi ^ 2 / 6) :=
          hsum1.trans (mul_le_mul_of_nonneg_left hzeta (by positivity))
      _ = 1 / (6 * κ ^ 2) := by field_simp [Real.pi_ne_zero, hκ0.ne']
  -- Absorb `c₀` and conjugation into `c' k := conj (c k) * exp (I * k * c₀)` so `P (c₀ + φ) = ‖∑ c' k e^{I k φ}‖²`!
  let c' : Fin N → ℂ := fun k => conj (c k) * Complex.exp (Complex.I * (k : ℂ) * (c₀ : ℂ))
  have hc'_norm : ∀ k : Fin N, ‖c' k‖ = ‖c k‖ := fun k => by
    dsimp [c']; rw [norm_mul, Complex.norm_conj,
      show Complex.I * (k : ℂ) * (c₀ : ℂ) = (((k : ℝ) * c₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hP_eq : ∀ φ : ℝ, P (c₀ + φ) = ‖∑ k : Fin N, c' k * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))‖ ^ 2 := by
    intro φ
    dsimp only [P]
    rw [← Complex.norm_conj]
    refine congrArg (fun w : ℂ => ‖w‖ ^ 2) ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : conj (-(Complex.I * (k : ℂ) * ((c₀ + φ : ℝ) : ℂ))) =
        Complex.I * (k : ℂ) * (c₀ : ℂ) + Complex.I * (k : ℂ) * (φ : ℂ) := by
      simp [Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, Complex.exp_add]; dsimp [c']; ring
  have hcongr : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑ m ∈ Finset.range M, 4 / (c₀ + 2 * Real.pi * (m : ℝ) + φ) ^ 2) * P (c₀ + φ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        W φ * ‖∑ k : Fin N, c' k * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun φ hφ => ?_
    rw [Set.uIcc_of_le h2pi.le] at hφ
    rw [hP_eq φ]; dsimp only [W]; rw [max_eq_right hφ.1]
  rw [hsplit, hcongr]
  have hbd := narrow_band_toeplitz_quadratic_bound c' hW_cont hW_le
  simpa only [hc'_norm] using hbd

/-- Two-sided UV trigonometric polynomial bound (`c₀ ≤ |θ| ≤ c₀ + 2π M`): exact constant `1 / (3 κ²)`. -/
theorem trig_poly_uv_two_sided_le {N : ℕ} (c : Fin N → ℂ) (M : ℕ)
    {κ c₀ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hc₀ : 2 * Real.pi * κ ≤ c₀) :
    (1 / (2 * Real.pi)) *
        ((∫ θ in c₀..(c₀ + 2 * Real.pi * (M : ℝ)),
            (4 / θ ^ 2) * ‖∑ k : Fin N, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2) +
         (∫ θ in (-(c₀ + 2 * Real.pi * (M : ℝ)))..(-c₀),
            (4 / θ ^ 2) * ‖∑ k : Fin N, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2)) ≤
      (1 / (3 * κ ^ 2)) * ∑ k : Fin N, ‖c k‖ ^ 2 := by
  have hpos := trig_poly_uv_band_le c M hκ0 hκ1 hc₀
  let c_conj : Fin N → ℂ := fun k => conj (c k)
  have hneg_eq : ∫ θ in (-(c₀ + 2 * Real.pi * (M : ℝ)))..(-c₀),
        (4 / θ ^ 2) * ‖∑ k : Fin N, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2 =
      ∫ θ in c₀..(c₀ + 2 * Real.pi * (M : ℝ)),
        (4 / θ ^ 2) * ‖∑ k : Fin N, c_conj k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun θ => (4 / θ ^ 2) * ‖∑ k : Fin N, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2)
      (a := c₀) (b := c₀ + 2 * Real.pi * (M : ℝ))
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [neg_sq]
    refine congrArg (fun r : ℝ => (4 / θ ^ 2) * r) ?_
    rw [← Complex.norm_conj]
    refine congrArg (fun w : ℂ => ‖w‖ ^ 2) ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← Complex.exp_conj]; dsimp only [c_conj]
    have hconj : conj (-(Complex.I * (k : ℂ) * ((-θ : ℝ) : ℂ))) =
        -(Complex.I * (k : ℂ) * (θ : ℂ)) := by
      simp [Complex.conj_ofReal, Complex.conj_I]
    rw [hconj]
  have hneg := trig_poly_uv_band_le c_conj M hκ0 hκ1 hc₀
  have hnorm : ∑ k : Fin N, ‖c_conj k‖ ^ 2 = ∑ k : Fin N, ‖c k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => by simp [c_conj]
  rw [hnorm] at hneg
  rw [hneg_eq, mul_add]
  have h13 : (1 / (6 * κ ^ 2)) * ∑ k : Fin N, ‖c k‖ ^ 2 + (1 / (6 * κ ^ 2)) * ∑ k : Fin N, ‖c k‖ ^ 2 =
      (1 / (3 * κ ^ 2)) * ∑ k : Fin N, ‖c k‖ ^ 2 := by ring
  linarith

/-! ## 2. Micro-Band Phase Linearization & Dirichlet Polynomial UV Toeplitz Bound -/

private lemma norm_exp_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact ((Complex.hasDerivAt_exp _).comp t h1).congr_deriv (mul_comm _ _)
  have hint : IntervalIntegrable (fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I)) volume 0 x :=
    (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := x) (f := fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I))
    (C := (1 : ℝ)) fun t _ => by
      rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa only [one_mul, sub_zero] using hbd

private lemma sub_log_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.log (1 + x) ∧ x - Real.log (1 + x) ≤ x ^ 2 / 2 :=
  ⟨by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)],
   by linarith [log_one_add_ge hx]⟩

private lemma norm_add_sq_le_weighted {α : ℝ} (hα : 0 < α) (u v : ℂ) :
    ‖u + v‖ ^ 2 ≤ (1 + α) * ‖u‖ ^ 2 + (1 + 1 / α) * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have h2 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq : 0 ≤ (Real.sqrt α * ‖u‖ - ‖v‖ / Real.sqrt α) ^ 2 := sq_nonneg _
  have hα_s : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hcross : 2 * ‖u‖ * ‖v‖ ≤ α * ‖u‖ ^ 2 + (1 / α) * ‖v‖ ^ 2 := by
    have hexp : (Real.sqrt α * ‖u‖ - ‖v‖ / Real.sqrt α) ^ 2 =
        α * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + (1 / α) * ‖v‖ ^ 2 := by
      have hsq_a : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      field_simp [hα_s, hα.ne']
      rw [show Real.sqrt α ^ 2 = α from hsq_a]; ring
    linarith
  nlinarith

/-- **Micro-Band Dirichlet Polynomial UV Toeplitz Bound (`micro_band_dirichlet_uv_toeplitz_le`):**
For coefficients `a : ℕ → ℂ` supported on `[Y_j, Y_j + N_j)` (`1 ≤ Y_j`, `1 ≤ N_j`), `0 < κ ≤ 1`,
`2π κ Y_j ≤ T_U`, `1 ≤ M`, and ANY `α > 0`:
`(1 / (2π)) ∫_{|t| ≥ T_U} (4 / t²) ‖dirichletPoly (Y_j + N_j) a t‖² dt` is bounded by
`((1 + α) / (3 κ² Y_j) + (1 + 1/α) * 2 M Y_j N_j (N_j / Y_j)⁴ + tail(M, Y_j, N_j)) * ∑ ‖a n‖²`. -/
theorem micro_band_dirichlet_uv_toeplitz_le :
    ∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ (Y_j N_j M : ℕ), 1 ≤ Y_j → 1 ≤ N_j → 1 ≤ M →
      ∀ (a : ℕ → ℂ), (∀ n, n ∉ Finset.Ico Y_j (Y_j + N_j) → a n = 0) →
      ∀ {κ T_U α : ℝ}, 0 < κ → κ ≤ 1 → 2 * Real.pi * κ * (Y_j : ℝ) ≤ T_U → 0 < α →
        (1 / (2 * Real.pi)) *
            ∫ t in {t : ℝ | T_U ≤ |t|}, (4 / t ^ 2) * ‖dirichletPoly (Y_j + N_j) a t‖ ^ 2 ≤
          ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ)) +
            (1 + 1 / α) * (2 * (M : ℝ) * (Y_j : ℝ) * (N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4) +
            (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
              4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2)) *
            (∑ n ∈ Finset.Ico Y_j (Y_j + N_j), ‖a n‖ ^ 2) := by
  obtain ⟨C_mv, hCmv, htail⟩ := dirichlet_poly_inv_sq_abs_ge_le
  refine ⟨C_mv, hCmv, ?_⟩
  intro Y_j N_j M hYj hNj hM a hsupp κ T_U α hκ0 hκ1 hTU hα
  have hYpos : (0 : ℝ) < (Y_j : ℝ) := by exact_mod_cast hYj
  have hTU_pos : 0 < T_U := lt_of_lt_of_le (by positivity) hTU
  set B : ℝ := T_U + 2 * Real.pi * (M : ℝ) * (Y_j : ℝ)
  have hB_ge : 2 * Real.pi * (M : ℝ) * (Y_j : ℝ) ≤ B := by dsimp [B]; linarith
  have hTB : T_U ≤ B := by dsimp [B]; exact le_add_of_nonneg_right (by positivity)
  set S_a : ℝ := ∑ n ∈ Finset.Ico Y_j (Y_j + N_j), ‖a n‖ ^ 2
  have hSa_eq : ∑ n ∈ Finset.Icc 1 (Y_j + N_j), ‖a n‖ ^ 2 = S_a := by
    have hsub : Finset.Ico Y_j (Y_j + N_j) ⊆ Finset.Icc 1 (Y_j + N_j) := fun n hn => by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢; omega
    rw [← Finset.sum_subset hsub]
    intro n _ hnot; simp [hsupp n hnot]
  -- Split `{t | T_U ≤ |t|}` into mid-band `T_U ≤ |t| < B` and high tail `B ≤ |t|`
  obtain ⟨hint_TU, _⟩ := htail (Y_j + N_j) (by omega) a T_U hTU_pos
  obtain ⟨hint_M, hbd_M⟩ := htail (Y_j + N_j) (by omega) a (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) (by positivity)
  rw [hSa_eq] at hbd_M
  let F : ℝ → ℝ := fun t => (4 / t ^ 2) * ‖dirichletPoly (Y_j + N_j) a t‖ ^ 2
  have hF_eq : ∀ t : ℝ, F t = 4 * (‖dirichletPoly (Y_j + N_j) a t‖ ^ 2 / t ^ 2) := fun t => by dsimp [F]; ring
  have hint_F_TU : IntegrableOn F {t : ℝ | T_U ≤ |t|} volume :=
    (hint_TU.const_mul 4).congr (Eventually.of_forall fun t => (hF_eq t).symm)
  have hS_mid_tail : {t : ℝ | T_U ≤ |t|} = ({t : ℝ | T_U ≤ |t| ∧ |t| < B} ∪ {t : ℝ | B ≤ |t|}) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h; by_cases hb : |t| < B; exact Or.inl ⟨h, hb⟩; exact Or.inr (le_of_not_gt hb)
    · rintro (⟨h, _⟩ | h); exact h; linarith
  have hdisj_mt : Disjoint {t : ℝ | T_U ≤ |t| ∧ |t| < B} {t : ℝ | B ≤ |t|} := by
    rw [Set.disjoint_left]; intro t h1 h2; simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  have hmeas_tail : MeasurableSet {t : ℝ | B ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint_mid : IntegrableOn F {t : ℝ | T_U ≤ |t| ∧ |t| < B} volume :=
    hint_F_TU.mono_set fun t ht => ht.1
  have hint_tail : IntegrableOn F {t : ℝ | B ≤ |t|} volume :=
    hint_F_TU.mono_set fun t ht => le_trans hTB ht
  -- Tail bound on `{t | B ≤ |t|} ⊆ {t | 2π M Y_j ≤ |t|}`
  have htail_le : (1 / (2 * Real.pi)) * ∫ t in {t : ℝ | B ≤ |t|}, F t ≤
      (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
        4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2) * S_a := by
    have hsub : {t : ℝ | B ≤ |t|} ⊆ {t : ℝ | 2 * Real.pi * (M : ℝ) * (Y_j : ℝ) ≤ |t|} := fun t ht =>
      le_trans hB_ge ht
    have hmono : ∫ t in {t : ℝ | B ≤ |t|}, F t ≤
        ∫ t in {t : ℝ | 2 * Real.pi * (M : ℝ) * (Y_j : ℝ) ≤ |t|}, F t :=
      MeasureTheory.setIntegral_mono_set
        ((hint_M.const_mul 4).congr (Eventually.of_forall fun t => (hF_eq t).symm))
        (Eventually.of_forall fun t => by dsimp [F]; positivity) (Filter.Eventually.of_forall hsub)
    have hmul4 : ∫ t in {t : ℝ | 2 * Real.pi * (M : ℝ) * (Y_j : ℝ) ≤ |t|}, F t =
        4 * ∫ t in {t : ℝ | 2 * Real.pi * (M : ℝ) * (Y_j : ℝ) ≤ |t|},
          ‖dirichletPoly (Y_j + N_j) a t‖ ^ 2 / t ^ 2 := by
      simp_rw [hF_eq]; exact MeasureTheory.integral_const_mul 4 _
    rw [hmul4] at hmono
    have h2pi : 1 / (2 * Real.pi) * (4 * ((4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
        4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2) * S_a)) =
        (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
          4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2) * S_a := by
      field_simp [Real.pi_ne_zero]; ring
    calc (1 / (2 * Real.pi)) * ∫ t in {t : ℝ | B ≤ |t|}, F t
        ≤ (1 / (2 * Real.pi)) * (4 * ((4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
            4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2) * S_a)) :=
          mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hbd_M (by norm_num))) (by positivity)
      _ = _ := h2pi
  -- Mid-band bound: split into `[T_U, B]` and `[-B, -T_U]`, phase-linearize `n^{-it} = Y_j^{-it} e^{-i (t/Y_j) k} + err`
  let c : Fin N_j → ℂ := fun k => a (Y_j + k.val)
  have hc_sum : ∑ k : Fin N_j, ‖c k‖ ^ 2 = S_a := by
    dsimp only [S_a, c]
    rw [Fin.sum_univ_eq_sum_range (fun k => ‖a (Y_j + k)‖ ^ 2)]
    refine Finset.sum_nbij' (fun k => Y_j + k) (fun n => n - Y_j) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
    · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
    · intro k _; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; omega
    · intro k _; rfl
  let Q : ℝ → ℂ := fun t => ∑ k : Fin N_j, c k * Complex.exp (-(Complex.I * (k : ℂ) * ((t / (Y_j : ℝ) : ℝ) : ℂ)))
  have hdp_eq : ∀ t : ℝ, dirichletPoly (Y_j + N_j) a t =
      (Y_j : ℂ) ^ (-(Complex.I * (t : ℂ))) *
        (Q t + ∑ k : Fin N_j, c k * Complex.exp (-(Complex.I * (k : ℂ) * ((t / (Y_j : ℝ) : ℝ) : ℂ))) *
          (Complex.exp ((t * ((k : ℝ) / (Y_j : ℝ) - Real.log (1 + (k : ℝ) / (Y_j : ℝ))) : ℝ) * Complex.I) - 1)) := by
    intro t
    unfold dirichletPoly
    have hsub : Finset.Ico Y_j (Y_j + N_j) ⊆ Finset.Icc 1 (Y_j + N_j) := fun n hn => by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢; omega
    rw [← Finset.sum_subset hsub (fun n _ hnot => by simp [hsupp n hnot])]
    have hbij : ∑ n ∈ Finset.Ico Y_j (Y_j + N_j), a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        ∑ k : Fin N_j, c k * ((Y_j + k.val : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => a (Y_j + k) * ((Y_j + k : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ))))]
      refine Finset.sum_nbij' (fun n => n - Y_j) (fun k => Y_j + k) ?_ ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
      · intro n hn; simp only [Finset.mem_Ico] at hn; omega
      · intro k _; omega
      · intro n hn; simp only [Finset.mem_Ico] at hn; rw [Nat.add_sub_of_le hn.1]
    rw [hbij, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ((Y_j + k.val : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ))) =
        (Y_j : ℂ) ^ (-(Complex.I * (t : ℂ))) *
          Complex.exp (-(Complex.I * (k : ℂ) * ((t / (Y_j : ℝ) : ℝ) : ℂ))) *
          Complex.exp ((t * ((k : ℝ) / (Y_j : ℝ) - Real.log (1 + (k : ℝ) / (Y_j : ℝ))) : ℝ) * Complex.I) := by
      have hne1 : (Y_j : ℂ) ≠ 0 := by exact_mod_cast (show Y_j ≠ 0 by omega)
      have hne2 : ((Y_j + k.val : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show Y_j + k.val ≠ 0 by omega)
      rw [Complex.cpow_def_of_ne_zero hne2, Complex.cpow_def_of_ne_zero hne1, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hlog : Complex.log ((Y_j + k.val : ℕ) : ℂ) =
          ((Real.log (Y_j : ℝ) + Real.log (1 + (k : ℝ) / (Y_j : ℝ)) : ℝ) : ℂ) := by
        have hr : ((Y_j + k.val : ℕ) : ℝ) = (Y_j : ℝ) * (1 + (k : ℝ) / (Y_j : ℝ)) := by
          push_cast; field_simp [hYpos.ne']
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity), hr,
            Real.log_mul hYpos.ne' (by positivity)]
      have hlogY : Complex.log (Y_j : ℂ) = ((Real.log (Y_j : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hYpos.le]
      rw [hlog, hlogY]; push_cast; ring
    rw [h1]; ring
  have hpt_bd : ∀ t : ℝ, t ≠ 0 →
      F t ≤ (1 + α) * ((4 / t ^ 2) * ‖Q t‖ ^ 2) +
        (1 + 1 / α) * ((N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 * S_a) := by
    intro t ht
    have hnormY : ‖(Y_j : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := norm_natCast_cpow_neg_I_mul hYj t
    set E : ℂ := ∑ k : Fin N_j, c k * Complex.exp (-(Complex.I * (k : ℂ) * ((t / (Y_j : ℝ) : ℝ) : ℂ))) *
      (Complex.exp ((t * ((k : ℝ) / (Y_j : ℝ) - Real.log (1 + (k : ℝ) / (Y_j : ℝ))) : ℝ) * Complex.I) - 1)
    have hE_le : ‖E‖ ^ 2 ≤ (N_j : ℝ) * (t ^ 2 * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 / 4) * S_a := by
      have hcs : ‖E‖ ^ 2 ≤ (N_j : ℝ) * ∑ k : Fin N_j,
          ‖c k * Complex.exp (-(Complex.I * (k : ℂ) * ((t / (Y_j : ℝ) : ℝ) : ℂ))) *
            (Complex.exp ((t * ((k : ℝ) / (Y_j : ℝ) - Real.log (1 + (k : ℝ) / (Y_j : ℝ))) : ℝ) * Complex.I) - 1)‖ ^ 2 := by
        have h1 : ‖E‖ ≤ ∑ k : Fin N_j,
            ‖c k * Complex.exp (-(Complex.I * (k : ℂ) * ((t / (Y_j : ℝ) : ℝ) : ℂ))) *
              (Complex.exp ((t * ((k : ℝ) / (Y_j : ℝ) - Real.log (1 + (k : ℝ) / (Y_j : ℝ))) : ℝ) * Complex.I) - 1)‖ :=
          norm_sum_le _ _
        have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N_j)))
          (f := fun k => ‖c k * Complex.exp (-(Complex.I * (k : ℂ) * ((t / (Y_j : ℝ) : ℝ) : ℂ))) *
            (Complex.exp ((t * ((k : ℝ) / (Y_j : ℝ) - Real.log (1 + (k : ℝ) / (Y_j : ℝ))) : ℝ) * Complex.I) - 1)‖)
        simp only [Finset.card_univ, Fintype.card_fin] at h2
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
      refine hcs.trans ?_
      rw [← hc_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hexp_norm : ‖Complex.exp (-(Complex.I * (k : ℂ) * ((t / (Y_j : ℝ) : ℝ) : ℂ)))‖ = 1 := by
        have harg : -(Complex.I * (k : ℂ) * ((t / (Y_j : ℝ) : ℝ) : ℂ)) =
            ((-( (k : ℝ) * (t / (Y_j : ℝ)) ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hexp_norm, mul_one, mul_pow]
      have hphase := norm_exp_I_sub_one_le (t * ((k : ℝ) / (Y_j : ℝ) - Real.log (1 + (k : ℝ) / (Y_j : ℝ))))
      have hlog := sub_log_one_add_le (x := (k : ℝ) / (Y_j : ℝ)) (by positivity)
      have hph_bd : |t * ((k : ℝ) / (Y_j : ℝ) - Real.log (1 + (k : ℝ) / (Y_j : ℝ)))| ≤
          |t| * (((N_j : ℝ) / (Y_j : ℝ)) ^ 2 / 2) := by
        rw [abs_mul, abs_of_nonneg hlog.1]
        refine mul_le_mul_of_nonneg_left (hlog.2.trans ?_) (abs_nonneg t)
        have hk_le : (k : ℝ) ≤ (N_j : ℝ) := by exact_mod_cast k.isLt.le
        gcongr
      have hsq_bd : ‖Complex.exp ((t * ((k : ℝ) / (Y_j : ℝ) - Real.log (1 + (k : ℝ) / (Y_j : ℝ))) : ℝ) * Complex.I) - 1‖ ^ 2 ≤
          t ^ 2 * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 / 4 := by
        calc _ ≤ (|t| * (((N_j : ℝ) / (Y_j : ℝ)) ^ 2 / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hphase.trans hph_bd) 2
          _ = t ^ 2 * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 / 4 := by rw [mul_pow, sq_abs]; ring
      calc ‖c k‖ ^ 2 * ‖Complex.exp ((t * ((k : ℝ) / (Y_j : ℝ) - Real.log (1 + (k : ℝ) / (Y_j : ℝ))) : ℝ) * Complex.I) - 1‖ ^ 2
          ≤ ‖c k‖ ^ 2 * (t ^ 2 * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 / 4) := mul_le_mul_of_nonneg_left hsq_bd (sq_nonneg _)
        _ = t ^ 2 * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 / 4 * ‖c k‖ ^ 2 := mul_comm _ _
    have hmain : ‖dirichletPoly (Y_j + N_j) a t‖ ^ 2 ≤ (1 + α) * ‖Q t‖ ^ 2 + (1 + 1 / α) * ‖E‖ ^ 2 := by
      rw [hdp_eq t, norm_mul, hnormY, one_mul]
      exact norm_add_sq_le_weighted hα (Q t) E
    have h4t : 4 / t ^ 2 * ((1 + 1 / α) * ((N_j : ℝ) * (t ^ 2 * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 / 4) * S_a)) =
        (1 + 1 / α) * ((N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 * S_a) := by
      field_simp [ht]
    have hmain2 : ‖dirichletPoly (Y_j + N_j) a t‖ ^ 2 ≤
        (1 + α) * ‖Q t‖ ^ 2 + (1 + 1 / α) * ((N_j : ℝ) * (t ^ 2 * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 / 4) * S_a) := by
      have h1 := mul_le_mul_of_nonneg_left hE_le (by positivity : 0 ≤ 1 + 1 / α)
      linarith [hmain]
    calc F t = (4 / t ^ 2) * ‖dirichletPoly (Y_j + N_j) a t‖ ^ 2 := rfl
      _ ≤ (4 / t ^ 2) * ((1 + α) * ‖Q t‖ ^ 2 + (1 + 1 / α) * ((N_j : ℝ) * (t ^ 2 * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 / 4) * S_a)) :=
          mul_le_mul_of_nonneg_left hmain2 (by positivity)
      _ = (1 + α) * ((4 / t ^ 2) * ‖Q t‖ ^ 2) + (1 + 1 / α) * ((N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 * S_a) := by
          rw [mul_add, h4t]; ring
  -- Integrate `hpt_bd` over `{t | T_U ≤ |t| ∧ |t| < B} = Ico T_U B ∪ Ioc (-B) (-T_U)`
  have hmid_eq : {t : ℝ | T_U ≤ |t| ∧ |t| < B} = Set.Ico T_U B ∪ Set.Ioc (-B) (-T_U) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, le_abs, abs_lt]
    constructor
    · rintro ⟨h1 | h1, h2, h3⟩
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h2, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, by linarith, h2⟩
      · exact ⟨Or.inr (by linarith), h1, by linarith⟩
  have hmid_disj : Disjoint (Set.Ico T_U B) (Set.Ioc (-B) (-T_U)) := by
    rw [Set.disjoint_left]; intro t h1 h2; simp only [Set.mem_Ico, Set.mem_Ioc] at h1 h2; linarith
  -- Change variable `t = Y_j * θ` on `[T_U, B]` and `[-B, -T_U]` and apply `trig_poly_uv_two_sided_le`!
  set c₀ : ℝ := T_U / (Y_j : ℝ)
  have hc₀_ge : 2 * Real.pi * κ ≤ c₀ := (le_div_iff₀ hYpos).mpr hTU
  have hQ_pos : ∫ t in T_U..B, (4 / t ^ 2) * ‖Q t‖ ^ 2 =
      (1 / (Y_j : ℝ)) * ∫ θ in c₀..(c₀ + 2 * Real.pi * (M : ℝ)),
        (4 / θ ^ 2) * ‖∑ k : Fin N_j, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t => (4 / t ^ 2) * ‖Q t‖ ^ 2) (a := c₀) (b := c₀ + 2 * Real.pi * (M : ℝ)) (c := (Y_j : ℝ)) hYpos.ne'
    have h1 : (Y_j : ℝ) * c₀ = T_U := mul_div_cancel₀ T_U hYpos.ne'
    have h2 : (Y_j : ℝ) * (c₀ + 2 * Real.pi * (M : ℝ)) = B := by
      dsimp only [B, c₀]; field_simp [hYpos.ne']
    rw [h1, h2, smul_eq_mul] at hcomp
    have hrew : ∫ θ in c₀..(c₀ + 2 * Real.pi * (M : ℝ)), (4 / ((Y_j : ℝ) * θ) ^ 2) * ‖Q ((Y_j : ℝ) * θ)‖ ^ 2 =
        (1 / (Y_j : ℝ) ^ 2) * ∫ θ in c₀..(c₀ + 2 * Real.pi * (M : ℝ)),
          (4 / θ ^ 2) * ‖∑ k : Fin N_j, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hQθ : Q ((Y_j : ℝ) * θ) = ∑ k : Fin N_j, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
        dsimp only [Q]; simp only [mul_div_cancel_left₀ θ hYpos.ne']
      rw [hQθ, mul_pow]; ring
    rw [hrew] at hcomp
    have hcalc : (Y_j : ℝ)⁻¹ * (∫ t in T_U..B, (4 / t ^ 2) * ‖Q t‖ ^ 2) =
        (1 / (Y_j : ℝ) ^ 2) * ∫ θ in c₀..(c₀ + 2 * Real.pi * (M : ℝ)),
          (4 / θ ^ 2) * ‖∑ k : Fin N_j, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2 := hcomp.symm
    have hmul := congrArg (fun r : ℝ => (Y_j : ℝ) * r) hcalc
    field_simp [hYpos.ne'] at hmul ⊢; linarith
  have hQ_neg : ∫ t in (-B)..(-T_U), (4 / t ^ 2) * ‖Q t‖ ^ 2 =
      (1 / (Y_j : ℝ)) * ∫ θ in (-(c₀ + 2 * Real.pi * (M : ℝ)))..(-c₀),
        (4 / θ ^ 2) * ‖∑ k : Fin N_j, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t => (4 / t ^ 2) * ‖Q t‖ ^ 2) (a := -(c₀ + 2 * Real.pi * (M : ℝ))) (b := -c₀) (c := (Y_j : ℝ)) hYpos.ne'
    have h1 : (Y_j : ℝ) * (-(c₀ + 2 * Real.pi * (M : ℝ))) = -B := by
      dsimp only [B, c₀]; field_simp [hYpos.ne']
    have h2 : (Y_j : ℝ) * (-c₀) = -T_U := by dsimp only [c₀]; field_simp [hYpos.ne']
    rw [h1, h2, smul_eq_mul] at hcomp
    have hrew : ∫ θ in (-(c₀ + 2 * Real.pi * (M : ℝ)))..(-c₀), (4 / ((Y_j : ℝ) * θ) ^ 2) * ‖Q ((Y_j : ℝ) * θ)‖ ^ 2 =
        (1 / (Y_j : ℝ) ^ 2) * ∫ θ in (-(c₀ + 2 * Real.pi * (M : ℝ)))..(-c₀),
          (4 / θ ^ 2) * ‖∑ k : Fin N_j, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hQθ : Q ((Y_j : ℝ) * θ) = ∑ k : Fin N_j, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ))) := by
        dsimp only [Q]; simp only [mul_div_cancel_left₀ θ hYpos.ne']
      rw [hQθ, mul_pow]; ring
    rw [hrew] at hcomp
    have hcalc : (Y_j : ℝ)⁻¹ * (∫ t in (-B)..(-T_U), (4 / t ^ 2) * ‖Q t‖ ^ 2) =
        (1 / (Y_j : ℝ) ^ 2) * ∫ θ in (-(c₀ + 2 * Real.pi * (M : ℝ)))..(-c₀),
          (4 / θ ^ 2) * ‖∑ k : Fin N_j, c k * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2 := hcomp.symm
    have hmul := congrArg (fun r : ℝ => (Y_j : ℝ) * r) hcalc
    field_simp [hYpos.ne'] at hmul ⊢; linarith
  -- Bound mid-band integral cleanly
  have hQ_cont : Continuous Q := by dsimp [Q]; fun_prop
  have hint_Q_pos : IntervalIntegrable (fun t => (4 / t ^ 2) * ‖Q t‖ ^ 2) volume T_U B := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hTB]
    exact (continuousOn_const.div (continuous_pow 2).continuousOn fun t (ht : t ∈ Set.Icc T_U B) =>
      pow_ne_zero 2 (lt_of_lt_of_le hTU_pos ht.1).ne').mul (hQ_cont.norm.pow 2).continuousOn
  have hint_Q_neg : IntervalIntegrable (fun t => (4 / t ^ 2) * ‖Q t‖ ^ 2) volume (-B) (-T_U) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le (by linarith)]
    exact (continuousOn_const.div (continuous_pow 2).continuousOn fun t (ht : t ∈ Set.Icc (-B) (-T_U)) =>
      pow_ne_zero 2 (by linarith [ht.2])).mul (hQ_cont.norm.pow 2).continuousOn
  have hmid_le : (1 / (2 * Real.pi)) * ∫ t in {t : ℝ | T_U ≤ |t| ∧ |t| < B}, F t ≤
      ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ)) +
        (1 + 1 / α) * (2 * (M : ℝ) * (Y_j : ℝ) * (N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4)) * S_a := by
    have hint_pos_Ico : IntegrableOn F (Set.Ico T_U B) volume :=
      hint_mid.mono_set fun t ht => by rw [hmid_eq]; exact Or.inl ht
    have hint_neg_Ioc : IntegrableOn F (Set.Ioc (-B) (-T_U)) volume :=
      hint_mid.mono_set fun t ht => by rw [hmid_eq]; exact Or.inr ht
    rw [hmid_eq, MeasureTheory.setIntegral_union hmid_disj measurableSet_Ioc hint_pos_Ico hint_neg_Ioc,
      MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hTB, ← intervalIntegral.integral_of_le (by linarith : -B ≤ -T_U)]
    have h1 : ∫ t in T_U..B, F t ≤ (1 + α) * (∫ t in T_U..B, (4 / t ^ 2) * ‖Q t‖ ^ 2) +
        (1 + 1 / α) * ((N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 * S_a) * (B - T_U) := by
      have hF_pos_int : IntervalIntegrable F volume T_U B :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hTB).mpr (hint_pos_Ico.congr_set_ae Ico_ae_eq_Ioc.symm)
      have hmono := intervalIntegral.integral_mono_on hTB hF_pos_int
        ((hint_Q_pos.const_mul (1 + α)).add intervalIntegrable_const)
        fun t ht => hpt_bd t (lt_of_lt_of_le hTU_pos ht.1).ne'
      rw [intervalIntegral.integral_add (hint_Q_pos.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have h2 : ∫ t in (-B)..(-T_U), F t ≤ (1 + α) * (∫ t in (-B)..(-T_U), (4 / t ^ 2) * ‖Q t‖ ^ 2) +
        (1 + 1 / α) * ((N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 * S_a) * (B - T_U) := by
      have hF_neg_int : IntervalIntegrable F volume (-B) (-T_U) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -B ≤ -T_U)).mpr hint_neg_Ioc
      have hmono := intervalIntegral.integral_mono_on (by linarith : -B ≤ -T_U) hF_neg_int
        ((hint_Q_neg.const_mul (1 + α)).add intervalIntegrable_const)
        fun t ht => hpt_bd t (by linarith [ht.2])
      rw [intervalIntegral.integral_add (hint_Q_neg.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : -T_U - -B = B - T_U := by ring
      rw [hlen] at hmono; linarith
    have htoep := trig_poly_uv_two_sided_le c M hκ0 hκ1 hc₀_ge
    rw [hc_sum] at htoep
    have hQ_tot : (1 / (2 * Real.pi)) * ((∫ t in T_U..B, (4 / t ^ 2) * ‖Q t‖ ^ 2) +
          (∫ t in (-B)..(-T_U), (4 / t ^ 2) * ‖Q t‖ ^ 2)) ≤ (1 / (3 * κ ^ 2 * (Y_j : ℝ))) * S_a := by
      rw [hQ_pos, hQ_neg, ← mul_add]
      calc (1 / (2 * Real.pi)) * ((1 / (Y_j : ℝ)) * _)
          = (1 / (Y_j : ℝ)) * ((1 / (2 * Real.pi)) * _) := by ring
        _ ≤ (1 / (Y_j : ℝ)) * ((1 / (3 * κ ^ 2)) * S_a) := mul_le_mul_of_nonneg_left htoep (by positivity)
        _ = (1 / (3 * κ ^ 2 * (Y_j : ℝ))) * S_a := by ring
    have hBT : B - T_U = 2 * Real.pi * (M : ℝ) * (Y_j : ℝ) := by dsimp [B]; ring
    have herr_eq : (1 / (2 * Real.pi)) * (2 * ((1 + 1 / α) * ((N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 * S_a) * (B - T_U))) =
        (1 + 1 / α) * (2 * (M : ℝ) * (Y_j : ℝ) * (N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4) * S_a := by
      rw [hBT]; field_simp [Real.pi_ne_zero]
    have hmain_eq : (1 + α) * ((1 / (3 * κ ^ 2 * (Y_j : ℝ))) * S_a) =
        ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ))) * S_a := by ring
    have hcomb1 : (1 / (2 * Real.pi)) * ((∫ t in T_U..B, F t) + ∫ t in (-B)..(-T_U), F t) ≤
        (1 + α) * ((1 / (2 * Real.pi)) * ((∫ t in T_U..B, (4 / t ^ 2) * ‖Q t‖ ^ 2) +
          (∫ t in (-B)..(-T_U), (4 / t ^ 2) * ‖Q t‖ ^ 2))) +
        (1 / (2 * Real.pi)) * (2 * ((1 + 1 / α) * ((N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 * S_a) * (B - T_U))) := by
      have hadd := add_le_add h1 h2
      have hmul := mul_le_mul_of_nonneg_left hadd (by positivity : 0 ≤ 1 / (2 * Real.pi))
      linarith
    have hcomb2 : (1 + α) * ((1 / (2 * Real.pi)) * ((∫ t in T_U..B, (4 / t ^ 2) * ‖Q t‖ ^ 2) +
          (∫ t in (-B)..(-T_U), (4 / t ^ 2) * ‖Q t‖ ^ 2))) ≤ ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ))) * S_a := by
      rw [← hmain_eq]; exact mul_le_mul_of_nonneg_left hQ_tot (by positivity)
    linarith
  -- Combine mid-band + high tail!
  rw [hS_mid_tail, MeasureTheory.setIntegral_union hdisj_mt hmeas_tail hint_mid hint_tail, mul_add]
  have hsum_rhs : ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ)) +
        (1 + 1 / α) * (2 * (M : ℝ) * (Y_j : ℝ) * (N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4)) * S_a +
      (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
        4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2) * S_a =
      ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ)) +
        (1 + 1 / α) * (2 * (M : ℝ) * (Y_j : ℝ) * (N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4) +
        (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
          4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2)) * S_a := by ring
  linarith

/-! ## 3. Global `∑_j (microBump y0 δ j y)² ≤ 1` -/

/-- Everywhere upper bound `∑_{j < K} (microBump y0 δ j y)² ≤ 1` for ALL `y : ℝ`! -/
theorem sum_sq_microBump_le_one {y0 δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 2 ≤ K) (y : ℝ) :
    ∑ j ∈ Finset.range K, (microBump y0 δ j y) ^ 2 ≤ 1 := by
  by_cases hmid : y0 + δ ≤ y ∧ y ≤ y0 + (K : ℝ) * δ
  · exact (sum_sq_microBump_eq_one hδ hK hmid.1 hmid.2).le
  · rw [not_and_or] at hmid
    rcases hmid with hlo | hhi
    · push Not at hlo
      have hsub : ({0} : Finset ℕ) ⊆ Finset.range K := by
        intro j hj; simp only [Finset.mem_singleton] at hj; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      · simp only [Finset.sum_singleton]
        have hb := microBump_bounds (y0 := y0) hδ 0 y
        nlinarith [hb.1, hb.2]
      · intro j _ hnot
        simp only [Finset.mem_singleton] at hnot
        have h0 := microBump_eq_zero_of_outside (y0 := y0) hδ j (y := y) (Or.inl (by
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
          nlinarith))
        rw [h0, zero_pow two_ne_zero]
    · push Not at hhi
      have hsub : ({K - 1} : Finset ℕ) ⊆ Finset.range K := by
        intro j hj; simp only [Finset.mem_singleton] at hj; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      · simp only [Finset.sum_singleton]
        have hb := microBump_bounds (y0 := y0) hδ (K - 1) y
        nlinarith [hb.1, hb.2]
      · intro j hj hnot
        simp only [Finset.mem_singleton] at hnot
        have hjlt := Finset.mem_range.mp hj
        have h0 := microBump_eq_zero_of_outside (y0 := y0) hδ j (y := y) (Or.inr (by
          have hj2 : ((j + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ K)
          nlinarith))
        rw [h0, zero_pow two_ne_zero]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `trig_poly_uv_two_sided_le` at `N = 2, M = 1, κ = 1` and `sum_sq_microBump_le_one`. -/
example :
    (1 / (2 * Real.pi)) *
        ((∫ θ in (2 * Real.pi)..(2 * Real.pi + 2 * Real.pi * (1 : ℕ)),
            (4 / θ ^ 2) * ‖∑ k : Fin 2, (1 : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2) +
         (∫ θ in (-(2 * Real.pi + 2 * Real.pi * (1 : ℕ)))..(-(2 * Real.pi)),
            (4 / θ ^ 2) * ‖∑ k : Fin 2, (1 : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ^ 2)) ≤
      (1 / (3 * (1 : ℝ) ^ 2)) * ∑ _k : Fin 2, ‖(1 : ℂ)‖ ^ 2 ∧
    ∑ j ∈ Finset.range 4, (microBump 0 1 j (1 / 2)) ^ 2 ≤ 1 :=
  ⟨trig_poly_uv_two_sided_le (fun _ : Fin 2 => (1 : ℂ)) 1 one_pos le_rfl (by linarith),
   sum_sq_microBump_le_one one_pos (by norm_num) (1 / 2)⟩

end ZeroHardGapAH.ParityPerron
