/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Localization.BFHBump
import MicroWindow.Localization.RieszInterp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# companion Localization — Midpoint Bernstein Inequality & Exact `companion` Lemma 3.1

100% pure-Mathlib proof of the classic Markov–Bernstein midpoint inequality for real polynomials
and its exact specialization to `companion` Lemma 3.1 (`S01` Lem. 2.1, `this-series`, Wave 2A-1):
1. **Midpoint Bernstein Inequality (`midpoint_bernstein_bound` & `midpoint_bernstein_sSup`):**
   For ANY real polynomial `P : Polynomial ℝ`, center `a : ℝ`, and radius `r > 0`:
   `|P.derivative.eval a| ≤ (P.natDegree : ℝ) / r * sSup ((fun x => |P.eval x|) '' Set.Icc (a - r) (a + r))`.
2. **Exact `companion` Lemma 3.1 (`f141_lemma31_bernstein_deriv`):**
   For `Δ ≥ 10`, `X ≥ 1`, `D = bfhBumpPoly Δ X`, `P = bfhBumpSq Δ X`, `d = D.natDegree`, and all `z ∈ ℝ`:
   `|P'(z)| ≤ 800 Δ¹² 1_{z ∈ [-2 Δ⁻⁴, Δ⁻¹ + 2 Δ⁻⁴]} + 2 d Δ⁴ exp(-Δ²) 1_{|z| ≤ X} + 16π Δ⁴⁰ exp(4π Δ⁸ |z|) 1_{|z| > X}`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex Real Finset Set Polynomial

namespace MicroWindow.Localization

noncomputable section

/-! ## 1. Midpoint Bernstein Inequality for Real Polynomials -/

/-- **Unit-Interval Midpoint Bernstein Inequality:**
For any real polynomial `Q : Polynomial ℝ` and `M ≥ 0` with `|Q.eval x| ≤ M` on `[-1, 1]`,
`|Q.derivative.eval 0| ≤ (Q.natDegree : ℝ) * M`. -/
theorem unit_midpoint_bernstein (Q : Polynomial ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ M) :
    |Q.derivative.eval 0| ≤ (Q.natDegree : ℝ) * M := by
  by_cases hd0 : Q.natDegree = 0
  · have hconst : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    rw [hd0, hconst, Polynomial.derivative_C, Polynomial.eval_zero, abs_zero]
    simp
  · set d := Q.natDegree
    have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hmono : ∀ n : ℕ, n ≤ d →
        ((n : ℂ) * (0 : ℂ) ^ (n - 1) * (-1 : ℂ)) =
        (1 / (4 * (d : ℂ))) *
          ∑ k ∈ Finset.range (2 * d),
            ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
              ((Real.cos (Real.pi / 2 + rieszNode d k) : ℝ) : ℂ) ^ n) := fun n hn => by
      have hcos_pow : ∀ θ : ℝ, ((Real.cos θ : ℝ) : ℂ) ^ n =
          ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (n + 1),
              ((Nat.choose n j : ℕ) : ℂ) *
                Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ)) : ℤ) : ℂ) * (θ : ℂ)) := by
        intro θ
        have hcos : ((Real.cos θ : ℝ) : ℂ) =
            (1 / 2 : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) := by
          have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
              ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
            rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
              ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
            rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
            push_cast; ring
          rw [h1, h2]; ring
        rw [hcos, mul_pow, add_pow]
        push_cast
        rw [one_div, inv_pow, one_div]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        have harg : (j : ℂ) * (Complex.I * (θ : ℂ)) + ((n - j : ℕ) : ℂ) * (-Complex.I * (θ : ℂ)) =
            Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) * (θ : ℂ) := by
          rw [Nat.cast_sub hj_le]; push_cast; ring
        rw [harg, mul_comm]; push_cast; rfl
      have hderiv_lhs : HasDerivAt (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ) ^ n)
          ((n : ℂ) * (0 : ℂ) ^ (n - 1) * (-1 : ℂ)) (Real.pi / 2) := by
        have h1 : HasDerivAt (fun θ : ℝ => Real.cos θ) (-Real.sin (Real.pi / 2)) (Real.pi / 2) :=
          Real.hasDerivAt_cos (Real.pi / 2)
        have h2 : HasDerivAt (fun θ : ℝ => (Real.cos θ) ^ n)
            ((n : ℝ) * (Real.cos (Real.pi / 2)) ^ (n - 1) * (-Real.sin (Real.pi / 2))) (Real.pi / 2) :=
          h1.pow n
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h2
        have h3 : HasDerivAt (fun θ : ℝ => (((Real.cos θ) ^ n : ℝ) : ℂ))
            ((((n : ℝ) * (0 : ℝ) ^ (n - 1) * (-1 : ℝ) : ℝ) : ℂ)) (Real.pi / 2) :=
          h2.ofReal_comp
        convert h3 using 1
        · ext θ; simp
        · push_cast; ring
      have hderiv_rhs : HasDerivAt (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ) ^ n)
          (((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (n + 1),
              ((Nat.choose n j : ℕ) : ℂ) *
                (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) *
                  Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ))))
          (Real.pi / 2) := by
        have hfun : (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ) ^ n) = fun (θ : ℝ) =>
            ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
              ∑ j ∈ Finset.range (n + 1),
                ((Nat.choose n j : ℕ) : ℂ) *
                  Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) * (θ : ℂ)) :=
          funext hcos_pow
        rw [hfun]
        refine HasDerivAt.const_mul _ ?_
        have hsum := HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun j _ => by
          have hlin : HasDerivAt (fun θ : ℝ => Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) * (θ : ℂ))
              (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ))) (Real.pi / 2) := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := Real.pi / 2)).const_mul
              (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)))
          have hexp : HasDerivAt
              (fun θ : ℝ => Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) * (θ : ℂ)))
              (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) *
                Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ)))
              (Real.pi / 2) := by
            simpa [mul_comm] using hlin.cexp
          exact hexp.const_mul ((Nat.choose n j : ℕ) : ℂ)
        exact hsum
      have hderiv_eq := hderiv_lhs.unique hderiv_rhs
      rw [hderiv_eq]
      simp_rw [hcos_pow (Real.pi / 2 + rieszNode d _)]
      have hswap :
          (1 / (4 * (d : ℂ))) *
            ∑ k ∈ Finset.range (2 * d),
              ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
                (((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
                  ∑ j ∈ Finset.range (n + 1),
                    ((Nat.choose n j : ℕ) : ℂ) *
                      Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) *
                        ((Real.pi / 2 + rieszNode d k : ℝ) : ℂ)))) =
          ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
            ∑ j ∈ Finset.range (n + 1),
              ((Nat.choose n j : ℕ) : ℂ) *
                (Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ)) *
                  ((1 / (4 * (d : ℂ))) *
                    ∑ k ∈ Finset.range (2 * d),
                      ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
                        Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) *
                          (rieszNode d k : ℂ))))) := by
        have hstep : ∀ k ∈ Finset.range (2 * d),
            ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
              (((1 / (2 : ℝ) ^ n : ℝ) : ℂ) *
                ∑ j ∈ Finset.range (n + 1),
                  ((Nat.choose n j : ℕ) : ℂ) *
                    Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) *
                      ((Real.pi / 2 + rieszNode d k : ℝ) : ℂ)))) =
            ∑ j ∈ Finset.range (n + 1),
              ((1 / (2 : ℝ) ^ n : ℝ) : ℂ) * ((Nat.choose n j : ℕ) : ℂ) *
                Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ)) *
                ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) *
                    (rieszNode d k : ℂ))) := fun k _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hadd : Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) *
                ((Real.pi / 2 + rieszNode d k : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) * ((Real.pi / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((2 * (j : ℤ) - (n : ℤ) : ℤ) : ℂ)) * (rieszNode d k : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hadd]; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hswap]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [riesz_interp_exp hd (m := 2 * (j : ℤ) - (n : ℤ)) (by omega) (by omega)]
      ring
    have hQ_deriv : -((Q.derivative.eval 0 : ℝ) : ℂ) =
        ∑ n ∈ Finset.range (d + 1), ((Q.coeff n : ℝ) : ℂ) * ((n : ℂ) * (0 : ℂ) ^ (n - 1) * (-1 : ℂ)) := by
      have h1 : Q.derivative.eval 0 = Q.coeff 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
      rw [h1]
      have hterm : ∀ n ∈ Finset.range (d + 1),
          ((Q.coeff n : ℝ) : ℂ) * ((n : ℂ) * (0 : ℂ) ^ (n - 1) * (-1 : ℂ)) =
            if n = 1 then -((Q.coeff 1 : ℝ) : ℂ) else 0 := fun n _ => by
        cases n with
        | zero => simp
        | succ m =>
          cases m with
          | zero => simp
          | succ k => simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have h1mem : 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      simp [h1mem]
    have hQ_eval : ∀ θ : ℝ, ((Q.eval (Real.cos θ) : ℝ) : ℂ) =
        ∑ n ∈ Finset.range (d + 1), ((Q.coeff n : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) ^ n := fun θ => by
      rw [Polynomial.eval_eq_sum_range (p := Q) (x := Real.cos θ), Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun n _ => by push_cast; rfl
    have hQ_riesz : -((Q.derivative.eval 0 : ℝ) : ℂ) =
        (1 / (4 * (d : ℂ))) *
          ∑ k ∈ Finset.range (2 * d),
            ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
              ((Q.eval (Real.cos (Real.pi / 2 + rieszNode d k)) : ℝ) : ℂ)) := by
      rw [hQ_deriv]
      have h1 : ∑ n ∈ Finset.range (d + 1),
            ((Q.coeff n : ℝ) : ℂ) * ((n : ℂ) * (0 : ℂ) ^ (n - 1) * (-1 : ℂ)) =
          ∑ n ∈ Finset.range (d + 1), ((Q.coeff n : ℝ) : ℂ) *
            ((1 / (4 * (d : ℂ))) * ∑ k ∈ Finset.range (2 * d),
              ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
                ((Real.cos (Real.pi / 2 + rieszNode d k) : ℝ) : ℂ) ^ n)) :=
        Finset.sum_congr rfl fun n hn => by
          rw [hmono n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
      rw [h1]
      simp_rw [hQ_eval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_congr rfl fun n _ => by ring
    have hnorm := congrArg norm hQ_riesz
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one,
      norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at hnorm
    rw [hnorm]
    have hsum_le :
        ‖∑ k ∈ Finset.range (2 * d),
          ((((-1 : ℝ) ^ k / (Real.sin (rieszNode d k / 2)) ^ 2 : ℝ) : ℂ) *
            ((Q.eval (Real.cos (Real.pi / 2 + rieszNode d k)) : ℝ) : ℂ))‖ ≤
        (∑ k ∈ Finset.range (2 * d), (1 / (Real.sin (rieszNode d k / 2)) ^ 2)) * M := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (sq_nonneg _)]
      have hcos_mem : Real.cos (Real.pi / 2 + rieszNode d k) ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      exact mul_le_mul_of_nonneg_left (hbdd _ hcos_mem) (by positivity)
    calc (1 / (4 * (d : ℝ))) * _
        ≤ (1 / (4 * (d : ℝ))) * ((∑ k ∈ Finset.range (2 * d), (1 / (Real.sin (rieszNode d k / 2)) ^ 2)) * M) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((1 / (4 * (d : ℝ))) * ∑ k ∈ Finset.range (2 * d), (1 / (Real.sin (rieszNode d k / 2)) ^ 2)) * M := by
          ring
      _ = (d : ℝ) * M := by rw [riesz_weight_sum hd]

/-- **Midpoint Bernstein Inequality (Upper-Bound Form):**
For ANY real polynomial `P : Polynomial ℝ`, center `a : ℝ`, radius `r > 0`, and bound `M ≥ 0`
with `|P.eval x| ≤ M` on `[a - r, a + r]`:
`|P.derivative.eval a| ≤ (P.natDegree : ℝ) / r * M`. -/
theorem midpoint_bernstein_bound (P : Polynomial ℝ) (a : ℝ) {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hbdd : ∀ x ∈ Set.Icc (a - r) (a + r), |P.eval x| ≤ M) :
    |P.derivative.eval a| ≤ (P.natDegree : ℝ) / r * M := by
  let L : Polynomial ℝ := Polynomial.C r * Polynomial.X + Polynomial.C a
  let Q : Polynomial ℝ := P.comp L
  have hQ_eval : ∀ x : ℝ, Q.eval x = P.eval (a + r * x) := fun x => by
    dsimp only [Q, L]; rw [Polynomial.eval_comp]; simp [add_comm]
  have hQ_deg : Q.natDegree ≤ P.natDegree := by
    dsimp only [Q, L]
    have hLdeg : (Polynomial.C r * Polynomial.X + Polynomial.C a).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp [Polynomial.natDegree_C_mul_X _ hr.ne']
    exact (Polynomial.natDegree_comp_le).trans (by simpa using Nat.mul_le_mul_left P.natDegree hLdeg)
  have hQ_deriv0 : Q.derivative.eval 0 = r * P.derivative.eval a := by
    dsimp only [Q, L]
    rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp]
    have hL0 : (Polynomial.C r * Polynomial.X + Polynomial.C a).eval 0 = a := by simp
    have hLd : (Polynomial.C r * Polynomial.X + Polynomial.C a).derivative = Polynomial.C r := by
      simp [Polynomial.derivative_add]
    rw [hL0, hLd, Polynomial.eval_C, mul_comm]
  have hQ_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ M := fun x hx => by
    rw [hQ_eval]
    exact hbdd (a + r * x) ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hunit := unit_midpoint_bernstein Q hM hQ_bdd
  rw [hQ_deriv0, abs_mul, abs_of_pos hr] at hunit
  have hdegR : (Q.natDegree : ℝ) ≤ (P.natDegree : ℝ) := by exact_mod_cast hQ_deg
  have hle : r * |P.derivative.eval a| ≤ (P.natDegree : ℝ) * M :=
    hunit.trans (mul_le_mul_of_nonneg_right hdegR hM)
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  linarith

/-- **Midpoint Bernstein Inequality (`sSup` Form):**
For ANY real polynomial `P : Polynomial ℝ`, center `a : ℝ`, and radius `r > 0`:
`|P.derivative.eval a| ≤ (P.natDegree : ℝ) / r * sSup ((fun x => |P.eval x|) '' Set.Icc (a - r) (a + r))`. -/
theorem midpoint_bernstein_sSup (P : Polynomial ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    |P.derivative.eval a| ≤
      (P.natDegree : ℝ) / r * sSup ((fun x => |P.eval x|) '' Set.Icc (a - r) (a + r)) := by
  have hcomp : IsCompact ((fun x => |P.eval x|) '' Set.Icc (a - r) (a + r)) :=
    isCompact_Icc.image P.continuous.abs
  have hbdd : BddAbove ((fun x => |P.eval x|) '' Set.Icc (a - r) (a + r)) := hcomp.bddAbove
  have hnonneg : 0 ≤ sSup ((fun x => |P.eval x|) '' Set.Icc (a - r) (a + r)) :=
    (abs_nonneg (P.eval a)).trans (le_csSup hbdd ⟨a, ⟨by linarith, by linarith⟩, rfl⟩)
  exact midpoint_bernstein_bound P a hr hnonneg fun x hx => le_csSup hbdd ⟨x, hx, rfl⟩

/-! ## 2. Exact `companion` Lemma 3.1 (`S01` Lem. 2.1 — Bernstein Localized Derivative Bound) -/

/-- **Exact `companion` Lemma 3.1 (`S01` Lem. 2.1, Eq. (2.4)):**
For `Δ ≥ 10`, `X ≥ 1`, `D = bfhBumpPoly Δ X`, `P = bfhBumpSq Δ X`, `d = D.natDegree`, and ALL `z ∈ ℝ`:
`|P'(z)| ≤ 800 Δ¹² 1_{z ∈ [-2 Δ⁻⁴, Δ⁻¹ + 2 Δ⁻⁴]} + 2 d Δ⁴ exp(-Δ²) 1_{|z| ≤ X} + 16π Δ⁴⁰ exp(4π Δ⁸ |z|) 1_{|z| > X}`. -/
theorem f141_lemma31_bernstein_deriv {Δ X : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) (z : ℝ) :
    let D := bfhBumpPoly Δ X
    let P := bfhBumpSq Δ X
    let d := D.natDegree
    |P.derivative.eval z| ≤
      (if z ∈ Set.Icc (-2 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 2 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) +
      (if |z| ≤ X then 2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) else 0) +
      (if X < |z| then 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) else 0) := by
  intro D P d
  have hΔpos : 0 < Δ := by linarith
  have hXpos : 0 < X := by linarith
  have hterm1_nn : 0 ≤ (if z ∈ Set.Icc (-2 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 2 * Δ ^ (-4 : ℤ))
      then 800 * Δ ^ 12 else 0) := by split_ifs <;> positivity
  have hterm2_nn : 0 ≤ (if |z| ≤ X then 2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) else 0) := by
    split_ifs <;> positivity
  have hterm3_nn : 0 ≤ (if X < |z| then 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|)
      else 0) := by split_ifs <;> positivity
  have hPdeg : (P.natDegree : ℝ) ≤ 2 * (d : ℝ) := by
    have : P.natDegree ≤ 2 * d := by
      dsimp only [P, bfhBumpSq, d, D]; rw [sq]; exact Polynomial.natDegree_mul_le.trans (by omega)
    exact_mod_cast this
  by_cases hzX : |z| ≤ X
  · by_cases hact : z ∈ Set.Icc (-2 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 2 * Δ ^ (-4 : ℤ))
    · have hbern := midpoint_bernstein_bound P z hXpos (by norm_num : (0 : ℝ) ≤ 2) fun x hx => by
        have hx_abs : |x| ≤ 2 * X := abs_le.mpr ⟨by linarith [hx.1, (abs_le.mp hzX).1],
          by linarith [hx.2, (abs_le.mp hzX).2]⟩
        rw [abs_of_nonneg (bfhBumpSq_nonneg Δ X x)]
        exact bfhBumpSq_le_two hΔ hX hx_abs
      have hdegP := bfhBumpSq_natDegree_le hΔ hX
      have hbound : (P.natDegree : ℝ) / X * 2 ≤ 800 * Δ ^ 12 := by
        calc (P.natDegree : ℝ) / X * 2
            ≤ (400 * X * Δ ^ 12) / X * 2 := by gcongr
          _ = 800 * Δ ^ 12 := by field_simp [hXpos.ne']; ring
      have h1 : |P.derivative.eval z| ≤ 800 * Δ ^ 12 := hbern.trans hbound
      simp only [hact, ↓reduceIte]
      linarith [hterm2_nn, hterm3_nn]
    · set r := Δ ^ (-4 : ℤ)
      have hr_pos : 0 < r := by dsimp only [r]; rw [zpow_neg]; norm_cast; positivity
      have hr_le_X : r ≤ X := by
        dsimp only [r]; rw [zpow_neg]; norm_cast
        have h1 : (1 : ℝ) ≤ Δ ^ 4 := one_le_pow₀ (by linarith)
        have h2 : (Δ ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith
      have hbern := midpoint_bernstein_bound P z hr_pos (Real.exp_pos (-Δ ^ 2)).le fun x hx => by
        have hx_abs : |x| ≤ 2 * X := abs_le.mpr ⟨by linarith [hx.1, (abs_le.mp hzX).1, hr_le_X],
          by linarith [hx.2, (abs_le.mp hzX).2, hr_le_X]⟩
        have hx_off : x ∉ Set.Icc (-r) (Δ⁻¹ + r) := fun hmem =>
          hact ⟨by linarith [hx.2, hmem.1], by linarith [hx.1, hmem.2]⟩
        rw [abs_of_nonneg (bfhBumpSq_nonneg Δ X x)]
        exact (bfhBumpSq_off_support_le hΔ hX hx_abs hx_off).2
      have hinv_r : (1 : ℝ) / r = Δ ^ 4 := by
        dsimp only [r]; rw [zpow_neg]; norm_cast; rw [one_div, inv_inv]
      have hbound : (P.natDegree : ℝ) / r * Real.exp (-Δ ^ 2) ≤
          2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) := by
        calc (P.natDegree : ℝ) / r * Real.exp (-Δ ^ 2)
            = (P.natDegree : ℝ) * (1 / r) * Real.exp (-Δ ^ 2) := by ring
          _ = (P.natDegree : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) := by rw [hinv_r]
          _ ≤ 2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) := by gcongr
      have h2 : |P.derivative.eval z| ≤ 2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) := hbern.trans hbound
      simp only [hzX, ↓reduceIte]
      linarith [hterm1_nn, hterm3_nn]
  · have hz_gt : X < |z| := lt_of_not_ge hzX
    have hPderiv : P.derivative.eval z = 2 * D.eval z * D.derivative.eval z := by
      dsimp only [P, bfhBumpSq, D]
      rw [sq, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
      ring
    rw [hPderiv, abs_mul, abs_mul, abs_of_pos two_pos]
    have hD := bfhBumpPoly_global_bound (X := X) hΔ z
    have hD' := bfhBumpPoly_deriv_global_bound (X := X) hΔ z
    have hprod : 2 * |D.eval z| * |D.derivative.eval z| ≤
        16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) := by
      have h1 := mul_le_mul hD hD' (abs_nonneg _) (by positivity)
      have hexp : Real.exp (2 * Real.pi * Δ ^ 8 * |z|) * Real.exp (2 * Real.pi * Δ ^ 8 * |z|) =
          Real.exp (4 * Real.pi * Δ ^ 8 * |z|) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : 2 * (|D.eval z| * |D.derivative.eval z|) ≤
          2 * ((2 * Δ ^ 16 * Real.exp (2 * Real.pi * Δ ^ 8 * |z|)) *
            (4 * Real.pi * Δ ^ 24 * Real.exp (2 * Real.pi * Δ ^ 8 * |z|))) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      calc 2 * |D.eval z| * |D.derivative.eval z|
          = 2 * (|D.eval z| * |D.derivative.eval z|) := by ring
        _ ≤ 2 * ((2 * Δ ^ 16 * Real.exp (2 * Real.pi * Δ ^ 8 * |z|)) *
              (4 * Real.pi * Δ ^ 24 * Real.exp (2 * Real.pi * Δ ^ 8 * |z|))) := h2
        _ = 16 * Real.pi * Δ ^ 40 *
              (Real.exp (2 * Real.pi * Δ ^ 8 * |z|) * Real.exp (2 * Real.pi * Δ ^ 8 * |z|)) := by ring
        _ = 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) := by rw [hexp]
    simp only [hz_gt, ↓reduceIte]
    linarith [hterm1_nn, hterm2_nn]

end

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness #1: Midpoint Bernstein at `a = 0, r = 1` on `P(x) = x` (`|P'(0)| = 1 ≤ 1`). -/
example : |(Polynomial.X : Polynomial ℝ).derivative.eval 0| ≤
    ((Polynomial.X : Polynomial ℝ).natDegree : ℝ) / 1 *
      sSup ((fun x => |(Polynomial.X : Polynomial ℝ).eval x|) '' Set.Icc (0 - 1) (0 + 1)) :=
  midpoint_bernstein_sSup Polynomial.X 0 one_pos

/-- Non-vacuity witness #2: `companion` Lemma 3.1 instantiated at `Δ = 10, X = 1, z = 0`. -/
example :
    |(bfhBumpSq 10 1).derivative.eval 0| ≤
      (if (0 : ℝ) ∈ Set.Icc (-2 * (10 : ℝ) ^ (-4 : ℤ)) ((10 : ℝ)⁻¹ + 2 * (10 : ℝ) ^ (-4 : ℤ))
        then 800 * (10 : ℝ) ^ 12 else 0) +
      (if |(0 : ℝ)| ≤ 1 then 2 * ((bfhBumpPoly 10 1).natDegree : ℝ) * (10 : ℝ) ^ 4 * Real.exp (-(10 : ℝ) ^ 2) else 0) +
      (if (1 : ℝ) < |(0 : ℝ)| then 16 * Real.pi * (10 : ℝ) ^ 40 * Real.exp (4 * Real.pi * (10 : ℝ) ^ 8 * |(0 : ℝ)|) else 0) :=
  f141_lemma31_bernstein_deriv (by norm_num) (by norm_num) 0

end MicroWindow.Localization
