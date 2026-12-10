/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.Core
import MicroWindow.SeamC.BFHVarianceAndMoments

/-!
# companion Seam (c) — Holomorphic Tilt `E₁^{hol}` & FTC Steinhaus Prime-Shift (`SeamCHolomorphicSteinhaus`)

100% pure-Mathlib holomorphic tilt machinery for Proposition 4.1 (`companion` §4):
- `E1_hol N T δ s := truncExp N ((1 / 2 : ℂ) * P_1 T δ s)`
- `truncExp_sub_exp_norm_le` & `seam_c_holomorphic_indicator_le` (companion `(4.1)` via `F141MicroWindow.seam_c_case_a_slope_and_taylor.2`)
- Exact derivative `hasDerivAt_truncExp`: `(truncExp (k + 1))' = truncExp k`
- Exact binomial shift `truncExp_add_eq`
- Steinhaus `L²` bound `steinhaus_truncExp_l2_le` (`≤ exp (∑ ‖a p‖²)`)
- Exact FTC Steinhaus prime-shift bound `steinhaus_E1_hol_prime_shift_le`:
  `|E_rand P [‖truncExp (N + 1) (∑ q : P, a q.1 * X_q)‖² * cos (θ p)]| ≤ 2 ‖a p‖ e^{2 ‖a p‖} e^{∑ q ∈ P, ‖a q‖²}`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open HardGapBarrier1.HarperComb

namespace MicroWindow.SeamC

noncomputable section

/-- Holomorphic tilt `E₁^{hol}(s) := E_N((1/2) P_1(s))` on `p ≤ x₀(T)`. -/
def E1_hol (N : ℕ) (T δ : ℝ) (s : ℂ) : ℂ :=
  truncExp N ((1 / 2 : ℂ) * P_1 T δ s)

/-! ## 0. Tiny Finset Continuity & Integration Helpers -/

private lemma cont_finset_sum {X α E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset α) (f : α → X → E)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x => ∑ a ∈ s, f a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma cont_finset_prod {X α E : Type*} [TopologicalSpace X] [CommMonoid E]
    [TopologicalSpace E] [ContinuousMul E] (s : Finset α) (f : α → X → E)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x => ∏ a ∈ s, f a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma integrable_finset_sum' {X α E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset α) (f : α → X → E)
    (hf : ∀ a ∈ s, Integrable (f a) μ) : Integrable (fun x => ∑ a ∈ s, f a x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma integral_finset_sum' {X α E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (s : Finset α) (f : α → X → E)
    (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∫ x, (∑ a ∈ s, f a x) ∂μ = ∑ a ∈ s, ∫ x, f a x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s f fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private lemma continuous_truncExp (k : ℕ) : Continuous (truncExp k) := by
  unfold truncExp
  exact cont_finset_sum (Finset.range (k + 1)) (fun d z => z ^ d / (Nat.factorial d : ℂ))
    fun d _ => (continuous_pow d).div_const _

/-! ## 1. Sharp Holomorphic Taylor Remainder & Indicator Bound (`(4.1)`) -/

private lemma factorial_mul_pow_le_factorial_add (m j : ℕ) :
    Nat.factorial m * m ^ j ≤ Nat.factorial (j + m) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, show k + 1 + m = (k + m) + 1 by omega, Nat.factorial_succ, mul_comm (k + m + 1)]
    exact Nat.mul_le_mul ih (by omega)

/-- Sharp Taylor remainder `(4.1)`: for `1 ≤ V`, `N = ⌊2 * V⌋₊`, and `‖z‖ ≤ V / 4`,
`‖exp z - truncExp N z‖ ≤ (8 / 7) * (e / 8) ^ (2 * V)`. -/
theorem truncExp_sub_exp_norm_le {V : ℝ} (hV : 1 ≤ V) {z : ℂ} (hz : ‖z‖ ≤ V / 4) :
    ‖Complex.exp z - truncExp ⌊2 * V⌋₊ z‖ ≤ (8 / 7 : ℝ) * (Real.exp 1 / 8) ^ (2 * V) := by
  set N : ℕ := ⌊2 * V⌋₊
  have h2V_lt : 2 * V < ((N + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (2 * V)
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by linarith only [hV, h2V_lt]
  have hhs : HasSum (fun d : ℕ => z ^ d / (Nat.factorial d : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z
  have hsumm : Summable (fun d : ℕ => z ^ d / (Nat.factorial d : ℂ)) := hhs.summable
  have hrem_eq : Complex.exp z - truncExp N z =
      ∑' j : ℕ, z ^ (j + (N + 1)) / (Nat.factorial (j + (N + 1)) : ℂ) := by
    rw [← hhs.tsum_eq, truncExp]
    exact (eq_sub_of_add_eq' (hsumm.sum_add_tsum_nat_add (N + 1))).symm
  have hrat : ‖z‖ / ((N + 1 : ℕ) : ℝ) ≤ 1 / 8 := by
    rw [div_le_iff₀ hN1_pos]; linarith only [hz, h2V_lt]
  have hterm : ∀ j : ℕ, ‖z ^ (j + (N + 1)) / (Nat.factorial (j + (N + 1)) : ℂ)‖ ≤
        (‖z‖ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * (1 / 8 : ℝ) ^ j := fun j => by
    rw [norm_div, norm_pow, Complex.norm_natCast, pow_add]
    have hfac : (Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ j ≤ (Nat.factorial (j + (N + 1)) : ℝ) := by
      exact_mod_cast factorial_mul_pow_le_factorial_add (N + 1) j
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ ‖z‖ ^ j * ‖z‖ ^ (N + 1)) (by positivity) hfac
    have h2 : ‖z‖ ^ j * ‖z‖ ^ (N + 1) / ((Nat.factorial (N + 1) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ j) =
        (‖z‖ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * (‖z‖ / ((N + 1 : ℕ) : ℝ)) ^ j := by
      rw [div_pow]; field_simp [hN1_pos.ne', (Nat.factorial_pos (N + 1)).ne']
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat j) (by positivity))
  have htsum : ‖Complex.exp z - truncExp N z‖ ≤ (8 / 7 : ℝ) * (‖z‖ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) := by
    rw [hrem_eq]
    calc ‖∑' j : ℕ, z ^ (j + (N + 1)) / (Nat.factorial (j + (N + 1)) : ℂ)‖
        ≤ ∑' j : ℕ, ‖z ^ (j + (N + 1)) / (Nat.factorial (j + (N + 1)) : ℂ)‖ :=
          norm_tsum_le_tsum_norm (hsumm.comp_injective (add_left_injective (N + 1))).norm
      _ ≤ ∑' j : ℕ, (‖z‖ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) * (1 / 8 : ℝ) ^ j :=
          (hsumm.comp_injective (add_left_injective (N + 1))).norm.tsum_le_tsum hterm
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      _ = (8 / 7 : ℝ) * (‖z‖ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ)) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hstirl : ‖z‖ ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) ≤ (Real.exp 1 / 8) ^ (2 * V) := by
    have h1 := div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) (N + 1)) (by positivity) (pow_div_exp_le_factorial (N + 1))
    have h2 : ‖z‖ ^ (N + 1) / (((N + 1 : ℕ) : ℝ) ^ (N + 1) / Real.exp ((N + 1 : ℕ) : ℝ)) =
        (Real.exp 1 * (‖z‖ / ((N + 1 : ℕ) : ℝ))) ^ (N + 1) := by
      rw [mul_pow, div_pow, ← Real.exp_nat_mul, mul_one]; field_simp [hN1_pos.ne']
    have h3 : (Real.exp 1 * (‖z‖ / ((N + 1 : ℕ) : ℝ))) ^ (N + 1) ≤ (Real.exp 1 / 8) ^ (N + 1) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith only [hrat, Real.exp_pos 1]) (N + 1)
    have h4 : (Real.exp 1 / 8) ^ (N + 1) ≤ (Real.exp 1 / 8) ^ (2 * V) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith only [Real.exp_one_lt_d9]) h2V_lt.le
    exact h1.trans (h2 ▸ h3.trans h4)
  exact htsum.trans (mul_le_mul_of_nonneg_left hstirl (by norm_num))

/-- **Holomorphic Indicator Bound (`companion` `(4.1)`):**
For `1 ≤ V`, whenever `u - 1 ≤ S_1 T δ t` and `‖P_1 T δ s‖ ≤ V / 2`,
`1 ≤ 4 * Real.exp (1 - u) * ‖E1_hol ⌊2 * V⌋₊ T δ s‖ ^ 2`. -/
theorem seam_c_holomorphic_indicator_le {V u T δ t : ℝ} (hV : 1 ≤ V)
    (hu : u - 1 ≤ S_1 T δ t)
    (hP1 : ‖P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ V / 2) :
    1 ≤ 4 * Real.exp (1 - u) * ‖E1_hol ⌊2 * V⌋₊ T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
  set z : ℂ := (1 / 2 : ℂ) * P_1 T δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hz : ‖z‖ ≤ V / 4 := by
    dsimp only [z]; rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith only [hP1]
  have hrem : ‖Complex.exp z - truncExp ⌊2 * V⌋₊ z‖ ≤ (1 / 2 : ℝ) * ‖Complex.exp z‖ := by
    have h1 := (truncExp_sub_exp_norm_le hV hz).trans (seam_c_case_a_slope_and_taylor.2 V hV)
    have h2 : -V / 4 ≤ z.re := by linarith only [hz, (abs_le.mp (Complex.abs_re_le_norm z)).1]
    rw [Complex.norm_exp]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num))
  have htri : (1 / 2 : ℝ) * ‖Complex.exp z‖ ≤ ‖truncExp ⌊2 * V⌋₊ z‖ := by
    have hsub := norm_sub_norm_le (Complex.exp z) (truncExp ⌊2 * V⌋₊ z)
    linarith only [hsub, hrem]
  have hsq : Real.exp (2 * z.re) ≤ 4 * ‖truncExp ⌊2 * V⌋₊ z‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) htri 2
    rw [mul_pow, Complex.norm_exp, ← Real.exp_nat_mul] at h1
    push_cast at h1; linarith only [h1]
  have hzre : 2 * z.re = S_1 T δ t := by
    dsimp only [z]; unfold S_1; simp [Complex.mul_re]
  rw [hzre] at hsq
  have hprod : 1 ≤ Real.exp (1 - u) * Real.exp (S_1 T δ t) := by
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp ((1 - u) + S_1 T δ t) := Real.exp_le_exp.mpr (by linarith only [hu])
      _ = Real.exp (1 - u) * Real.exp (S_1 T δ t) := Real.exp_add _ _
  have h4 := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (1 - u)).le
  change 1 ≤ 4 * Real.exp (1 - u) * ‖truncExp ⌊2 * V⌋₊ z‖ ^ 2
  linarith only [hprod, h4, show Real.exp (1 - u) * (4 * ‖truncExp ⌊2 * V⌋₊ z‖ ^ 2) =
    4 * Real.exp (1 - u) * ‖truncExp ⌊2 * V⌋₊ z‖ ^ 2 by ring]

/-! ## 2. Exact Derivative `E_{k+1}' = E_k` & Binomial Shift Identity -/

/-- Exact complex derivative `E_{k+1}'(z) = E_k(z)`. -/
theorem hasDerivAt_truncExp (k : ℕ) (z : ℂ) :
    HasDerivAt (truncExp (k + 1)) (truncExp k z) z := by
  induction k with
  | zero =>
    have heq : truncExp 1 = fun w : ℂ => 1 + w := by ext w; simp [truncExp, Finset.sum_range_succ]
    rw [heq]; simpa [truncExp] using (hasDerivAt_id z).const_add (1 : ℂ)
  | succ m ih =>
    have heq : truncExp (m + 2) = fun w : ℂ => truncExp (m + 1) w + w ^ (m + 2) / (Nat.factorial (m + 2) : ℂ) := by
      ext w; unfold truncExp; rw [Finset.sum_range_succ]
    have hterm : HasDerivAt (fun w : ℂ => w ^ (m + 2) / (Nat.factorial (m + 2) : ℂ))
        (z ^ (m + 1) / (Nat.factorial (m + 1) : ℂ)) z := by
      have h1 := (hasDerivAt_pow (m + 2) z).div_const (Nat.factorial (m + 2) : ℂ)
      have hval : ((m + 2 : ℕ) : ℂ) * z ^ (m + 2 - 1) / (Nat.factorial (m + 2) : ℂ) =
          z ^ (m + 1) / (Nat.factorial (m + 1) : ℂ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, show m + 2 - 1 = m + 1 by omega,
          mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
      rw [← hval]; exact h1
    have hsum := ih.fun_add hterm
    have hrhs : truncExp m z + z ^ (m + 1) / (Nat.factorial (m + 1) : ℂ) = truncExp (m + 1) z := by
      unfold truncExp; rw [← Finset.sum_range_succ]
    rw [heq, ← hrhs]; exact hsum

/-- Exact polynomial binomial shift identity:
`E_k(z₀ + h) = ∑_{j=0}^k (h^j / j!) E_{k - j}(z₀)`. -/
theorem truncExp_add_eq (k : ℕ) (z₀ h : ℂ) :
    truncExp k (z₀ + h) = ∑ j ∈ Finset.range (k + 1), (h ^ j / (Nat.factorial j : ℂ)) * truncExp (k - j) z₀ := by
  induction k with
  | zero => simp [truncExp]
  | succ m ih =>
    have hsplit : truncExp (m + 1) (z₀ + h) = truncExp m (z₀ + h) + (z₀ + h) ^ (m + 1) / (Nat.factorial (m + 1) : ℂ) := by
      unfold truncExp; rw [Finset.sum_range_succ]
    rw [hsplit, ih, add_pow, Finset.sum_div]
    have hbin : ∑ j ∈ Finset.range (m + 2), z₀ ^ j * h ^ (m + 1 - j) * ((m + 1).choose j : ℂ) / (Nat.factorial (m + 1) : ℂ) =
        ∑ j ∈ Finset.range (m + 2), (h ^ j / (Nat.factorial j : ℂ)) * (z₀ ^ (m + 1 - j) / (Nat.factorial (m + 1 - j) : ℂ)) := by
      rw [← Finset.sum_range_reflect (fun j => (h ^ j / (Nat.factorial j : ℂ)) * (z₀ ^ (m + 1 - j) / (Nat.factorial (m + 1 - j) : ℂ))) (m + 2)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 2 - 1 - j = m + 1 - j by omega, show m + 1 - (m + 1 - j) = j by omega]
      have hchC : ((m + 1).choose j : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (m + 1 - j) : ℂ) =
          (Nat.factorial (m + 1) : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
      have hf1 : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne'
      have hf2 : (Nat.factorial (m + 1 - j) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hf3 : (Nat.factorial (m + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      field_simp [hf1, hf2, hf3]
      linear_combination h ^ (m + 1 - j) * z₀ ^ j * hchC
    rw [hbin, Finset.sum_range_succ (fun j => (h ^ j / (Nat.factorial j : ℂ)) * (z₀ ^ (m + 1 - j) / (Nat.factorial (m + 1 - j) : ℂ))) (m + 1),
      Finset.sum_range_succ (fun j => (h ^ j / (Nat.factorial j : ℂ)) * truncExp (m + 1 - j) z₀) (m + 1)]
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, truncExp]
    rw [Finset.sum_range_one, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub, ← mul_add]; congr 1; exact (Finset.sum_range_succ _ _).symm
    · simp

/-! ## 3. Steinhaus Orthogonality, Measure-Preserving Flip & Exact FTC Prime-Shift Bound -/

/-- Orthogonality of homogeneous degrees under the genuine Steinhaus product measure:
for `n ≠ m`, `E_rand P [Z^n * conj(Z^m)] = 0`. -/
lemma E_rand_primePoly_pow_mul_conj_eq_zero {P : Finset ℕ} (a : ℕ → ℂ) {n m : ℕ} (hnm : n ≠ m) :
    E_rand P (fun θ => (∑ p : P, a p.1 * steinhausX p θ) ^ n *
      starRingEnd ℂ ((∑ p : P, a p.1 * steinhausX p θ) ^ m)) = 0 := by
  set ef : (Fin n → P) → (Fin m → P) → P → ℤ := fun f g p =>
    ((Finset.univ.filter fun i : Fin n => f i = p).card : ℤ) -
      ((Finset.univ.filter fun j : Fin m => g j = p).card : ℤ)
  have hsum_eq : ∀ θ : P → ℝ,
      (∑ p : P, a p.1 * steinhausX p θ) ^ n * starRingEnd ℂ ((∑ p : P, a p.1 * steinhausX p θ) ^ m) =
        ∑ f : Fin n → P, ∑ g : Fin m → P,
          ((∏ i : Fin n, a (f i).1) * starRingEnd ℂ (∏ j : Fin m, a (g j).1)) *
            ∏ p : P, Complex.exp (((ef f g p : ℝ) * θ p : ℝ) * Complex.I) := by
    intro θ
    have hpow : ∀ (k : ℕ), (∑ p : P, a p.1 * steinhausX p θ) ^ k =
        ∑ f : Fin k → P, (∏ i : Fin k, a (f i).1) * ∏ i : Fin k, steinhausX (f i) θ := fun k => by
      rw [Fintype.sum_pow]; refine Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
    rw [hpow n, hpow m, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_; rw [map_mul]
    have hX : (∏ i : Fin n, steinhausX (f i) θ) * starRingEnd ℂ (∏ j : Fin m, steinhausX (g j) θ) =
        ∏ p : P, Complex.exp (((ef f g p : ℝ) * θ p : ℝ) * Complex.I) := by
      have h1 : ∏ i : Fin n, steinhausX (f i) θ =
          ∏ p : P, Complex.exp (((Finset.univ.filter fun i : Fin n => f i = p).card : ℂ) * ((θ p : ℂ) * Complex.I)) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := (Finset.univ : Finset P)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun p _ => ?_
        have hcon : ∏ i ∈ Finset.univ.filter (fun i : Fin n => f i = p), steinhausX (f i) θ =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin n => f i = p), Complex.exp ((θ p : ℂ) * Complex.I) :=
          Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; rfl
        rw [hcon, Finset.prod_const, ← Complex.exp_nat_mul]
      have h2 : starRingEnd ℂ (∏ j : Fin m, steinhausX (g j) θ) =
          ∏ p : P, Complex.exp (-(((Finset.univ.filter fun j : Fin m => g j = p).card : ℂ) * ((θ p : ℂ) * Complex.I))) := by
        rw [map_prod, ← Finset.prod_fiberwise_of_maps_to (g := g) (t := (Finset.univ : Finset P)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun p _ => ?_
        have hcon : ∏ j ∈ Finset.univ.filter (fun j : Fin m => g j = p), starRingEnd ℂ (steinhausX (g j) θ) =
            ∏ _j ∈ Finset.univ.filter (fun j : Fin m => g j = p), Complex.exp (-((θ p : ℂ) * Complex.I)) :=
          Finset.prod_congr rfl fun j hj => by
            rw [(Finset.mem_filter.mp hj).2]; unfold steinhausX; rw [← Complex.exp_conj]; congr 1; simp [mul_comm]
        rw [hcon, Finset.prod_const, ← Complex.exp_nat_mul]; congr 1; ring
      rw [h1, h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => by
        rw [← Complex.exp_add]; congr 1; dsimp only [ef]; push_cast; ring
    linear_combination ((∏ i : Fin n, a (f i).1) * starRingEnd ℂ (∏ j : Fin m, a (g j).1)) * hX
  simp_rw [hsum_eq]
  have hprob : IsProbabilityMeasure (steinhausMeasure P) := by
    unfold steinhausMeasure; exact Measure.pi.instIsProbabilityMeasure _
  have hint_prod : ∀ (e : P → ℤ),
      Integrable (fun θ : P → ℝ => ∏ p : P, Complex.exp (((e p : ℝ) * θ p : ℝ) * Complex.I)) (steinhausMeasure P) := fun e => by
    have hcont : Continuous (fun θ : P → ℝ => ∏ p : P, Complex.exp (((e p : ℝ) * θ p : ℝ) * Complex.I)) :=
      cont_finset_prod (Finset.univ : Finset P) (fun p (θ : P → ℝ) => Complex.exp (((e p : ℝ) * θ p : ℝ) * Complex.I)) fun p _ =>
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_apply p))).mul continuous_const)
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun θ => ?_)
    rw [norm_prod, Finset.prod_eq_one fun p _ => by rw [Complex.norm_exp]; simp [Complex.mul_re]]
  set term : (Fin n → P) → (Fin m → P) → (P → ℝ) → ℂ := fun f g θ =>
    ((∏ i : Fin n, a (f i).1) * starRingEnd ℂ (∏ j : Fin m, a (g j).1)) *
      ∏ p : P, Complex.exp (((ef f g p : ℝ) * θ p : ℝ) * Complex.I)
  have hint_term : ∀ f g, Integrable (term f g) (steinhausMeasure P) := fun f g => (hint_prod (ef f g)).const_mul _
  unfold E_rand
  rw [integral_finset_sum' Finset.univ (fun f θ => ∑ g : Fin m → P, term f g θ)
    fun f _ => integrable_finset_sum' Finset.univ (fun g θ => term f g θ) fun g _ => hint_term f g]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [integral_finset_sum' Finset.univ (fun g θ => term f g θ) fun g _ => hint_term f g]
  refine Finset.sum_eq_zero fun g _ => ?_
  dsimp only [term]; rw [MeasureTheory.integral_const_mul]
  have hne : ¬(∀ p : P, ef f g p = 0) := by
    intro hall
    have hsum_f : ∑ p : P, (Finset.univ.filter fun i : Fin n => f i = p).card = n := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n)) (Finset.univ : Finset P) f
    have hsum_g : ∑ p : P, (Finset.univ.filter fun j : Fin m => g j = p).card = m := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin m)) (Finset.univ : Finset P) g
    have hsum_e : ∑ p : P, ef f g p = (n : ℤ) - (m : ℤ) := by
      dsimp only [ef]; rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hsum_f, hsum_g]
    have hz : ∑ p : P, ef f g p = 0 := Finset.sum_eq_zero fun p _ => hall p
    exact hnm (Int.ofNat.inj (by omega : (n : ℤ) = (m : ℤ)))
  have hE := E_rand_prod_exp_int P (ef f g)
  unfold E_rand at hE; rw [hE, ite_eq_right_iff.mpr fun h => absurd h hne, mul_zero]

/-- **Steinhaus `L²` Moment Bound for `truncExp` (`(4.2)`):**
For any prime set `P`, `a : ℕ → ℂ`, and `k : ℕ`,
`E_rand P [‖truncExp k (∑ p : P, a p.1 * X_p)‖²] ≤ exp (∑ p ∈ P, ‖a p‖²)`. -/
theorem steinhaus_truncExp_l2_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (a : ℕ → ℂ) (k : ℕ) :
    E_rand P (fun θ => ‖truncExp k (∑ p : P, a p.1 * steinhausX p θ)‖ ^ 2) ≤
      Real.exp (∑ p ∈ P, ‖a p‖ ^ 2) := by
  set Z : (P → ℝ) → ℂ := fun θ => ∑ p : P, a p.1 * steinhausX p θ
  have hprob : IsProbabilityMeasure (steinhausMeasure P) := by
    unfold steinhausMeasure; exact Measure.pi.instIsProbabilityMeasure _
  have hZ_cont : Continuous Z := cont_finset_sum Finset.univ (fun p θ => a p.1 * steinhausX p θ) fun p _ =>
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_apply p)).mul continuous_const))
  have hZ_le : ∀ θ : P → ℝ, ‖Z θ‖ ≤ ∑ p ∈ P, ‖a p‖ := fun θ => by
    calc ‖∑ p : P, a p.1 * steinhausX p θ‖
        ≤ ∑ p : P, ‖a p.1 * steinhausX p θ‖ := norm_sum_le _ _
      _ = ∑ p : P, ‖a p.1‖ := Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_steinhausX p θ, mul_one]
      _ = ∑ p ∈ P, ‖a p‖ := Finset.sum_coe_sort P (fun p => ‖a p‖)
  have hint_term : ∀ n m : ℕ, Integrable (fun θ : P → ℝ =>
      (Z θ ^ n / (Nat.factorial n : ℂ)) * starRingEnd ℂ (Z θ ^ m / (Nat.factorial m : ℂ))) (steinhausMeasure P) := fun n m => by
    have hc : Continuous (fun θ : P → ℝ => (Z θ ^ n / (Nat.factorial n : ℂ)) * starRingEnd ℂ (Z θ ^ m / (Nat.factorial m : ℂ))) :=
      ((hZ_cont.pow n).div_const _).mul (Complex.continuous_conj.comp ((hZ_cont.pow m).div_const _))
    refine Integrable.of_bound hc.aestronglyMeasurable
      (((∑ p ∈ P, ‖a p‖) ^ n / (Nat.factorial n : ℝ)) * ((∑ p ∈ P, ‖a p‖) ^ m / (Nat.factorial m : ℝ)))
      (ae_of_all _ fun θ => ?_)
    rw [norm_mul, Complex.norm_conj, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hZ_le θ) n) (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hZ_le θ) m) (Nat.cast_nonneg _)) (by positivity) (by positivity)
  have hexpand : E_rand P (fun θ => ‖truncExp k (Z θ)‖ ^ 2) =
      ∑ n ∈ Finset.range (k + 1), E_rand P (fun θ => ‖Z θ‖ ^ (2 * n)) / ((Nat.factorial n : ℝ) ^ 2) := by
    have hpt : ∀ θ : P → ℝ, ‖truncExp k (Z θ)‖ ^ 2 =
        ∑ n ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
          ((Z θ ^ n / (Nat.factorial n : ℂ)) * starRingEnd ℂ (Z θ ^ m / (Nat.factorial m : ℂ))).re := fun θ => by
      have h1 : ((‖truncExp k (Z θ)‖ ^ 2 : ℝ) : ℂ) =
          ∑ n ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (k + 1),
            (Z θ ^ n / (Nat.factorial n : ℂ)) * starRingEnd ℂ (Z θ ^ m / (Nat.factorial m : ℂ)) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', truncExp, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _
      have h2 := congrArg Complex.re h1
      simpa [Complex.re_sum, ← Complex.ofReal_pow] using h2
    have hint_re : ∀ n m : ℕ, Integrable (fun θ : P → ℝ =>
        ((Z θ ^ n / (Nat.factorial n : ℂ)) * starRingEnd ℂ (Z θ ^ m / (Nat.factorial m : ℂ))).re) (steinhausMeasure P) :=
      fun n m => Complex.reCLM.integrable_comp (hint_term n m)
    unfold E_rand; simp_rw [hpt]
    rw [integral_finset_sum' _ _ fun n _ => integrable_finset_sum' _ _ fun m _ => hint_re n m]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_finset_sum' _ _ fun m _ => hint_re n m,
      Finset.sum_eq_single n (fun m _ hmn => ?_) (fun hnot => absurd hn hnot)]
    · have hdiag : ∀ θ : P → ℝ,
          ((Z θ ^ n / (Nat.factorial n : ℂ)) * starRingEnd ℂ (Z θ ^ n / (Nat.factorial n : ℂ))).re =
            ‖Z θ‖ ^ (2 * n) / ((Nat.factorial n : ℝ) ^ 2) := fun θ => by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, norm_div, norm_pow, Complex.norm_natCast, div_pow, ← pow_mul, mul_comm n 2]
      simp_rw [hdiag]; exact MeasureTheory.integral_div _ _
    · have hre_comm := Complex.reCLM.integral_comp_comm (hint_term n m)
      have hfac : ∀ θ : P → ℝ,
          (Z θ ^ n / (Nat.factorial n : ℂ)) * starRingEnd ℂ (Z θ ^ m / (Nat.factorial m : ℂ)) =
            ((1 / ((Nat.factorial n : ℂ) * (Nat.factorial m : ℂ))) * (Z θ ^ n * starRingEnd ℂ (Z θ ^ m))) := fun θ => by
        rw [map_div₀, Complex.conj_natCast]; ring
      have hzero : ∫ θ, (Z θ ^ n / (Nat.factorial n : ℂ)) * starRingEnd ℂ (Z θ ^ m / (Nat.factorial m : ℂ)) ∂(steinhausMeasure P) = 0 := by
        simp_rw [hfac, MeasureTheory.integral_const_mul]
        have hE0 := E_rand_primePoly_pow_mul_conj_eq_zero (P := P) a (Ne.symm hmn)
        unfold E_rand at hE0; rw [hE0, mul_zero]
      have hre_eq : ∫ θ, ((Z θ ^ n / (Nat.factorial n : ℂ)) * starRingEnd ℂ (Z θ ^ m / (Nat.factorial m : ℂ))).re ∂(steinhausMeasure P) =
          (∫ θ, (Z θ ^ n / (Nat.factorial n : ℂ)) * starRingEnd ℂ (Z θ ^ m / (Nat.factorial m : ℂ)) ∂(steinhausMeasure P)).re := hre_comm
      rw [hre_eq, hzero, Complex.zero_re]
  rw [hexpand]
  have hterm_le : ∀ n ∈ Finset.range (k + 1),
      E_rand P (fun θ => ‖Z θ‖ ^ (2 * n)) / ((Nat.factorial n : ℝ) ^ 2) ≤
        (∑ p ∈ P, ‖a p‖ ^ 2) ^ n / (Nat.factorial n : ℝ) := fun n _ => by
    have hm := bfh_lemma24_steinhaus_moment hP a n
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    calc E_rand P (fun θ => ‖Z θ‖ ^ (2 * n)) / ((Nat.factorial n : ℝ) ^ 2)
        ≤ ((Nat.factorial n : ℝ) * (∑ p ∈ P, ‖a p‖ ^ 2) ^ n) / ((Nat.factorial n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hm (sq_nonneg _)
      _ = (∑ p ∈ P, ‖a p‖ ^ 2) ^ n / (Nat.factorial n : ℝ) := by field_simp [hfac_pos.ne']
  exact (Finset.sum_le_sum hterm_le).trans
    (Real.sum_le_exp_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (k + 1))

private lemma measurePreserving_steinhaus_flip (P : Finset ℕ) (p : P) :
    MeasurePreserving (fun θ : P → ℝ => Function.update θ p
      (if θ p ≤ Real.pi then θ p + Real.pi else θ p - Real.pi))
      (steinhausMeasure P) (steinhausMeasure P) := by
  set τ : ℝ → ℝ := fun x => if x ≤ Real.pi then x + Real.pi else x - Real.pi
  have hτ_mp : MeasurePreserving τ steinhausPhaseMeasure steinhausPhaseMeasure := by
    have hmeas : Measurable τ := Measurable.ite measurableSet_Iic (measurable_id.add_const _) (measurable_id.sub_const _)
    refine ⟨hmeas, ?_⟩
    unfold steinhausPhaseMeasure
    ext s hs
    simp only [Measure.map_apply hmeas hs, smul_apply, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
    congr 1
    have hIcc_eq_Ioc : ∀ t : Set ℝ, volume (t ∩ Set.Icc 0 (2 * Real.pi)) = volume (t ∩ Set.Ioc 0 (2 * Real.pi)) := fun t => by
      refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right t Set.Ioc_subset_Icc_self))
      refine (measure_mono (show t ∩ Set.Icc 0 (2 * Real.pi) ⊆ (t ∩ Set.Ioc 0 (2 * Real.pi)) ∪ {0} by
        rintro x ⟨hxt, hx0, hx2⟩; rcases eq_or_lt_of_le hx0 with rfl | hpos; exact Or.inr rfl; exact Or.inl ⟨hxt, hpos, hx2⟩)).trans
          ((measure_union_le _ _).trans (by simp))
    rw [hIcc_eq_Ioc, hIcc_eq_Ioc]
    have hsplit_l : τ ⁻¹' s ∩ Set.Ioc 0 (2 * Real.pi) =
        ((fun x => x + Real.pi) ⁻¹' (s ∩ Set.Ioc Real.pi (2 * Real.pi)) ∩ Set.Ioc 0 Real.pi) ∪
        ((fun x => x - Real.pi) ⁻¹' (s ∩ Set.Ioc 0 Real.pi) ∩ Set.Ioc Real.pi (2 * Real.pi)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_Ioc, τ]
      by_cases hx : x ≤ Real.pi
      · have hite : (if x ≤ Real.pi then x + Real.pi else x - Real.pi) = x + Real.pi := by simp [hx]
        rw [hite]
        exact ⟨fun ⟨hxs, hx0, _⟩ => Or.inl ⟨⟨hxs, by linarith, by linarith⟩, hx0, hx⟩,
          fun h => h.elim (fun ⟨⟨hxs, _, _⟩, hx0, _⟩ => ⟨hxs, hx0, by linarith⟩) (fun ⟨_, hgt, _⟩ => by linarith)⟩
      · have hite : (if x ≤ Real.pi then x + Real.pi else x - Real.pi) = x - Real.pi := by simp [hx]
        rw [hite]
        exact ⟨fun ⟨hxs, _, hx2⟩ => Or.inr ⟨⟨hxs, by linarith, by linarith⟩, lt_of_not_ge hx, hx2⟩,
          fun h => h.elim (fun ⟨_, _, hle⟩ => absurd hle hx) (fun ⟨⟨hxs, _, _⟩, hgt, hx2⟩ => ⟨hxs, by linarith [Real.pi_pos], hx2⟩)⟩
    have hsplit_r : s ∩ Set.Ioc 0 (2 * Real.pi) = (s ∩ Set.Ioc Real.pi (2 * Real.pi)) ∪ (s ∩ Set.Ioc 0 Real.pi) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun ⟨hxs, hx0, hx2⟩ => by by_cases hx : x ≤ Real.pi; exact Or.inr ⟨hxs, hx0, hx⟩; exact Or.inl ⟨hxs, lt_of_not_ge hx, hx2⟩,
        fun h => h.elim (fun ⟨hxs, hgt, hx2⟩ => ⟨hxs, by linarith [Real.pi_pos], hx2⟩)
          (fun ⟨hxs, hx0, hle⟩ => ⟨hxs, hx0, by linarith [Real.pi_pos]⟩)⟩
    have hdisj_l : Disjoint ((fun x => x + Real.pi) ⁻¹' (s ∩ Set.Ioc Real.pi (2 * Real.pi)) ∩ Set.Ioc 0 Real.pi)
        ((fun x => x - Real.pi) ⁻¹' (s ∩ Set.Ioc 0 Real.pi) ∩ Set.Ioc Real.pi (2 * Real.pi)) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2.2, h2.2.1]
    have hdisj_r : Disjoint (s ∩ Set.Ioc Real.pi (2 * Real.pi)) (s ∩ Set.Ioc 0 Real.pi) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2.1, h2.2.2]
    rw [hsplit_l, hsplit_r,
      measure_union hdisj_l (((hs.inter measurableSet_Ioc).preimage (measurable_sub_const Real.pi)).inter measurableSet_Ioc),
      measure_union hdisj_r (hs.inter measurableSet_Ioc)]
    have h1 : (fun x => x + Real.pi) ⁻¹' (s ∩ Set.Ioc Real.pi (2 * Real.pi)) ∩ Set.Ioc 0 Real.pi =
        (fun x => x + Real.pi) ⁻¹' (s ∩ Set.Ioc Real.pi (2 * Real.pi)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, and_iff_left_iff_imp]; rintro ⟨_, h1, h2⟩; exact ⟨by linarith, by linarith⟩
    have h2 : (fun x => x - Real.pi) ⁻¹' (s ∩ Set.Ioc 0 Real.pi) ∩ Set.Ioc Real.pi (2 * Real.pi) =
        (fun x => x - Real.pi) ⁻¹' (s ∩ Set.Ioc 0 Real.pi) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, and_iff_left_iff_imp]; rintro ⟨_, h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rw [h1, h2, measure_preimage_add_right, show (fun x => x - Real.pi) = (fun x => x + (-Real.pi)) by ext x; ring, measure_preimage_add_right]
  have hcoord : ∀ q : P, MeasurePreserving (fun x : ℝ => if q = p then τ x else x) steinhausPhaseMeasure steinhausPhaseMeasure := fun q => by
    by_cases hqp : q = p; · simpa [hqp] using hτ_mp
    · simp only [hqp, ite_false]; exact MeasurePreserving.id _
  have heq : (fun θ : P → ℝ => fun q : P => if q = p then τ (θ q) else θ q) =
      (fun θ : P → ℝ => Function.update θ p (if θ p ≤ Real.pi then θ p + Real.pi else θ p - Real.pi)) := by
    ext θ q; by_cases hqp : q = p
    · subst hqp; simp [τ]
    · simp [hqp]
  exact heq ▸ MeasureTheory.measurePreserving_pi _ _ hcoord

private lemma truncExp_ftc_diff_le (N : ℕ) (z w : ℂ) :
    |‖truncExp (N + 1) (z + w)‖ ^ 2 - ‖truncExp (N + 1) (z - w)‖ ^ 2| ≤
      4 * ‖w‖ * (∑ j ∈ Finset.range (N + 1), (‖w‖ ^ j / (Nat.factorial j : ℝ)) * ‖truncExp (N - j) z‖) *
        (∑ j ∈ Finset.range (N + 2), (‖w‖ ^ j / (Nat.factorial j : ℝ)) * ‖truncExp (N + 1 - j) z‖) := by
  set F : ℝ → ℂ := fun s => truncExp (N + 1) (z + (s : ℂ) * w)
  set g : ℝ → ℝ := fun s => ‖F s‖ ^ 2
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (truncExp N (z + (s : ℂ) * w) * w) s := fun s => by
    have hlin : HasDerivAt (fun r : ℝ => z + (r : ℂ) * w) w s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w).const_add z
    exact (hasDerivAt_truncExp N (z + (s : ℂ) * w)).comp s hlin
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (2 * ((truncExp N (z + (s : ℂ) * w) * w) * starRingEnd ℂ (F s)).re) s := fun s => by
    have hre : HasDerivAt (fun r : ℝ => (F r).re) (truncExp N (z + (s : ℂ) * w) * w).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hF_deriv s)
    have him : HasDerivAt (fun r : ℝ => (F r).im) (truncExp N (z + (s : ℂ) * w) * w).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hF_deriv s)
    have hsq := (hre.pow 2).fun_add (him.pow 2)
    have hg_eq : (fun i : ℝ => ((fun r : ℝ => (F r).re) ^ 2) i + ((fun r : ℝ => (F r).im) ^ 2) i) = g := by
      ext r; dsimp only [g, Pi.pow_apply]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hd_eq : (2 : ℕ) * (F s).re ^ (2 - 1) * (truncExp N (z + (s : ℂ) * w) * w).re +
        (2 : ℕ) * (F s).im ^ (2 - 1) * (truncExp N (z + (s : ℂ) * w) * w).im =
        2 * ((truncExp N (z + (s : ℂ) * w) * w) * starRingEnd ℂ (F s)).re := by
      simp [Complex.mul_re]; ring
    rw [hg_eq, hd_eq] at hsq; exact hsq
  have hcont_d : Continuous (fun s : ℝ => 2 * ((truncExp N (z + (s : ℂ) * w) * w) * starRingEnd ℂ (F s)).re) := by
    have hlin : Continuous (fun s : ℝ => z + (s : ℂ) * w) := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact continuous_const.mul (Complex.continuous_re.comp (((((continuous_truncExp N).comp hlin).mul continuous_const)).mul
      (Complex.continuous_conj.comp ((continuous_truncExp (N + 1)).comp hlin))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := (1 : ℝ))
    (fun s _ => hg_deriv s) (hcont_d.intervalIntegrable (-1) 1)
  have hg1 : g 1 = ‖truncExp (N + 1) (z + w)‖ ^ 2 := by simp [g, F]
  have hgm1 : g (-1) = ‖truncExp (N + 1) (z - w)‖ ^ 2 := by simp [g, F, sub_eq_add_neg]
  rw [hg1, hgm1] at hftc; rw [← hftc]
  have hbd_s : ∀ s ∈ Set.uIoc (-1 : ℝ) 1,
      ‖2 * ((truncExp N (z + (s : ℂ) * w) * w) * starRingEnd ℂ (F s)).re‖ ≤
        2 * ‖w‖ * (∑ j ∈ Finset.range (N + 1), (‖w‖ ^ j / (Nat.factorial j : ℝ)) * ‖truncExp (N - j) z‖) *
          (∑ j ∈ Finset.range (N + 2), (‖w‖ ^ j / (Nat.factorial j : ℝ)) * ‖truncExp (N + 1 - j) z‖) := fun s hs => by
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hs1 : ‖(s : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨hs.1.le, hs.2⟩
    have hsw : ‖(s : ℂ) * w‖ ≤ ‖w‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg w) hs1
    have hE_le : ∀ k : ℕ, ‖truncExp k (z + (s : ℂ) * w)‖ ≤
        ∑ j ∈ Finset.range (k + 1), (‖w‖ ^ j / (Nat.factorial j : ℝ)) * ‖truncExp (k - j) z‖ := fun k => by
      rw [truncExp_add_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hsw j) (Nat.cast_nonneg _)) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : |((truncExp N (z + (s : ℂ) * w) * w) * starRingEnd ℂ (F s)).re| ≤
        ‖w‖ * ‖truncExp N (z + (s : ℂ) * w)‖ * ‖truncExp (N + 1) (z + (s : ℂ) * w)‖ := by
      calc _ ≤ ‖(truncExp N (z + (s : ℂ) * w) * w) * starRingEnd ℂ (F s)‖ := Complex.abs_re_le_norm _
        _ = ‖w‖ * ‖truncExp N (z + (s : ℂ) * w)‖ * ‖F s‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]; ring
    have h2 := mul_le_mul (hE_le N) (hE_le (N + 1)) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg w))
    linarith only [h1, h3, norm_nonneg w]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd_s
  rw [Real.norm_eq_abs, show |(1 : ℝ) - (-1)| = 2 by norm_num] at hint_le
  linarith only [hint_le]

/-- **Exact FTC Holomorphic Prime-Shift Bound (`companion` §4 Step 2):**
For `p ∈ P`, using `E_{N+1}' = E_N`, FTC on `g(s) = ‖E_{N+1}(z₀ + s h)‖²`, and phase-flip `θ_p ↦ θ_p + π`,
`|E_rand P [‖truncExp (N + 1) (∑ q : P, a q.1 * X_q)‖² * cos(θ_p)]| ≤ 2 ‖a p‖ e^{2 ‖a p‖} e^{∑ q ∈ P, ‖a q‖²}`. -/
theorem steinhaus_E1_hol_prime_shift_le {P : Finset ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    (a : ℕ → ℂ) (N : ℕ) (p : ℕ) (hp : p ∈ P) :
    |E_rand P (fun θ => ‖truncExp (N + 1) (∑ q : P, a q.1 * steinhausX q θ)‖ ^ 2 * Real.cos (θ ⟨p, hp⟩))| ≤
      2 * ‖a p‖ * Real.exp (2 * ‖a p‖) * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := by
  set a' : ℕ → ℂ := fun q => if q = p then 0 else a q
  set z0 : (P → ℝ) → ℂ := fun θ => ∑ q : P, a' q.1 * steinhausX q θ
  set h_fn : (P → ℝ) → ℂ := fun θ => a p * steinhausX ⟨p, hp⟩ θ
  have hsplit : ∀ θ : P → ℝ, ∑ q : P, a q.1 * steinhausX q θ = z0 θ + h_fn θ := fun θ => by
    dsimp only [z0, h_fn, a']
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p, hp⟩ : P)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p, hp⟩ : P))]
    simp only [ite_true, zero_mul, zero_add]
    rw [add_comm]; congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have hne : q.1 ≠ p := fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h)
    simp [hne]
  have hnorm_h : ∀ θ : P → ℝ, ‖h_fn θ‖ = ‖a p‖ := fun θ => by
    dsimp only [h_fn]; rw [norm_mul, norm_steinhausX ⟨p, hp⟩ θ, mul_one]
  set φ : (P → ℝ) → (P → ℝ) := fun θ => Function.update θ ⟨p, hp⟩
    (if θ ⟨p, hp⟩ ≤ Real.pi then θ ⟨p, hp⟩ + Real.pi else θ ⟨p, hp⟩ - Real.pi)
  have hflip_mp : MeasurePreserving φ (steinhausMeasure P) (steinhausMeasure P) :=
    measurePreserving_steinhaus_flip P ⟨p, hp⟩
  set F_int : (P → ℝ) → ℝ := fun θ => ‖truncExp (N + 1) (∑ q : P, a q.1 * steinhausX q θ)‖ ^ 2 * Real.cos (θ ⟨p, hp⟩)
  have hφ_eq : ∀ θ : P → ℝ, F_int (φ θ) = -(‖truncExp (N + 1) (z0 θ - h_fn θ)‖ ^ 2 * Real.cos (θ ⟨p, hp⟩)) := fun θ => by
    dsimp only [F_int]
    have hz : z0 (φ θ) = z0 θ := by
      dsimp only [z0, a']
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hqp : q.1 = p
      · simp [hqp]
      · simp only [hqp, ite_false]; congr 1
        have hne : q ≠ ⟨p, hp⟩ := fun h => hqp (congrArg Subtype.val h)
        simp [steinhausX, φ, Function.update_of_ne hne]
    have hh : h_fn (φ θ) = -h_fn θ := by
      dsimp only [h_fn, steinhausX, φ]; rw [Function.update_self]; split_ifs
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      · rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    have hc : Real.cos ((φ θ) ⟨p, hp⟩) = -Real.cos (θ ⟨p, hp⟩) := by
      dsimp only [φ]; rw [Function.update_self]; split_ifs
      · exact Real.cos_add_pi _
      · exact Real.cos_sub_pi _
    rw [hsplit (φ θ), hz, hh, hc, ← sub_eq_add_neg]; ring
  have hprob : IsProbabilityMeasure (steinhausMeasure P) := by
    unfold steinhausMeasure; exact Measure.pi.instIsProbabilityMeasure _
  have hint_trunc : ∀ (b : ℕ → ℂ) (k : ℕ),
      Integrable (fun θ : P → ℝ => ‖truncExp k (∑ q : P, b q.1 * steinhausX q θ)‖ ^ 2) (steinhausMeasure P) := fun b k => by
    have hZ : Continuous (fun θ : P → ℝ => ∑ q : P, b q.1 * steinhausX q θ) :=
      cont_finset_sum Finset.univ (fun q θ => b q.1 * steinhausX q θ) fun q _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_apply q)).mul continuous_const))
    refine Integrable.of_bound ((((continuous_truncExp k).comp hZ).norm).pow 2).aestronglyMeasurable
      ((Real.exp (∑ q ∈ P, ‖b q‖)) ^ 2) (ae_of_all _ fun θ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hZ_le : ‖∑ q : P, b q.1 * steinhausX q θ‖ ≤ ∑ q ∈ P, ‖b q‖ := by
      calc _ ≤ ∑ q : P, ‖b q.1 * steinhausX q θ‖ := norm_sum_le _ _
        _ = ∑ q : P, ‖b q.1‖ := Finset.sum_congr rfl fun q _ => by rw [norm_mul, norm_steinhausX q θ, mul_one]
        _ = ∑ q ∈ P, ‖b q‖ := Finset.sum_coe_sort P (fun q => ‖b q‖)
    have ht_le : ‖truncExp k (∑ q : P, b q.1 * steinhausX q θ)‖ ≤ Real.exp (∑ q ∈ P, ‖b q‖) := by
      unfold truncExp
      calc _ ≤ ∑ d ∈ Finset.range (k + 1), ‖(∑ q : P, b q.1 * steinhausX q θ) ^ d / (Nat.factorial d : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ d ∈ Finset.range (k + 1), (∑ q ∈ P, ‖b q‖) ^ d / (Nat.factorial d : ℝ) :=
            Finset.sum_le_sum fun d _ => by
              rw [norm_div, norm_pow, Complex.norm_natCast]
              exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hZ_le d) (Nat.cast_nonneg _)
        _ ≤ Real.exp (∑ q ∈ P, ‖b q‖) := Real.sum_le_exp_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (k + 1)
    exact pow_le_pow_left₀ (norm_nonneg _) ht_le 2
  have hF_int : Integrable F_int (steinhausMeasure P) := by
    have hcoord_p : Continuous (fun θ : P → ℝ => θ ⟨p, hp⟩) := continuous_apply (⟨p, hp⟩ : P)
    have hc : Continuous (fun θ : P → ℝ => Real.cos (θ ⟨p, hp⟩)) := Real.continuous_cos.comp hcoord_p
    refine (hint_trunc a (N + 1)).mono' ((hint_trunc a (N + 1)).aestronglyMeasurable.mul hc.aestronglyMeasurable)
      (ae_of_all _ fun θ => ?_)
    dsimp only [F_int]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have havg : E_rand P F_int = (1 / 2 : ℝ) * E_rand P (fun θ =>
      (‖truncExp (N + 1) (z0 θ + h_fn θ)‖ ^ 2 - ‖truncExp (N + 1) (z0 θ - h_fn θ)‖ ^ 2) * Real.cos (θ ⟨p, hp⟩)) := by
    have hmp_eq : E_rand P (fun θ => F_int (φ θ)) = E_rand P F_int := by
      unfold E_rand
      have h1 : ∫ θ, F_int θ ∂(Measure.map φ (steinhausMeasure P)) = ∫ θ, F_int (φ θ) ∂(steinhausMeasure P) :=
        MeasureTheory.integral_map hflip_mp.measurable.aemeasurable
          (hflip_mp.map_eq.symm ▸ hF_int.aestronglyMeasurable)
      rw [hflip_mp.map_eq] at h1; exact h1.symm
    have hFφ_int : Integrable (fun θ => F_int (φ θ)) (steinhausMeasure P) :=
      (MeasureTheory.integrable_map_measure (g := F_int)
        (hflip_mp.map_eq.symm ▸ hF_int.aestronglyMeasurable) hflip_mp.measurable.aemeasurable).mp
        (hflip_mp.map_eq.symm ▸ hF_int)
    have hadd : E_rand P F_int + E_rand P (fun θ => F_int (φ θ)) =
        E_rand P (fun θ => F_int θ + F_int (φ θ)) := (MeasureTheory.integral_add hF_int hFφ_int).symm
    have hpt : ∀ θ : P → ℝ, F_int θ + F_int (φ θ) =
        (‖truncExp (N + 1) (z0 θ + h_fn θ)‖ ^ 2 - ‖truncExp (N + 1) (z0 θ - h_fn θ)‖ ^ 2) * Real.cos (θ ⟨p, hp⟩) := fun θ => by
      rw [hφ_eq θ]; dsimp only [F_int]; rw [hsplit θ]; ring
    simp_rw [hpt] at hadd; linarith only [hmp_eq, hadd]
  rw [havg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hE_z0 : ∀ k : ℕ, ∫ θ, ‖truncExp k (z0 θ)‖ ^ 2 ∂(steinhausMeasure P) ≤ Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := fun k => by
    refine (steinhaus_truncExp_l2_le hP a' k).trans (Real.exp_le_exp.mpr (Finset.sum_le_sum fun q _ => ?_))
    dsimp only [a']; split_ifs <;> simp
  have hpt_le : ∀ θ : P → ℝ,
      ‖(‖truncExp (N + 1) (z0 θ + h_fn θ)‖ ^ 2 - ‖truncExp (N + 1) (z0 θ - h_fn θ)‖ ^ 2) * Real.cos (θ ⟨p, hp⟩)‖ ≤
        4 * ‖a p‖ * ∑ j₁ ∈ Finset.range (N + 1), ∑ j₂ ∈ Finset.range (N + 2),
          ((‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ))) *
            ((‖truncExp (N - j₁) (z0 θ)‖ ^ 2 + ‖truncExp (N + 1 - j₂) (z0 θ)‖ ^ 2) / 2) := fun θ => by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one (θ ⟨p, hp⟩))).trans
      (truncExp_ftc_diff_le N (z0 θ) (h_fn θ))
    rw [hnorm_h θ] at h1
    refine h1.trans ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₁ _ => ?_) (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j₂ _ => ?_
    have ham : ‖truncExp (N - j₁) (z0 θ)‖ * ‖truncExp (N + 1 - j₂) (z0 θ)‖ ≤
        (‖truncExp (N - j₁) (z0 θ)‖ ^ 2 + ‖truncExp (N + 1 - j₂) (z0 θ)‖ ^ 2) / 2 := by
      nlinarith only [sq_nonneg (‖truncExp (N - j₁) (z0 θ)‖ - ‖truncExp (N + 1 - j₂) (z0 θ)‖)]
    have hmul := mul_le_mul_of_nonneg_left ham
      (show 0 ≤ (‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ)) by positivity)
    have hrearr : (‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ) * ‖truncExp (N - j₁) (z0 θ)‖) *
        (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ) * ‖truncExp (N + 1 - j₂) (z0 θ)‖) =
        ((‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ))) *
          (‖truncExp (N - j₁) (z0 θ)‖ * ‖truncExp (N + 1 - j₂) (z0 θ)‖) := by ring
    linarith only [hmul, hrearr]
  have hint_z0 : ∀ k : ℕ, Integrable (fun θ : P → ℝ => ‖truncExp k (z0 θ)‖ ^ 2) (steinhausMeasure P) := fun k => hint_trunc a' k
  have hint_pair : ∀ j₁ j₂ : ℕ, Integrable (fun θ : P → ℝ =>
      ((‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ))) *
        ((‖truncExp (N - j₁) (z0 θ)‖ ^ 2 + ‖truncExp (N + 1 - j₂) (z0 θ)‖ ^ 2) / 2)) (steinhausMeasure P) := fun j₁ j₂ =>
    (((hint_z0 (N - j₁)).add (hint_z0 (N + 1 - j₂))).div_const 2).const_mul _
  have hint_rhs : Integrable (fun θ : P → ℝ =>
      4 * ‖a p‖ * ∑ j₁ ∈ Finset.range (N + 1), ∑ j₂ ∈ Finset.range (N + 2),
        ((‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ))) *
          ((‖truncExp (N - j₁) (z0 θ)‖ ^ 2 + ‖truncExp (N + 1 - j₂) (z0 θ)‖ ^ 2) / 2)) (steinhausMeasure P) :=
    (integrable_finset_sum' _ _ fun j₁ _ => integrable_finset_sum' _ _ fun j₂ _ => hint_pair j₁ j₂).const_mul _
  have hle_int : |E_rand P (fun θ => (‖truncExp (N + 1) (z0 θ + h_fn θ)‖ ^ 2 - ‖truncExp (N + 1) (z0 θ - h_fn θ)‖ ^ 2) * Real.cos (θ ⟨p, hp⟩))| ≤
      E_rand P (fun θ => 4 * ‖a p‖ * ∑ j₁ ∈ Finset.range (N + 1), ∑ j₂ ∈ Finset.range (N + 2),
        ((‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ))) *
          ((‖truncExp (N - j₁) (z0 θ)‖ ^ 2 + ‖truncExp (N + 1 - j₂) (z0 θ)‖ ^ 2) / 2)) := by
    unfold E_rand; rw [← Real.norm_eq_abs]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hint_rhs (ae_of_all _ hpt_le))
  have hrhs_eval : E_rand P (fun θ => 4 * ‖a p‖ * ∑ j₁ ∈ Finset.range (N + 1), ∑ j₂ ∈ Finset.range (N + 2),
      ((‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ))) *
        ((‖truncExp (N - j₁) (z0 θ)‖ ^ 2 + ‖truncExp (N + 1 - j₂) (z0 θ)‖ ^ 2) / 2)) ≤
      4 * ‖a p‖ * Real.exp (2 * ‖a p‖) * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := by
    unfold E_rand
    rw [MeasureTheory.integral_const_mul,
      integral_finset_sum' _ _ fun j₁ _ => integrable_finset_sum' _ _ fun j₂ _ => hint_pair j₁ j₂]
    have hsum_le : ∑ j₁ ∈ Finset.range (N + 1), ∫ θ, (∑ j₂ ∈ Finset.range (N + 2),
        ((‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ))) *
          ((‖truncExp (N - j₁) (z0 θ)‖ ^ 2 + ‖truncExp (N + 1 - j₂) (z0 θ)‖ ^ 2) / 2)) ∂(steinhausMeasure P) ≤
        Real.exp (2 * ‖a p‖) * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := by
      have hterm : ∀ j₁ ∈ Finset.range (N + 1),
          ∫ θ, (∑ j₂ ∈ Finset.range (N + 2),
            ((‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ))) *
              ((‖truncExp (N - j₁) (z0 θ)‖ ^ 2 + ‖truncExp (N + 1 - j₂) (z0 θ)‖ ^ 2) / 2)) ∂(steinhausMeasure P) ≤
            (‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * Real.exp ‖a p‖ * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := fun j₁ _ => by
        rw [integral_finset_sum' _ _ fun j₂ _ => hint_pair j₁ j₂]
        have hinner : ∀ j₂ ∈ Finset.range (N + 2),
            ∫ θ, ((‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ))) *
              ((‖truncExp (N - j₁) (z0 θ)‖ ^ 2 + ‖truncExp (N + 1 - j₂) (z0 θ)‖ ^ 2) / 2) ∂(steinhausMeasure P) ≤
              ((‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ))) * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := fun j₂ _ => by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div,
            MeasureTheory.integral_add (hint_z0 (N - j₁)) (hint_z0 (N + 1 - j₂))]
          exact mul_le_mul_of_nonneg_left (by linarith only [hE_z0 (N - j₁), hE_z0 (N + 1 - j₂)]) (by positivity)
        calc _ ≤ ∑ j₂ ∈ Finset.range (N + 2), ((‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ))) *
              Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := Finset.sum_le_sum hinner
          _ = (‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * (∑ j₂ ∈ Finset.range (N + 2), ‖a p‖ ^ j₂ / (Nat.factorial j₂ : ℝ)) *
                Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ ≤ (‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * Real.exp ‖a p‖ * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (norm_nonneg _) (N + 2)) (by positivity)) (Real.exp_pos _).le
      calc _ ≤ ∑ j₁ ∈ Finset.range (N + 1), (‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * Real.exp ‖a p‖ * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := Finset.sum_le_sum hterm
        _ = (∑ j₁ ∈ Finset.range (N + 1), ‖a p‖ ^ j₁ / (Nat.factorial j₁ : ℝ)) * Real.exp ‖a p‖ * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := by rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ Real.exp ‖a p‖ * Real.exp ‖a p‖ * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (norm_nonneg _) (N + 1)) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (2 * ‖a p‖) * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := by rw [← Real.exp_add, two_mul]
    calc 4 * ‖a p‖ * _ ≤ 4 * ‖a p‖ * (Real.exp (2 * ‖a p‖) * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 4 * ‖a p‖ * Real.exp (2 * ‖a p‖) * Real.exp (∑ q ∈ P, ‖a q‖ ^ 2) := by ring
  linarith only [hle_int, hrhs_eval]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `truncExp_add_eq` at `k = 2` and `steinhaus_E1_hol_prime_shift_le` on `P = {2}`. -/
example :
    (truncExp 2 ((1 : ℂ) + 2) = ∑ j ∈ Finset.range 3, ((2 : ℂ) ^ j / (Nat.factorial j : ℂ)) * truncExp (2 - j) 1) ∧
    (|E_rand ({2} : Finset ℕ) (fun θ => ‖truncExp 2 (∑ q : ({2} : Finset ℕ), (1 / 4 : ℂ) * steinhausX q θ)‖ ^ 2 *
        Real.cos (θ ⟨2, Finset.mem_singleton_self 2⟩))| ≤
      2 * ‖(1 / 4 : ℂ)‖ * Real.exp (2 * ‖(1 / 4 : ℂ)‖) * Real.exp (∑ _q ∈ ({2} : Finset ℕ), ‖(1 / 4 : ℂ)‖ ^ 2)) :=
  ⟨truncExp_add_eq 2 1 2,
    steinhaus_E1_hol_prime_shift_le (fun p hp => by rw [Finset.mem_singleton.mp hp]; decide) (fun _ => 1 / 4) 1 2
      (Finset.mem_singleton_self 2)⟩

end MicroWindow.SeamC
