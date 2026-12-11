/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Quintic Smoothstep, Macro Bump & Quadratic Micro-Band Partition

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. **Quintic Smoothstep `smoothStep5`** (`p(v) = 10 v³ - 15 v⁴ + 6 v⁵`):
   Proves `p(0) = p'(0) = p''(0) = 0`, `p(1) = 1`, `p'(1) = p''(1) = 0`, `0 ≤ p(v) ≤ 1`,
   `|p'| ≤ 2`, `|p''| ≤ 15`, `|p'''| ≤ 60` on `[0, 1]`, and `p(v) + p(1 - v) = 1`.
2. **Macro Flat-Top Bump `macroBump` & Quadratic `sin/cos` Micro-Band Partition `microBump`:**
   - `macroBump a b r y`: continuous, `0` outside `(a, b)`, `1` on `[a + r, b - r]`, `∈ [0, 1]`.
   - `microBump y0 δ j y`: continuous, supported on `[y0 + j δ, y0 + (j + 2) δ]`, and
     `∑_{j < K} (microBump y0 δ j y)² = 1` identically on `[y0 + δ, y0 + K δ]`!
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Real Set Filter

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Quintic Smoothstep `smoothStep5` & Derivatives -/

/-- Quintic Hermite smoothstep `p(v) = 10 v³ - 15 v⁴ + 6 v⁵` on `[0, 1]`. -/
def smoothStep5 (v : ℝ) : ℝ :=
  10 * v ^ 3 - 15 * v ^ 4 + 6 * v ^ 5

/-- First derivative `p'(v) = 30 v² (1 - v)²`. -/
def smoothStep5Deriv1 (v : ℝ) : ℝ :=
  30 * v ^ 2 * (1 - v) ^ 2

/-- Second derivative `p''(v) = 60 v (1 - v) (1 - 2 v)`. -/
def smoothStep5Deriv2 (v : ℝ) : ℝ :=
  60 * v * (1 - v) * (1 - 2 * v)

/-- Third derivative `p'''(v) = 60 (1 - 6 v + 6 v²)`. -/
def smoothStep5Deriv3 (v : ℝ) : ℝ :=
  60 * (1 - 6 * v + 6 * v ^ 2)

lemma hasDerivAt_smoothStep5 (v : ℝ) :
    HasDerivAt smoothStep5 (smoothStep5Deriv1 v) v := by
  unfold smoothStep5 smoothStep5Deriv1
  have h1 := (hasDerivAt_pow 3 v).const_mul (10 : ℝ)
  have h2 := (hasDerivAt_pow 4 v).const_mul (15 : ℝ)
  have h3 := (hasDerivAt_pow 5 v).const_mul (6 : ℝ)
  convert (h1.sub h2).add h3 using 1; ring

lemma hasDerivAt_smoothStep5Deriv1 (v : ℝ) :
    HasDerivAt smoothStep5Deriv1 (smoothStep5Deriv2 v) v := by
  have hrew : smoothStep5Deriv1 = fun x : ℝ => 30 * x ^ 2 - 60 * x ^ 3 + 30 * x ^ 4 := by
    ext x; unfold smoothStep5Deriv1; ring
  rw [hrew]
  unfold smoothStep5Deriv2
  have h1 := (hasDerivAt_pow 2 v).const_mul (30 : ℝ)
  have h2 := (hasDerivAt_pow 3 v).const_mul (60 : ℝ)
  have h3 := (hasDerivAt_pow 4 v).const_mul (30 : ℝ)
  convert (h1.sub h2).add h3 using 1; ring

lemma hasDerivAt_smoothStep5Deriv2 (v : ℝ) :
    HasDerivAt smoothStep5Deriv2 (smoothStep5Deriv3 v) v := by
  have hrew : smoothStep5Deriv2 = fun x : ℝ => 60 * x - 180 * x ^ 2 + 120 * x ^ 3 := by
    ext x; unfold smoothStep5Deriv2; ring
  rw [hrew]
  unfold smoothStep5Deriv3
  have h1 := (hasDerivAt_id' v).const_mul (60 : ℝ)
  have h2 := (hasDerivAt_pow 2 v).const_mul (180 : ℝ)
  have h3 := (hasDerivAt_pow 3 v).const_mul (120 : ℝ)
  convert (h1.sub h2).add h3 using 1; ring

lemma smoothStep5_endpoints :
    smoothStep5 0 = 0 ∧ smoothStep5 1 = 1 ∧
    smoothStep5Deriv1 0 = 0 ∧ smoothStep5Deriv1 1 = 0 ∧
    smoothStep5Deriv2 0 = 0 ∧ smoothStep5Deriv2 1 = 0 := by
  unfold smoothStep5 smoothStep5Deriv1 smoothStep5Deriv2
  norm_num

lemma smoothStep5_symm (v : ℝ) : smoothStep5 v + smoothStep5 (1 - v) = 1 := by
  unfold smoothStep5; ring

lemma smoothStep5_bounds {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ smoothStep5 v ∧ smoothStep5 v ≤ 1 ∧ |smoothStep5Deriv1 v| ≤ 2 ∧
    |smoothStep5Deriv2 v| ≤ 15 ∧ |smoothStep5Deriv3 v| ≤ 60 := by
  have hmono : MonotoneOn smoothStep5 (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_smoothStep5 x).continuousAt).continuousOn
    · exact fun x _ => (hasDerivAt_smoothStep5 x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hasDerivAt_smoothStep5 x).deriv]
      unfold smoothStep5Deriv1; positivity
  have h0 : smoothStep5 0 ≤ smoothStep5 v := hmono ⟨le_rfl, zero_le_one⟩ ⟨hv0, hv1⟩ hv0
  have h1 : smoothStep5 v ≤ smoothStep5 1 := hmono ⟨hv0, hv1⟩ ⟨zero_le_one, le_rfl⟩ hv1
  have hv14 : v * (1 - v) ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
  have hv0' : 0 ≤ v * (1 - v) := mul_nonneg hv0 (by linarith)
  refine ⟨by linarith [smoothStep5_endpoints.1], by linarith [smoothStep5_endpoints.2.1], ?_, ?_, ?_⟩
  · unfold smoothStep5Deriv1
    rw [abs_of_nonneg (by positivity)]
    have : (v * (1 - v)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hv0' hv14 2
    nlinarith
  · unfold smoothStep5Deriv2
    rw [abs_le]; constructor <;> nlinarith [hv0', hv14]
  · unfold smoothStep5Deriv3
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v - 1 / 2)]

/-! ## 2. Macro Flat-Top Bump `macroBump` & Quadratic `sin/cos` Micro-Band Partition -/

/-- Smooth `C²` (piecewise `C³`) flat-top macro bump on `[a, b]` with ramp width `r > 0`
(`2 r ≤ b - a`): equals `1` on `[a + r, b - r]`, `0` outside `(a, b)`, and `∈ [0, 1]` everywhere. -/
def macroBump (a b r y : ℝ) : ℝ :=
  if y ≤ a then 0
  else if y ≤ a + r then smoothStep5 ((y - a) / r)
  else if y ≤ b - r then 1
  else if y ≤ b then smoothStep5 ((b - y) / r)
  else 0

lemma macroBump_eq_one {a b r y : ℝ} (hr : 0 < r) (h1 : a + r ≤ y) (h2 : y ≤ b - r) :
    macroBump a b r y = 1 := by
  unfold macroBump
  have hnot1 : ¬(y ≤ a) := by linarith
  rw [ite_eq_right hnot1]
  by_cases h1eq : y ≤ a + r
  · have hy : y = a + r := le_antisymm h1eq h1
    rw [ite_eq_left h1eq, hy, show a + r - a = r by ring, div_self hr.ne', smoothStep5_endpoints.2.1]
  · rw [ite_eq_right h1eq, ite_eq_left h2]

lemma macroBump_bounds {a b r y : ℝ} (hr : 0 < r) (_h2r : 2 * r ≤ b - a) :
    0 ≤ macroBump a b r y ∧ macroBump a b r y ≤ 1 := by
  unfold macroBump
  split_ifs with h1 h2 h3 h4
  · exact ⟨le_rfl, zero_le_one⟩
  · have h := smoothStep5_bounds (v := (y - a) / r) (by rw [le_div_iff₀ hr]; linarith)
      (by rw [div_le_one hr]; linarith)
    exact ⟨h.1, h.2.1⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have h := smoothStep5_bounds (v := (b - y) / r) (by rw [le_div_iff₀ hr]; linarith)
      (by rw [div_le_one hr]; linarith)
    exact ⟨h.1, h.2.1⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma macroBump_eq_zero_of_not_mem {a b r y : ℝ} (hy : y ≤ a ∨ b ≤ y) (hr : 0 < r) (h2r : 2 * r ≤ b - a) :
    macroBump a b r y = 0 := by
  rcases hy with h1 | h2
  · unfold macroBump; rw [ite_eq_left h1]
  · unfold macroBump
    have hnot1 : ¬(y ≤ a) := by linarith
    have hnot2 : ¬(y ≤ a + r) := by linarith
    have hnot3 : ¬(y ≤ b - r) := by linarith
    rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3]
    by_cases hbeq : y ≤ b
    · have hyb : y = b := le_antisymm hbeq h2
      rw [ite_eq_left hbeq, hyb, sub_self, zero_div, smoothStep5_endpoints.1]
    · rw [ite_eq_right hbeq]

/-- Smooth `C²` (piecewise `C³`) micro-band bump on `[y0 + j δ, y0 + (j + 2) δ]` built from
`sin(π/2 * smoothStep5)` and `cos(π/2 * smoothStep5)`, satisfying `∑_j (microBump j y)² = 1`! -/
def microBump (y0 δ : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  let a := y0 + (j : ℝ) * δ
  if y ≤ a then 0
  else if y ≤ a + δ then Real.sin ((Real.pi / 2) * smoothStep5 ((y - a) / δ))
  else if y ≤ a + 2 * δ then Real.cos ((Real.pi / 2) * smoothStep5 ((y - (a + δ)) / δ))
  else 0

lemma microBump_bounds {y0 δ : ℝ} (hδ : 0 < δ) (j : ℕ) (y : ℝ) :
    0 ≤ microBump y0 δ j y ∧ microBump y0 δ j y ≤ 1 := by
  unfold microBump
  dsimp only
  split_ifs with h1 h2 h3
  · exact ⟨le_rfl, zero_le_one⟩
  · have hp := smoothStep5_bounds (v := (y - (y0 + (j : ℝ) * δ)) / δ)
      (by rw [le_div_iff₀ hδ]; linarith) (by rw [div_le_one hδ]; linarith)
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) hp.1) (by nlinarith [Real.pi_pos]),
      Real.sin_le_one _⟩
  · have hp := smoothStep5_bounds (v := (y - (y0 + (j : ℝ) * δ + δ)) / δ)
      (by rw [le_div_iff₀ hδ]; linarith) (by rw [div_le_one hδ]; linarith)
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩,
      Real.cos_le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma microBump_eq_zero_of_outside {y0 δ : ℝ} (hδ : 0 < δ) (j : ℕ) {y : ℝ}
    (hy : y ≤ y0 + (j : ℝ) * δ ∨ y0 + ((j + 2 : ℕ) : ℝ) * δ ≤ y) :
    microBump y0 δ j y = 0 := by
  unfold microBump; dsimp only
  rcases hy with h1 | h2
  · rw [ite_eq_left h1]
  · have h2' : y0 + (j : ℝ) * δ + 2 * δ ≤ y := by push_cast at h2; linarith
    have hnot1 : ¬(y ≤ y0 + (j : ℝ) * δ) := by linarith
    have hnot2 : ¬(y ≤ y0 + (j : ℝ) * δ + δ) := by linarith
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
    by_cases heq : y ≤ y0 + (j : ℝ) * δ + 2 * δ
    · have hy_eq : y = y0 + (j : ℝ) * δ + 2 * δ := le_antisymm heq h2'
      rw [ite_eq_left heq, hy_eq,
          show (y0 + (j : ℝ) * δ + 2 * δ - (y0 + (j : ℝ) * δ + δ)) / δ = 1 by field_simp [hδ.ne']; ring,
          smoothStep5_endpoints.2.1, mul_one, Real.cos_pi_div_two]
    · rw [ite_eq_right heq]

/-- **Exact Quadratic Partition of Unity (`∑_{j < K} (microBump y0 δ j y)² = 1`):**
For EVERY `y ∈ [y0 + δ, y0 + K δ]` (with `K ≥ 2`, `δ > 0`), the squared micro-band bumps sum to `1`
identically (only two adjacent bumps are nonzero on each tile, contributing `cos² + sin² = 1`!). -/
theorem sum_sq_microBump_eq_one {y0 δ : ℝ} (hδ : 0 < δ) {K : ℕ} (hK : 2 ≤ K)
    {y : ℝ} (hy1 : y0 + δ ≤ y) (hy2 : y ≤ y0 + (K : ℝ) * δ) :
    ∑ j ∈ Finset.range K, (microBump y0 δ j y) ^ 2 = 1 := by
  by_cases hy_top : y = y0 + (K : ℝ) * δ
  · subst hy_top
    rw [Finset.sum_eq_single (K - 1)]
    · unfold microBump; dsimp only
      have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      have hnot1 : ¬(y0 + (K : ℝ) * δ ≤ y0 + ((K - 1 : ℕ) : ℝ) * δ) := by rw [hK1]; nlinarith
      have hle2 : y0 + (K : ℝ) * δ ≤ y0 + ((K - 1 : ℕ) : ℝ) * δ + δ := by rw [hK1]; linarith
      rw [ite_eq_right hnot1, ite_eq_left hle2, hK1,
          show (y0 + (K : ℝ) * δ - (y0 + ((K : ℝ) - 1) * δ)) / δ = 1 by field_simp [hδ.ne']; ring,
          smoothStep5_endpoints.2.1, mul_one, Real.sin_pi_div_two, one_pow]
    · intro j hj hne
      have hj_lt : j + 2 ≤ K := by
        have := Finset.mem_range.mp hj; omega
      have h0 := microBump_eq_zero_of_outside hδ j (y := y0 + (K : ℝ) * δ) (Or.inr (by
        have : ((j + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj_lt
        nlinarith))
      rw [h0, zero_pow two_ne_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have hy_lt : y < y0 + (K : ℝ) * δ := lt_of_le_of_ne hy2 hy_top
    set q : ℕ := Nat.floor ((y - y0) / δ)
    have hq_ge1 : 1 ≤ q := by
      have h1 : (1 : ℝ) ≤ (y - y0) / δ := by rw [one_le_div hδ]; linarith
      exact Nat.le_floor h1
    have hq_ltK : q < K := by
      have h1 : (q : ℝ) ≤ (y - y0) / δ := Nat.floor_le (by rw [le_div_iff₀ hδ]; linarith)
      have h2 : (y - y0) / δ < (K : ℝ) := by rw [div_lt_iff₀ hδ]; linarith
      exact_mod_cast lt_of_le_of_lt h1 h2
    have hq_lo : y0 + (q : ℝ) * δ ≤ y := by
      have h1 : (q : ℝ) ≤ (y - y0) / δ := Nat.floor_le (by rw [le_div_iff₀ hδ]; linarith)
      rw [le_div_iff₀ hδ] at h1; linarith
    have hq_hi : y < y0 + ((q : ℝ) + 1) * δ := by
      have h1 : (y - y0) / δ < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hδ] at h1; linarith
    have hsub : ({q - 1, q} : Finset ℕ) ⊆ Finset.range K := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by omega : q - 1 ≠ q)]
      have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hq_ge1, Nat.cast_one]
      by_cases hy_eq : y = y0 + (q : ℝ) * δ
      · rw [hy_eq]
        have h1 : microBump y0 δ (q - 1) (y0 + (q : ℝ) * δ) = 1 := by
          unfold microBump; dsimp only; rw [hqm1]
          have hnot1 : ¬(y0 + (q : ℝ) * δ ≤ y0 + ((q : ℝ) - 1) * δ) := by nlinarith
          have hle2 : y0 + (q : ℝ) * δ ≤ y0 + ((q : ℝ) - 1) * δ + δ := by linarith
          rw [ite_eq_right hnot1, ite_eq_left hle2,
              show (y0 + (q : ℝ) * δ - (y0 + ((q : ℝ) - 1) * δ)) / δ = 1 by field_simp [hδ.ne']; ring,
              smoothStep5_endpoints.2.1, mul_one, Real.sin_pi_div_two]
        have h2 : microBump y0 δ q (y0 + (q : ℝ) * δ) = 0 :=
          microBump_eq_zero_of_outside hδ q (Or.inl le_rfl)
        rw [h1, h2]; norm_num
      · have hq_lt : y0 + (q : ℝ) * δ < y := lt_of_le_of_ne hq_lo (Ne.symm hy_eq)
        have h1 : microBump y0 δ (q - 1) y =
            Real.cos ((Real.pi / 2) * smoothStep5 ((y - (y0 + (q : ℝ) * δ)) / δ)) := by
          unfold microBump; dsimp only; rw [hqm1]
          have hnot1 : ¬(y ≤ y0 + ((q : ℝ) - 1) * δ) := by nlinarith
          have hnot2 : ¬(y ≤ y0 + ((q : ℝ) - 1) * δ + δ) := by linarith
          have hle3 : y ≤ y0 + ((q : ℝ) - 1) * δ + 2 * δ := by linarith
          rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left hle3]
          congr 3; ring
        have h2 : microBump y0 δ q y =
            Real.sin ((Real.pi / 2) * smoothStep5 ((y - (y0 + (q : ℝ) * δ)) / δ)) := by
          unfold microBump; dsimp only
          have hnot1 : ¬(y ≤ y0 + (q : ℝ) * δ) := not_le.mpr hq_lt
          have hle2 : y ≤ y0 + (q : ℝ) * δ + δ := by linarith
          rw [ite_eq_right hnot1, ite_eq_left hle2]
        rw [h1, h2, Real.cos_sq_add_sin_sq]
    · intro j hj hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hzero : microBump y0 δ j y = 0 := by
        by_cases hjlt : j < q - 1
        · refine microBump_eq_zero_of_outside hδ j (Or.inr ?_)
          have : ((j + 2 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ q)
          nlinarith
        · refine microBump_eq_zero_of_outside hδ j (Or.inl ?_)
          have : (q : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ j)
          nlinarith
      rw [hzero, zero_pow two_ne_zero]

lemma continuous_macroBump {a b r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ b - a) :
    Continuous (macroBump a b r) := by
  unfold macroBump
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun y hy => ?_
  · refine Continuous.if_le (by unfold smoothStep5; fun_prop) ?_ continuous_id continuous_const fun y hy => ?_
    · refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun y hy => ?_
      · refine Continuous.if_le (by unfold smoothStep5; fun_prop) continuous_const continuous_id continuous_const fun y hy => ?_
        rw [hy, sub_self, zero_div, smoothStep5_endpoints.1]
      · rw [hy, ite_eq_left (by linarith : b - r ≤ b), show b - (b - r) = r by ring, div_self hr.ne', smoothStep5_endpoints.2.1]
    · rw [hy, ite_eq_left (by linarith : a + r ≤ b - r), show a + r - a = r by ring, div_self hr.ne', smoothStep5_endpoints.2.1]
  · rw [hy, ite_eq_left (by linarith : a ≤ a + r), sub_self, zero_div, smoothStep5_endpoints.1]

lemma continuous_microBump {y0 δ : ℝ} (hδ : 0 < δ) (j : ℕ) : Continuous (microBump y0 δ j) := by
  unfold microBump; dsimp only
  set a := y0 + (j : ℝ) * δ
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun y hy => ?_
  · refine Continuous.if_le (by unfold smoothStep5; fun_prop) ?_ continuous_id continuous_const fun y hy => ?_
    · refine Continuous.if_le (by unfold smoothStep5; fun_prop) continuous_const continuous_id continuous_const fun y hy => ?_
      rw [hy, show a + 2 * δ - (a + δ) = δ by ring, div_self hδ.ne', smoothStep5_endpoints.2.1, mul_one, Real.cos_pi_div_two]
    · rw [hy, ite_eq_left (by linarith : a + δ ≤ a + 2 * δ), show a + δ - a = δ by ring, sub_self, div_self hδ.ne', zero_div,
          smoothStep5_endpoints.2.1, smoothStep5_endpoints.1, mul_one, mul_zero, Real.sin_pi_div_two, Real.cos_zero]
  · rw [hy, ite_eq_left (by linarith : a ≤ a + δ), sub_self, zero_div, smoothStep5_endpoints.1, mul_zero, Real.sin_zero]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `smoothStep5` endpoints, `macroBump = 1` on flat top, and exact quadratic
partition `∑_{j < 4} (microBump 0 1 j 2.5)² = 1`. -/
example :
    smoothStep5 0 = 0 ∧ smoothStep5 1 = 1 ∧
    macroBump 0 1 (1 / 4) (1 / 2) = 1 ∧
    ∑ j ∈ Finset.range 4, (microBump 0 1 j (5 / 2)) ^ 2 = 1 :=
  ⟨smoothStep5_endpoints.1, smoothStep5_endpoints.2.1,
   macroBump_eq_one (by norm_num) (by norm_num) (by norm_num),
   sum_sq_microBump_eq_one one_pos (by norm_num) (by norm_num) (by norm_num)⟩

end ZeroHardGapAH.ParityPerron
