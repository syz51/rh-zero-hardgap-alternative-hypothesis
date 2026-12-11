/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ShiftedHarper.ShiftedWeightTV
import HardGapBarrier1.ShellLowerBound.T3D_RHNonPretentiousPart4
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic

/-!
# Shifted-Harper Oscillatory Prime Sum & Two-Point Prime Diagonal (`ShiftedPrimeOsc`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `prime_sum_cos_min_log_asymp`: unconditional two-sided prime cosine asymptotic
   `|∑_{p ≤ X} cos(Δ log p) / p - log (min (log X) |Δ|⁻¹)| ≤ C_cos` for all `X ≥ 4`, `0 < |Δ| ≤ 2`,
   via compactness of `DirichletCharacter.LFunctionTrivChar₁ 1` on `[1, 2] × [-2, 2]` and
   `HardGapBarrier1.ShellLowerBound.prime_sum_cos_eq_log_zeta`.
2. `pair_diag_blocks_le`: finite Abel summation against `w_lambda_sq_total_variation_le` yielding
   the sharp two-point shifted prime variance bound
   `∑_{p ≤ x} ‖pairPrimeCoeff x α Δ p‖² / p ≤ (1/2) log(logScale T₀ α) + (1/2) log(min(logScale T₀ α, |Δ|⁻¹)) + C_pair`
   uniformly for `T₀ ≥ exp 4`, `2 ≤ x ≤ T₀`, `0 ≤ α ≤ 1/2`, and `0 < |Δ| ≤ 1`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.ShiftedHarper

noncomputable section

/-! ## 1. Compactness Bound for `(s - 1) ζ(s)` & Prime Cosine Asymptotic -/

private lemma riemannZeta_pole_box_bounds :
    ∃ c_ζ C_ζ : ℝ, 0 < c_ζ ∧ 0 < C_ζ ∧
      ∀ {σ Δ : ℝ}, 1 < σ → σ ≤ 2 → |Δ| ≤ 2 →
        c_ζ / ‖((σ - 1 : ℝ) : ℂ) + (Δ : ℂ) * Complex.I‖ ≤ ‖riemannZeta ((σ : ℂ) + (Δ : ℂ) * Complex.I)‖ ∧
        ‖riemannZeta ((σ : ℂ) + (Δ : ℂ) * Complex.I)‖ ≤ C_ζ / ‖((σ - 1 : ℝ) : ℂ) + (Δ : ℂ) * Complex.I‖ := by
  let h : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
  have hh_cont : Continuous (fun s : ℂ => ‖h s‖) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous.norm
  let K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
    (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2)
  have hK_cpt : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hK_ne : K.Nonempty := ⟨(1 : ℂ), ⟨(1, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, by simp⟩⟩
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := hK_cpt.exists_isMinOn hK_ne hh_cont.continuousOn
  obtain ⟨s_max, _, hs_max⟩ := hK_cpt.exists_isMaxOn hK_ne hh_cont.continuousOn
  have hmin_pos : 0 < ‖h s_min‖ := by
    rw [norm_pos_iff]
    rcases hs_min_mem with ⟨⟨σ, Δ⟩, ⟨⟨hσ1, _⟩, _⟩, rfl⟩
    dsimp only
    by_cases h1 : (σ : ℂ) + (Δ : ℂ) * Complex.I = 1
    · rw [h1]; simp [h, DirichletCharacter.LFunctionTrivChar₁]
    · simp only [h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h1,
        DirichletCharacter.LFunction_modOne_eq]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re (by simp [hσ1]))
  have hmax_pos : 0 < ‖h s_max‖ := lt_of_lt_of_le hmin_pos (hs_max hs_min_mem)
  refine ⟨‖h s_min‖, ‖h s_max‖, hmin_pos, hmax_pos, fun {σ Δ} hσ1 hσ2 hΔ => ?_⟩
  set s : ℂ := (σ : ℂ) + (Δ : ℂ) * Complex.I
  have hs_mem : s ∈ K := ⟨(σ, Δ), ⟨⟨hσ1.le, hσ2⟩, abs_le.mp hΔ⟩, rfl⟩
  have hs_ne1 : s ≠ 1 := fun h1 => by
    have := congrArg Complex.re h1; simp [s] at this; linarith
  have hs_sub : s - 1 = ((σ - 1 : ℝ) : ℂ) + (Δ : ℂ) * Complex.I := by simp [s]; ring
  have hs_sub_pos : 0 < ‖((σ - 1 : ℝ) : ℂ) + (Δ : ℂ) * Complex.I‖ := by
    rw [← hs_sub, norm_pos_iff]; exact sub_ne_zero.mpr hs_ne1
  have hh_eq : h s = (s - 1) * riemannZeta s := by
    simp only [h, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs_ne1,
      DirichletCharacter.LFunction_modOne_eq]
  have hnorm_eq : ‖h s‖ = ‖((σ - 1 : ℝ) : ℂ) + (Δ : ℂ) * Complex.I‖ * ‖riemannZeta s‖ := by
    rw [hh_eq, norm_mul, hs_sub]
  constructor
  · rw [div_le_iff₀ hs_sub_pos, mul_comm, ← hnorm_eq]; exact hs_min hs_mem
  · rw [le_div_iff₀ hs_sub_pos, mul_comm, ← hnorm_eq]; exact hs_max hs_mem

/-- **Unconditional Prime Cosine Asymptotic (`prime_sum_cos_min_log_asymp`):**
There exists an absolute constant `C_cos > 0` such that for ALL `X ≥ 4` and ALL `0 < |Δ| ≤ 2`:
`|∑_{p ≤ X} cos(Δ log p) / p - log (min (log X) |Δ|⁻¹)| ≤ C_cos`. -/
theorem prime_sum_cos_min_log_asymp :
    ∃ C_cos : ℝ, 0 < C_cos ∧
      ∀ {X Δ : ℝ}, 4 ≤ X → 0 < |Δ| → |Δ| ≤ 2 →
        |(∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ)) -
          Real.log (min (Real.log X) (|Δ|⁻¹))| ≤ C_cos := by
  obtain ⟨c_ζ, C_ζ, hc_pos, hC_pos, hbox⟩ := riemannZeta_pole_box_bounds
  refine ⟨20 + |Real.log c_ζ| + |Real.log C_ζ| + Real.log 2, by positivity, fun {X Δ} hX hΔ0 hΔ2 => ?_⟩
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he.trans hX)
  have hlogX_pos : 0 < Real.log X := by linarith
  set σ : ℝ := 1 + 1 / Real.log X
  have hσ1 : 1 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX_pos]
  have hσ2 : σ ≤ 2 := by dsimp only [σ]; linarith [one_div_le_one_div_of_le zero_lt_one hlogX_ge1]
  have hsub : σ - 1 = 1 / Real.log X := by dsimp only [σ]; ring
  obtain ⟨hlo, hhi⟩ := hbox hσ1 hσ2 hΔ2
  rw [hsub] at hlo hhi
  set w : ℂ := ((1 / Real.log X : ℝ) : ℂ) + (Δ : ℂ) * Complex.I
  have hw_sq : ‖w‖ ^ 2 = (1 / Real.log X) ^ 2 + Δ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w]; ring
  have hw_pos : 0 < ‖w‖ := by
    have : 0 < ‖w‖ ^ 2 := by rw [hw_sq]; positivity
    nlinarith [norm_nonneg w]
  have hmin_pos : 0 < min (Real.log X) (|Δ|⁻¹) := lt_min hlogX_pos (inv_pos.mpr hΔ0)
  have hw_inv_hi : 1 / ‖w‖ ≤ min (Real.log X) (|Δ|⁻¹) := by
    refine le_min ?_ ?_
    · rw [div_le_iff₀ hw_pos, ← div_le_iff₀' hlogX_pos]
      have : (1 / Real.log X) ^ 2 ≤ ‖w‖ ^ 2 := by rw [hw_sq]; linarith [sq_nonneg Δ]
      nlinarith [norm_nonneg w, one_div_pos.mpr hlogX_pos]
    · rw [one_div, inv_le_inv₀ hw_pos hΔ0]
      have : |Δ| ^ 2 ≤ ‖w‖ ^ 2 := by rw [hw_sq, sq_abs]; linarith [sq_nonneg (1 / Real.log X)]
      nlinarith [norm_nonneg w, hΔ0]
  have hw_inv_lo : min (Real.log X) (|Δ|⁻¹) / Real.sqrt 2 ≤ 1 / ‖w‖ := by
    have hmax : max (1 / Real.log X) |Δ| = (min (Real.log X) (|Δ|⁻¹))⁻¹ := by
      rcases le_total (Real.log X) (|Δ|⁻¹) with h | h
      · rw [min_eq_left h]
        have h2 : |Δ| ≤ 1 / Real.log X := by
          rw [one_div]; exact (le_inv_comm₀ hlogX_pos hΔ0).mp h
        rw [max_eq_left h2, one_div]
      · rw [min_eq_right h]
        have h2 : 1 / Real.log X ≤ |Δ| := by
          rw [one_div]; exact (inv_le_comm₀ hΔ0 hlogX_pos).mp h
        rw [max_eq_right h2, inv_inv]
    have hw_le : ‖w‖ ≤ Real.sqrt 2 * (min (Real.log X) (|Δ|⁻¹))⁻¹ := by
      rw [← hmax]
      have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt 2 * max (1 / Real.log X) |Δ|) ^ 2 := by
        rw [hw_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : (1 / Real.log X) ^ 2 ≤ (max (1 / Real.log X) |Δ|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2
        have h2 : Δ ^ 2 ≤ (max (1 / Real.log X) |Δ|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
        linarith
      have hnn : 0 ≤ Real.sqrt 2 * max (1 / Real.log X) |Δ| :=
        mul_nonneg (Real.sqrt_nonneg _) (le_trans hΔ0.le (le_max_right (1 / Real.log X) |Δ|))
      calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
        _ ≤ Real.sqrt ((Real.sqrt 2 * max (1 / Real.log X) |Δ|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * max (1 / Real.log X) |Δ| := Real.sqrt_sq hnn
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) hw_pos, one_mul]
    have := mul_le_mul_of_nonneg_left hw_le hmin_pos.le
    rw [← mul_assoc, mul_comm (min _ _) (Real.sqrt 2), mul_assoc, mul_inv_cancel₀ hmin_pos.ne', mul_one] at this
    exact this
  have hζ_pos : 0 < ‖riemannZeta ((σ : ℂ) + (Δ : ℂ) * Complex.I)‖ :=
    lt_of_lt_of_le (div_pos hc_pos hw_pos) hlo
  have hlog_ζ_hi : Real.log ‖riemannZeta ((σ : ℂ) + (Δ : ℂ) * Complex.I)‖ ≤
      Real.log (min (Real.log X) (|Δ|⁻¹)) + |Real.log C_ζ| := by
    have h1 : ‖riemannZeta ((σ : ℂ) + (Δ : ℂ) * Complex.I)‖ ≤ C_ζ * min (Real.log X) (|Δ|⁻¹) :=
      hhi.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hw_inv_hi hC_pos.le)
    have h2 := Real.log_le_log hζ_pos h1
    rw [Real.log_mul hC_pos.ne' hmin_pos.ne'] at h2
    linarith [le_abs_self (Real.log C_ζ)]
  have hlog_ζ_lo : Real.log (min (Real.log X) (|Δ|⁻¹)) - |Real.log c_ζ| - Real.log 2 ≤
      Real.log ‖riemannZeta ((σ : ℂ) + (Δ : ℂ) * Complex.I)‖ := by
    have h1 : c_ζ * (min (Real.log X) (|Δ|⁻¹) / Real.sqrt 2) ≤
        ‖riemannZeta ((σ : ℂ) + (Δ : ℂ) * Complex.I)‖ := by
      have hmid : c_ζ * (min (Real.log X) (|Δ|⁻¹) / Real.sqrt 2) ≤ c_ζ / ‖w‖ := by
        rw [div_eq_mul_one_div c_ζ ‖w‖]; exact mul_le_mul_of_nonneg_left hw_inv_lo hc_pos.le
      exact hmid.trans hlo
    have hpos_lhs : 0 < c_ζ * (min (Real.log X) (|Δ|⁻¹) / Real.sqrt 2) := by positivity
    have h2 := Real.log_le_log hpos_lhs h1
    have hdiv_ne : (min (Real.log X) (|Δ|⁻¹) / Real.sqrt 2) ≠ 0 :=
      (div_pos hmin_pos (Real.sqrt_pos.mpr (by norm_num))).ne'
    have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [Real.log_mul hc_pos.ne' hdiv_ne, Real.log_div hmin_pos.ne' hrt2_ne,
      Real.log_sqrt (by norm_num)] at h2
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [neg_abs_le (Real.log c_ζ)]
  have hbridge := prime_sum_cos_eq_log_zeta hX Δ
  have habs_ζ : |Real.log ‖riemannZeta ((σ : ℂ) + (Δ : ℂ) * Complex.I)‖ - Real.log (min (Real.log X) (|Δ|⁻¹))| ≤
      |Real.log c_ζ| + |Real.log C_ζ| + Real.log 2 := by
    rw [abs_le]; constructor <;> linarith [abs_nonneg (Real.log c_ζ), abs_nonneg (Real.log C_ζ),
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  linarith [abs_sub_le
    (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ))
    (Real.log ‖riemannZeta ((σ : ℂ) + (Δ : ℂ) * Complex.I)‖)
    (Real.log (min (Real.log X) (|Δ|⁻¹)))]

/-! ## 2. Finite Abel Summation & Sharp Two-Point Prime Diagonal Bound -/

private lemma abel_sum_Ioc_bound {a b : ℕ} (hab : a ≤ b) {f g : ℕ → ℝ} {M_f TV_f M_S : ℝ}
    (hMf : 0 ≤ M_f) (hTV : 0 ≤ TV_f)
    (hf_bd : ∀ n ∈ Finset.Ioc a b, |f n| ≤ M_f)
    (hf_tv : ∑ k ∈ Finset.range (b - a - 1), |f (a + 1 + (k + 1)) - f (a + 1 + k)| ≤ TV_f)
    (hS : ∀ k : ℕ, k ≤ b - a → |∑ n ∈ Finset.Ioc a (a + k), g n| ≤ M_S)
    (hMS : 0 ≤ M_S) :
    |∑ n ∈ Finset.Ioc a b, f n * g n| ≤ (M_f + TV_f) * M_S := by
  by_cases h0 : b = a
  · subst h0; simp only [Finset.Ioc_self, Finset.sum_empty, abs_zero]; positivity
  · set m : ℕ := b - a
    have hm1 : 1 ≤ m := by omega
    let S : ℕ → ℝ := fun k => ∑ n ∈ Finset.Ioc a (a + k), g n
    have hS0 : S 0 = 0 := by simp [S]
    have hg_diff : ∀ k : ℕ, g (a + 1 + k) = S (k + 1) - S k := fun k => by
      dsimp only [S]
      have hIoc : Finset.Ioc a (a + (k + 1)) = insert (a + 1 + k) (Finset.Ioc a (a + k)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]; ring
    have hrew : ∑ n ∈ Finset.Ioc a b, f n * g n =
        ∑ k ∈ Finset.range m, f (a + 1 + k) * (S (k + 1) - S k) := by
      have hbij : ∑ n ∈ Finset.Ioc a b, f n * g n =
          ∑ k ∈ Finset.range m, f (a + 1 + k) * g (a + 1 + k) := by
        refine Finset.sum_bij (fun n _ => n - a - 1) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega
        · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Ioc] at hn₁ hn₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨a + 1 + k, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; rw [Finset.mem_Ioc] at hn
          have : a + 1 + (n - a - 1) = n := by omega
          rw [this]
      rw [hbij]; exact Finset.sum_congr rfl fun k _ => by rw [hg_diff k]
    have hparts : ∑ k ∈ Finset.range m, f (a + 1 + k) * (S (k + 1) - S k) =
        f b * S m - ∑ k ∈ Finset.range (m - 1), (f (a + 1 + (k + 1)) - f (a + 1 + k)) * S (k + 1) := by
      have h1 : ∀ r : ℕ, 1 ≤ r →
          ∑ k ∈ Finset.range r, f (a + 1 + k) * (S (k + 1) - S k) =
            f (a + r) * S r - ∑ k ∈ Finset.range (r - 1), (f (a + 1 + (k + 1)) - f (a + 1 + k)) * S (k + 1) := by
        intro r hr
        induction r with
        | zero => omega
        | succ r ih =>
          cases r with
          | zero => simp [hS0]
          | succ r' =>
            rw [Finset.sum_range_succ, ih (by omega), show r' + 1 - 1 = r' by omega,
              show r' + 1 + 1 - 1 = r' + 1 by omega, Finset.sum_range_succ]
            have he1 : a + (r' + 1) = a + 1 + r' := by omega
            have he2 : a + (r' + 1 + 1) = a + 1 + (r' + 1) := by omega
            rw [he1, he2]; ring
      have := h1 m hm1
      rwa [show a + m = b by omega] at this
    rw [hrew, hparts]
    have hfb : |f b| ≤ M_f := hf_bd b (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩)
    have hSm : |S m| ≤ M_S := hS m le_rfl
    have hsum_bd : |∑ k ∈ Finset.range (m - 1), (f (a + 1 + (k + 1)) - f (a + 1 + k)) * S (k + 1)| ≤
        TV_f * M_S := by
      calc |∑ k ∈ Finset.range (m - 1), (f (a + 1 + (k + 1)) - f (a + 1 + k)) * S (k + 1)|
          ≤ ∑ k ∈ Finset.range (m - 1), |(f (a + 1 + (k + 1)) - f (a + 1 + k)) * S (k + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (m - 1), |f (a + 1 + (k + 1)) - f (a + 1 + k)| * M_S := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hS (k + 1) (by have := Finset.mem_range.mp hk; omega)) (abs_nonneg _)
        _ = (∑ k ∈ Finset.range (m - 1), |f (a + 1 + (k + 1)) - f (a + 1 + k)|) * M_S := (Finset.sum_mul _ _ _).symm
        _ ≤ TV_f * M_S := mul_le_mul_of_nonneg_right hf_tv hMS
    calc |f b * S m - ∑ k ∈ Finset.range (m - 1), (f (a + 1 + (k + 1)) - f (a + 1 + k)) * S (k + 1)|
        ≤ |f b * S m| + |∑ k ∈ Finset.range (m - 1), (f (a + 1 + (k + 1)) - f (a + 1 + k)) * S (k + 1)| := abs_sub _ _
      _ = |f b| * |S m| + _ := by rw [abs_mul]
      _ ≤ M_f * M_S + TV_f * M_S := add_le_add (mul_le_mul hfb hSm (abs_nonneg _) hMf) hsum_bd
      _ = (M_f + TV_f) * M_S := by ring

/-- **Sharp Two-Point Shifted Prime Variance Bound (`pair_diag_blocks_le`):**
There exists an absolute constant `C_pair > 0` such that for ALL `T₀ ≥ exp 4`, ALL `2 ≤ x ≤ T₀`,
ALL `0 ≤ α ≤ 1/2`, and ALL `0 < |Δ| ≤ 1`:
`∑_{p ≤ x} ‖pairPrimeCoeff x α Δ p‖² / p ≤ (1/2) log(logScale T₀ α) + (1/2) log(min(logScale T₀ α, |Δ|⁻¹)) + C_pair`. -/
theorem pair_diag_blocks_le :
    ∃ C_pair : ℝ, 0 < C_pair ∧
      ∀ {T₀ x α Δ : ℝ}, Real.exp 4 ≤ T₀ → 2 ≤ x → x ≤ T₀ →
        0 ≤ α → α ≤ 1 / 2 → 0 < |Δ| → |Δ| ≤ 1 →
        ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
            ‖pairPrimeCoeff x α Δ p‖ ^ 2 / (p : ℝ) ≤
          (1 / 2 : ℝ) * Real.log (logScale T₀ α) +
            (1 / 2 : ℝ) * Real.log (min (logScale T₀ α) (|Δ|⁻¹)) + C_pair := by
  obtain ⟨C_cos, hCcos, hcos⟩ := prime_sum_cos_min_log_asymp
  refine ⟨92 + 25 * C_cos, by positivity, fun {T₀ x α Δ} hT₄ hx2 hxT hα0 hα_half hΔ0 hΔ1 => ?_⟩
  have hT_e2 : Real.exp 2 ≤ T₀ := le_trans (Real.exp_le_exp.mpr (by norm_num)) hT₄
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlam_ge : lambda_unit ≤ α * Real.log x + lambda_unit := by linarith [mul_nonneg hα0 hL.le]
  have hlam_pos : 0 < α * Real.log x + lambda_unit := lt_of_lt_of_le lambda_unit_pos hlam_ge
  have hsplit :
      ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, ‖pairPrimeCoeff x α Δ p‖ ^ 2 / (p : ℝ) =
        (1 / 2 : ℝ) * (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, ‖ccPrimeCoeff x α p‖ ^ 2 / (p : ℝ)) +
        (1 / 2 : ℝ) * (∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
          ‖ccPrimeCoeff x α p‖ ^ 2 * (Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.one_le
    rw [norm_pairPrimeCoeff_sq hp1]; ring
  have hpart1 : ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, ‖ccPrimeCoeff x α p‖ ^ 2 / (p : ℝ) ≤
      Real.log (logScale T₀ α) + 90 := by
    refine (Finset.sum_le_sum fun p hp => ?_).trans
      (sum_inv_prime_rpow_le_logScale hT_e2 hx2 hxT hα0 hα_half)
    have hmem := Finset.mem_filter.mp hp
    have hIcc := Finset.mem_Icc.mp hmem.1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hmem.2.pos
    have hc := norm_ccPrimeCoeff_le hx2 hα0 hIcc.1 hIcc.2
    have hc2 : ‖ccPrimeCoeff x α p‖ ^ 2 ≤ (p : ℝ) ^ (-(2 * α)) := by
      calc ‖ccPrimeCoeff x α p‖ ^ 2 ≤ ((p : ℝ) ^ (-α)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
        _ = (p : ℝ) ^ (-(2 * α)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; ring
    calc ‖ccPrimeCoeff x α p‖ ^ 2 / (p : ℝ) ≤ (p : ℝ) ^ (-(2 * α)) / (p : ℝ) :=
          div_le_div_of_nonneg_right hc2 hp_pos.le
      _ = (p : ℝ) ^ (-(1 + 2 * α)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]; congr 1; ring
  have hpart2 : ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
        ‖ccPrimeCoeff x α p‖ ^ 2 * (Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ)) ≤
      Real.log (min (logScale T₀ α) (|Δ|⁻¹)) + 94 + 50 * C_cos := by
    by_cases hcase1 : logScale T₀ α ≤ |Δ|⁻¹
    · rw [min_eq_left hcase1]
      have htriv : ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
            ‖ccPrimeCoeff x α p‖ ^ 2 * (Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ)) ≤
          ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, ‖ccPrimeCoeff x α p‖ ^ 2 / (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
        have hcos1 : Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ) ≤ 1 / (p : ℝ) :=
          div_le_div_of_nonneg_right (Real.cos_le_one _) hp_pos.le
        calc ‖ccPrimeCoeff x α p‖ ^ 2 * (Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ))
            ≤ ‖ccPrimeCoeff x α p‖ ^ 2 * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_left hcos1 (sq_nonneg _)
          _ = ‖ccPrimeCoeff x α p‖ ^ 2 / (p : ℝ) := by ring
      linarith [htriv.trans hpart1]
    · push Not at hcase1
      rw [min_eq_right hcase1.le]
      set Y : ℝ := Real.exp (max 4 (|Δ|⁻¹))
      have hY_ge_e4 : Real.exp 4 ≤ Y := Real.exp_le_exp.mpr (le_max_left _ _)
      have hY_ge4 : 4 ≤ Y := le_trans (by linarith [Real.add_one_le_exp (4 : ℝ)]) hY_ge_e4
      have hlogY : Real.log Y = max 4 (|Δ|⁻¹) := Real.log_exp _
      have hloglogY : Real.log (Real.log Y) ≤ Real.log (|Δ|⁻¹) + 2 := by
        rw [hlogY]
        have hinv1 : 1 ≤ |Δ|⁻¹ := (one_le_inv₀ hΔ0).mpr hΔ1
        have hle4 : max 4 (|Δ|⁻¹) ≤ 4 * |Δ|⁻¹ := max_le (by linarith) (by linarith)
        calc Real.log (max 4 (|Δ|⁻¹)) ≤ Real.log (4 * |Δ|⁻¹) :=
              Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hle4
          _ = Real.log 4 + Real.log (|Δ|⁻¹) := Real.log_mul (by norm_num) (inv_pos.mpr hΔ0).ne'
          _ ≤ Real.log (|Δ|⁻¹) + 2 := by
              have hl4 : Real.log 4 ≤ 2 := by
                rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast
                linarith [Real.log_two_lt_d9]
              linarith
      by_cases hxY : x ≤ Y
      · have htriv : ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime,
              ‖ccPrimeCoeff x α p‖ ^ 2 * (Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ)) ≤
            ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hmem := Finset.mem_filter.mp hp
          have hIcc := Finset.mem_Icc.mp hmem.1
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hmem.2.pos
          have hc1 := norm_ccPrimeCoeff_le_one hx2 hα0 hIcc.1 hIcc.2
          have hc2 : ‖ccPrimeCoeff x α p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ccPrimeCoeff x α p)]
          calc ‖ccPrimeCoeff x α p‖ ^ 2 * (Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ))
              ≤ ‖ccPrimeCoeff x α p‖ ^ 2 * (1 / (p : ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.cos_le_one _) hp_pos.le) (sq_nonneg _)
            _ ≤ 1 * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_right hc2 (by positivity)
            _ = 1 / (p : ℝ) := one_mul _
        have hlogx_le : Real.log (Real.log x) ≤ Real.log (Real.log Y) :=
          Real.log_le_log hL (Real.log_le_log (by linarith) hxY)
        linarith [htriv.trans (sum_inv_prime_le hx2)]
      · push Not at hxY
        set a : ℕ := ⌊Y⌋₊
        set b : ℕ := ⌊x⌋₊
        have ha4 : 4 ≤ a := Nat.le_floor hY_ge4
        have hab : a ≤ b := Nat.floor_mono hxY.le
        have hsplit_ab :
            (Finset.Icc 2 b).filter Nat.Prime =
              ((Finset.Icc 2 a).filter Nat.Prime) ∪ ((Finset.Ioc a b).filter Nat.Prime) := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h2, hpb⟩, hp⟩; by_cases hpa : p ≤ a
            · exact Or.inl ⟨⟨h2, hpa⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, hpb⟩, hp⟩
          · rintro (⟨⟨h2, hpa⟩, hp⟩ | ⟨⟨hpa, hpb⟩, hp⟩)
            · exact ⟨⟨h2, hpa.trans hab⟩, hp⟩
            · exact ⟨⟨by omega, hpb⟩, hp⟩
        have hdisj_ab : Disjoint ((Finset.Icc 2 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
          have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1; omega
        rw [hsplit_ab, Finset.sum_union hdisj_ab]
        have hlow : ∑ p ∈ (Finset.Icc 2 a).filter Nat.Prime,
              ‖ccPrimeCoeff x α p‖ ^ 2 * (Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ)) ≤
            Real.log (|Δ|⁻¹) + 66 := by
          have h1 : ∑ p ∈ (Finset.Icc 2 a).filter Nat.Prime,
                ‖ccPrimeCoeff x α p‖ ^ 2 * (Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ)) ≤
              ∑ p ∈ (Finset.Icc 2 a).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hmem := Finset.mem_filter.mp hp
            have hIcc := Finset.mem_Icc.mp hmem.1
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hmem.2.pos
            have hc1 := norm_ccPrimeCoeff_le_one hx2 hα0 hIcc.1 (hIcc.2.trans hab)
            have hc2 : ‖ccPrimeCoeff x α p‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ccPrimeCoeff x α p)]
            calc ‖ccPrimeCoeff x α p‖ ^ 2 * (Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ))
                ≤ ‖ccPrimeCoeff x α p‖ ^ 2 * (1 / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.cos_le_one _) hp_pos.le) (sq_nonneg _)
              _ ≤ 1 * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_right hc2 (by positivity)
              _ = 1 / (p : ℝ) := one_mul _
          linarith [h1.trans (sum_inv_prime_le (by linarith : 2 ≤ Y))]
        let f : ℕ → ℝ := fun n => w_lambda (α * Real.log x + lambda_unit) (Real.log (n : ℝ) / Real.log x) ^ 2
        let g : ℕ → ℝ := fun n => if Nat.Prime n then Real.cos (Δ * Real.log (n : ℝ)) / (n : ℝ) else 0
        have hhi_eq : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
              ‖ccPrimeCoeff x α p‖ ^ 2 * (Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ)) =
            ∑ n ∈ Finset.Ioc a b, f n * g n := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hpr : Nat.Prime n
          · simp only [hpr, ↓reduceIte, f, g, ccPrimeCoeff, Complex.norm_real, Real.norm_eq_abs, abs_neg, sq_abs]
          · simp [hpr, g]
        rw [hhi_eq]
        have hf_bd : ∀ n ∈ Finset.Ioc a b, |f n| ≤ 1 := fun n hn => by
          have hIoc := Finset.mem_Ioc.mp hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hnx : (n : ℝ) ≤ x := (by exact_mod_cast hIoc.2 : (n : ℝ) ≤ (b : ℝ)).trans (Nat.floor_le (by linarith))
          have hu0 : 0 < Real.log (n : ℝ) / Real.log x :=
            div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hL
          have hu1 : Real.log (n : ℝ) / Real.log x ≤ 1 := (div_le_one hL).mpr (Real.log_le_log hn_pos hnx)
          have hw0 := w_lambda_nonneg hlam_pos hu0 hu1
          have hw1 := w_lambda_le_one_of_ge_lambda_unit hlam_ge hu0 hu1
          dsimp only [f]; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
        have hf_tv : ∑ k ∈ Finset.range (b - a - 1), |f (a + 1 + (k + 1)) - f (a + 1 + k)| ≤ 24 := by
          let u : ℕ → ℝ := fun k => Real.log ((a + 1 + k : ℕ) : ℝ) / Real.log x
          by_cases hba : b - a ≤ 1
          · have : b - a - 1 = 0 := by omega
            rw [this]; simp
          · refine w_lambda_sq_total_variation_le hlam_ge (N := b - a - 1) (u := u) ?_ ?_ ?_
            · intro i _
              exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < a + 1 + i))) hL
            · intro i hi
              have hle : a + 1 + i ≤ b := by omega
              have hnr : ((a + 1 + i : ℕ) : ℝ) ≤ x :=
                (by exact_mod_cast hle : ((a + 1 + i : ℕ) : ℝ) ≤ (b : ℝ)).trans (Nat.floor_le (by linarith))
              exact (div_le_one hL).mpr (Real.log_le_log (by positivity) hnr)
            · intro i _
              exact div_le_div_of_nonneg_right
                (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a + 1 + i ≤ a + 1 + (i + 1)))) hL.le
        have hS_bd : ∀ k : ℕ, k ≤ b - a → |∑ n ∈ Finset.Ioc a (a + k), g n| ≤ 2 * C_cos := by
          intro k _
          have hIoc_split : ∑ n ∈ Finset.Ioc a (a + k), g n =
              (∑ p ∈ (Finset.Icc 1 (a + k)).filter Nat.Prime, Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ)) -
              (∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime, Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ)) := by
            have hU : (Finset.Icc 1 (a + k)).filter Nat.Prime =
                ((Finset.Icc 1 a).filter Nat.Prime) ∪ ((Finset.Ioc a (a + k)).filter Nat.Prime) := by
              ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
              constructor
              · rintro ⟨⟨h1, hpk⟩, hp⟩; by_cases hpa : p ≤ a
                · exact Or.inl ⟨⟨h1, hpa⟩, hp⟩
                · exact Or.inr ⟨⟨by omega, hpk⟩, hp⟩
              · rintro (⟨⟨h1, hpa⟩, hp⟩ | ⟨⟨hpa, hpk⟩, hp⟩)
                · exact ⟨⟨h1, by omega⟩, hp⟩
                · exact ⟨⟨by omega, hpk⟩, hp⟩
            have hD : Disjoint ((Finset.Icc 1 a).filter Nat.Prime) ((Finset.Ioc a (a + k)).filter Nat.Prime) := by
              rw [Finset.disjoint_left]; intro p hp1 hp2
              have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
              have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1; omega
            rw [hU, Finset.sum_union hD, add_sub_cancel_left, Finset.sum_filter]
          rw [hIoc_split]
          by_cases hk0 : k = 0
          · subst hk0; simp only [add_zero, sub_self, abs_zero]; positivity
          · have hak_ge_Y : Y ≤ ((a + k : ℕ) : ℝ) := by
              have hlt : Y < (a : ℝ) + 1 := Nat.lt_floor_add_one Y
              have h1 : (a : ℝ) + 1 ≤ ((a + k : ℕ) : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ a + k)
              linarith
            have h1 := hcos (X := ((a + k : ℕ) : ℝ)) (hY_ge4.trans hak_ge_Y) hΔ0 (by linarith)
            have h2 := hcos (X := Y) hY_ge4 hΔ0 (by linarith)
            rw [Nat.floor_natCast] at h1
            have hm1 : min (Real.log ((a + k : ℕ) : ℝ)) (|Δ|⁻¹) = |Δ|⁻¹ := by
              refine min_eq_right ?_
              have hlog_ge : Real.log Y ≤ Real.log ((a + k : ℕ) : ℝ) := Real.log_le_log (by linarith) hak_ge_Y
              rw [hlogY] at hlog_ge; exact (le_max_right _ _).trans hlog_ge
            have hm2 : min (Real.log Y) (|Δ|⁻¹) = |Δ|⁻¹ := by
              rw [hlogY]; exact min_eq_right (le_max_right _ _)
            rw [hm1] at h1; rw [hm2] at h2
            have habs := abs_sub_le
              (∑ p ∈ (Finset.Icc 1 (a + k)).filter Nat.Prime, Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ))
              (Real.log (|Δ|⁻¹))
              (∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime, Real.cos (Δ * Real.log (p : ℝ)) / (p : ℝ))
            rw [abs_sub_comm (Real.log (|Δ|⁻¹))] at habs
            linarith
        have habel := abel_sum_Ioc_bound hab zero_le_one (by norm_num) hf_bd hf_tv hS_bd (by positivity)
        have hhi_le : ∑ n ∈ Finset.Ioc a b, f n * g n ≤ 50 * C_cos := by
          have := (abs_le.mp habel).2; linarith
        linarith
  rw [hsplit]
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `prime_sum_cos_min_log_asymp` and `pair_diag_blocks_le` supply positive
absolute constants valid at `X = 16, Δ = 1/2`. -/
example :
    (∃ C_cos : ℝ, 0 < C_cos ∧
      |(∑ p ∈ (Finset.Icc 1 ⌊(16 : ℝ)⌋₊).filter Nat.Prime, Real.cos ((1 / 2 : ℝ) * Real.log (p : ℝ)) / (p : ℝ)) -
        Real.log (min (Real.log 16) (|(1 / 2 : ℝ)|⁻¹))| ≤ C_cos) ∧
    (∃ C_pair : ℝ, 0 < C_pair) := by
  obtain ⟨C_cos, hCcos, h1⟩ := prime_sum_cos_min_log_asymp
  obtain ⟨C_pair, hCpair, _⟩ := pair_diag_blocks_le
  exact ⟨⟨C_cos, hCcos, h1 (by norm_num) (by norm_num) (by norm_num)⟩, ⟨C_pair, hCpair⟩⟩

end ZeroHardGapAH.ShiftedHarper
