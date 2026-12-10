/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.RatLG_Expand
import MicroWindow.RationalMVT.RatLG_Sigma24
import MicroWindow.RationalMVT.RatLG_Sigma3
import FormalMath.Zeta23.RvM.Statement
import FormalMath.Zeta23.GammaFacts.Complete

/-!
# companion Theorem 3(2) — RH Rational Landau–Gonek Mean-Value Theorem

100% pure-Mathlib proof of Proposition 1.2 / Theorem 3(2) of `companion` (`this-series`),
assembling `ratPoly_sq_expand_of_RH`, `ratShift_eq_ordered_vonMangoldtReal`,
`HardGapBarrier1.LandauGonek.landau_gonek_explicit_formula`, `rat_sigma2_bound`,
`rat_sigma3_bound`, `rat_sigma4_bound`, and `Zeta23.RvM.riemannVonMangoldt`:
1. `rational_lg_mvt_Ncount`: exact `Ncount` form under `RiemannHypothesis` (`10 ≤ T`).
2. `rational_lg_mvt_rvm`: Riemann–von Mangoldt asymptotic form (`T_min ≤ T`).
3. `rational_lg_mvt_E0`: normalized discrete average `E₀[|H|²]` corollary for Wave 2 (`SeamAB`).
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset

namespace MicroWindow.RationalMVT

noncomputable section

/-! ## 1. Theorem 3(2) — Exact `Ncount` Form under `RiemannHypothesis` -/

/-- **Theorem 3(2) (`companion` Prop. 1.2 — Exact `Ncount` Form under `RiemannHypothesis`):**
100% pure-Mathlib proof: there exists an absolute constant `C > 0` such that under
`RiemannHypothesis`, for all `1 ≤ X₁`, `1 ≤ X₂`, `10 ≤ T`, and arbitrary `c : ℕ × ℕ → ℂ`:
`|∑_{T < γ ≤ 2T} m_ρ |H(γ)|² - (N(T, 2T) C₂ - (T / π) ratShift X₁ X₂ c)| ≤ C X₁ X₂^{3/2} L_{XT}^{5/2} C₂`. -/
theorem rational_lg_mvt_Ncount :
    ∃ C : ℝ, 0 < C ∧ (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
      1 ≤ X₁ → 1 ≤ X₂ → 10 ≤ T →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag X₁ X₂ c -
          (T / Real.pi) * ratShift X₁ X₂ c)| ≤
        C * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c) := by
  obtain ⟨CLG, hCLG_pos, hLG⟩ := HardGapBarrier1.LandauGonek.landau_gonek_explicit_formula
  refine ⟨50000 * CLG, by positivity, fun hRH X₁ X₂ T c hX₁ hX₂ hT => ?_⟩
  set R := ratSet X₁ X₂
  set L_X := Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ))
  set L_XT := Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)
  set C₂ := ratDiag X₁ X₂ c
  have hX₁pos : (0 : ℝ) < (X₁ : ℝ) := by exact_mod_cast (by omega : 0 < X₁)
  have hX₂pos : (0 : ℝ) < (X₂ : ℝ) := by exact_mod_cast (by omega : 0 < X₂)
  have hX₁X₂ : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast Nat.mul_pos hX₁ hX₂
  have hLX_ge : (1 / 2 : ℝ) ≤ L_X := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log 2 ≤ L_X := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hLX_pos : 0 < L_X := by linarith
  have hLXT_ge1 : (1 : ℝ) ≤ L_XT := by
    have h1 : Real.exp 1 ≤ 2 * (X₁ : ℝ) * (X₂ : ℝ) * T := by nlinarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L_XT := Real.log_le_log (Real.exp_pos 1) h1
  have hLXT_pos : 0 < L_XT := by linarith
  have hLX_le_LXT : L_X ≤ L_XT := Real.log_le_log (by linarith) (by nlinarith)
  have hlog2T_le : Real.log (2 * T) ≤ L_XT := Real.log_le_log (by linarith) (by nlinarith)
  have hC₂_nn : 0 ≤ C₂ := ratDiag_nonneg X₁ X₂ c
  have hdiff_eq :
      (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        ((Zeta23.Ncount T (2 * T) : ℝ) * C₂ - (T / Real.pi) * ratShift X₁ X₂ c) =
      2 * (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
          (HardGapBarrier1.LandauGonek.zeroSum T (2 * T)
              (HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁)) +
            ((T / (2 * Real.pi) : ℝ) : ℂ) *
              (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) : ℂ))).re := by
    rw [ratPoly_sq_expand_of_RH hRH X₁ X₂ T c]
    have hshift : (T / Real.pi) * ratShift X₁ X₂ c =
        2 * (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
            (((T / (2 * Real.pi) : ℝ) : ℂ) *
              (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) : ℂ))).re := by
      rw [← ratShift_eq_ordered_vonMangoldtReal X₁ X₂ c]
      have hpull : (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
            (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
              (((T / (2 * Real.pi) : ℝ) : ℂ) *
                (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) : ℂ))) =
          ((T / (2 * Real.pi) : ℝ) : ℂ) *
            ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
              (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
                (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r₂ _ => by ring
      rw [hpull, Complex.re_ofReal_mul]; ring
    rw [hshift]
    have hadd : (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
            (HardGapBarrier1.LandauGonek.zeroSum T (2 * T)
                (HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁)) +
              ((T / (2 * Real.pi) : ℝ) : ℂ) *
                (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) : ℂ))) =
        (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
            HardGapBarrier1.LandauGonek.zeroSum T (2 * T)
              (HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁))) +
        (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
            (((T / (2 * Real.pi) : ℝ) : ℂ) *
              (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) : ℂ))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hadd, Complex.add_re]; ring
  rw [hdiff_eq, abs_mul, abs_of_pos two_pos]
  have hll_le : ∀ y : ℝ, 1 < y → y ≤ (X₁ : ℝ) * (X₂ : ℝ) →
      Real.log (Real.log (3 * y)) ≤ 4 * Real.sqrt L_X := fun y hy1 hyX => by
    have h3y : 3 * y ≤ (2 * (X₁ : ℝ) * (X₂ : ℝ)) ^ (2 : ℕ) := by nlinarith
    have hlog3y : Real.log (3 * y) ≤ 2 * L_X := by
      calc Real.log (3 * y) ≤ Real.log ((2 * (X₁ : ℝ) * (X₂ : ℝ)) ^ (2 : ℕ)) :=
            Real.log_le_log (by linarith) h3y
        _ = 2 * L_X := by rw [Real.log_pow]; push_cast; ring
    have hsq2 : Real.sqrt (2 * L_X) ≤ 2 * Real.sqrt L_X := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    calc Real.log (Real.log (3 * y))
        ≤ Real.log (2 * L_X) := Real.log_le_log (Real.log_pos (by linarith)) hlog3y
      _ = 2 * Real.log (Real.sqrt (2 * L_X)) := by rw [Real.log_sqrt (by positivity)]; ring
      _ ≤ 2 * (Real.sqrt (2 * L_X) - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))) (by norm_num)
      _ ≤ 4 * Real.sqrt L_X := by linarith
  have hnorm_sum :
      |(∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
          (HardGapBarrier1.LandauGonek.zeroSum T (2 * T)
              (HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁)) +
            ((T / (2 * Real.pi) : ℝ) : ℂ) *
              (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) : ℂ))).re| ≤
      CLG * (L_XT * (4 * Real.sqrt L_X) *
          (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
            ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁)) +
        (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
            HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁)) +
        L_XT * (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          ‖c r₁‖ * ‖c r₂‖ / (Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁)))) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    have hinner : ∀ r₁ ∈ R,
        ‖∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
            (HardGapBarrier1.LandauGonek.zeroSum T (2 * T)
                (HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁)) +
              ((T / (2 * Real.pi) : ℝ) : ℂ) *
                (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) : ℂ))‖ ≤
        ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2), CLG * (
          L_XT * (4 * Real.sqrt L_X) * (‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁)) +
          ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
            HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁) +
          L_XT * (‖c r₁‖ * ‖c r₂‖ /
            (Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁)))) := by
      intro r₁ hr₁
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
      obtain ⟨hr₂R, hlt⟩ := Finset.mem_filter.mp hr₂
      set y : ℝ := ratVal r₂ / ratVal r₁
      have hy1 : 1 < y := (one_lt_div (ratVal_pos hr₁)).mpr
        ((ratVal_lt_iff (ratSet_pos_snd hr₁) (ratSet_pos_snd hr₂R)).mpr hlt)
      have hypos : 0 < y := by linarith
      have hyX : y ≤ (X₁ : ℝ) * (X₂ : ℝ) := by
        rw [show y = ((r₂.1 * r₁.2 : ℕ) : ℝ) / ((r₁.1 * r₂.2 : ℕ) : ℝ) from ratVal_div_eq hr₁ hr₂R]
        have hA : ((r₂.1 * r₁.2 : ℕ) : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by
          exact_mod_cast Nat.mul_le_mul (ratSet_le_fst hr₂R) (ratSet_le_snd hr₁)
        have hB : (1 : ℝ) ≤ ((r₁.1 * r₂.2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (ratSet_pos_fst hr₁) (ratSet_pos_snd hr₂R)
        exact (div_le_self (by positivity) hB).trans hA
      have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
      have hlg := hLG y T hy1 hT
      have hcoef : ‖c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt y : ℝ) : ℂ)‖ =
          ‖c r₁‖ * ‖c r₂‖ / Real.sqrt y := by
        rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hsq_pos]
      rw [norm_mul, hcoef]
      have h1 : y * Real.log (2 * y * T) * Real.log (Real.log (3 * y)) ≤
          y * L_XT * (4 * Real.sqrt L_X) := by
        have hl1 : Real.log (2 * y * T) ≤ L_XT := Real.log_le_log (by positivity) (by nlinarith)
        have hl2 := hll_le y hy1 hyX
        have hl2_nn : 0 ≤ Real.log (Real.log (3 * y)) := Real.log_nonneg (by
          have : Real.exp 1 ≤ 3 * y := by linarith [Real.exp_one_lt_d9]
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (3 * y) := Real.log_le_log (Real.exp_pos 1) this)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hl1 hypos.le) hl2 hl2_nn (by positivity)
      have h2 : Real.log y * min T (y / HardGapBarrier1.LandauGonek.distNearestPrimePow y) ≤
          Real.log y * (y / HardGapBarrier1.LandauGonek.distNearestPrimePow y) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.log_pos hy1).le
      have h3 : Real.log (2 * T) * min T (1 / Real.log y) ≤ L_XT * (1 / Real.log y) :=
        mul_le_mul hlog2T_le (min_le_right _ _)
          (le_min (by linarith) (div_nonneg zero_le_one (Real.log_pos hy1).le)) hLXT_pos.le
      have hcomb : ‖HardGapBarrier1.LandauGonek.zeroSum T (2 * T)
            (HardGapBarrier1.LandauGonek.xPow y) +
          ((T / (2 * Real.pi) : ℝ) : ℂ) *
            ((HardGapBarrier1.LandauGonek.vonMangoldtReal y : ℝ) : ℂ)‖ ≤
          CLG * (y * L_XT * (4 * Real.sqrt L_X) +
            Real.log y * (y / HardGapBarrier1.LandauGonek.distNearestPrimePow y) +
            L_XT * (1 / Real.log y)) :=
        hlg.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hCLG_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hcomb
        (div_nonneg (mul_nonneg (norm_nonneg (c r₁)) (norm_nonneg (c r₂))) hsq_pos.le)
      have halg : ‖c r₁‖ * ‖c r₂‖ / Real.sqrt y *
          (CLG * (y * L_XT * (4 * Real.sqrt L_X) +
            Real.log y * (y / HardGapBarrier1.LandauGonek.distNearestPrimePow y) +
            L_XT * (1 / Real.log y))) =
          CLG * (L_XT * (4 * Real.sqrt L_X) * (‖c r₁‖ * ‖c r₂‖ * Real.sqrt y) +
            ‖c r₁‖ * ‖c r₂‖ * Real.sqrt y * Real.log y /
              HardGapBarrier1.LandauGonek.distNearestPrimePow y +
            L_XT * (‖c r₁‖ * ‖c r₂‖ / (Real.sqrt y * Real.log y))) := by
        field_simp [hsq_pos.ne']
        rw [Real.sq_sqrt hypos.le]
      linarith
    refine (Finset.sum_le_sum hinner).trans_eq ?_
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hX₂_le : (X₂ : ℝ) ≤ (X₂ : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : (1 : ℝ) ≤ (X₂ : ℝ) := by exact_mod_cast hX₂
    calc (X₂ : ℝ) = (X₂ : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (X₂ : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hL_rpow_mono : L_X ^ ((5 : ℝ) / 2) ≤ L_XT ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow hLX_pos.le hLX_le_LXT (by norm_num)
  have hLXT_52 : L_XT * L_X * Real.sqrt L_X ≤ L_XT ^ ((5 : ℝ) / 2) := by
    have hsq : Real.sqrt L_X ≤ Real.sqrt L_XT := Real.sqrt_le_sqrt hLX_le_LXT
    have hmul : L_XT * L_X * Real.sqrt L_X ≤ L_XT * L_XT * Real.sqrt L_XT :=
      mul_le_mul (mul_le_mul_of_nonneg_left hLX_le_LXT hLXT_pos.le) hsq
        (Real.sqrt_nonneg _) (by positivity)
    have heq : L_XT * L_XT * Real.sqrt L_XT = L_XT ^ ((5 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rw [show L_XT * L_XT = L_XT ^ (2 : ℕ) by ring, ← Real.rpow_natCast L_XT 2]
      rw [← Real.rpow_add hLXT_pos]; norm_num
    linarith
  have hLXT_2_le : L_XT * L_X ≤ L_XT ^ ((5 : ℝ) / 2) := by
    have h1 : L_XT * L_X ≤ L_XT ^ (2 : ℕ) := by nlinarith
    have h2 : L_XT ^ (2 : ℕ) ≤ L_XT ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast L_XT 2]
      exact Real.rpow_le_rpow_of_exponent_le hLXT_ge1 (by norm_num)
    linarith
  set M := (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L_XT ^ ((5 : ℝ) / 2) * C₂
  have hM_nn : 0 ≤ M := by positivity
  have hterm2 : L_XT * (4 * Real.sqrt L_X) *
      (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁)) ≤ 12 * M := by
    have h2 := mul_le_mul_of_nonneg_left (rat_sigma2_bound hX₁ hX₂ c) (by positivity : 0 ≤ L_XT * (4 * Real.sqrt L_X))
    have hstep : (X₂ : ℝ) * (L_XT * L_X * Real.sqrt L_X) ≤ (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L_XT ^ ((5 : ℝ) / 2) :=
      mul_le_mul hX₂_le hLXT_52 (by positivity) (by positivity)
    have hstep2 := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 12 * (X₁ : ℝ) * C₂)
    linarith
  have hterm3 : (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖c r₁‖ * ‖c r₂‖ * Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁) /
          HardGapBarrier1.LandauGonek.distNearestPrimePow (ratVal r₂ / ratVal r₁)) ≤ 23200 * M := by
    have h3 := rat_sigma3_bound hX₁ hX₂ c
    have hstep := mul_le_mul_of_nonneg_left hL_rpow_mono
      (by positivity : 0 ≤ 23200 * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * C₂)
    linarith
  have hterm4 : L_XT * (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        ‖c r₁‖ * ‖c r₂‖ / (Real.sqrt (ratVal r₂ / ratVal r₁) * Real.log (ratVal r₂ / ratVal r₁))) ≤ 9 * M := by
    have h4 := mul_le_mul_of_nonneg_left (rat_sigma4_bound hX₁ hX₂ c) hLXT_pos.le
    have hstep : (X₂ : ℝ) * (L_XT * L_X) ≤ (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L_XT ^ ((5 : ℝ) / 2) :=
      mul_le_mul hX₂_le hLXT_2_le (by positivity) (by positivity)
    have hstep2 := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 9 * (X₁ : ℝ) * C₂)
    linarith
  have htot := hnorm_sum.trans (mul_le_mul_of_nonneg_left (show _ ≤ 23221 * M by linarith) hCLG_pos.le)
  have hclgM : 0 ≤ CLG * M := by positivity
  calc 2 * _ ≤ 2 * (CLG * (23221 * M)) := mul_le_mul_of_nonneg_left htot (by norm_num)
    _ = 46442 * (CLG * M) := by ring
    _ ≤ 50000 * (CLG * M) := by linarith
    _ = 50000 * CLG * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) * L_XT ^ ((5 : ℝ) / 2) * C₂ := by
        simp only [M]; ring

/-! ## 2. Riemann–von Mangoldt Asymptotic & Normalized `E₀[|H|²]` Corollaries -/

/-- **Theorem 3(2) (`companion` Prop. 1.2 — Riemann–von Mangoldt Form under `RiemannHypothesis`):**
Replaces `Ncount T (2 * T)` by `(T / (2π)) * Zeta23.ell1 T` using
`Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts`. -/
theorem rational_lg_mvt_rvm :
    ∃ C T_min : ℝ, 0 < C ∧ 10 ≤ T_min ∧ (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
      1 ≤ X₁ → 1 ≤ X₂ → T_min ≤ T →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        (T / (2 * Real.pi) * Zeta23.ell1 T * ratDiag X₁ X₂ c -
          (T / Real.pi) * ratShift X₁ X₂ c)| ≤
        C * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c) := by
  obtain ⟨C1, hC1, hLG⟩ := rational_lg_mvt_Ncount
  obtain ⟨C2, T2, hRvM⟩ := (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts).main
  refine ⟨C1 + |C2| + 1, max 10 T2, by positivity, le_max_left _ _, fun hRH X₁ X₂ T c hX₁ hX₂ hT => ?_⟩
  have hT10 : 10 ≤ T := (le_max_left _ _).trans hT
  have hT2 : T2 ≤ T := (le_max_right _ _).trans hT
  have h1 := hLG hRH X₁ X₂ T c hX₁ hX₂ hT10
  have h2 := hRvM T hT2
  rw [Zeta23.zetaZeroConfig_N] at h2
  have hC₂_nn : 0 ≤ ratDiag X₁ X₂ c := ratDiag_nonneg X₁ X₂ c
  have hX₁1 : (1 : ℝ) ≤ (X₁ : ℝ) := by exact_mod_cast hX₁
  have hX₂1 : (1 : ℝ) ≤ (X₂ : ℝ) := by exact_mod_cast hX₂
  have hX₁X₂ : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by nlinarith
  have hX₂_32 : (1 : ℝ) ≤ (X₂ : ℝ) ^ ((3 : ℝ) / 2) := Real.one_le_rpow hX₂1 (by norm_num)
  have hLXT_ge1 : (1 : ℝ) ≤ Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T) := by
    have h1 : Real.exp 1 ≤ 2 * (X₁ : ℝ) * (X₂ : ℝ) * T := by
      have h2X : (2 : ℝ) ≤ 2 * (X₁ : ℝ) * (X₂ : ℝ) := by nlinarith
      nlinarith [Real.exp_one_lt_d9, h2X, hT10]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T) := Real.log_le_log (Real.exp_pos 1) h1
  have hlog_le : Real.log T ≤ (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
      (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) := by
    have hlt : Real.log T ≤ Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T) :=
      Real.log_le_log (by linarith) (by
        have h2X : (2 : ℝ) ≤ 2 * (X₁ : ℝ) * (X₂ : ℝ) := by nlinarith
        nlinarith [h2X, hT10])
    have hrpow : Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T) ≤
        (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) := by
      calc _ = (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hLXT_ge1 (by norm_num)
    have hprod1 : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) := by nlinarith
    nlinarith
  have hdiff_split :
      (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        (T / (2 * Real.pi) * Zeta23.ell1 T * ratDiag X₁ X₂ c -
          (T / Real.pi) * ratShift X₁ X₂ c) =
      ((∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag X₁ X₂ c -
          (T / Real.pi) * ratShift X₁ X₂ c)) +
      ((Zeta23.Ncount T (2 * T) : ℝ) - T / (2 * Real.pi) * Zeta23.ell1 T) *
        ratDiag X₁ X₂ c := by ring
  rw [hdiff_split]
  have htri := abs_add_le
    ((∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
      ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag X₁ X₂ c -
        (T / Real.pi) * ratShift X₁ X₂ c))
    (((Zeta23.Ncount T (2 * T) : ℝ) - T / (2 * Real.pi) * Zeta23.ell1 T) *
      ratDiag X₁ X₂ c)
  rw [abs_mul, abs_of_nonneg hC₂_nn] at htri
  have h2' : |(Zeta23.Ncount T (2 * T) : ℝ) - T / (2 * Real.pi) * Zeta23.ell1 T| ≤
      (|C2| + 1) * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
        (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) := by
    have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hC2_le : C2 * Real.log T ≤ |C2| * Real.log T :=
      mul_le_mul_of_nonneg_right (le_abs_self C2) hlogT0
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ |C2| + 1)
    nlinarith
  have h2S := mul_le_mul_of_nonneg_right h2' hC₂_nn
  linarith

/-- Normalized discrete zero average `E₀[|H|²]` on `T < γ ≤ 2T`. -/
def ratZeroAvg (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ) : ℝ :=
  (∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
    (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) / (Zeta23.Ncount T (2 * T) : ℝ)

/-- **Normalized `E₀[|H|²]` Corollary (`companion` Prop. 1.2 / Wave 2 `SeamAB`):**
For `T ≥ T_min`, `Ncount T (2 * T) ≥ (T / (8 π)) log T > 0`, and
`|E₀[|H|²] - (C₂ - (T / (π N(T, 2T))) ratShift X₁ X₂ c)| ≤ C * (X₁ X₂^{3/2} L_{XT}^{5/2}) / (T log T) * C₂`. -/
theorem rational_lg_mvt_E0 :
    ∃ C T_min : ℝ, 0 < C ∧ 10 ≤ T_min ∧
      (∀ T : ℝ, T_min ≤ T → (T / (8 * Real.pi)) * Real.log T ≤ (Zeta23.Ncount T (2 * T) : ℝ)) ∧
      (RiemannHypothesis → ∀ (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ),
        1 ≤ X₁ → 1 ≤ X₂ → T_min ≤ T →
        |ratZeroAvg X₁ X₂ T c -
          (ratDiag X₁ X₂ c - (T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X₁ X₂ c)| ≤
          C * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
            (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) *
            ratDiag X₁ X₂ c) := by
  obtain ⟨C1, hC1, hLG⟩ := rational_lg_mvt_Ncount
  obtain ⟨C2, T2, hRvM⟩ := (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts).main
  set T_min : ℝ := max (max 10 T2) (max (Real.exp 8) (8 * Real.pi * (|C2| + 1)))
  have hTmin_ge10 : 10 ≤ T_min := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_lb : ∀ T : ℝ, T_min ≤ T → (T / (8 * Real.pi)) * Real.log T ≤ (Zeta23.Ncount T (2 * T) : ℝ) := by
    intro T hT
    have hT2 : T2 ≤ T := le_trans (le_max_right 10 T2) (le_trans (le_max_left _ _) hT)
    have hTe8 : Real.exp 8 ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT)
    have hTC2 : 8 * Real.pi * (|C2| + 1) ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT)
    have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos 8) hTe8
    have hlogT8 : 8 ≤ Real.log T := by
      calc (8 : ℝ) = Real.log (Real.exp 8) := (Real.log_exp 8).symm
        _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 8) hTe8
    have hell : (1 / 2 : ℝ) * Real.log T ≤ Zeta23.ell1 T := by
      unfold Zeta23.ell1 Zeta23.l
      have h2pi_le : Real.log (2 * Real.pi) ≤ 2 := by
        have hlt : 2 * Real.pi ≤ Real.exp 2 := by
          have he := Real.exp_one_gt_d9
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.pi_lt_d4]
        calc Real.log (2 * Real.pi) ≤ Real.log (Real.exp 2) := Real.log_le_log (by positivity) hlt
          _ = 2 := Real.log_exp 2
      have hdiv : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
        Real.log_div hTpos.ne' (by positivity)
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hrvm := hRvM T hT2
    rw [Zeta23.zetaZeroConfig_N] at hrvm
    have h1 := (abs_le.mp hrvm).1
    have hmain : (T / (4 * Real.pi)) * Real.log T ≤ T / (2 * Real.pi) * Zeta23.ell1 T := by
      have hmul := mul_le_mul_of_nonneg_left hell (by positivity : 0 ≤ T / (2 * Real.pi))
      have heq : T / (2 * Real.pi) * (1 / 2 * Real.log T) = T / (4 * Real.pi) * Real.log T := by ring
      linarith
    have herr : C2 * Real.log T ≤ (T / (8 * Real.pi)) * Real.log T := by
      have hC2_le : C2 ≤ T / (8 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [le_abs_self C2, Real.pi_pos]
      exact mul_le_mul_of_nonneg_right hC2_le (by linarith)
    have hsplit_T : T / (4 * Real.pi) * Real.log T - T / (8 * Real.pi) * Real.log T =
        T / (8 * Real.pi) * Real.log T := by ring
    linarith
  refine ⟨8 * Real.pi * C1, T_min, by positivity, hTmin_ge10, hN_lb, fun hRH X₁ X₂ T c hX₁ hX₂ hT => ?_⟩
  have hT10 : 10 ≤ T := hTmin_ge10.trans hT
  have hNge := hN_lb T hT
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hN_pos : 0 < (Zeta23.Ncount T (2 * T) : ℝ) := lt_of_lt_of_le (by positivity) hNge
  have hbd := hLG hRH X₁ X₂ T c hX₁ hX₂ hT10
  have hlhs : ratZeroAvg X₁ X₂ T c -
        (ratDiag X₁ X₂ c - (T / (Real.pi * (Zeta23.Ncount T (2 * T) : ℝ))) * ratShift X₁ X₂ c) =
      ((∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag X₁ X₂ c - (T / Real.pi) * ratShift X₁ X₂ c)) /
        (Zeta23.Ncount T (2 * T) : ℝ) := by
    unfold ratZeroAvg
    field_simp [hN_pos.ne', Real.pi_ne_zero]
  rw [hlhs, abs_div, abs_of_pos hN_pos]
  have hinv_le : (1 : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ) ≤ (8 * Real.pi) / (T * Real.log T) := by
    rw [div_le_div_iff₀ hN_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left hNge (by positivity : (0 : ℝ) ≤ 8 * Real.pi)
    have hmul : 8 * Real.pi * (T / (8 * Real.pi) * Real.log T) = T * Real.log T := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hC₂_nn : 0 ≤ ratDiag X₁ X₂ c := ratDiag_nonneg X₁ X₂ c
  have hX₁X₂ : (1 : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast Nat.mul_pos hX₁ hX₂
  have hlog_nn : 0 ≤ Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T) := Real.log_nonneg (by nlinarith)
  have hnum_nn : 0 ≤ C1 * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
      (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c := by positivity
  calc |(∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2) -
        ((Zeta23.Ncount T (2 * T) : ℝ) * ratDiag X₁ X₂ c - (T / Real.pi) * ratShift X₁ X₂ c)| /
        (Zeta23.Ncount T (2 * T) : ℝ)
      ≤ (C1 * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c) *
          ((1 : ℝ) / (Zeta23.Ncount T (2 * T) : ℝ)) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hbd hN_pos.le
    _ ≤ (C1 * (X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) * ratDiag X₁ X₂ c) *
          ((8 * Real.pi) / (T * Real.log T)) :=
        mul_le_mul_of_nonneg_left hinv_le hnum_nn
    _ = (8 * Real.pi * C1) * ((X₁ : ℝ) * (X₂ : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (X₁ : ℝ) * (X₂ : ℝ) * T)) ^ ((5 : ℝ) / 2) / (T * Real.log T)) *
          ratDiag X₁ X₂ c := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: Theorem 3(2) (`rational_lg_mvt_Ncount`) instantiated at `X₁ = 3, X₂ = 2, T = 100`. -/
example :
    ∃ C : ℝ, 0 < C ∧ (RiemannHypothesis →
      |(∑ ρ ∈ (Zeta23.zerosIn_finite (100 : ℝ) (2 * 100)).toFinset,
          (Zeta23.zeroMult ρ : ℝ) *
            ‖ratPoly 3 2 (fun r => if r = (1, 1) then 1 else if r = (3, 2) then Complex.I else 0) ρ.im‖ ^ 2) -
        ((Zeta23.Ncount (100 : ℝ) (2 * 100) : ℝ) *
            ratDiag 3 2 (fun r => if r = (1, 1) then 1 else if r = (3, 2) then Complex.I else 0) -
          ((100 : ℝ) / Real.pi) *
            ratShift 3 2 (fun r => if r = (1, 1) then 1 else if r = (3, 2) then Complex.I else 0))| ≤
        C * (3 : ℝ) * (2 : ℝ) ^ ((3 : ℝ) / 2) *
          (Real.log (2 * (3 : ℝ) * (2 : ℝ) * 100)) ^ ((5 : ℝ) / 2) *
          ratDiag 3 2 (fun r => if r = (1, 1) then 1 else if r = (3, 2) then Complex.I else 0)) := by
  obtain ⟨C, hC, h⟩ := rational_lg_mvt_Ncount
  exact ⟨C, hC, fun hRH => h hRH 3 2 100 _ (by norm_num) (by norm_num) (by norm_num)⟩

end MicroWindow.RationalMVT
