/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.MicroMacroAssembly
import ZeroHardGapAH.ParityLipschitz.MirskyConstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Micro-Band UV Sum & Squarefree Swap

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `exp_le_one_add_two_sq`, `sum_sq_microBump_le_one`, `sqf_Ioc_sum_le` (via `MirskyConstant.sqf_single_asymptotic_error`).
2. `macro_band_micro_uv_sum_le`: uniform per-micro-band narrow-band Toeplitz + Montgomery–Vaughan UV bound
   at shrinking micro-scale `δ ~ Y^{-7/10}`, summed over all `K` micro-bands and swapped onto
   `∑_{n ∈ Ioc L_band R_band} μ(n)²` via `sum_sq_microBump_le_one`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open MeasureTheory Real Set Filter
open ZeroHardGapAH.ParityLipschitz

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Elementary Helpers (`exp_le_one_add_two_sq`, `sqf_Ioc_sum_le`) -/

lemma exp_le_one_add_two_sq {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at h1
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rwa [inv_mul_cancel₀ (Real.exp_pos x).ne'] at this
  have h3 : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by nlinarith [sq_nonneg x]
  nlinarith

private lemma exp_le_two_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : Real.exp x ≤ 2 :=
  (exp_le_one_add_two_sq hx0 hx1).trans (by nlinarith)

private lemma exp_sub_one_le_four_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : Real.exp x - 1 ≤ 4 * x := by
  have := exp_le_one_add_two_sq hx0 hx1; nlinarith

private lemma sqf_Icc_abs_sub_le (N : ℕ) :
    |(∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) ^ 2) - (N : ℝ) * (6 / Real.pi ^ 2)| ≤
      5 * Real.sqrt (N : ℝ) + 1 := by
  have hcast : ∀ n : ℕ, sqfInd n = (ArithmeticFunction.moebius n : ℝ) ^ 2 := fun n => by
    unfold sqfInd muSq mu; push_cast; rfl
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    set Z : ℕ := Nat.floor (Real.sqrt (N : ℝ))
    have hZ1 : 1 ≤ Z := Nat.le_floor (by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h1)
    have hZ_le : (Z : ℝ) ≤ Real.sqrt (N : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have hZ_ge : Real.sqrt (N : ℝ) / 2 ≤ (Z : ℝ) := by
      have hlt : Real.sqrt (N : ℝ) < (Z : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1Z : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ1
      linarith
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ1
    have h2N : 2 * (N : ℝ) / (Z : ℝ) ≤ 4 * Real.sqrt (N : ℝ) := by
      rw [div_le_iff₀ hZ_pos]
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
      nlinarith
    have herr := sqf_single_asymptotic_error N hZ1
    simp_rw [hcast] at herr
    linarith

lemma sqf_Ioc_sum_le {L R : ℕ} (hLR : L ≤ R) :
    ∑ n ∈ Finset.Ioc L R, (ArithmeticFunction.moebius n : ℝ) ^ 2 ≤
      ((R - L : ℕ) : ℝ) * (6 / Real.pi ^ 2) + 10 * Real.sqrt (R : ℝ) + 2 := by
  have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Ioc L R) :=
    Finset.disjoint_left.mpr fun n h1 h2 => by simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hunion : Finset.Icc 1 L ∪ Finset.Ioc L R = Finset.Icc 1 R := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsplit : ∑ n ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius n : ℝ) ^ 2 =
      (∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.moebius n : ℝ) ^ 2) +
      ∑ n ∈ Finset.Ioc L R, (ArithmeticFunction.moebius n : ℝ) ^ 2 := by
    rw [← hunion, Finset.sum_union hdisj]
  have hR := (abs_le.mp (sqf_Icc_abs_sub_le R)).2
  have hL := (abs_le.mp (sqf_Icc_abs_sub_le L)).1
  have hsq : Real.sqrt (L : ℝ) ≤ Real.sqrt (R : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hLR)
  have hsub : ((R - L : ℕ) : ℝ) = (R : ℝ) - (L : ℝ) := Nat.cast_sub hLR
  rw [hsub]; linarith

/-! ## 2. Summed Micro-Band UV Bound at Scale `δ ~ Y^{-7/10}` (`macro_band_micro_uv_sum_le`) -/

set_option maxHeartbeats 800000 in
/-- **Summed Micro-Band UV Toeplitz + MV Bound (`macro_band_micro_uv_sum_le`):**
Packages the uniform per-band UV bound from `micro_band_uv_ibp_le` together with the finite
double-sum swap onto `Ioc ⌊e^{a-δ}⌋ ⌊e^{a+η+δ}⌋` via `sum_sq_microBump_le_one`. -/
theorem macro_band_micro_uv_sum_le :
    ∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ {a η ε₁ α δ : ℝ} {H K M : ℕ},
        1 ≤ H → 0 < η → η ≤ ε₁ / 4 → η ≤ 1 / 64 → 0 < ε₁ → ε₁ ≤ 1 / 16 →
        0 < α → α ≤ 1 / 4 → 4 ≤ K → 1 ≤ M → 1 ≤ a →
        let Y := Real.exp a
        let Δ := Real.log (1 + (H : ℝ) / Y)
        let κ := Real.exp (-2 * ε₁)
        let T_U := 2 * Real.pi * Real.exp (-(3 / 2) * ε₁) * Y
        let y0 := a - δ
        1024 ≤ Y → 4 * (H : ℝ) ≤ Y → 1 / (Real.exp (ε₁ / 2) - Real.exp (ε₁ / 4)) ≤ Y → (16 : ℝ) ^ 4 ≤ Y →
        δ = η / ((K - 1 : ℕ) : ℝ) → (1 / 2) * Y ^ (-(7 / 10 : ℝ)) ≤ δ → δ ≤ Y ^ (-(7 / 10 : ℝ)) → δ ≤ η →
        (∑ j ∈ Finset.range K, (1 / (2 * Real.pi)) *
            ∫ t in {t : ℝ | T_U ≤ |t|},
              ‖∫ y in (y0 + (j : ℝ) * δ)..(y0 + ((j + 2 : ℕ) : ℝ) * δ),
                (microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ) *
                  Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2) ≤
          ((1 + α) ^ 2 / (3 * κ ^ 2 * (Real.exp (-η) * Y)) +
            (1 + α) * (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / (Real.exp (-η) * Y) +
            (1 + α) * (1 + 1 / α) * (2 * (M : ℝ) * 2 * 10 * 5 ^ 4) * Y ^ (-(3 / 2 : ℝ))) *
            (∑ n ∈ Finset.Ioc (Nat.floor (Real.exp (a - δ))) (Nat.floor (Real.exp (a + η + δ))),
              (ArithmeticFunction.moebius n : ℝ) ^ 2) +
          (K : ℝ) * (((1 + 1 / α) / Real.pi) *
            (4 / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) +
              4 * C_mv * (4 * Real.pi) / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) ^ 2) *
            (2 * (32 * (1 + (H : ℝ))) * (8 * (H : ℝ)) ^ 2) * Y ^ (-(6 / 5 : ℝ))) := by
  obtain ⟨C_mv, hCmv, huv⟩ := micro_band_uv_ibp_le
  refine ⟨C_mv, hCmv, ?_⟩
  intro a η ε₁ α δ H K M hH hη hη_ε₁ hη_64 hε₁ hε₁_16 hα hα_4 hK4 hM1 ha1
    Y Δ κ T_U y0 hY1024 hYH hYpad hY16 hδ_eq hδ_ge hδ_le hδ_η
  have hY_pos : 0 < Y := by linarith
  have hY_ge1 : 1 ≤ Y := by linarith
  have hκ_pos : 0 < κ := Real.exp_pos _
  have hκ_le1 : κ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - 1 by omega)
  have hδ_pos : 0 < δ := by rw [hδ_eq]; exact div_pos hη hKm1_pos
  have hδ_64 : δ ≤ 1 / 64 := hδ_η.trans hη_64
  have hΔ_pos : 0 < Δ := Real.log_pos (by dsimp [Δ, Y]; linarith [show (0 : ℝ) < (H : ℝ) / Y by positivity])
  have hΔ_le : Δ ≤ (H : ℝ) / Y := by
    dsimp [Δ, Y]; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (H : ℝ) / Y by positivity)]
  have hΔ_14 : Δ ≤ 1 / 4 := hΔ_le.trans (by rw [div_le_iff₀ hY_pos]; linarith)
  have hb_eq : a + η = a + ((K - 1 : ℕ) : ℝ) * δ := by
    rw [hδ_eq, mul_div_cancel₀ _ hKm1_pos.ne']
  set c_pad : ℝ := Real.exp (ε₁ / 2) - Real.exp (ε₁ / 4)
  have hcp_pos : 0 < c_pad := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  set coeff_main : ℝ := (1 + α) ^ 2 / (3 * κ ^ 2 * (Real.exp (-η) * Y)) +
    (1 + α) * (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / (Real.exp (-η) * Y)
  set coeff_ph : ℝ := (1 + α) * (1 + 1 / α) * (2 * (M : ℝ) * 2 * 10 * 5 ^ 4) * Y ^ (-(3 / 2 : ℝ))
  set uv_err_j : ℝ := ((1 + 1 / α) / Real.pi) *
    (4 / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) +
      4 * C_mv * (4 * Real.pi) / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) ^ 2) *
    (2 * (32 * (1 + (H : ℝ))) * (8 * (H : ℝ)) ^ 2) * Y ^ (-(6 / 5 : ℝ))
  have huv_each : ∀ j ∈ Finset.range K,
      let a_j := y0 + (j : ℝ) * δ
      let b_j := y0 + ((j + 2 : ℕ) : ℝ) * δ
      let Y_j := Nat.floor (Real.exp a_j) + 1
      let N_j := Nat.floor (Real.exp b_j) + 1 - Y_j
      (1 / (2 * Real.pi)) * (∫ t in {t : ℝ | T_U ≤ |t|},
          ‖∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ) *
            Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2) ≤
        (coeff_main + coeff_ph) *
          (∑ n ∈ Finset.Ico Y_j (Y_j + N_j),
            (ArithmeticFunction.moebius n : ℝ) ^ 2 * (microBump y0 δ j (Real.log (n : ℝ))) ^ 2) +
        uv_err_j := fun j hj => by
    intro a_j b_j Y_j N_j
    set N_hi : ℕ := Nat.floor (Real.exp (b_j + Δ))
    have hj_lt : j < K := Finset.mem_range.mp hj
    have haj_ge : a - δ ≤ a_j := by dsimp [a_j, y0]; linarith [show (0 : ℝ) ≤ (j : ℝ) * δ by positivity]
    have haj_le : a_j ≤ a + η := by
      have hjK : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show j ≤ K - 1 by omega)
      dsimp [a_j, y0]; rw [hb_eq]; nlinarith
    have hbj_le : b_j ≤ a + η + δ := by
      have hjK : ((j + 2 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show j + 2 ≤ K + 1 by omega)
      dsimp [b_j, y0]; rw [hb_eq, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      push_cast at hjK ⊢; nlinarith
    have haj0 : 0 ≤ a_j := by linarith
    have hexp_aj_lo : Real.exp (-η) * Y ≤ Real.exp a_j := by
      rw [show Real.exp (-η) * Y = Real.exp (a - η) by dsimp [Y]; rw [sub_eq_add_neg, Real.exp_add]; ring]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp_aj_hi : Real.exp a_j ≤ Real.exp η * Y := by
      rw [show Real.exp η * Y = Real.exp (a + η) by dsimp [Y]; rw [Real.exp_add]; ring]
      exact Real.exp_le_exp.mpr haj_le
    have hYj_lo : Real.exp (-η) * Y ≤ (Y_j : ℝ) := by
      have h1 : Real.exp a_j ≤ (Y_j : ℝ) := by dsimp [Y_j]; push_cast; linarith [Nat.lt_floor_add_one (Real.exp a_j)]
      exact hexp_aj_lo.trans h1
    have hYj_hi_strict : (Y_j : ℝ) ≤ Real.exp η * Y + 1 := by
      have := Nat.floor_le (Real.exp_pos a_j).le
      dsimp [Y_j]; push_cast; linarith
    have hYj_le_2Y : (Y_j : ℝ) ≤ 2 * Y := by
      have h1 : Real.exp η ≤ 3 / 2 := (exp_le_one_add_two_sq hη.le (by linarith)).trans (by nlinarith)
      nlinarith
    have hYj_pos : (0 : ℝ) < (Y_j : ℝ) := by positivity
    have h2πκYj : 2 * Real.pi * κ * (Y_j : ℝ) ≤ T_U := by
      have h2 : 1 ≤ Y * c_pad := (div_le_iff₀ hcp_pos).mp (by dsimp [c_pad]; exact hYpad)
      have h3 : Real.exp η ≤ Real.exp (ε₁ / 4) := Real.exp_le_exp.mpr hη_ε₁
      have h4 : (Y_j : ℝ) ≤ Real.exp (ε₁ / 2) * Y := by
        have : Real.exp η * Y + 1 ≤ Real.exp (ε₁ / 4) * Y + Y * c_pad := by nlinarith
        dsimp [c_pad] at this; linarith
      have h5 : κ * (Y_j : ℝ) ≤ Real.exp (-(3 / 2) * ε₁) * Y := by
        calc κ * (Y_j : ℝ) ≤ κ * (Real.exp (ε₁ / 2) * Y) := mul_le_mul_of_nonneg_left h4 hκ_pos.le
          _ = (Real.exp (-2 * ε₁) * Real.exp (ε₁ / 2)) * Y := by dsimp [κ]; ring
          _ = Real.exp (-(3 / 2) * ε₁) * Y := by rw [← Real.exp_add]; congr 2; ring
      dsimp [T_U]; nlinarith [Real.pi_pos]
    have hδY_ge : 4 ≤ δ * Real.exp a_j := by
      have hY30 : 16 ≤ Y ^ (3 / 10 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hY16 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [show (16 : ℝ) ^ 4 = (16 : ℝ) ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul (by positivity)] at h
        norm_num at h
        exact h.trans (Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num))
      have he_m : (1 / 2 : ℝ) ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
      have hmul : (1 / 4) * Y ^ (3 / 10 : ℝ) ≤ δ * Real.exp a_j := by
        have hpow : Y ^ (-(7 / 10 : ℝ)) * Y = Y ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_add_one hY_pos.ne']; norm_num
        calc (1 / 4) * Y ^ (3 / 10 : ℝ) = ((1 / 2) * Y ^ (-(7 / 10 : ℝ))) * ((1 / 2) * Y) := by rw [← hpow]; ring
          _ ≤ δ * (Real.exp (-η) * Y) := mul_le_mul hδ_ge (by nlinarith) (by positivity) hδ_pos.le
          _ ≤ δ * Real.exp a_j := mul_le_mul_of_nonneg_left hexp_aj_lo hδ_pos.le
      linarith
    have hbj_eq : b_j = a_j + 2 * δ := by dsimp [a_j, b_j]; push_cast; ring
    have hNj_ge1 : 1 ≤ N_j := by
      have hexp_ge : Real.exp a_j + 2 * δ * Real.exp a_j ≤ Real.exp b_j := by
        calc Real.exp a_j + 2 * δ * Real.exp a_j = Real.exp a_j * (2 * δ + 1) := by ring
          _ ≤ Real.exp a_j * Real.exp (2 * δ) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * δ)) (Real.exp_pos a_j).le
          _ = Real.exp b_j := by rw [← Real.exp_add, ← hbj_eq]
      have hfl1 := Nat.floor_le (Real.exp_pos a_j).le
      have hfl2 := Nat.lt_floor_add_one (Real.exp b_j)
      have hlt : (Nat.floor (Real.exp a_j) : ℝ) + 1 < (Nat.floor (Real.exp b_j) : ℝ) := by linarith
      have : Nat.floor (Real.exp a_j) + 1 ≤ Nat.floor (Real.exp b_j) := by exact_mod_cast hlt.le
      dsimp [N_j, Y_j]; omega
    have hNj_le : (N_j : ℝ) ≤ 5 * δ * (Y_j : ℝ) := by
      have hexp_le : Real.exp b_j - Real.exp a_j ≤ 4 * δ * Real.exp a_j := by
        rw [hbj_eq, Real.exp_add]
        have h1 := exp_le_one_add_two_sq (by positivity : 0 ≤ 2 * δ) (by linarith)
        nlinarith [Real.exp_pos a_j]
      have hfl_le : Nat.floor (Real.exp a_j) ≤ Nat.floor (Real.exp b_j) :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
      have hcast_N : (N_j : ℝ) = (Nat.floor (Real.exp b_j) : ℝ) - (Nat.floor (Real.exp a_j) : ℝ) := by
        dsimp [N_j, Y_j]; rw [show Nat.floor (Real.exp b_j) + 1 - (Nat.floor (Real.exp a_j) + 1) =
          Nat.floor (Real.exp b_j) - Nat.floor (Real.exp a_j) by omega, Nat.cast_sub hfl_le]
      have h1 : (N_j : ℝ) ≤ Real.exp b_j - Real.exp a_j + 1 := by
        rw [hcast_N]; linarith [Nat.floor_le (Real.exp_pos b_j).le, Nat.lt_floor_add_one (Real.exp a_j)]
      have h2 : Real.exp a_j ≤ (Y_j : ℝ) := by dsimp [Y_j]; push_cast; linarith [Nat.lt_floor_add_one (Real.exp a_j)]
      nlinarith
    have hNj_le_10 : (N_j : ℝ) ≤ 10 * Y ^ (3 / 10 : ℝ) := by
      have hpow : Y ^ (-(7 / 10 : ℝ)) * Y = Y ^ (3 / 10 : ℝ) := by
        rw [← Real.rpow_add_one hY_pos.ne']; norm_num
      calc (N_j : ℝ) ≤ 5 * δ * (Y_j : ℝ) := hNj_le
        _ ≤ 5 * Y ^ (-(7 / 10 : ℝ)) * (2 * Y) := mul_le_mul (mul_le_mul_of_nonneg_left hδ_le (by norm_num)) hYj_le_2Y hYj_pos.le (by positivity)
        _ = 10 * Y ^ (3 / 10 : ℝ) := by rw [← hpow]; ring
    have hNj_div : (N_j : ℝ) / (Y_j : ℝ) ≤ 5 * Y ^ (-(7 / 10 : ℝ)) := by
      rw [div_le_iff₀ hYj_pos]; exact hNj_le.trans (by nlinarith)
    have hYjNj_le : ((Y_j + N_j : ℕ) : ℝ) ≤ 2 * (Y_j : ℝ) := by
      have h5 : 5 * δ ≤ 1 := by linarith
      calc ((Y_j + N_j : ℕ) : ℝ) = (Y_j : ℝ) + (N_j : ℝ) := by push_cast; rfl
        _ ≤ (Y_j : ℝ) + 5 * δ * (Y_j : ℝ) := by linarith
        _ ≤ (Y_j : ℝ) + 1 * (Y_j : ℝ) := by gcongr
        _ = 2 * (Y_j : ℝ) := by ring
    have hmain := huv (y0 := y0) (δ := δ) (Δ := Δ) (κ := κ) (T_U := T_U) (α := α) (j := j) (M := M)
      hδ_pos hΔ_pos hκ_pos hκ_le1 hα hM1 haj0 hNj_ge1 h2πκYj
    have hc1 : (1 + α) * ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ))) ≤ (1 + α) ^ 2 / (3 * κ ^ 2 * (Real.exp (-η) * Y)) := by
      rw [show (1 + α) * ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ))) = (1 + α) ^ 2 / (3 * κ ^ 2 * (Y_j : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    have hc2 : (1 + α) * ((1 + 1 / α) * (2 * (M : ℝ) * (Y_j : ℝ) * (N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4)) ≤ coeff_ph := by
      have hdiv4 : ((N_j : ℝ) / (Y_j : ℝ)) ^ 4 ≤ 5 ^ 4 * Y ^ (-(14 / 5 : ℝ)) := by
        have h := pow_le_pow_left₀ (by positivity) hNj_div 4
        rwa [mul_pow, ← Real.rpow_natCast (Y ^ _), ← Real.rpow_mul hY_pos.le,
            show -(7 / 10 : ℝ) * (4 : ℕ) = -(14 / 5 : ℝ) by norm_num] at h
      have hpow : Y * Y ^ (3 / 10 : ℝ) * Y ^ (-(14 / 5 : ℝ)) = Y ^ (-(3 / 2 : ℝ)) := by
        rw [mul_comm Y (Y ^ (3 / 10 : ℝ)), ← Real.rpow_add_one hY_pos.ne', ← Real.rpow_add hY_pos]; norm_num
      calc _ ≤ (1 + α) * ((1 + 1 / α) * (2 * (M : ℝ) * (2 * Y) * (10 * Y ^ (3 / 10 : ℝ)) * (5 ^ 4 * Y ^ (-(14 / 5 : ℝ))))) := by gcongr
        _ = (1 + α) * (1 + 1 / α) * (2 * (M : ℝ) * 2 * 10 * 5 ^ 4) * (Y * Y ^ (3 / 10 : ℝ) * Y ^ (-(14 / 5 : ℝ))) := by ring
        _ = coeff_ph := by rw [hpow]
    have hc3 : (1 + α) * ((2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
        4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2)) ≤
        (1 + α) * (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / (Real.exp (-η) * Y) := by
      have h4a : 4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ≤ (4 / (2 * Real.pi * (M : ℝ))) / (Real.exp (-η) * Y) := by
        rw [div_div]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      have h4b : 4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2 ≤
          (8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / (Real.exp (-η) * Y) := by
        have hstep : 4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2 ≤
            4 * C_mv * (2 * Real.pi * (2 * (Y_j : ℝ))) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2 := by gcongr
        have heq : 4 * C_mv * (2 * Real.pi * (2 * (Y_j : ℝ))) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2 =
            (8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / (Y_j : ℝ) := by
          field_simp [Real.pi_ne_zero, (show (M : ℝ) ≠ 0 by positivity), hYj_pos.ne']; ring
        rw [heq] at hstep
        exact hstep.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hYj_lo)
      have hsum := add_le_add h4a h4b
      rw [← add_div] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 + α) * (2 / Real.pi))
      simpa [mul_assoc, mul_div_assoc] using hmul
    have hNhi_le : (N_hi : ℝ) ≤ 2 * Y := by
      have h1 : Real.exp (η + δ + Δ) ≤ 2 := exp_le_two_of_le_half (by positivity) (by linarith)
      calc (N_hi : ℝ) ≤ Real.exp (b_j + Δ) := Nat.floor_le (Real.exp_pos _).le
        _ ≤ Real.exp (a + η + δ + Δ) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (η + δ + Δ) * Y := by dsimp [Y]; rw [show a + η + δ + Δ = (η + δ + Δ) + a by ring, Real.exp_add]
        _ ≤ 2 * Y := mul_le_mul_of_nonneg_right h1 hY_pos.le
    have hNhi_diff : ((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) ≤ 32 * (1 + (H : ℝ)) * Y ^ (3 / 10 : ℝ) := by
      have hfl_le : Nat.floor (Real.exp a_j) ≤ N_hi := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
      rw [Nat.cast_sub hfl_le]
      have h1 : Real.exp (b_j + Δ) - Real.exp a_j ≤ 4 * (2 * δ + Δ) * Real.exp a_j := by
        calc Real.exp (b_j + Δ) - Real.exp a_j
            = Real.exp a_j * (Real.exp (2 * δ + Δ) - 1) := by
                rw [hbj_eq, show a_j + 2 * δ + Δ = a_j + (2 * δ + Δ) by ring, Real.exp_add]; ring
          _ ≤ Real.exp a_j * (4 * (2 * δ + Δ)) :=
                mul_le_mul_of_nonneg_left (exp_sub_one_le_four_mul (by positivity) (by linarith)) (Real.exp_pos a_j).le
          _ = 4 * (2 * δ + Δ) * Real.exp a_j := by ring
      have h2 : (N_hi : ℝ) - (Nat.floor (Real.exp a_j) : ℝ) ≤ 4 * (2 * δ + Δ) * Real.exp a_j + 1 := by
        linarith [Nat.floor_le (Real.exp_pos (b_j + Δ)).le, Nat.lt_floor_add_one (Real.exp a_j)]
      have h3 : 2 * δ + Δ ≤ (2 + (H : ℝ)) * Y ^ (-(7 / 10 : ℝ)) := by
        have hY_inv : (1 : ℝ) / Y ≤ Y ^ (-(7 / 10 : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
        have hΔ' : Δ ≤ (H : ℝ) * Y ^ (-(7 / 10 : ℝ)) :=
          hΔ_le.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hY_inv (Nat.cast_nonneg H))
        linarith
      have hpow : Y ^ (-(7 / 10 : ℝ)) * Y = Y ^ (3 / 10 : ℝ) := by
        rw [← Real.rpow_add_one hY_pos.ne']; norm_num
      have h4 : 4 * (2 * δ + Δ) * Real.exp a_j ≤ 8 * (2 + (H : ℝ)) * Y ^ (3 / 10 : ℝ) := by
        have hre_le : Real.exp a_j ≤ 2 * Y := (by dsimp [Y_j]; push_cast; linarith [Nat.lt_floor_add_one (Real.exp a_j)] : Real.exp a_j ≤ (Y_j : ℝ)).trans hYj_le_2Y
        calc 4 * (2 * δ + Δ) * Real.exp a_j ≤ 4 * ((2 + (H : ℝ)) * Y ^ (-(7 / 10 : ℝ))) * (2 * Y) := by gcongr
          _ = 8 * (2 + (H : ℝ)) * (Y ^ (-(7 / 10 : ℝ)) * Y) := by ring
          _ = 8 * (2 + (H : ℝ)) * Y ^ (3 / 10 : ℝ) := by rw [hpow]
      have h1Y : 1 ≤ Y ^ (3 / 10 : ℝ) := Real.one_le_rpow hY_ge1 (by norm_num)
      have hcoef : 8 * (2 + (H : ℝ)) + 1 ≤ 32 * (1 + (H : ℝ)) := by linarith
      calc (N_hi : ℝ) - (Nat.floor (Real.exp a_j) : ℝ)
          ≤ 4 * (2 * δ + Δ) * Real.exp a_j + 1 := h2
        _ ≤ 8 * (2 + (H : ℝ)) * Y ^ (3 / 10 : ℝ) + Y ^ (3 / 10 : ℝ) := add_le_add h4 h1Y
        _ = (8 * (2 + (H : ℝ)) + 1) * Y ^ (3 / 10 : ℝ) := by ring
        _ ≤ 32 * (1 + (H : ℝ)) * Y ^ (3 / 10 : ℝ) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    have h4Δδ : (4 * Δ / δ) ^ 2 ≤ (8 * (H : ℝ)) ^ 2 * Y ^ (-(3 / 5 : ℝ)) := by
      have h1 : 4 * Δ / δ ≤ (8 * (H : ℝ)) * Y ^ (-(3 / 10 : ℝ)) := by
        rw [div_le_iff₀ hδ_pos]
        have hpow : Y ^ (-(3 / 10 : ℝ)) * Y ^ (-(7 / 10 : ℝ)) = Y⁻¹ := by
          rw [← Real.rpow_add hY_pos, show -(3 / 10 : ℝ) + -(7 / 10 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        calc 4 * Δ ≤ 4 * ((H : ℝ) / Y) := by linarith
          _ = (8 * (H : ℝ)) * Y ^ (-(3 / 10 : ℝ)) * ((1 / 2) * Y ^ (-(7 / 10 : ℝ))) := by
              rw [div_eq_mul_inv, ← hpow]; ring
          _ ≤ (8 * (H : ℝ)) * Y ^ (-(3 / 10 : ℝ)) * δ := mul_le_mul_of_nonneg_left hδ_ge (by positivity)
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rwa [mul_pow, ← Real.rpow_natCast (Y ^ _), ← Real.rpow_mul hY_pos.le,
          show -(3 / 10 : ℝ) * (2 : ℕ) = -(3 / 5 : ℝ) by norm_num] at h2
    have hmv_fac : 4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2 ≤
        (4 / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) +
          4 * C_mv * (4 * Real.pi) / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) ^ 2) / Y := by
      have ha_t : 4 / T_U = (4 / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁))) / Y := by dsimp [T_U]; rw [div_div]
      have hb_t : 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2 ≤
          (4 * C_mv * (4 * Real.pi) / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) ^ 2) / Y := by
        calc _ ≤ 4 * C_mv * (2 * Real.pi * (2 * Y)) / T_U ^ 2 := by gcongr
          _ = (4 * C_mv * (4 * Real.pi) / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) ^ 2) / Y := by
              dsimp [T_U]; field_simp [Real.pi_ne_zero, (Real.exp_pos _).ne', hY_pos.ne']; ring
      rw [add_div, ← ha_t]; linarith
    have herr_j : ((1 + 1 / α) / Real.pi) * (4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2) *
        (2 * ((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 * Δ / δ) ^ 2) ≤ uv_err_j := by
      have hpow : Y ^ (3 / 10 : ℝ) * Y ^ (-(3 / 5 : ℝ)) / Y = Y ^ (-(13 / 10 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; norm_num
      have hpow_le : Y ^ (-(13 / 10 : ℝ)) ≤ Y ^ (-(6 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)
      calc _ ≤ ((1 + 1 / α) / Real.pi) *
            ((4 / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) +
              4 * C_mv * (4 * Real.pi) / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) ^ 2) / Y) *
            (2 * (32 * (1 + (H : ℝ)) * Y ^ (3 / 10 : ℝ)) * ((8 * (H : ℝ)) ^ 2 * Y ^ (-(3 / 5 : ℝ)))) := by gcongr
        _ = ((1 + 1 / α) / Real.pi) *
            (4 / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) +
              4 * C_mv * (4 * Real.pi) / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) ^ 2) *
            (2 * (32 * (1 + (H : ℝ))) * (8 * (H : ℝ)) ^ 2) * (Y ^ (3 / 10 : ℝ) * Y ^ (-(3 / 5 : ℝ)) / Y) := by ring
        _ ≤ uv_err_j := by rw [hpow]; dsimp [uv_err_j]; gcongr
    have hcoeff_tot : (1 + α) * ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ)) +
        (1 + 1 / α) * (2 * (M : ℝ) * (Y_j : ℝ) * (N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4) +
        (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
          4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2)) ≤
        coeff_main + coeff_ph := by dsimp [coeff_main]; linarith
    have hstep1 := mul_le_mul_of_nonneg_right hcoeff_tot
      (Finset.sum_nonneg fun _ _ => by positivity : 0 ≤ ∑ n ∈ Finset.Ico Y_j (Y_j + N_j),
        (ArithmeticFunction.moebius n : ℝ) ^ 2 * (microBump y0 δ j (Real.log (n : ℝ))) ^ 2)
    have hmain' : (1 / (2 * Real.pi)) * (∫ t in {t : ℝ | T_U ≤ |t|},
        ‖∫ y in a_j..b_j, (microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ) *
          Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2) ≤
        (1 + α) * ((1 + α) / (3 * κ ^ 2 * (Y_j : ℝ)) +
          (1 + 1 / α) * (2 * (M : ℝ) * (Y_j : ℝ) * (N_j : ℝ) * ((N_j : ℝ) / (Y_j : ℝ)) ^ 4) +
          (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) +
            4 * C_mv * (2 * Real.pi * ((Y_j + N_j : ℕ) : ℝ)) / (2 * Real.pi * (M : ℝ) * (Y_j : ℝ)) ^ 2)) *
          (∑ n ∈ Finset.Ico Y_j (Y_j + N_j), (ArithmeticFunction.moebius n : ℝ) ^ 2 * (microBump y0 δ j (Real.log (n : ℝ))) ^ 2) +
        ((1 + 1 / α) / Real.pi) * (4 / T_U + 4 * C_mv * (2 * Real.pi * (N_hi : ℝ)) / T_U ^ 2) *
          (2 * ((N_hi - Nat.floor (Real.exp a_j) : ℕ) : ℝ) * (4 * Δ / δ) ^ 2) := hmain
    linarith
  set L_band : ℕ := Nat.floor (Real.exp (a - δ))
  set R_band : ℕ := Nat.floor (Real.exp (a + η + δ))
  have hdouble_sum : ∑ j ∈ Finset.range K,
        ∑ n ∈ Finset.Ico (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1)
          (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1 +
            (Nat.floor (Real.exp (y0 + ((j + 2 : ℕ) : ℝ) * δ)) + 1 -
              (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1))),
          (ArithmeticFunction.moebius n : ℝ) ^ 2 * (microBump y0 δ j (Real.log (n : ℝ))) ^ 2 ≤
      ∑ n ∈ Finset.Ioc L_band R_band, (ArithmeticFunction.moebius n : ℝ) ^ 2 := by
    have hsub_j : ∀ j ∈ Finset.range K,
        Finset.Ico (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1)
          (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1 +
            (Nat.floor (Real.exp (y0 + ((j + 2 : ℕ) : ℝ) * δ)) + 1 -
              (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1))) ⊆ Finset.Ioc L_band R_band := fun j hj => by
      intro n hn; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hn ⊢
      have hjK : ((j + 2 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show j + 2 ≤ K + 1 by have := Finset.mem_range.mp hj; omega)
      have hlo : L_band ≤ Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by dsimp [y0]; linarith [show (0 : ℝ) ≤ (j : ℝ) * δ by positivity]))
      have hhi : Nat.floor (Real.exp (y0 + ((j + 2 : ℕ) : ℝ) * δ)) ≤ R_band :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by
          dsimp [y0]; rw [hb_eq, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; push_cast at hjK ⊢; nlinarith))
      omega
    calc _ ≤ ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc L_band R_band,
            (ArithmeticFunction.moebius n : ℝ) ^ 2 * (microBump y0 δ j (Real.log (n : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum_of_subset_of_nonneg (hsub_j j hj) fun _ _ _ => by positivity
      _ = ∑ n ∈ Finset.Ioc L_band R_band, (ArithmeticFunction.moebius n : ℝ) ^ 2 *
            (∑ j ∈ Finset.range K, (microBump y0 δ j (Real.log (n : ℝ))) ^ 2) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ n ∈ Finset.Ioc L_band R_band, (ArithmeticFunction.moebius n : ℝ) ^ 2 :=
          Finset.sum_le_sum fun n _ => mul_le_of_le_one_right (sq_nonneg _) (sum_sq_microBump_le_one hδ_pos (by omega : 2 ≤ K) _)
  calc _ ≤ ∑ j ∈ Finset.range K, ((coeff_main + coeff_ph) *
          (∑ n ∈ Finset.Ico (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1)
            (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1 +
              (Nat.floor (Real.exp (y0 + ((j + 2 : ℕ) : ℝ) * δ)) + 1 -
                (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1))),
            (ArithmeticFunction.moebius n : ℝ) ^ 2 * (microBump y0 δ j (Real.log (n : ℝ))) ^ 2) + uv_err_j) :=
        Finset.sum_le_sum huv_each
    _ = (coeff_main + coeff_ph) * (∑ j ∈ Finset.range K,
          ∑ n ∈ Finset.Ico (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1)
            (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1 +
              (Nat.floor (Real.exp (y0 + ((j + 2 : ℕ) : ℝ) * δ)) + 1 -
                (Nat.floor (Real.exp (y0 + (j : ℝ) * δ)) + 1))),
            (ArithmeticFunction.moebius n : ℝ) ^ 2 * (microBump y0 δ j (Real.log (n : ℝ))) ^ 2) + (K : ℝ) * uv_err_j := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (coeff_main + coeff_ph) * (∑ n ∈ Finset.Ioc L_band R_band, (ArithmeticFunction.moebius n : ℝ) ^ 2) +
          (K : ℝ) * uv_err_j := by
        have hcm_nn : 0 ≤ coeff_main + coeff_ph := by dsimp [coeff_main, coeff_ph]; positivity
        exact add_le_add (mul_le_mul_of_nonneg_left hdouble_sum hcm_nn) le_rfl
    _ = _ := by dsimp only [coeff_main, coeff_ph, uv_err_j, L_band, R_band]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `sum_sq_microBump_le_one` and `sqf_Ioc_sum_le` hold at concrete parameters. -/
example :
    (∑ j ∈ Finset.range 4, (microBump 0 1 j (5 / 2)) ^ 2 ≤ 1) ∧
    (∑ n ∈ Finset.Ioc 1 4, (ArithmeticFunction.moebius n : ℝ) ^ 2 ≤
      ((4 - 1 : ℕ) : ℝ) * (6 / Real.pi ^ 2) + 10 * Real.sqrt (4 : ℝ) + 2) :=
  ⟨sum_sq_microBump_le_one one_pos (by norm_num) (5 / 2), sqf_Ioc_sum_le (by omega)⟩

end ZeroHardGapAH.ParityPerron
