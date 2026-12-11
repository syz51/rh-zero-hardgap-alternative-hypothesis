/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.LowFreqContourSplit
import ZeroHardGapAH.ParityPerron.ZeroHardGapCapHeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Macro-Band Low-Frequency `L²` Vanishing

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
Proves `macro_low_freq_l2_eventually_le`: under `RiemannHypothesis` and `ZeroHardGapStrictPureAH`
(ZERO Hard-Gap, ZERO Chowla, ZERO `TT25`), the macro-band low-frequency energy
`(1 / π) ∫_0^{T_U^*} ‖F_mac(t)‖² dt` vanishes as `a → ∞`!
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.ParityPerron

noncomputable section

private lemma exp_mul_eq_rpow {B c : ℝ} : Real.exp (c * B) = (Real.exp B) ^ c := by
  rw [Real.rpow_def_of_pos (Real.exp_pos B), Real.log_exp, mul_comm]

private lemma rpow_sq_eq {Y p : ℝ} (hY : 0 ≤ Y) : (Y ^ p) ^ (2 : ℕ) = Y ^ (2 * p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hY]; congr 1; push_cast; ring

private lemma inv_sq_eq_rpow {Y : ℝ} (hY : 0 ≤ Y) : (Y ^ (2 : ℕ))⁻¹ = Y ^ (-(2 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg hY]; norm_num

set_option maxHeartbeats 600000 in
/-- **Macro-Band Low-Frequency `L²` Vanishing (`macro_low_freq_l2_eventually_le`):**
Under `RiemannHypothesis` and `ZeroHardGapStrictPureAH` (ZERO Hard-Gap, ZERO Chowla, ZERO `TT25`),
for every `H ≥ 1`, `η > 0`, `r > 0` (`4 r ≤ η`), `ε₁ > 0` (`2 r ≤ ε₁ / 8`), and `ε > 0`, there
exists `a₀ : ℝ` such that for ALL `a ≥ a₀`, with `Δ = log(1 + H / e^a)` and
`T_U^* = 2π e^{-ε₁} e^a`, `(1 / π) ∫_0^{T_U^*} ‖F_mac(t)‖² dt ≤ ε`! -/
theorem macro_low_freq_l2_eventually_le (hRH : RiemannHypothesis) (hAH : ZeroHardGapStrictPureAH)
    {H : ℕ} (hH : 1 ≤ H) {η r ε₁ ε : ℝ} (hη : 0 < η) (hr : 0 < r) (h4r : 4 * r ≤ η)
    (hε₁ : 0 < ε₁) (h2r_ε₁ : 2 * r ≤ ε₁ / 8) (hε : 0 < ε) :
    ∃ a₀ : ℝ, ∀ a : ℝ, a₀ ≤ a →
      let Δ : ℝ := Real.log (1 + (H : ℝ) / Real.exp a)
      let T_U_star : ℝ := 2 * Real.pi * Real.exp (-ε₁) * Real.exp a
      (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star,
        ‖∫ y in (a - 2 * r)..(a + η + 2 * r),
          (macroBump (a - 2 * r) (a + η + 2 * r) r y : ℂ) * (mobiusMultSum Δ y : ℂ) *
            Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2 ≤ ε := by
  obtain ⟨θ₀, T_start, hT_start12, hAH_θ⟩ := hAH
  obtain ⟨a_AH, ha_AH⟩ := hAH_θ (H := H) (η := η) (r := r) (ε := ε / 400) hH hη hr h4r (by positivity)
  obtain ⟨C_cap, hCcap, hcap⟩ := exists_good_cap_height_rh hRH
  obtain ⟨C_rh1, hCrh1, hv_bd⟩ := central_vert_l2_bound hRH
  obtain ⟨C_rh2, hCrh2, hb_bd⟩ := central_bottom_cap_l2_bound hRH
  -- Step 1: Choose fixed `c_L ≥ 2` (independent of `a`) so the left edge `≤ ε / 400`!
  obtain ⟨k_L, hk_L⟩ := exists_nat_gt ((400 * Real.exp 1 / (2 * Real.pi ^ 2) * (400 / ε)) / ((3 / 8) * ε₁))
  set c_L : ℕ := max 2 (k_L + 1)
  have hcL2 : 2 ≤ c_L := le_max_left _ _
  have hcL_real : (2 : ℝ) ≤ (c_L : ℝ) := by exact_mod_cast hcL2
  have hleft_base : (400 / (2 * Real.pi ^ 2 * (2 * (c_L : ℝ) - 1))) * Real.exp 1 *
      Real.exp (-((2 * c_L - 1 : ℕ) : ℝ) * ((3 / 8) * ε₁)) ≤ ε / 400 := by
    have h2c1 : (k_L : ℝ) ≤ ((2 * c_L - 1 : ℕ) : ℝ) := by
      have : k_L ≤ 2 * c_L - 1 := by omega
      exact_mod_cast this
    have hexp_ge : ((2 * c_L - 1 : ℕ) : ℝ) * ((3 / 8) * ε₁) ≤
        Real.exp (((2 * c_L - 1 : ℕ) : ℝ) * ((3 / 8) * ε₁)) := by
      linarith [Real.add_one_le_exp (((2 * c_L - 1 : ℕ) : ℝ) * ((3 / 8) * ε₁))]
    have hbig : (400 * Real.exp 1 / (2 * Real.pi ^ 2)) * (400 / ε) ≤
        Real.exp (((2 * c_L - 1 : ℕ) : ℝ) * ((3 / 8) * ε₁)) := by
      have h1 : (400 * Real.exp 1 / (2 * Real.pi ^ 2)) * (400 / ε) < (k_L : ℝ) * ((3 / 8) * ε₁) :=
        (div_lt_iff₀ (by positivity)).mp hk_L
      exact h1.le.trans ((mul_le_mul_of_nonneg_right h2c1 (by positivity)).trans hexp_ge)
    have hinv : Real.exp (-((2 * c_L - 1 : ℕ) : ℝ) * ((3 / 8) * ε₁)) ≤
        (ε / 400) / (400 * Real.exp 1 / (2 * Real.pi ^ 2)) := by
      rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
      have h2 := (mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ ε / 400))
      have heq : (ε / 400) * ((400 * Real.exp 1 / (2 * Real.pi ^ 2)) * (400 / ε)) =
          400 * Real.exp 1 / (2 * Real.pi ^ 2) := by field_simp [hε.ne']
      linarith
    have hdenom : 400 / (2 * Real.pi ^ 2 * (2 * (c_L : ℝ) - 1)) * Real.exp 1 ≤ 400 * Real.exp 1 / (2 * Real.pi ^ 2) := by
      have hrew : 400 / (2 * Real.pi ^ 2 * (2 * (c_L : ℝ) - 1)) * Real.exp 1 =
          (400 * Real.exp 1 / (2 * Real.pi ^ 2)) / (2 * (c_L : ℝ) - 1) := by
        field_simp [Real.pi_ne_zero, (by linarith : 2 * (c_L : ℝ) - 1 ≠ 0)]
      rw [hrew]
      exact div_le_self (by positivity) (by linarith)
    calc _ ≤ (400 * Real.exp 1 / (2 * Real.pi ^ 2)) * Real.exp (-((2 * c_L - 1 : ℕ) : ℝ) * ((3 / 8) * ε₁)) :=
          mul_le_mul_of_nonneg_right hdenom (Real.exp_pos _).le
      _ ≤ (400 * Real.exp 1 / (2 * Real.pi ^ 2)) * ((ε / 400) / (400 * Real.exp 1 / (2 * Real.pi ^ 2))) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ε / 400 := by field_simp [Real.pi_ne_zero]
  -- Step 2: Assemble fixed positive constants (independent of `a`) for the 8 power-decay terms (`Y^{-γ} ≤ Y^{-1/64}`)!
  set c_d : ℝ := 2 * Real.pi * (Real.exp (-(5 / 8) * ε₁) - Real.exp (-ε₁))
  have hcd_pos : 0 < c_d := mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  set c_U : ℝ := 2 * Real.pi * Real.exp (-(5 / 8) * ε₁)
  have hcU_pos : 0 < c_U := by positivity
  set E_b : ℝ := Real.exp (η + 2 * r)
  have hEb_pos : 0 < E_b := Real.exp_pos _
  set C_χ : ℝ := Real.exp 4 * (1 + ((c_L : ℝ) + 2) ^ 2 / 144) ^ (c_L + 1)
  set C_top : ℝ := ((c_L : ℝ) + 3 / 4) ^ 2 * (2400 * Real.exp (5 / 4)) ^ 2 / (4 * Real.pi ^ 3) * (2 * C_χ + 4 * Real.exp 8 + 1) ^ 2
  set C_lo : ℝ := ((c_L : ℝ) + 1 / 16) ^ 2 * (2 * Real.exp (5 / 4)) ^ 2 / (2 * Real.pi ^ 2) * (2 * C_χ + 4 * Real.exp 8 + 1) ^ 2
  set C_mir : ℝ := (11 / 16 : ℝ) ^ 2 * (2 * Real.exp (5 / 4)) ^ 2 / (2 * Real.pi ^ 2) * (4 * Real.exp 8) ^ 2
  set C_t1 : ℝ := (1 / Real.pi) * (2 * Real.pi) * ((5 / (2 * Real.pi)) * (Real.exp (5 / 4) * (H : ℝ)) * ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) ^ 2
  set C_t2 : ℝ := C_t1 / c_d ^ 4
  set C_t3 : ℝ := (1 / Real.pi) * E_b ^ (9 / 8 : ℝ) * (4 * (C_rh1 * (3 : ℝ) ^ (1 / 32 : ℝ)) ^ 2 * (Real.exp (9 / 16) * (H : ℝ)) ^ 2)
  set C_t4 : ℝ := (1 / Real.pi) * ((1 / (2 * Real.pi)) * (C_rh2 * (3 : ℝ) ^ (1 / 32 : ℝ)) *
    (Real.exp (5 / 4) * (H : ℝ)) * ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) ^ 2 / 5
  set C_t5 : ℝ := (1 / Real.pi) * E_b ^ (5 / 2 : ℝ) * (Real.exp (5 / 4) * (H : ℝ)) ^ 2 * (25 * (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3) / 2
  set C_t7 : ℝ := C_top * (2 * Real.pi) * (max 5 (C_cap * c_U ^ (1 / 16 : ℝ))) ^ 2 * E_b ^ (5 / 2 : ℝ) / (c_U ^ 2 * r ^ 4 * c_d ^ 6)
  set C_t8 : ℝ := C_lo * (η + 4 * r) * (max 5 C_cap) ^ 2 * E_b ^ (9 / 8 : ℝ)
  set C_t9 : ℝ := C_mir * (η + 4 * r) * (max 5 C_cap) ^ 2 * E_b
  set C_max : ℝ := max (max (max C_t1 C_t2) (max C_t3 C_t4)) (max (max C_t5 C_t7) (max C_t8 C_t9))
  -- Choose `Y_min ≥ 16` huge enough for all geometry + decay inequalities simultaneously!
  set c_gap_left : ℝ := 2 * Real.pi * (Real.exp (-(3 / 8) * ε₁ - 2 * r) - Real.exp (-(5 / 8) * ε₁))
  have hcgl_pos : 0 < c_gap_left := mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  set Y_min : ℝ := max (max (max (max 16 (H : ℝ)) ((2 * (c_L : ℝ) ^ 2) ^ 2))
      (max ((2 * Real.pi * E_b ^ (1 / 2 : ℝ)) ^ 4) ((2 / (2 * Real.pi * Real.exp (-2 * r))) ^ 4)))
    (max (max (16 / c_U) (1 / c_gap_left)) (max ((2 / c_U) ^ 4)
      (((400 / ε) * (C_max + 1)) ^ (64 : ℝ))))
  have hYmin_ge16 : 16 ≤ Y_min := by
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_left _ _
  set a₀ : ℝ := max (max a_AH (2 * r)) (max (Real.log Y_min) (Real.log (T_start ^ 2)))
  refine ⟨a₀, fun a ha => ?_⟩
  intro Δ T_U_star
  set A : ℝ := a - 2 * r
  set B : ℝ := a + η + 2 * r
  set Y : ℝ := Real.exp a
  have hA0 : 0 ≤ A := by
    have h2r_le : 2 * r ≤ a₀ := (le_max_right a_AH (2 * r)).trans (le_max_left (max a_AH (2 * r)) _)
    dsimp [A]; linarith
  have hB0 : 0 ≤ B := by dsimp [B]; linarith
  have h2r_BA : 2 * r ≤ B - A := by dsimp [A, B]; linarith
  have hBA_eq : B - A = η + 4 * r := by dsimp [A, B]; ring
  have hY_ge : Y_min ≤ Y := by
    have hlog : Real.log Y_min ≤ a := le_trans ((le_max_left _ _).trans (le_max_right _ _)) ha
    have h16_pos : (0 : ℝ) < 16 := by norm_num
    have hYmin_pos : 0 < Y_min := lt_of_lt_of_le h16_pos hYmin_ge16
    rw [← Real.exp_log hYmin_pos]; exact Real.exp_le_exp.mpr hlog
  have hY16 : 16 ≤ Y := hYmin_ge16.trans hY_ge
  have hY_pos : 0 < Y := by linarith
  have hY_ge1 : 1 ≤ Y := by linarith
  have hHY : (H : ℝ) ≤ Y := (le_trans (le_max_right 16 (H : ℝ)) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))).trans hY_ge
  have hΔ0 : 0 ≤ Δ := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (H : ℝ) / Y by positivity])
  have hΔ_le : Δ ≤ (H : ℝ) / Y := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (H : ℝ) / Y); linarith
  have hΔ1 : Δ ≤ 1 := hΔ_le.trans ((div_le_one hY_pos).mpr hHY)
  have hTU_pos : 0 < T_U_star := by dsimp [T_U_star]; positivity
  have hTU_le : T_U_star ≤ 2 * Real.pi * Y := by
    have hexp1 : Real.exp (-ε₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc T_U_star = (2 * Real.pi * Y) * Real.exp (-ε₁) := by dsimp [T_U_star, Y]; ring
      _ ≤ (2 * Real.pi * Y) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = 2 * Real.pi * Y := mul_one _
  -- Extract zero-free good cap heights `T₀ ∈ [Y^{3/4}, Y^{3/4}+1]` and `T_U' ∈ [c_U Y, c_U Y + 1]`!
  have hY34_ge16 : 16 ≤ Y ^ (3 / 4 : ℝ) := by
    have h1 : (2 * (c_L : ℝ) ^ 2) ^ 2 ≤ Y := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hY_ge
    have h64 : (64 : ℝ) ≤ Y := by
      have h8 : (8 : ℝ) ≤ 2 * (c_L : ℝ) ^ 2 := by
        have : (4 : ℝ) ≤ (c_L : ℝ) ^ 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ (c_L : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hcL_real 2
        linarith
      exact (show (64 : ℝ) = 8 ^ 2 by norm_num ▸ pow_le_pow_left₀ (by norm_num) h8 2).trans h1
    have h16_4 : (16 : ℝ) ^ 4 ≤ Y ^ 3 :=
      (show (16 : ℝ) ^ 4 ≤ (64 : ℝ) ^ 3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h64 3)
    have h4 : ((16 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ (Y ^ (3 : ℝ)) ^ (1 / 4 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      exact_mod_cast h16_4
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hY_pos.le] at h4; norm_num at h4; exact h4
  have hcUY_ge16 : 16 ≤ c_U * Y := by
    have h1 : 16 / c_U ≤ Y := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hY_ge
    linarith [(div_le_iff₀ hcU_pos).mp h1]
  obtain ⟨T₀, hT₀_lo1, hT₀_hi1, hζ_T₀, hbd_T₀_raw⟩ := hcap hY34_ge16
  obtain ⟨T_U', hTU'_lo1, hTU'_hi1, hζ_TU', hbd_TU'_raw⟩ := hcap hcUY_ge16
  -- Verify all geometric inequalities for `T₀, T_U', d = c_d * Y`!
  set d : ℝ := c_d * Y
  have hd_pos : 0 < d := mul_pos hcd_pos hY_pos
  have hgap : T_U_star + d ≤ T_U' := by
    have heq : T_U_star + d = c_U * Y := by dsimp [T_U_star, d, c_d, c_U, Y]; ring
    linarith
  have hT₀12 : 12 ≤ T₀ := by linarith
  have hT₀_le2Y34 : T₀ ≤ 2 * Y ^ (3 / 4 : ℝ) := by linarith
  have hT₀_2cL2 : 2 * (c_L : ℝ) ^ 2 ≤ T₀ := by
    have h1 : (2 * (c_L : ℝ) ^ 2) ^ 2 ≤ Y := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hY_ge
    have hsq : 2 * (c_L : ℝ) ^ 2 ≤ Y ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show (2 * (c_L : ℝ) ^ 2) ^ 2 = (2 * (c_L : ℝ) ^ 2) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul (by positivity)] at h; norm_num at h; exact h
    exact hsq.trans ((Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)).trans hT₀_lo1)
  have hExpB : Real.exp B = E_b * Y := by dsimp [B, E_b, Y]; rw [show a + η + 2 * r = (η + 2 * r) + a by ring, Real.exp_add]
  have hExpA : Real.exp A = Real.exp (-2 * r) * Y := by dsimp [A, Y]; rw [show a - 2 * r = -2 * r + a by ring, Real.exp_add]
  have hT₀_lo_cap : 2 * Real.pi * Real.exp (B / 2) ≤ T₀ := by
    have h1 : (2 * Real.pi * E_b ^ (1 / 2 : ℝ)) ^ 4 ≤ Y :=
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hY_ge
    have h2 : 2 * Real.pi * E_b ^ (1 / 2 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [show (2 * Real.pi * E_b ^ (1 / 2 : ℝ)) ^ 4 = (2 * Real.pi * E_b ^ (1 / 2 : ℝ)) ^ (4 : ℝ) by norm_cast,
          ← Real.rpow_mul (by positivity)] at h; norm_num at h; exact h
    have hB2 : Real.exp (B / 2) = E_b ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) := by
      rw [show B / 2 = (1 / 2 : ℝ) * B by ring, exp_mul_eq_rpow, hExpB, Real.mul_rpow hEb_pos.le hY_pos.le]
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hY_pos.le (1 / 2 : ℝ))
    rw [← Real.rpow_add hY_pos] at hmul; norm_num at hmul
    rw [hB2]; linarith
  have hT₀_hi_cap : T₀ ≤ 2 * Real.pi * Real.exp A := by
    have h1 : (2 / (2 * Real.pi * Real.exp (-2 * r))) ^ 4 ≤ Y :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hY_ge
    have h2 : 2 / (2 * Real.pi * Real.exp (-2 * r)) ≤ Y ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hnn : 0 ≤ 2 / (2 * Real.pi * Real.exp (-2 * r)) := by positivity
      rw [show (2 / (2 * Real.pi * Real.exp (-2 * r))) ^ 4 = (2 / (2 * Real.pi * Real.exp (-2 * r))) ^ (4 : ℝ) by norm_cast,
          ← Real.rpow_mul hnn, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h; exact h
    have h3 : 2 ≤ 2 * Real.pi * Real.exp (-2 * r) * Y ^ (1 / 4 : ℝ) := by
      linarith [(div_le_iff₀ (by positivity : 0 < 2 * Real.pi * Real.exp (-2 * r))).mp h2]
    have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hY_pos.le (3 / 4 : ℝ))
    rw [mul_assoc, ← Real.rpow_add hY_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hmul
    rw [hExpA]; linarith
  have hTU'_ratio : T_U' / (2 * Real.pi * Real.exp A) ≤ Real.exp (-(3 / 8) * ε₁) := by
    rw [div_le_iff₀ (by positivity), hExpA]
    have h1 : 1 / c_gap_left ≤ Y := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hY_ge
    have h2 : 1 ≤ c_gap_left * Y := by linarith [(div_le_iff₀ hcgl_pos).mp h1]
    have h3 : c_U * Y + 1 ≤ Real.exp (-(3 / 8) * ε₁) * (2 * Real.pi * (Real.exp (-2 * r) * Y)) := by
      have heq : Real.exp (-(3 / 8) * ε₁) * (2 * Real.pi * (Real.exp (-2 * r) * Y)) - c_U * Y = c_gap_left * Y := by
        dsimp [c_gap_left, c_U]; rw [show -(3 / 8) * ε₁ - 2 * r = -(3 / 8) * ε₁ + (-2 * r) by ring, Real.exp_add]; ring
      linarith
    linarith
  have hTU'_hi_cap : T_U' ≤ 2 * Real.pi * Real.exp A := by
    have h1 := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi * Real.exp A)).mp hTU'_ratio
    have h2 : Real.exp (-(3 / 8) * ε₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact h1.trans (mul_le_of_le_one_left (by positivity) h2)
  have hTU'_hi_Y : T_U' ≤ 2 * Real.pi * Y :=
    hTU'_hi_cap.trans (mul_le_mul_of_nonneg_left (by rw [hExpA]; exact mul_le_of_le_one_left hY_pos.le (Real.exp_le_one_iff.mpr (by linarith))) (by positivity))
  have hTT : T₀ ≤ T_U' := by
    have h1 : (2 / c_U) ^ 4 ≤ Y := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hY_ge
    have h2 : 2 / c_U ≤ Y ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [show (2 / c_U) ^ 4 = (2 / c_U) ^ (4 : ℝ) by norm_cast, ← Real.rpow_mul (by positivity)] at h
      norm_num at h; exact h
    have h3 : 2 ≤ c_U * Y ^ (1 / 4 : ℝ) := by have := (div_le_iff₀ hcU_pos).mp h2; linarith
    have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hY_pos.le (3 / 4 : ℝ))
    rw [mul_assoc, ← Real.rpow_add hY_pos] at hmul; norm_num at hmul
    linarith
  have hT_start_pos : 0 < T_start := by linarith
  have hT₀_ge_start : T_start ≤ T₀ := by
    have hT_start_sq_le_Y : T_start ^ 2 ≤ Y := by
      have hlog : Real.log (T_start ^ 2) ≤ a :=
        le_trans ((le_max_right (Real.log Y_min) (Real.log (T_start ^ 2))).trans (le_max_right _ _)) ha
      rw [← Real.exp_log (by positivity : (0 : ℝ) < T_start ^ 2)]
      exact Real.exp_le_exp.mpr hlog
    have hsq : T_start ≤ Y ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hT_start_sq_le_Y (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show T_start ^ 2 = T_start ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hT_start_pos.le] at h
      norm_num at h; exact h
    exact hsq.trans ((Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num)).trans hT₀_lo1)
  -- Invoke `ZeroHardGapStrictPureAH` to obtain `boxes` with `L²` budget `≤ ε / 400`!
  obtain ⟨boxes, hcfg, hbox_bd⟩ := ha_AH (le_trans (le_trans (le_max_left a_AH (2 * r)) (le_max_left _ _)) ha)
    hT₀_ge_start hTT hTU'_hi_Y hTU_pos (by linarith)
  -- Define `M₀, M₁` and verify all 9 algebraic decay bounds using `Y^{-1/64} ≤ ε / (400 * (C_max + 1))`!
  set M₀ : ℝ := max 5 C_cap * Y ^ (3 / 64 : ℝ)
  set M₁ : ℝ := max 5 (C_cap * c_U ^ (1 / 16 : ℝ)) * Y ^ (1 / 16 : ℝ)
  have hY_dec : Y ^ (-(1 / 64 : ℝ)) ≤ (ε / 400) / (C_max + 1) := by
    have h1 : ((400 / ε) * (C_max + 1)) ^ (64 : ℝ) ≤ Y :=
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hY_ge
    have hCmax_nn : 0 ≤ C_max := by
      refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (le_max_left _ _); dsimp [C_t1]; positivity
    have h2 : (400 / ε) * (C_max + 1) ≤ Y ^ (1 / 64 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 64)
      rw [← Real.rpow_mul (by positivity), show (64 : ℝ) * (1 / 64) = 1 by norm_num, Real.rpow_one] at h; exact h
    rw [Real.rpow_neg hY_pos.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hY_pos _)]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (ε / 400) / (C_max + 1))
    have heq : (ε / 400) / (C_max + 1) * ((400 / ε) * (C_max + 1)) = 1 := by field_simp [hε.ne', (by linarith : C_max + 1 ≠ 0)]
    linarith
  have hpow_le : ∀ {C γ : ℝ}, 0 ≤ C → C ≤ C_max → 1 / 64 ≤ γ → C * Y ^ (-γ) ≤ ε / 400 := fun {C γ} hC hCm hγ => by
    have h1 : Y ^ (-γ) ≤ Y ^ (-(1 / 64 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)
    calc C * Y ^ (-γ) ≤ C * Y ^ (-(1 / 64 : ℝ)) := mul_le_mul_of_nonneg_left h1 hC
      _ ≤ C_max * ((ε / 400) / (C_max + 1)) := mul_le_mul hCm hY_dec (Real.rpow_nonneg hY_pos.le _) (by linarith)
      _ ≤ (C_max + 1) * ((ε / 400) / (C_max + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 400 := by field_simp [(by linarith : C_max + 1 ≠ 0)]
  have hM₀_ge5 : 5 ≤ M₀ := by
    calc (5 : ℝ) = 5 * 1 := (mul_one 5).symm
      _ ≤ max 5 C_cap * Y ^ (3 / 64 : ℝ) := mul_le_mul (le_max_left _ _) (Real.one_le_rpow hY_ge1 (by norm_num)) zero_le_one (by positivity)
  have hM₁_ge5 : 5 ≤ M₁ := by
    calc (5 : ℝ) = 5 * 1 := (mul_one 5).symm
      _ ≤ max 5 (C_cap * c_U ^ (1 / 16 : ℝ)) * Y ^ (1 / 16 : ℝ) :=
          mul_le_mul (le_max_left _ _) (Real.one_le_rpow hY_ge1 (by norm_num)) zero_le_one (by positivity)
  have hbd_T₀ : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4), ‖invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ ≤ M₀ := fun σ hσ => by
    refine (hbd_T₀_raw σ hσ.1 hσ.2).trans ?_
    rw [← Real.rpow_mul hY_pos.le]; norm_num
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hY_pos.le _)
  have hbd_TU' : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4), ‖invZeta ((σ : ℂ) + (T_U' : ℂ) * Complex.I)‖ ≤ M₁ := fun σ hσ => by
    refine (hbd_TU'_raw σ hσ.1 hσ.2).trans ?_
    rw [Real.mul_rpow hcU_pos.le hY_pos.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hY_pos.le _)
  have hC1 : (1 / Real.pi) * (T_U_star * ((5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) *
      ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / T₀ ^ 2)) ^ 2) ≤ ε / 400 := by
    have hExpB54 : Real.exp ((5 / 4) * B) = E_b ^ (5 / 4 : ℝ) * Y ^ (5 / 4 : ℝ) := by
      rw [exp_mul_eq_rpow, hExpB, Real.mul_rpow hEb_pos.le hY_pos.le]
    have h_in : (5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / T₀ ^ 2) ≤
        ((5 / (2 * Real.pi)) * (Real.exp (5 / 4) * (H : ℝ)) * ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) * Y ^ (-(5 / 4 : ℝ)) := by
      have h1 : Real.exp ((5 / 4) * Δ) * Δ ≤ Real.exp (5 / 4) * ((H : ℝ) / Y) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hΔ_le hΔ0 (Real.exp_pos _).le
      have h2 : 1 / T₀ ^ 2 ≤ 1 / (Y ^ (3 / 4 : ℝ)) ^ 2 := by gcongr
      rw [hExpB54]
      have hpow : (1 / Y) * Y ^ (5 / 4 : ℝ) * (1 / (Y ^ (3 / 4 : ℝ)) ^ 2) = Y ^ (-(5 / 4 : ℝ)) := by
        rw [rpow_sq_eq hY_pos.le, one_div, one_div, ← Real.rpow_neg_one, ← Real.rpow_neg hY_pos.le,
            ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; norm_num
      calc _ ≤ (5 / (2 * Real.pi)) * (Real.exp (5 / 4) * ((H : ℝ) / Y)) * ((120 / r ^ 2) * (E_b ^ (5 / 4 : ℝ) * Y ^ (5 / 4 : ℝ))) *
              (1 / (Y ^ (3 / 4 : ℝ)) ^ 2) := by gcongr
        _ = ((5 / (2 * Real.pi)) * (Real.exp (5 / 4) * (H : ℝ)) * ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) *
              ((1 / Y) * Y ^ (5 / 4 : ℝ) * (1 / (Y ^ (3 / 4 : ℝ)) ^ 2)) := by ring
        _ = _ := by rw [hpow]
    have hsq : ((5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / T₀ ^ 2)) ^ 2 ≤
        ((5 / (2 * Real.pi)) * (Real.exp (5 / 4) * (H : ℝ)) * ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) ^ 2 * Y ^ (-(5 / 2 : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) h_in 2).trans_eq (by rw [mul_pow, rpow_sq_eq hY_pos.le]; norm_num)
    have hcomb : (1 / Real.pi) * (T_U_star * ((5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) *
        ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / T₀ ^ 2)) ^ 2) ≤ C_t1 * Y ^ (-(3 / 2 : ℝ)) := by
      calc _ ≤ (1 / Real.pi) * ((2 * Real.pi * Y) * (((5 / (2 * Real.pi)) * (Real.exp (5 / 4) * (H : ℝ)) *
              ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) ^ 2 * Y ^ (-(5 / 2 : ℝ)))) := by gcongr
        _ = C_t1 * (Y * Y ^ (-(5 / 2 : ℝ))) := by dsimp [C_t1]; ring
        _ = C_t1 * Y ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_one_add' hY_pos.le (by norm_num)]; norm_num
    exact hcomb.trans (hpow_le (by dsimp [C_t1]; positivity)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (by norm_num))
  have hC2 : (1 / Real.pi) * (T_U_star * ((5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) *
      ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / d ^ 2)) ^ 2) ≤ ε / 400 := by
    have hExpB54 : Real.exp ((5 / 4) * B) = E_b ^ (5 / 4 : ℝ) * Y ^ (5 / 4 : ℝ) := by
      rw [exp_mul_eq_rpow, hExpB, Real.mul_rpow hEb_pos.le hY_pos.le]
    have h_in : (5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / d ^ 2) ≤
        ((5 / (2 * Real.pi)) * (Real.exp (5 / 4) * (H : ℝ)) * ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ)) / c_d ^ 2) * Y ^ (-(7 / 4 : ℝ)) := by
      have h1 : Real.exp ((5 / 4) * Δ) * Δ ≤ Real.exp (5 / 4) * ((H : ℝ) / Y) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hΔ_le hΔ0 (Real.exp_pos _).le
      rw [hExpB54]
      have hpow : (1 / Y) * Y ^ (5 / 4 : ℝ) * (1 / Y ^ 2) = Y ^ (-(7 / 4 : ℝ)) := by
        rw [one_div, one_div, ← Real.rpow_neg_one, inv_sq_eq_rpow hY_pos.le,
            ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; norm_num
      calc _ ≤ (5 / (2 * Real.pi)) * (Real.exp (5 / 4) * ((H : ℝ) / Y)) * ((120 / r ^ 2) * (E_b ^ (5 / 4 : ℝ) * Y ^ (5 / 4 : ℝ))) *
              (1 / (c_d * Y) ^ 2) := by gcongr
        _ = ((5 / (2 * Real.pi)) * (Real.exp (5 / 4) * (H : ℝ)) * ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ)) / c_d ^ 2) *
              ((1 / Y) * Y ^ (5 / 4 : ℝ) * (1 / Y ^ 2)) := by
            rw [mul_pow, one_div (c_d ^ 2 * Y ^ 2), mul_inv, ← one_div, ← one_div]; ring
        _ = _ := by rw [hpow]
    have hsq : ((5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / d ^ 2)) ^ 2 ≤
        (((5 / (2 * Real.pi)) * (Real.exp (5 / 4) * (H : ℝ)) * ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) ^ 2 / (c_d ^ 2) ^ 2) * Y ^ (-(7 / 2 : ℝ)) :=
      (pow_le_pow_left₀ (by positivity) h_in 2).trans_eq (by rw [mul_pow, div_pow, rpow_sq_eq hY_pos.le]; norm_num)
    have hcomb : (1 / Real.pi) * (T_U_star * ((5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) *
        ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) * (1 / d ^ 2)) ^ 2) ≤ C_t2 * Y ^ (-(5 / 2 : ℝ)) := by
      calc _ ≤ (1 / Real.pi) * ((2 * Real.pi * Y) * ((((5 / (2 * Real.pi)) * (Real.exp (5 / 4) * (H : ℝ)) *
              ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) ^ 2 / (c_d ^ 2) ^ 2) * Y ^ (-(7 / 2 : ℝ)))) := by gcongr
        _ = C_t2 * (Y * Y ^ (-(7 / 2 : ℝ))) := by dsimp [C_t2, C_t1]; ring
        _ = C_t2 * Y ^ (-(5 / 2 : ℝ)) := by rw [← Real.rpow_one_add' hY_pos.le (by norm_num)]; norm_num
    exact hcomb.trans (hpow_le (by dsimp [C_t2, C_t1]; positivity)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (by norm_num))
  have hT₀2_le : T₀ + 2 ≤ 3 * Y ^ (3 / 4 : ℝ) := by linarith
  have hC3 : (1 / Real.pi) * (Real.exp ((9 / 8) * B) * (2 * T₀ * (C_rh1 * (T₀ + 2) ^ (1 / 32 : ℝ)) ^ 2 *
      (Real.exp ((9 / 16) * Δ) * Δ) ^ 2)) ≤ ε / 400 := by
    have hExpB98 : Real.exp ((9 / 8) * B) = E_b ^ (9 / 8 : ℝ) * Y ^ (9 / 8 : ℝ) := by
      rw [exp_mul_eq_rpow, hExpB, Real.mul_rpow hEb_pos.le hY_pos.le]
    have hT₀_p : (T₀ + 2) ^ (1 / 32 : ℝ) ≤ (3 : ℝ) ^ (1 / 32 : ℝ) * Y ^ (3 / 128 : ℝ) := by
      calc _ ≤ (3 * Y ^ (3 / 4 : ℝ)) ^ (1 / 32 : ℝ) := Real.rpow_le_rpow (by linarith) hT₀2_le (by norm_num)
        _ = (3 : ℝ) ^ (1 / 32 : ℝ) * Y ^ (3 / 128 : ℝ) := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hY_pos.le]; norm_num
    have hΔe : Real.exp ((9 / 16) * Δ) * Δ ≤ Real.exp (9 / 16) * ((H : ℝ) / Y) :=
      mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hΔ_le hΔ0 (Real.exp_pos _).le
    have hcomb : (1 / Real.pi) * (Real.exp ((9 / 8) * B) * (2 * T₀ * (C_rh1 * (T₀ + 2) ^ (1 / 32 : ℝ)) ^ 2 *
        (Real.exp ((9 / 16) * Δ) * Δ) ^ 2)) ≤ C_t3 * Y ^ (-(5 / 64 : ℝ)) := by
      rw [hExpB98]
      have hsq1 : (C_rh1 * (T₀ + 2) ^ (1 / 32 : ℝ)) ^ 2 ≤ (C_rh1 * (3 : ℝ) ^ (1 / 32 : ℝ)) ^ 2 * Y ^ (3 / 64 : ℝ) :=
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hT₀_p hCrh1.le) 2).trans_eq
          (by rw [← mul_assoc, mul_pow, rpow_sq_eq hY_pos.le]; norm_num)
      have hsq2 : (Real.exp ((9 / 16) * Δ) * Δ) ^ 2 ≤ (Real.exp (9 / 16) * (H : ℝ)) ^ 2 * Y ^ (-(2 : ℝ)) :=
        (pow_le_pow_left₀ (by positivity) hΔe 2).trans_eq
          (by rw [show Real.exp (9 / 16) * ((H : ℝ) / Y) = (Real.exp (9 / 16) * (H : ℝ)) / Y by ring,
                  div_pow, div_eq_mul_inv, inv_sq_eq_rpow hY_pos.le])
      have hpow : Y ^ (9 / 8 : ℝ) * Y ^ (3 / 4 : ℝ) * Y ^ (3 / 64 : ℝ) * Y ^ (-(2 : ℝ)) = Y ^ (-(5 / 64 : ℝ)) := by
        rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; norm_num
      calc _ ≤ (1 / Real.pi) * ((E_b ^ (9 / 8 : ℝ) * Y ^ (9 / 8 : ℝ)) * ((2 * (2 * Y ^ (3 / 4 : ℝ))) *
              ((C_rh1 * (3 : ℝ) ^ (1 / 32 : ℝ)) ^ 2 * Y ^ (3 / 64 : ℝ)) *
              ((Real.exp (9 / 16) * (H : ℝ)) ^ 2 * Y ^ (-(2 : ℝ))))) := by gcongr
        _ = C_t3 * (Y ^ (9 / 8 : ℝ) * Y ^ (3 / 4 : ℝ) * Y ^ (3 / 64 : ℝ) * Y ^ (-(2 : ℝ))) := by dsimp [C_t3]; ring
        _ = C_t3 * Y ^ (-(5 / 64 : ℝ)) := by rw [hpow]
    exact hcomb.trans (hpow_le (by dsimp [C_t3]; positivity)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (by norm_num))
  have hC4 : (1 / Real.pi) * (((1 / (2 * Real.pi)) * (C_rh2 * (T₀ + 2) ^ (1 / 32 : ℝ)) *
      (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * B))) ^ 2 * (1 / (5 * T₀ ^ 5))) ≤ ε / 400 := by
    have hExpB54 : Real.exp ((5 / 4) * B) = E_b ^ (5 / 4 : ℝ) * Y ^ (5 / 4 : ℝ) := by
      rw [exp_mul_eq_rpow, hExpB, Real.mul_rpow hEb_pos.le hY_pos.le]
    have hT₀_p : (T₀ + 2) ^ (1 / 32 : ℝ) ≤ (3 : ℝ) ^ (1 / 32 : ℝ) * Y ^ (3 / 128 : ℝ) := by
      calc _ ≤ (3 * Y ^ (3 / 4 : ℝ)) ^ (1 / 32 : ℝ) := Real.rpow_le_rpow (by linarith) hT₀2_le (by norm_num)
        _ = (3 : ℝ) ^ (1 / 32 : ℝ) * Y ^ (3 / 128 : ℝ) := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hY_pos.le]; norm_num
    have hΔe : Real.exp ((5 / 4) * Δ) * Δ ≤ Real.exp (5 / 4) * ((H : ℝ) / Y) :=
      mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hΔ_le hΔ0 (Real.exp_pos _).le
    have hcomb : (1 / Real.pi) * (((1 / (2 * Real.pi)) * (C_rh2 * (T₀ + 2) ^ (1 / 32 : ℝ)) *
        (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * B))) ^ 2 * (1 / (5 * T₀ ^ 5))) ≤
        C_t4 * Y ^ (-(205 / 64 : ℝ)) := by
      have h_in : (1 / (2 * Real.pi)) * (C_rh2 * (T₀ + 2) ^ (1 / 32 : ℝ)) * (Real.exp ((5 / 4) * Δ) * Δ) *
          ((120 / r ^ 2) * Real.exp ((5 / 4) * B)) ≤
          ((1 / (2 * Real.pi)) * (C_rh2 * (3 : ℝ) ^ (1 / 32 : ℝ)) * (Real.exp (5 / 4) * (H : ℝ)) *
            ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) * Y ^ (35 / 128 : ℝ) := by
        rw [hExpB54]
        have hpow : Y ^ (3 / 128 : ℝ) * (1 / Y) * Y ^ (5 / 4 : ℝ) = Y ^ (35 / 128 : ℝ) := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; norm_num
        calc _ ≤ (1 / (2 * Real.pi)) * (C_rh2 * ((3 : ℝ) ^ (1 / 32 : ℝ) * Y ^ (3 / 128 : ℝ))) *
                (Real.exp (5 / 4) * ((H : ℝ) / Y)) * ((120 / r ^ 2) * (E_b ^ (5 / 4 : ℝ) * Y ^ (5 / 4 : ℝ))) := by gcongr
          _ = ((1 / (2 * Real.pi)) * (C_rh2 * (3 : ℝ) ^ (1 / 32 : ℝ)) * (Real.exp (5 / 4) * (H : ℝ)) *
                ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) * (Y ^ (3 / 128 : ℝ) * (1 / Y) * Y ^ (5 / 4 : ℝ)) := by ring
          _ = _ := by rw [hpow]
      have hsq : ((1 / (2 * Real.pi)) * (C_rh2 * (T₀ + 2) ^ (1 / 32 : ℝ)) * (Real.exp ((5 / 4) * Δ) * Δ) *
          ((120 / r ^ 2) * Real.exp ((5 / 4) * B))) ^ 2 ≤
          ((1 / (2 * Real.pi)) * (C_rh2 * (3 : ℝ) ^ (1 / 32 : ℝ)) * (Real.exp (5 / 4) * (H : ℝ)) *
            ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) ^ 2 * Y ^ (2 * (35 / 128 : ℝ)) :=
        (pow_le_pow_left₀ (by positivity) h_in 2).trans_eq (by rw [mul_pow, rpow_sq_eq hY_pos.le])
      have hT5 : 1 / (5 * T₀ ^ 5) ≤ (1 / 5) * Y ^ (-(15 / 4 : ℝ)) := by
        have h1 : (Y ^ (3 / 4 : ℝ)) ^ 5 ≤ T₀ ^ 5 := pow_le_pow_left₀ (by positivity) hT₀_lo1 5
        rw [← Real.rpow_natCast (Y ^ _), ← Real.rpow_mul hY_pos.le] at h1; norm_num at h1
        rw [Real.rpow_neg hY_pos.le, one_div, ← div_eq_mul_inv]
        exact (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h1 (by norm_num))).trans_eq
          (by rw [mul_inv, ← one_div, ← div_eq_mul_inv])
      have hpow2 : Y ^ (2 * (35 / 128 : ℝ)) * Y ^ (-(15 / 4 : ℝ)) = Y ^ (-(205 / 64 : ℝ)) := by
        rw [← Real.rpow_add hY_pos]; norm_num
      calc _ ≤ (1 / Real.pi) * ((((1 / (2 * Real.pi)) * (C_rh2 * (3 : ℝ) ^ (1 / 32 : ℝ)) * (Real.exp (5 / 4) * (H : ℝ)) *
              ((120 / r ^ 2) * E_b ^ (5 / 4 : ℝ))) ^ 2 * Y ^ (2 * (35 / 128 : ℝ))) * ((1 / 5) * Y ^ (-(15 / 4 : ℝ)))) := by gcongr
        _ = C_t4 * (Y ^ (2 * (35 / 128 : ℝ)) * Y ^ (-(15 / 4 : ℝ))) := by dsimp [C_t4]; ring
        _ = C_t4 * Y ^ (-(205 / 64 : ℝ)) := by rw [hpow2]
    exact hcomb.trans (hpow_le (by dsimp [C_t4]; positivity)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) (by norm_num))
  have hC5 : (1 / Real.pi) * (Real.exp ((5 / 2) * B) * (Real.exp ((5 / 4) * Δ) * Δ) ^ 2 *
      (25 * (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3) / (2 * T₀ ^ 2)) ≤ ε / 400 := by
    have hExpB52 : Real.exp ((5 / 2) * B) = E_b ^ (5 / 2 : ℝ) * Y ^ (5 / 2 : ℝ) := by
      rw [exp_mul_eq_rpow, hExpB, Real.mul_rpow hEb_pos.le hY_pos.le]
    have hΔe : (Real.exp ((5 / 4) * Δ) * Δ) ^ 2 ≤ (Real.exp (5 / 4) * (H : ℝ)) ^ 2 * Y ^ (-(2 : ℝ)) := by
      have h1 := mul_le_mul (Real.exp_le_exp.mpr (by linarith : (5 / 4) * Δ ≤ 5 / 4)) hΔ_le hΔ0 (Real.exp_pos _).le
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq
        (by rw [show Real.exp (5 / 4) * ((H : ℝ) / Y) = (Real.exp (5 / 4) * (H : ℝ)) / Y by ring,
                div_pow, div_eq_mul_inv, inv_sq_eq_rpow hY_pos.le])
    have hT2 : Y ^ (3 / 2 : ℝ) ≤ T₀ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hT₀_lo1 2
      rwa [rpow_sq_eq hY_pos.le, show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num] at this
    have hcomb : (1 / Real.pi) * (Real.exp ((5 / 2) * B) * (Real.exp ((5 / 4) * Δ) * Δ) ^ 2 *
        (25 * (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3) / (2 * T₀ ^ 2)) ≤ C_t5 * Y ^ (-(1 : ℝ)) := by
      rw [hExpB52]
      have hpow : Y ^ (5 / 2 : ℝ) * Y ^ (-(2 : ℝ)) / Y ^ (3 / 2 : ℝ) = Y ^ (-(1 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hY_pos.le, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; norm_num
      calc _ ≤ (1 / Real.pi) * ((E_b ^ (5 / 2 : ℝ) * Y ^ (5 / 2 : ℝ)) * ((Real.exp (5 / 4) * (H : ℝ)) ^ 2 * Y ^ (-(2 : ℝ))) *
              (25 * (Real.exp 4 * 2) ^ 4 * (2 * Real.pi) ^ 3) / (2 * Y ^ (3 / 2 : ℝ))) := by gcongr
        _ = C_t5 * (Y ^ (5 / 2 : ℝ) * Y ^ (-(2 : ℝ)) / Y ^ (3 / 2 : ℝ)) := by dsimp [C_t5]; ring
        _ = C_t5 * Y ^ (-(1 : ℝ)) := by rw [hpow]
    exact hcomb.trans (hpow_le (by dsimp [C_t5]; positivity)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (by norm_num))
  have hC6 : (400 / (2 * Real.pi ^ 2 * (2 * (c_L : ℝ) - 1))) * (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ (2 * c_L) *
      (T_U' / (2 * Real.pi * Real.exp A)) ^ (2 * c_L - 1) ≤ ε / 400 := by
    have hfac : (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ (2 * c_L) ≤ Real.exp 1 := by
      have h1 : (c_L : ℝ) ^ 2 / T₀ ^ 2 ≤ 1 / (2 * (c_L : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hc4 : 4 * (c_L : ℝ) ^ 4 ≤ T₀ ^ 2 := by
          calc 4 * (c_L : ℝ) ^ 4 = (2 * (c_L : ℝ) ^ 2) ^ 2 := by ring
            _ ≤ T₀ ^ 2 := pow_le_pow_left₀ (by positivity) hT₀_2cL2 2
        have h2c : (2 : ℝ) ≤ 4 * (c_L : ℝ) := by linarith
        have h3 : (c_L : ℝ) ^ 2 * (2 * (c_L : ℝ)) ≤ 4 * (c_L : ℝ) ^ 4 := by
          calc (c_L : ℝ) ^ 2 * (2 * (c_L : ℝ)) = (c_L : ℝ) ^ 3 * 2 := by ring
            _ ≤ (c_L : ℝ) ^ 3 * (4 * (c_L : ℝ)) := mul_le_mul_of_nonneg_left h2c (by positivity)
            _ = 4 * (c_L : ℝ) ^ 4 := by ring
        linarith
      have h2 : 1 + (c_L : ℝ) ^ 2 / T₀ ^ 2 ≤ Real.exp (1 / (2 * (c_L : ℝ))) :=
        (by linarith : 1 + (c_L : ℝ) ^ 2 / T₀ ^ 2 ≤ 1 + 1 / (2 * (c_L : ℝ))).trans (by linarith [Real.add_one_le_exp (1 / (2 * (c_L : ℝ)))])
      calc _ ≤ (Real.exp (1 / (2 * (c_L : ℝ)))) ^ (2 * c_L) := pow_le_pow_left₀ (by positivity) h2 _
        _ = Real.exp (((2 * c_L : ℕ) : ℝ) * (1 / (2 * (c_L : ℝ)))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by push_cast; congr 1; field_simp [(by linarith : (c_L : ℝ) ≠ 0)]
    have hrat : (T_U' / (2 * Real.pi * Real.exp A)) ^ (2 * c_L - 1) ≤
        Real.exp (-((2 * c_L - 1 : ℕ) : ℝ) * ((3 / 8) * ε₁)) := by
      calc _ ≤ (Real.exp (-(3 / 8) * ε₁)) ^ (2 * c_L - 1) := pow_le_pow_left₀ (div_nonneg (by linarith) (by positivity)) hTU'_ratio _
        _ = Real.exp (((2 * c_L - 1 : ℕ) : ℝ) * (-(3 / 8) * ε₁)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((2 * c_L - 1 : ℕ) : ℝ) * ((3 / 8) * ε₁)) := by congr 1; ring
    have h2c1_pos : (0 : ℝ) < 2 * (c_L : ℝ) - 1 := by linarith
    have hstep1 : (400 / (2 * Real.pi ^ 2 * (2 * (c_L : ℝ) - 1))) * (1 + (c_L : ℝ) ^ 2 / T₀ ^ 2) ^ (2 * c_L) *
        (T_U' / (2 * Real.pi * Real.exp A)) ^ (2 * c_L - 1) ≤
        (400 / (2 * Real.pi ^ 2 * (2 * (c_L : ℝ) - 1))) * Real.exp 1 *
        Real.exp (-((2 * c_L - 1 : ℕ) : ℝ) * ((3 / 8) * ε₁)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfac (by positivity)) hrat
        (pow_nonneg (div_nonneg (by linarith) (by positivity)) _) (by positivity)
    exact hstep1.trans hleft_base
  have hC7 : C_top * T_U_star * M₁ ^ 2 * Real.exp ((5 / 2 : ℝ) * B) / (T_U' ^ 2 * r ^ 4 * d ^ 6) ≤ ε / 400 := by
    have hExpB52 : Real.exp ((5 / 2) * B) = E_b ^ (5 / 2 : ℝ) * Y ^ (5 / 2 : ℝ) := by
      rw [exp_mul_eq_rpow, hExpB, Real.mul_rpow hEb_pos.le hY_pos.le]
    have hM12 : M₁ ^ 2 = (max 5 (C_cap * c_U ^ (1 / 16 : ℝ))) ^ 2 * Y ^ (1 / 8 : ℝ) := by
      dsimp [M₁]; rw [mul_pow, rpow_sq_eq hY_pos.le]; norm_num
    have hcomb : C_top * T_U_star * M₁ ^ 2 * Real.exp ((5 / 2 : ℝ) * B) / (T_U' ^ 2 * r ^ 4 * d ^ 6) ≤
        C_t7 * Y ^ (-(35 / 8 : ℝ)) := by
      rw [hExpB52, hM12]
      have hpow : Y * Y ^ (1 / 8 : ℝ) * Y ^ (5 / 2 : ℝ) / (Y ^ 2 * Y ^ 6) = Y ^ (-(35 / 8 : ℝ)) := by
        rw [div_eq_mul_inv, show Y ^ 2 * Y ^ 6 = Y ^ (8 : ℕ) by ring, ← Real.rpow_natCast Y 8,
            ← Real.rpow_neg hY_pos.le, ← Real.rpow_one_add' hY_pos.le (by norm_num),
            ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; norm_num
      calc _ ≤ C_top * (2 * Real.pi * Y) * ((max 5 (C_cap * c_U ^ (1 / 16 : ℝ))) ^ 2 * Y ^ (1 / 8 : ℝ)) *
              (E_b ^ (5 / 2 : ℝ) * Y ^ (5 / 2 : ℝ)) / ((c_U * Y) ^ 2 * r ^ 4 * (c_d * Y) ^ 6) := by gcongr
        _ = C_t7 * (Y * Y ^ (1 / 8 : ℝ) * Y ^ (5 / 2 : ℝ) / (Y ^ 2 * Y ^ 6)) := by
            dsimp [C_t7]; field_simp
        _ = C_t7 * Y ^ (-(35 / 8 : ℝ)) := by rw [hpow]
    exact hcomb.trans (hpow_le (by dsimp [C_t7, C_top]; positivity)
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) (by norm_num))
  have hC8 : C_lo * (B - A) * M₀ ^ 2 * Real.exp ((9 / 8 : ℝ) * B) / T₀ ^ 2 ≤ ε / 400 := by
    have hExpB98 : Real.exp ((9 / 8) * B) = E_b ^ (9 / 8 : ℝ) * Y ^ (9 / 8 : ℝ) := by
      rw [exp_mul_eq_rpow, hExpB, Real.mul_rpow hEb_pos.le hY_pos.le]
    have hM02 : M₀ ^ 2 = (max 5 C_cap) ^ 2 * Y ^ (3 / 32 : ℝ) := by
      dsimp [M₀]; rw [mul_pow, rpow_sq_eq hY_pos.le]; norm_num
    have hT2 : Y ^ (3 / 2 : ℝ) ≤ T₀ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hT₀_lo1 2
      rwa [rpow_sq_eq hY_pos.le, show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num] at this
    have hcomb : C_lo * (B - A) * M₀ ^ 2 * Real.exp ((9 / 8 : ℝ) * B) / T₀ ^ 2 ≤ C_t8 * Y ^ (-(9 / 32 : ℝ)) := by
      rw [hBA_eq, hExpB98, hM02]
      have hpow : Y ^ (3 / 32 : ℝ) * Y ^ (9 / 8 : ℝ) / Y ^ (3 / 2 : ℝ) = Y ^ (-(9 / 32 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hY_pos.le, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; norm_num
      calc _ ≤ C_lo * (η + 4 * r) * ((max 5 C_cap) ^ 2 * Y ^ (3 / 32 : ℝ)) * (E_b ^ (9 / 8 : ℝ) * Y ^ (9 / 8 : ℝ)) / Y ^ (3 / 2 : ℝ) := by gcongr
        _ = C_t8 * (Y ^ (3 / 32 : ℝ) * Y ^ (9 / 8 : ℝ) / Y ^ (3 / 2 : ℝ)) := by dsimp [C_t8]; ring
        _ = C_t8 * Y ^ (-(9 / 32 : ℝ)) := by rw [hpow]
    exact hcomb.trans (hpow_le (by dsimp [C_t8, C_lo]; positivity)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (by norm_num))
  have hC9 : C_mir * (B - A) * M₀ ^ 2 * Real.exp B / T₀ ^ 2 ≤ ε / 400 := by
    have hM02 : M₀ ^ 2 = (max 5 C_cap) ^ 2 * Y ^ (3 / 32 : ℝ) := by
      dsimp [M₀]; rw [mul_pow, rpow_sq_eq hY_pos.le]; norm_num
    have hT2 : Y ^ (3 / 2 : ℝ) ≤ T₀ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hT₀_lo1 2
      rwa [rpow_sq_eq hY_pos.le, show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num] at this
    have hcomb : C_mir * (B - A) * M₀ ^ 2 * Real.exp B / T₀ ^ 2 ≤ C_t9 * Y ^ (-(13 / 32 : ℝ)) := by
      rw [hBA_eq, hExpB, hM02]
      have hpow : Y ^ (3 / 32 : ℝ) * Y / Y ^ (3 / 2 : ℝ) = Y ^ (-(13 / 32 : ℝ)) := by
        rw [div_eq_mul_inv, mul_comm (Y ^ (3 / 32 : ℝ)) Y, ← Real.rpow_one_add' hY_pos.le (by norm_num),
            ← Real.rpow_neg hY_pos.le, ← Real.rpow_add hY_pos]; norm_num
      calc _ ≤ C_mir * (η + 4 * r) * ((max 5 C_cap) ^ 2 * Y ^ (3 / 32 : ℝ)) * (E_b * Y) / Y ^ (3 / 2 : ℝ) := by gcongr
        _ = C_t9 * (Y ^ (3 / 32 : ℝ) * Y / Y ^ (3 / 2 : ℝ)) := by dsimp [C_t9]; ring
        _ = C_t9 * Y ^ (-(13 / 32 : ℝ)) := by rw [hpow]
    exact hcomb.trans (hpow_le (by dsimp [C_t9, C_mir]; positivity)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (by norm_num))
  have hΔ_pos : 0 < Δ := Real.log_pos (by linarith [show (0 : ℝ) < (H : ℝ) / Real.exp a by positivity])
  exact macro_low_freq_l2_from_contour hRH c_L hcL2 hΔ_pos hΔ1 hr h2r_BA hA0 hTU_pos.le hd_pos hgap hT₀12 hTT
    hT₀_lo_cap hT₀_hi_cap hTU'_hi_cap hM₀_ge5 hM₁_ge5 hε hζ_T₀ hζ_TU' hbd_T₀ hbd_TU' hcfg
    hC1 hC2 (hv_bd hΔ0 hr h2r_BA (by linarith) hTU_pos.le) hC3
    (hb_bd hΔ0 hr h2r_BA hB0 (by linarith) hTU_pos.le) hC4 hC5 hC6 hC7 hC8 hC9 hbox_bd

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: under `RiemannHypothesis ∧ ZeroHardGapStrictPureAH`, `macro_low_freq_l2_eventually_le`
instantiates cleanly at `H = 2, η = 1/100, r = 1/500, ε₁ = 1/20, ε = 1/100`. -/
example (hRH : RiemannHypothesis) (hAH : ZeroHardGapStrictPureAH) :
    ∃ a₀ : ℝ, ∀ a : ℝ, a₀ ≤ a →
      (1 / Real.pi) * ∫ t in (0 : ℝ)..(2 * Real.pi * Real.exp (-(1 / 20 : ℝ)) * Real.exp a),
        ‖∫ y in (a - 2 * (1 / 500 : ℝ))..(a + (1 / 100 : ℝ) + 2 * (1 / 500 : ℝ)),
          (macroBump (a - 2 * (1 / 500 : ℝ)) (a + (1 / 100 : ℝ) + 2 * (1 / 500 : ℝ)) (1 / 500 : ℝ) y : ℂ) *
            (mobiusMultSum (Real.log (1 + ((2 : ℕ) : ℝ) / Real.exp a)) y : ℂ) *
            Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2 ≤ 1 / 100 :=
  macro_low_freq_l2_eventually_le hRH hAH (H := 2) (by omega) (η := 1 / 100) (r := 1 / 500)
    (ε₁ := 1 / 20) (ε := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ZeroHardGapAH.ParityPerron
