/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.LowFreqContourVanishing
import ZeroHardGapAH.ParityPerron.MacroBandMicroUV
import ZeroHardGapAH.ParityPerron.MicroMacroLowFreq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Macro-Band `L²` Upper Bound `(2 / π² + ε) η`

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
Assembles `SmoothBumps`, `ExactPlancherelAndChi`, `MicroMacroLowFreq`, `LowFreqContourVanishing`,
and `MacroBandMicroUV` at the optimal shrinking micro-band scale `δ ~ Y^{-7/10}` (so every error
term decays at least as `O(Y^{-1/2}) → 0`) to prove `macro_band_mult_l2_eventually_le`:

  Under `RiemannHypothesis` and `ZeroHardGapStrictPureAH`, for every `H ≥ 1` and `ε > 0`, there
  exists `η_max > 0` such that for every `0 < η ≤ η_max`, there exists `a₀ : ℝ` such that for ALL
  `a ≥ a₀`, with `Δ = log (1 + H / e^a)`:
    `∫ y in a..(a + η), (mobiusMultSum Δ y)² ≤ (2 / π² + ε) * η`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open MeasureTheory Real Set Filter

namespace ZeroHardGapAH.ParityPerron

noncomputable section

private lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  have h1 : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := by
    by_cases h : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree h, abs_pow, abs_neg, abs_one, one_pow]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  exact_mod_cast h1

private lemma setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {S : Set ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    IntegrableOn (fun y => ∑ i ∈ s, f i y) S volume ∧
      ∫ y in S, (∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y in S, f i y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : IntegrableOn (f a) S volume := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, IntegrableOn (f i) S volume := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hint_s, hsum_s⟩ := ih hfs
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]; exact hfa.add hint_s
    · simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add hfa hint_s, hsum_s]

set_option maxHeartbeats 800000 in
/-- **Macro-Band `L²` Upper Bound `(2 / π² + ε) η` (`macro_band_mult_l2_eventually_le`):**
Under `RiemannHypothesis` and `ZeroHardGapStrictPureAH` (ZERO Hard-Gap, ZERO Chowla, ZERO `TT25`,
ZERO fake `h_toep_ub`), for every `H ≥ 1` and `ε > 0`, there exists `η_max > 0` such that for
every `0 < η ≤ η_max`, there exists `a₀ : ℝ` such that for ALL `a ≥ a₀`, with
`Δ = log (1 + H / e^a)`, `∫ y in a..(a + η), (mobiusMultSum Δ y)² ≤ (2 / π² + ε) * η`! -/
theorem macro_band_mult_l2_eventually_le (hRH : RiemannHypothesis) (hAH : ZeroHardGapStrictPureAH)
    {H : ℕ} (hH : 1 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ η_max : ℝ, 0 < η_max ∧
      ∀ {η : ℝ}, 0 < η → η ≤ η_max →
        ∃ a₀ : ℝ, ∀ a : ℝ, a₀ ≤ a →
          let Δ : ℝ := Real.log (1 + (H : ℝ) / Real.exp a)
          ∫ y in a..(a + η), (mobiusMultSum Δ y) ^ 2 ≤ (2 / Real.pi ^ 2 + ε) * η := by
  obtain ⟨C_mv, hCmv, huv_sum_thm⟩ := macro_band_micro_uv_sum_le
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  set α : ℝ := min (ε' / 40) (1 / 4)
  have hα_pos : 0 < α := lt_min (by positivity) (by norm_num)
  have hα_le4 : α ≤ 1 / 4 := min_le_right _ _
  have hα_leε : α ≤ ε' / 40 := min_le_left _ _
  set ε₁ : ℝ := min (ε' / 80) (1 / 16)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_16 : ε₁ ≤ 1 / 16 := min_le_right _ _
  have hε₁_leε : ε₁ ≤ ε' / 80 := min_le_left _ _
  set η_max : ℝ := min (ε₁ / 4) (ε' / 80)
  have hηmax_pos : 0 < η_max := lt_min (by positivity) (by positivity)
  set κ : ℝ := Real.exp (-2 * ε₁)
  have hκ_pos : 0 < κ := Real.exp_pos _
  set M : ℕ := Nat.ceil (400 * (1 + C_mv) / ε') + 2
  have hM1 : 1 ≤ M := by omega
  have hM_ge : 400 * (1 + C_mv) / ε' ≤ (M : ℝ) := by
    have := Nat.le_ceil (400 * (1 + C_mv) / ε'); dsimp [M]; push_cast; linarith
  refine ⟨η_max, hηmax_pos, ?_⟩
  intro η hη hη_max
  have hη_ε₁ : η ≤ ε₁ / 4 := hη_max.trans (min_le_left _ _)
  have hη_ε' : η ≤ ε' / 80 := hη_max.trans (min_le_right _ _)
  have hη_64 : η ≤ 1 / 64 := by linarith
  set r : ℝ := min (η / 4) (ε₁ / 16)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have h4r : 4 * r ≤ η := by linarith [min_le_left (η / 4) (ε₁ / 16)]
  have h2r_ε₁ : 2 * r ≤ ε₁ / 8 := by linarith [min_le_right (η / 4) (ε₁ / 16)]
  obtain ⟨a_lf, ha_lf⟩ := macro_low_freq_l2_eventually_le hRH hAH hH hη hr_pos h4r hε₁_pos h2r_ε₁
    (by positivity : 0 < ε' * η / 16)
  set c_gap : ℝ := 2 * Real.pi * (Real.exp (-ε₁) - Real.exp (-(3 / 2) * ε₁))
  have hcg_pos : 0 < c_gap := by
    have : Real.exp (-(3 / 2) * ε₁) < Real.exp (-ε₁) := Real.exp_lt_exp.mpr (by linarith)
    dsimp [c_gap]; nlinarith [Real.pi_pos]
  set c_pad : ℝ := Real.exp (ε₁ / 2) - Real.exp (ε₁ / 4)
  have hcp_pos : 0 < c_pad := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  set C_tail : ℝ := (1 + 1 / α) * (2 * η * (2 * Real.pi) / (2 * Real.pi ^ 2)) *
    ((1200 * 4) ^ 2 * (2 / (5 * c_gap ^ 5))) * (2 * η * (2 * (H : ℝ) + 1) ^ 2)
  set C_ph : ℝ := (1 + α) * (1 + 1 / α) * (2 * (M : ℝ) * 2 * 10 * 5 ^ 4) * (4 * η + 1)
  set C_uv_err : ℝ := ((1 + 1 / α) / Real.pi) *
    (4 / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) +
      4 * C_mv * (4 * Real.pi) / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) ^ 2) *
    (2 * (32 * (1 + (H : ℝ))) * (8 * (H : ℝ)) ^ 2) * (2 * η)
  set C_sqf_err : ℝ := ((1 + α) ^ 2 / (3 * κ ^ 2 * Real.exp (-η)) +
    (1 + α) * (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / Real.exp (-η)) *
    (1 + 20 + 2)
  set C_del_err : ℝ := ((1 + α) ^ 2 / (3 * κ ^ 2 * Real.exp (-η))) * (6 / Real.pi ^ 2) * 5
  set C_tot : ℝ := C_tail + C_ph + C_uv_err + C_sqf_err + C_del_err + 1
  have hCtot_pos : 0 < C_tot := by
    have : 0 ≤ C_tail := by dsimp [C_tail]; positivity
    have : 0 ≤ C_ph := by dsimp [C_ph]; positivity
    have : 0 ≤ C_uv_err := by dsimp [C_uv_err]; positivity
    have : 0 ≤ C_sqf_err := by dsimp [C_sqf_err]; positivity
    have : 0 ≤ C_del_err := by dsimp [C_del_err]; positivity
    dsimp [C_tot]; linarith
  set Y_req1 : ℝ := max (max 1024 (4 * (H : ℝ))) (max (1 / c_pad) ((5 / η) ^ 2))
  set Y_req2 : ℝ := max ((1 / r) ^ 2) (max (16 ^ 4) ((8 * C_tot / (ε' * η)) ^ 2))
  set Y_req : ℝ := max Y_req1 Y_req2
  have hYreq_pos : 0 < Y_req := by
    have : (1024 : ℝ) ≤ Y_req1 := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith [le_max_left Y_req1 Y_req2]
  refine ⟨max (max a_lf 1) (Real.log Y_req), ?_⟩
  intro a ha Δ
  set Y : ℝ := Real.exp a
  have ha_lf' : a_lf ≤ a := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ha)
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha)
  have hY_ge : Y_req ≤ Y := by
    have hlog : Real.log Y_req ≤ a := (le_max_right _ _).trans ha
    rw [← Real.exp_log hYreq_pos]; exact Real.exp_le_exp.mpr hlog
  have hY1024 : 1024 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hY_ge)
  have hY_pos : 0 < Y := by linarith
  have hY_ge1 : 1 ≤ Y := by linarith
  have hYH : 4 * (H : ℝ) ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hY_ge)
  have hYpad : 1 / c_pad ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hY_ge)
  have hY16 : (16 : ℝ) ^ 4 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hY_ge)
  have hΔ_pos : 0 < Δ := Real.log_pos (by linarith only [show (0 : ℝ) < (H : ℝ) / Real.exp a by positivity])
  set K : ℕ := Nat.ceil (η * Y ^ (7 / 10 : ℝ)) + 4
  have hK4 : 4 ≤ K := by omega
  have hK2 : 2 ≤ K := by omega
  have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - 1 by omega)
  have hKm1_ge : η * Y ^ (7 / 10 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (η * Y ^ (7 / 10 : ℝ)) ≤ K - 1))
  have h5η : 5 ≤ η * Y ^ (7 / 10 : ℝ) := by
    have h1 : (5 / η) ^ 2 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hY_ge)
    have h2 : 5 / η ≤ Y ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show (5 / η) ^ 2 = (5 / η) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (by positivity),
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h; exact h
    have h3 := (div_le_iff₀ hη).mp (h2.trans (Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num : (1 / 2 : ℝ) ≤ 7 / 10)))
    rwa [mul_comm] at h3
  have hK_le : (K : ℝ) ≤ 2 * η * Y ^ (7 / 10 : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ η * Y ^ (7 / 10 : ℝ) by positivity)
    dsimp [K]; push_cast; linarith only [hlt, h5η]
  have hKm1_le : ((K - 1 : ℕ) : ℝ) ≤ 2 * η * Y ^ (7 / 10 : ℝ) :=
    (by exact_mod_cast (by omega : K - 1 ≤ K) : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ)).trans hK_le
  set δ : ℝ := η / ((K - 1 : ℕ) : ℝ)
  have hδ_pos : 0 < δ := div_pos hη hKm1_pos
  have hδ_le_pow : δ ≤ Y ^ (-(7 / 10 : ℝ)) := by
    dsimp [δ]
    rw [Real.rpow_neg hY_pos.le, div_le_iff₀ hKm1_pos, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hY_pos _)]
    exact hKm1_ge
  have hδ_ge_pow : (1 / 2) * Y ^ (-(7 / 10 : ℝ)) ≤ δ := by
    dsimp [δ]
    rw [Real.rpow_neg hY_pos.le, le_div_iff₀ hKm1_pos]
    have h1 := mul_le_mul_of_nonneg_left hKm1_le (by positivity : 0 ≤ (1 / 2) * (Y ^ (7 / 10 : ℝ))⁻¹)
    have h2 : (1 / 2) * (Y ^ (7 / 10 : ℝ))⁻¹ * (2 * η * Y ^ (7 / 10 : ℝ)) = η := by
      field_simp [(Real.rpow_pos_of_pos hY_pos _).ne']
    linarith only [h1, h2]
  have hδ_le_r : δ ≤ r := by
    have h1 : (1 / r) ^ 2 ≤ Y := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hY_ge)
    have h2 : 1 / r ≤ Y ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show (1 / r) ^ 2 = (1 / r) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (by positivity),
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h; exact h
    have h3 : 1 / r ≤ Y ^ (7 / 10 : ℝ) := h2.trans (Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num))
    have h4 : Y ^ (-(7 / 10 : ℝ)) ≤ r := by
      rw [Real.rpow_neg hY_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hY_pos _) hr_pos]
      simpa only [one_div] using h3
    exact hδ_le_pow.trans h4
  have hδ_le_η : δ ≤ η := hδ_le_r.trans (by linarith only [h4r, hr_pos])
  set y0 : ℝ := a - δ
  set A : ℝ := a - 2 * r
  set B : ℝ := a + η + 2 * r
  set T_U : ℝ := 2 * Real.pi * Real.exp (-(3 / 2) * ε₁) * Y
  set T_U_star : ℝ := 2 * Real.pi * Real.exp (-ε₁) * Y
  have hTU_pos : 0 < T_U := by positivity
  have hTU_lt : T_U < T_U_star := by
    have hlt : Real.exp (-(3 / 2) * ε₁) < Real.exp (-ε₁) := Real.exp_lt_exp.mpr (by linarith only [hε₁_pos])
    dsimp [T_U, T_U_star]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt (by positivity)) hY_pos
  have hTU_gap : T_U_star - T_U = c_gap * Y := by dsimp [T_U_star, T_U, c_gap]; ring
  have hb_eq : a + η = a + ((K - 1 : ℕ) : ℝ) * δ := by dsimp [δ]; rw [mul_div_cancel₀ _ hKm1_pos.ne']
  -- Uniform bound `|mobiusMultSum Δ y| ≤ 2 H + 1` on `[A, B]`
  have hS_bd : ∀ y ∈ Set.Icc A B, |mobiusMultSum Δ y| ≤ 2 * (H : ℝ) + 1 := fun y hy => by
    unfold mobiusMultSum
    have h1 : |∑ n ∈ Finset.Ioc (Nat.floor (Real.exp y)) (Nat.floor (Real.exp (y + Δ))), (ArithmeticFunction.moebius n : ℝ)| ≤
        ((Nat.floor (Real.exp (y + Δ)) - Nat.floor (Real.exp y) : ℕ) : ℝ) := by
      calc _ ≤ ∑ n ∈ Finset.Ioc (Nat.floor (Real.exp y)) (Nat.floor (Real.exp (y + Δ))), |(ArithmeticFunction.moebius n : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ioc (Nat.floor (Real.exp y)) (Nat.floor (Real.exp (y + Δ))), (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => abs_moebius_le_one n
        _ = ((Nat.floor (Real.exp (y + Δ)) - Nat.floor (Real.exp y) : ℕ) : ℝ) := by simp
    have hfl_le : Nat.floor (Real.exp y) ≤ Nat.floor (Real.exp (y + Δ)) :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by linarith only [hΔ_pos]))
    have hdiff : ((Nat.floor (Real.exp (y + Δ)) - Nat.floor (Real.exp y) : ℕ) : ℝ) ≤
        Real.exp (y + Δ) - Real.exp y + 1 := by
      rw [Nat.cast_sub hfl_le]; linarith only [Nat.floor_le (Real.exp_pos (y + Δ)).le, Nat.lt_floor_add_one (Real.exp y)]
    have hexp_diff : Real.exp (y + Δ) - Real.exp y = Real.exp y * ((H : ℝ) / Y) := by
      rw [Real.exp_add, show Real.exp Δ = 1 + (H : ℝ) / Y from
        Real.exp_log (by linarith only [show (0 : ℝ) < (H : ℝ) / Y by positivity])]; ring
    have hexp_y : Real.exp y ≤ 2 * Y := by
      have h2 : Real.exp (η + 2 * r) ≤ 2 :=
        (exp_le_one_add_two_sq (by positivity) (by linarith only [hη_64, h4r])).trans (by nlinarith only [hη, hη_64, hr_pos, h4r])
      calc Real.exp y ≤ Real.exp B := Real.exp_le_exp.mpr hy.2
        _ = Real.exp (η + 2 * r) * Y := by dsimp [B, Y]; rw [show a + η + 2 * r = (η + 2 * r) + a by ring, Real.exp_add]
        _ ≤ 2 * Y := mul_le_mul_of_nonneg_right h2 hY_pos.le
    have hprod : Real.exp y * ((H : ℝ) / Y) ≤ 2 * (H : ℝ) := by
      calc Real.exp y * ((H : ℝ) / Y) ≤ (2 * Y) * ((H : ℝ) / Y) := mul_le_mul_of_nonneg_right hexp_y (by positivity)
        _ = 2 * (H : ℝ) := by field_simp [hY_pos.ne']
    linarith only [h1, hdiff, hexp_diff, hprod]
  -- Step 1: Partition `∫_a^{a+η} S(y)² ≤ ∑_{j < K} ∫_{a_j}^{b_j} (ψ_j S)²` & split via exact Plancherel!
  let F_mic : ℕ → ℝ → ℂ := fun j t =>
    ∫ y in (y0 + (j : ℝ) * δ)..(y0 + ((j + 2 : ℕ) : ℝ) * δ),
      (microBump y0 δ j y : ℂ) * (mobiusMultSum Δ y : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))
  have hpart_le : ∫ y in a..(a + η), (mobiusMultSum Δ y) ^ 2 ≤
      ∑ j ∈ Finset.range K, ∫ y in (y0 + (j : ℝ) * δ)..(y0 + ((j + 2 : ℕ) : ℝ) * δ),
        (microBump y0 δ j y * mobiusMultSum Δ y) ^ 2 := by
    have hpt_eq : ∀ y ∈ Set.uIcc a (a + η),
        (mobiusMultSum Δ y) ^ 2 = ∑ j ∈ Finset.range K, (microBump y0 δ j y * mobiusMultSum Δ y) ^ 2 := fun y hy => by
      rw [Set.uIcc_of_le (by linarith only [hη] : a ≤ a + η)] at hy
      have hK_eq : y0 + (K : ℝ) * δ = a + η := by
        dsimp [y0]; rw [hb_eq, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring
      have h1 := sum_sq_microBump_eq_one (y0 := y0) (y := y) hδ_pos hK2 (by dsimp [y0]; linarith only [hy.1]) (by rw [hK_eq]; exact hy.2)
      calc (mobiusMultSum Δ y) ^ 2 = 1 * (mobiusMultSum Δ y) ^ 2 := (one_mul _).symm
        _ = (∑ j ∈ Finset.range K, (microBump y0 δ j y) ^ 2) * (mobiusMultSum Δ y) ^ 2 := by rw [h1]
        _ = ∑ j ∈ Finset.range K, (microBump y0 δ j y * mobiusMultSum Δ y) ^ 2 := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have hint_j : ∀ j ∈ Finset.range K,
        IntegrableOn (fun y => (microBump y0 δ j y * mobiusMultSum Δ y) ^ 2) (Set.Ioc a (a + η)) volume := fun j _ =>
      (integrableOn_const (hs := by simp) (C := (2 * (H : ℝ) + 1) ^ 2)).mono'
        (((continuous_microBump hδ_pos j).aestronglyMeasurable.mul
          (measurable_mobiusMultSum Δ).aestronglyMeasurable).pow 2) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
          have hmb := microBump_bounds (y0 := y0) (δ := δ) (j := j) (y := y) hδ_pos
          have hmb2 : (microBump y0 δ j y) ^ 2 ≤ 1 := by nlinarith only [hmb.1, hmb.2]
          have hs2 : (mobiusMultSum Δ y) ^ 2 ≤ (2 * (H : ℝ) + 1) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd y ⟨by dsimp [A]; linarith only [hy.1, hr_pos], by dsimp [B]; linarith only [hy.2, hr_pos]⟩) 2
          calc (microBump y0 δ j y) ^ 2 * (mobiusMultSum Δ y) ^ 2
              ≤ 1 * (2 * (H : ℝ) + 1) ^ 2 := mul_le_mul hmb2 hs2 (sq_nonneg _) zero_le_one
            _ = (2 * (H : ℝ) + 1) ^ 2 := one_mul _)
    rw [intervalIntegral.integral_congr hpt_eq, intervalIntegral.integral_of_le (by linarith only [hη] : a ≤ a + η),
        (setIntegral_finset_sum_aux (Finset.range K) hint_j).2]
    refine Finset.sum_le_sum fun j hj => ?_
    set a_j : ℝ := y0 + (j : ℝ) * δ
    set b_j : ℝ := y0 + ((j + 2 : ℕ) : ℝ) * δ
    have haj_bj : a_j ≤ b_j := by dsimp [a_j, b_j]; push_cast; linarith only [hδ_pos]
    have haj_geA : A ≤ a_j := by dsimp [A, a_j, y0]; linarith only [hδ_le_r, hr_pos, show (0 : ℝ) ≤ (j : ℝ) * δ by positivity]
    have hbj_leB : b_j ≤ B := by
      have hjK : ((j + 2 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show j + 2 ≤ K + 1 by have := Finset.mem_range.mp hj; omega)
      have h1 : ((j + 2 : ℕ) : ℝ) * δ ≤ ((K + 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hjK hδ_pos.le
      have h2 : y0 + ((K + 1 : ℕ) : ℝ) * δ = a + η + δ := by
        dsimp [y0]; rw [hb_eq, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; push_cast; ring
      dsimp [B, b_j]; linarith only [h1, h2, hδ_le_r, hr_pos]
    have hint_AB : IntegrableOn (fun y => (microBump y0 δ j y * mobiusMultSum Δ y) ^ 2) (Set.Ioc A B) volume :=
      (integrableOn_const (hs := by simp) (C := (2 * (H : ℝ) + 1) ^ 2)).mono'
        (((continuous_microBump hδ_pos j).aestronglyMeasurable.mul
          (measurable_mobiusMultSum Δ).aestronglyMeasurable).pow 2) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
          have hmb := microBump_bounds (y0 := y0) (δ := δ) (j := j) (y := y) hδ_pos
          have hmb2 : (microBump y0 δ j y) ^ 2 ≤ 1 := by nlinarith only [hmb.1, hmb.2]
          have hs2 : (mobiusMultSum Δ y) ^ 2 ≤ (2 * (H : ℝ) + 1) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd y ⟨hy.1.le, hy.2⟩) 2
          calc (microBump y0 δ j y) ^ 2 * (mobiusMultSum Δ y) ^ 2
              ≤ 1 * (2 * (H : ℝ) + 1) ^ 2 := mul_le_mul hmb2 hs2 (sq_nonneg _) zero_le_one
            _ = (2 * (H : ℝ) + 1) ^ 2 := one_mul _)
    rw [intervalIntegral.integral_of_le haj_bj]
    have h1 : ∫ y in Set.Ioc a (a + η), (microBump y0 δ j y * mobiusMultSum Δ y) ^ 2 ≤
        ∫ y in Set.Ioc A B, (microBump y0 δ j y * mobiusMultSum Δ y) ^ 2 :=
      MeasureTheory.setIntegral_mono_set hint_AB (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Set.Ioc_subset_Ioc (by dsimp [A]; linarith only [hr_pos]) (by dsimp [B]; linarith only [hr_pos])))
    have h2 : ∫ y in Set.Ioc A B, (microBump y0 δ j y * mobiusMultSum Δ y) ^ 2 =
        ∫ y in Set.Ioc a_j b_j, (microBump y0 δ j y * mobiusMultSum Δ y) ^ 2 :=
      MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (f := fun y => (microBump y0 δ j y * mobiusMultSum Δ y) ^ 2)
        measurableSet_Ioc.nullMeasurableSet (Set.Ioc_subset_Ioc haj_geA hbj_leB) (Eventually.of_forall fun y hy => by
          simp only [Set.mem_sdiff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
          have hout : y ≤ a_j ∨ b_j ≤ y := by rcases hy.2 with h | h; exact Or.inl h; exact Or.inr h.le
          rw [microBump_eq_zero_of_outside hδ_pos j hout, zero_mul, zero_pow two_ne_zero])
    linarith only [h1, h2]
  have hpl_sum : ∑ j ∈ Finset.range K, ∫ y in (y0 + (j : ℝ) * δ)..(y0 + ((j + 2 : ℕ) : ℝ) * δ),
        (microBump y0 δ j y * mobiusMultSum Δ y) ^ 2 =
      (∑ j ∈ Finset.range K, (1 / Real.pi) * (∫ t in (0 : ℝ)..T_U, ‖F_mic j t‖ ^ 2)) +
      (∑ j ∈ Finset.range K, (1 / (2 * Real.pi)) * (∫ t in {t : ℝ | T_U ≤ |t|}, ‖F_mic j t‖ ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    set a_j : ℝ := y0 + (j : ℝ) * δ
    set b_j : ℝ := y0 + ((j + 2 : ℕ) : ℝ) * δ
    have haj_bj : a_j ≤ b_j := by dsimp [a_j, b_j]; push_cast; linarith only [hδ_pos]
    have haj_geA : A ≤ a_j := by dsimp [A, a_j, y0]; linarith only [hδ_le_r, hr_pos, show (0 : ℝ) ≤ (j : ℝ) * δ by positivity]
    have hbj_leB : b_j ≤ B := by
      have hjK : ((j + 2 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show j + 2 ≤ K + 1 by have := Finset.mem_range.mp hj; omega)
      have h1 : ((j + 2 : ℕ) : ℝ) * δ ≤ ((K + 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right hjK hδ_pos.le
      have h2 : y0 + ((K + 1 : ℕ) : ℝ) * δ = a + η + δ := by
        dsimp [y0]; rw [hb_eq, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; push_cast; ring
      dsimp [B, b_j]; linarith only [h1, h2, hδ_le_r, hr_pos]
    have hsplit := (exact_plancherel_freq_split (a := a_j) (b := b_j) (M_f := 2 * (H : ℝ) + 1) (T_U := T_U)
      haj_bj (by positivity) hTU_pos.le (f := fun y => microBump y0 δ j y * mobiusMultSum Δ y)
      ((continuous_microBump hδ_pos j).aestronglyMeasurable.mul (measurable_mobiusMultSum Δ).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        rw [abs_mul]
        have hmb := microBump_bounds (y0 := y0) (δ := δ) (j := j) (y := y) hδ_pos
        rw [abs_of_nonneg hmb.1]
        exact (mul_le_mul hmb.2 (hS_bd y ⟨haj_geA.trans hy.1, hy.2.trans hbj_leB⟩) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))).2
    have hcast : ∀ t : ℝ, (∫ y in a_j..b_j, ((microBump y0 δ j y * mobiusMultSum Δ y : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))) = F_mic j t := fun t =>
      intervalIntegral.integral_congr fun y _ => by push_cast; rfl
    simpa only [hcast] using hsplit
  -- Step 2: Low-frequency sum bound via `micro_to_macro_low_freq_bridge` + `macro_low_freq_l2_eventually_le`!
  have hlf_tot : ∑ j ∈ Finset.range K, (1 / Real.pi) * (∫ t in (0 : ℝ)..T_U, ‖F_mic j t‖ ^ 2) ≤
      (ε' / 8) * η + C_tail * Y ^ (-(1 / 2 : ℝ)) := by
    have hbr := micro_to_macro_low_freq_bridge (a := a) (b := a + η) (r := r) (δ := δ)
      (M_S := 2 * (H : ℝ) + 1) (T_U := T_U) (T_U_star := T_U_star) (α := α) (K := K)
      hδ_pos hδ_le_r hK2 hb_eq (by positivity) hTU_pos hTU_lt hα_pos (S := mobiusMultSum Δ)
      (measurable_mobiusMultSum Δ).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy; exact hS_bd y hy)
    have hlf_mac := ha_lf a ha_lf'
    have hterm1 : (1 + α) * ((1 / Real.pi) * ∫ u in (0 : ℝ)..T_U_star,
        ‖∫ y in A..B, (macroBump A B r y : ℂ) * (mobiusMultSum Δ y : ℂ) *
          Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ)))‖ ^ 2) ≤ (ε' / 8) * η :=
      calc _ ≤ (1 + α) * (ε' * η / 16) := mul_le_mul_of_nonneg_left hlf_mac (by positivity)
        _ ≤ (1 + 1 / 4) * (ε' * η / 16) := mul_le_mul_of_nonneg_right (by linarith only [hα_le4]) (by positivity)
        _ ≤ (ε' / 8) * η := by nlinarith only [hε'_pos, hη]
    have hE_mac : ∫ y in A..B, (macroBump A B r y * mobiusMultSum Δ y) ^ 2 ≤ 2 * η * (2 * (H : ℝ) + 1) ^ 2 := by
      have hAB : A ≤ B := by dsimp [A, B]; linarith only [hη, hr_pos]
      have hBA : B - A ≤ 2 * η := by dsimp [A, B]; linarith only [h4r]
      have hint_m : IntervalIntegrable (fun y => (macroBump A B r y * mobiusMultSum Δ y) ^ 2) volume A B :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB).mpr
          ((integrableOn_const (hs := by simp) (C := (2 * (H : ℝ) + 1) ^ 2)).mono'
            (((continuous_macroBump hr_pos (by dsimp [A, B]; linarith only [hη, hr_pos])).aestronglyMeasurable.mul
              (measurable_mobiusMultSum Δ).aestronglyMeasurable).pow 2) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
              have hmb := macroBump_bounds (a := A) (b := B) (r := r) (y := y) hr_pos (by dsimp [A, B]; linarith only [hη, hr_pos])
              have hmb2 : (macroBump A B r y) ^ 2 ≤ 1 := by nlinarith only [hmb.1, hmb.2]
              have hs2 : (mobiusMultSum Δ y) ^ 2 ≤ (2 * (H : ℝ) + 1) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd y ⟨hy.1.le, hy.2⟩) 2
              calc (macroBump A B r y) ^ 2 * (mobiusMultSum Δ y) ^ 2
                  ≤ 1 * (2 * (H : ℝ) + 1) ^ 2 := mul_le_mul hmb2 hs2 (sq_nonneg _) zero_le_one
                _ = (2 * (H : ℝ) + 1) ^ 2 := one_mul _))
      have hm := intervalIntegral.integral_mono_on hAB hint_m (intervalIntegrable_const (μ := volume))
        (fun y hy => by
          rw [mul_pow]
          have hmb := macroBump_bounds (a := A) (b := B) (r := r) (y := y) hr_pos (by dsimp [A, B]; linarith only [hη, hr_pos])
          have hmb2 : (macroBump A B r y) ^ 2 ≤ 1 := by nlinarith only [hmb.1, hmb.2]
          have hs2 : (mobiusMultSum Δ y) ^ 2 ≤ (2 * (H : ℝ) + 1) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd y hy) 2
          calc (macroBump A B r y) ^ 2 * (mobiusMultSum Δ y) ^ 2
              ≤ 1 * (2 * (H : ℝ) + 1) ^ 2 := mul_le_mul hmb2 hs2 (sq_nonneg _) zero_le_one
            _ = (2 * (H : ℝ) + 1) ^ 2 := one_mul _)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right hBA (by positivity))
    have hδ_inv2 : 1200 / δ ^ 2 ≤ (1200 * 4) * Y ^ (7 / 5 : ℝ) := by
      have h1 : (1 / 4) * Y ^ (-(7 / 5 : ℝ)) ≤ δ ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hδ_ge_pow 2
        rw [mul_pow, ← Real.rpow_natCast (Y ^ _), ← Real.rpow_mul hY_pos.le] at h; norm_num at h; exact h
      rw [div_le_iff₀ (sq_pos_of_pos hδ_pos)]
      calc (1200 : ℝ) = (1200 * 4) * ((1 / 4) * (Y ^ (7 / 5 : ℝ) * Y ^ (-(7 / 5 : ℝ)))) := by
            rw [← Real.rpow_add hY_pos]; norm_num
        _ = (1200 * 4) * Y ^ (7 / 5 : ℝ) * ((1 / 4) * Y ^ (-(7 / 5 : ℝ))) := by ring
        _ ≤ (1200 * 4) * Y ^ (7 / 5 : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hTU_le_2piY : T_U ≤ 2 * Real.pi * Y := by
      have hexp1 : Real.exp (-(3 / 2) * ε₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hε₁_pos])
      calc T_U = (2 * Real.pi * Y) * Real.exp (-(3 / 2) * ε₁) := by dsimp [T_U]; ring
        _ ≤ (2 * Real.pi * Y) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = 2 * Real.pi * Y := mul_one _
    have hterm2 : (1 + 1 / α) * ((K : ℝ) * T_U / (2 * Real.pi ^ 2)) *
        ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5))) *
        (∫ y in A..B, (macroBump A B r y * mobiusMultSum Δ y) ^ 2) ≤ C_tail * Y ^ (-(1 / 2 : ℝ)) := by
      have hδ4 : (1200 / δ ^ 2) ^ 2 ≤ (1200 * 4) ^ 2 * Y ^ (14 / 5 : ℝ) := by
        have h := pow_le_pow_left₀ (by positivity) hδ_inv2 2
        rwa [mul_pow, ← Real.rpow_natCast (Y ^ _), ← Real.rpow_mul hY_pos.le, show (7 / 5 : ℝ) * (2 : ℕ) = 14 / 5 by norm_num] at h
      have hpow : Y ^ (7 / 10 : ℝ) * Y * Y ^ (14 / 5 : ℝ) / Y ^ 5 = Y ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add_one hY_pos.ne', ← Real.rpow_add hY_pos, div_eq_mul_inv,
            show Y ^ (5 : ℕ) = Y ^ (5 : ℝ) by norm_cast, ← Real.rpow_neg hY_pos.le, ← Real.rpow_add hY_pos]
        norm_num
      have hE_nn : 0 ≤ ∫ y in A..B, (macroBump A B r y * mobiusMultSum Δ y) ^ 2 :=
        intervalIntegral.integral_nonneg (by dsimp [A, B]; linarith only [hη, hr_pos]) fun _ _ => sq_nonneg _
      rw [hTU_gap, mul_pow]
      calc _ ≤ (1 + 1 / α) * ((2 * η * Y ^ (7 / 10 : ℝ)) * (2 * Real.pi * Y) / (2 * Real.pi ^ 2)) *
            (((1200 * 4) ^ 2 * Y ^ (14 / 5 : ℝ)) * (2 / (5 * (c_gap ^ 5 * Y ^ 5)))) *
            (2 * η * (2 * (H : ℝ) + 1) ^ 2) := by gcongr
        _ = C_tail * (Y ^ (7 / 10 : ℝ) * Y * Y ^ (14 / 5 : ℝ) / Y ^ 5) := by dsimp [C_tail]; field_simp
        _ = C_tail * Y ^ (-(1 / 2 : ℝ)) := by rw [hpow]
    have hbr' : ∑ j ∈ Finset.range K, (1 / Real.pi) * (∫ t in (0 : ℝ)..T_U, ‖F_mic j t‖ ^ 2) ≤
        (1 + α) * ((1 / Real.pi) * ∫ u in (0 : ℝ)..T_U_star,
          ‖∫ y in A..B, (macroBump A B r y : ℂ) * (mobiusMultSum Δ y : ℂ) *
            Complex.exp (-(Complex.I * (u : ℂ) * (y : ℂ)))‖ ^ 2) +
        (1 + 1 / α) * ((K : ℝ) * T_U / (2 * Real.pi ^ 2)) *
          ((1200 / δ ^ 2) ^ 2 * (2 / (5 * (T_U_star - T_U) ^ 5))) *
          (∫ y in A..B, (macroBump A B r y * mobiusMultSum Δ y) ^ 2) := hbr
    linarith only [hbr', hterm1, hterm2]
  -- Step 3: Summed UV bound from `macro_band_micro_uv_sum_le` + `sqf_Ioc_sum_le`!
  set L_band : ℕ := Nat.floor (Real.exp (a - δ))
  set R_band : ℕ := Nat.floor (Real.exp (a + η + δ))
  have hLR : L_band ≤ R_band := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  set coeff_main : ℝ := (1 + α) ^ 2 / (3 * κ ^ 2 * (Real.exp (-η) * Y)) +
    (1 + α) * (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / (Real.exp (-η) * Y)
  set coeff_ph : ℝ := (1 + α) * (1 + 1 / α) * (2 * (M : ℝ) * 2 * 10 * 5 ^ 4) * Y ^ (-(3 / 2 : ℝ))
  set uv_err_j : ℝ := ((1 + 1 / α) / Real.pi) *
    (4 / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) +
      4 * C_mv * (4 * Real.pi) / (2 * Real.pi * Real.exp (-(3 / 2) * ε₁)) ^ 2) *
    (2 * (32 * (1 + (H : ℝ))) * (8 * (H : ℝ)) ^ 2) * Y ^ (-(6 / 5 : ℝ))
  have huv_sum : ∑ j ∈ Finset.range K, (1 / (2 * Real.pi)) * (∫ t in {t : ℝ | T_U ≤ |t|}, ‖F_mic j t‖ ^ 2) ≤
      (coeff_main + coeff_ph) * (∑ n ∈ Finset.Ioc L_band R_band, (ArithmeticFunction.moebius n : ℝ) ^ 2) +
      (K : ℝ) * uv_err_j :=
    huv_sum_thm hH hη hη_ε₁ hη_64 hε₁_pos hε₁_16 hα_pos hα_le4 hK4 hM1 ha1 hY1024 hYH hYpad hY16 rfl hδ_ge_pow hδ_le_pow hδ_le_η
  have hsqf_bd : ∑ n ∈ Finset.Ioc L_band R_band, (ArithmeticFunction.moebius n : ℝ) ^ 2 ≤
      (Y * (η + 2 * η ^ 2 + 5 * δ) + 1) * (6 / Real.pi ^ 2) + 20 * Real.sqrt Y + 2 := by
    have hdiff : ((R_band - L_band : ℕ) : ℝ) ≤ Y * (η + 2 * η ^ 2 + 5 * δ) + 1 := by
      rw [Nat.cast_sub hLR]
      have hexp_hi : Real.exp (a + η + δ) = Real.exp (η + δ) * Y := by
        dsimp [Y]; rw [show a + η + δ = (η + δ) + a by ring, Real.exp_add]
      have hexp_lo : Real.exp (a - δ) = Real.exp (-δ) * Y := by
        dsimp [Y]; rw [show a - δ = -δ + a by ring, Real.exp_add]
      have hhi : (R_band : ℝ) ≤ Real.exp (η + δ) * Y :=
        (Nat.floor_le (Real.exp_pos (a + η + δ)).le).trans_eq hexp_hi
      have hlo : Real.exp (-δ) * Y - 1 ≤ (L_band : ℝ) := by
        have hfl := Nat.lt_floor_add_one (Real.exp (a - δ))
        dsimp [L_band]; linarith only [hfl, hexp_lo]
      have hexp1 : Real.exp (η + δ) ≤ 1 + (η + δ) + 2 * (η + δ) ^ 2 :=
        exp_le_one_add_two_sq (by positivity) (by linarith only [hη_64, hδ_le_η])
      have hexp2 : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
      have hsub_e : Real.exp (η + δ) - Real.exp (-δ) ≤ η + 2 * η ^ 2 + 5 * δ := by
        have : 2 * (η + δ) ^ 2 ≤ 2 * η ^ 2 + 3 * δ := by nlinarith only [hη, hη_64, hδ_pos, hδ_le_η]
        linarith only [hexp1, hexp2, this]
      have hmulY := mul_le_mul_of_nonneg_right hsub_e hY_pos.le
      linarith only [hhi, hlo, hmulY]
    have hR_le_4Y : (R_band : ℝ) ≤ 4 * Y := by
      have h1 : Real.exp (η + δ) ≤ 4 :=
        (exp_le_one_add_two_sq (by positivity) (by linarith only [hη_64, hδ_le_η])).trans (by nlinarith only [hη, hη_64, hδ_pos, hδ_le_η])
      have hexp_hi : Real.exp (a + η + δ) = Real.exp (η + δ) * Y := by
        dsimp [Y]; rw [show a + η + δ = (η + δ) + a by ring, Real.exp_add]
      exact ((Nat.floor_le (Real.exp_pos (a + η + δ)).le).trans_eq hexp_hi).trans (mul_le_mul_of_nonneg_right h1 hY_pos.le)
    have hsqrtR : Real.sqrt (R_band : ℝ) ≤ 2 * Real.sqrt Y := by
      calc Real.sqrt (R_band : ℝ) ≤ Real.sqrt (4 * Y) := Real.sqrt_le_sqrt hR_le_4Y
        _ = Real.sqrt 4 * Real.sqrt Y := Real.sqrt_mul (by norm_num) Y
        _ = 2 * Real.sqrt Y := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h0 := sqf_Ioc_sum_le hLR
    have h6pi : 0 ≤ (6 : ℝ) / Real.pi ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hdiff h6pi
    linarith only [h0, h1, hsqrtR]
  have hsqf_coarse : ∑ n ∈ Finset.Ioc L_band R_band, (ArithmeticFunction.moebius n : ℝ) ^ 2 ≤ (4 * η + 1) * Y := by
    have h6pi : (6 : ℝ) / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith only [Real.pi_gt_three]
    have hrtY : Real.sqrt Y ≤ Y / 32 := by
      have h32 : (32 : ℝ) ≤ Real.sqrt Y := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]; exact Real.sqrt_le_sqrt (by norm_num; linarith only [hY1024])
      have hsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY_pos.le
      nlinarith only [h32, hsq]
    have hstep1 : (Y * (η + 2 * η ^ 2 + 5 * δ) + 1) * (6 / Real.pi ^ 2) ≤ Y * (η + 2 * η ^ 2 + 5 * δ) + 1 :=
      (mul_le_mul_of_nonneg_left h6pi (by positivity)).trans (mul_one _).le
    have hstep2 : η + 2 * η ^ 2 + 5 * δ ≤ 4 * η + 1 / 4 := by nlinarith only [hη, hη_64, hδ_pos, hδ_le_η]
    have hstep3 := mul_le_mul_of_nonneg_left hstep2 hY_pos.le
    linarith only [hsqf_bd, hstep1, hstep3, hrtY, hY1024]
  have hph_tot : coeff_ph * (∑ n ∈ Finset.Ioc L_band R_band, (ArithmeticFunction.moebius n : ℝ) ^ 2) ≤ C_ph * Y ^ (-(1 / 2 : ℝ)) := by
    have hpow : Y ^ (-(3 / 2 : ℝ)) * Y = Y ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add_one hY_pos.ne']; norm_num
    calc _ ≤ coeff_ph * ((4 * η + 1) * Y) := mul_le_mul_of_nonneg_left hsqf_coarse (by dsimp [coeff_ph]; positivity)
      _ = C_ph * (Y ^ (-(3 / 2 : ℝ)) * Y) := by dsimp [coeff_ph, C_ph]; ring
      _ = C_ph * Y ^ (-(1 / 2 : ℝ)) := by rw [hpow]
  have huv_err_tot : (K : ℝ) * uv_err_j ≤ C_uv_err * Y ^ (-(1 / 2 : ℝ)) := by
    have hpow : Y ^ (7 / 10 : ℝ) * Y ^ (-(6 / 5 : ℝ)) = Y ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hY_pos]; norm_num
    calc _ ≤ (2 * η * Y ^ (7 / 10 : ℝ)) * uv_err_j := mul_le_mul_of_nonneg_right hK_le (by dsimp [uv_err_j]; positivity)
      _ = C_uv_err * (Y ^ (7 / 10 : ℝ) * Y ^ (-(6 / 5 : ℝ))) := by dsimp [uv_err_j, C_uv_err]; ring
      _ = C_uv_err * Y ^ (-(1 / 2 : ℝ)) := by rw [hpow]
  have hcm_eq : coeff_main * Y = (1 + α) ^ 2 / (3 * κ ^ 2 * Real.exp (-η)) +
      (1 + α) * (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / Real.exp (-η) := by
    dsimp [coeff_main]; field_simp [hY_pos.ne', hκ_pos.ne', (Real.exp_pos (-η)).ne', Real.pi_ne_zero, (show (M : ℝ) ≠ 0 by positivity)]
  have hcm_main_num : ((1 + α) ^ 2 / (3 * κ ^ 2 * Real.exp (-η))) * ((η + 2 * η ^ 2) * (6 / Real.pi ^ 2)) ≤
      (2 / Real.pi ^ 2 + ε' / 2) * η := by
    have h1a : (1 + α) ^ 2 ≤ 1 + 3 * α := by nlinarith only [hα_pos, hα_le4]
    have hκinv : κ⁻¹ ^ 2 ≤ 1 + 8 * ε₁ := by
      have : κ⁻¹ ^ 2 = Real.exp (4 * ε₁) := by dsimp [κ]; rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
      rw [this]; exact (exp_le_one_add_two_sq (by positivity) (by linarith only [hε₁_16])).trans (by nlinarith only [hε₁_pos, hε₁_16])
    have heη : (Real.exp (-η))⁻¹ ≤ 1 + 2 * η := by
      rw [← Real.exp_neg, neg_neg]; exact (exp_le_one_add_two_sq hη.le (by linarith only [hη_64])).trans (by nlinarith only [hη, hη_64])
    have hprod : (1 + α) ^ 2 * (κ⁻¹ ^ 2 * (Real.exp (-η))⁻¹) * (1 + 2 * η) ≤ 1 + ε' / 2 := by
      have h1 : (1 + 3 * α) * (1 + 8 * ε₁) ≤ 1 + (3 / 10) * ε' := by nlinarith only [hα_pos, hα_le4, hα_leε, hε₁_pos, hε₁_16, hε₁_leε, hε'_le1]
      have h2 : (1 + 2 * η) * (1 + 2 * η) ≤ 1 + (1 / 10) * ε' := by nlinarith only [hη, hη_64, hη_ε', hε'_le1]
      have h3 : (1 + (3 / 10) * ε') * (1 + (1 / 10) * ε') ≤ 1 + ε' / 2 := by nlinarith only [hε'_pos, hε'_le1]
      calc (1 + α) ^ 2 * (κ⁻¹ ^ 2 * (Real.exp (-η))⁻¹) * (1 + 2 * η)
          ≤ (1 + 3 * α) * ((1 + 8 * ε₁) * (1 + 2 * η)) * (1 + 2 * η) := by gcongr
        _ = ((1 + 3 * α) * (1 + 8 * ε₁)) * ((1 + 2 * η) * (1 + 2 * η)) := by ring
        _ ≤ (1 + (3 / 10) * ε') * (1 + (1 / 10) * ε') := by gcongr
        _ ≤ 1 + ε' / 2 := h3
    have h2pi : (2 : ℝ) / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith only [Real.pi_gt_three]
    have heq : ((1 + α) ^ 2 / (3 * κ ^ 2 * Real.exp (-η))) * ((η + 2 * η ^ 2) * (6 / Real.pi ^ 2)) =
        ((1 + α) ^ 2 * (κ⁻¹ ^ 2 * (Real.exp (-η))⁻¹) * (1 + 2 * η)) * ((2 / Real.pi ^ 2) * η) := by
      field_simp [hκ_pos.ne', (Real.exp_pos (-η)).ne', Real.pi_ne_zero]; ring
    rw [heq]
    calc ((1 + α) ^ 2 * (κ⁻¹ ^ 2 * (Real.exp (-η))⁻¹) * (1 + 2 * η)) * ((2 / Real.pi ^ 2) * η)
        ≤ (1 + ε' / 2) * ((2 / Real.pi ^ 2) * η) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (2 / Real.pi ^ 2) * η + (ε' / 2 * η) * (2 / Real.pi ^ 2) := by ring
      _ ≤ (2 / Real.pi ^ 2) * η + (ε' / 2 * η) * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h2pi (show 0 ≤ ε' / 2 * η by positivity))
      _ = (2 / Real.pi ^ 2 + ε' / 2) * η := by ring
  have hcm_mv_num : ((1 + α) * (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / Real.exp (-η)) *
      ((η + 2 * η ^ 2 + 5 * δ) * (6 / Real.pi ^ 2)) ≤ (ε' / 4) * η := by
    have h1 : 4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2) ≤ 4 * (1 + C_mv) / (M : ℝ) := by
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM_ge1]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have ha_ : 4 / (2 * Real.pi * (M : ℝ)) ≤ 4 / (M : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hpi3, hM_ge1])
      have hb_ : 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2) ≤ 4 * C_mv / (M : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc 8 * C_mv * (M : ℝ) = (4 * C_mv) * (2 * (M : ℝ)) := by ring
          _ ≤ (4 * C_mv) * (2 * Real.pi * (M : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hpi3, hM_ge1, hM2]) (by positivity)
      rw [mul_add, mul_one, add_div]; linarith only [ha_, hb_]
    have h2 : 4 * (1 + C_mv) / (M : ℝ) ≤ ε' / 100 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]; have := (div_le_iff₀ hε'_pos).mp hM_ge; linarith only [this]
    have h3 : (1 + α) * (2 / Real.pi) / Real.exp (-η) ≤ 2 := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have he : (1 / 2 : ℝ) ≤ Real.exp (-η) := by linarith only [Real.add_one_le_exp (-η), hη_64]
      rw [div_le_iff₀ (Real.exp_pos (-η))]
      have h2pi : (2 : ℝ) / Real.pi ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi3.le
      nlinarith only [hα_pos, hα_le4, h2pi, he]
    have h4 : (η + 2 * η ^ 2 + 5 * δ) * (6 / Real.pi ^ 2) ≤ 7 * η := by
      have h6pi : (6 : ℝ) / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith only [Real.pi_gt_three]
      have hsum : η + 2 * η ^ 2 + 5 * δ ≤ 7 * η := by nlinarith only [hη, hη_64, hδ_pos, hδ_le_η]
      exact (mul_le_mul_of_nonneg_left h6pi (by positivity)).trans ((mul_one _).le.trans hsum)
    have hrew : (1 + α) * (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / Real.exp (-η) =
        ((1 + α) * (2 / Real.pi) / Real.exp (-η)) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) := by ring
    rw [hrew]
    have h12 : 4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2) ≤ ε' / 100 := h1.trans h2
    have hcomb : ((1 + α) * (2 / Real.pi) / Real.exp (-η)) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) *
        ((η + 2 * η ^ 2 + 5 * δ) * (6 / Real.pi ^ 2)) ≤ (2 * (ε' / 100)) * (7 * η) := by gcongr
    exact hcomb.trans (by nlinarith only [hε'_pos, hη])
  have hcm_tot : coeff_main * (∑ n ∈ Finset.Ioc L_band R_band, (ArithmeticFunction.moebius n : ℝ) ^ 2) ≤
      (2 / Real.pi ^ 2 + 3 * ε' / 4) * η + (C_sqf_err + C_del_err) * Y ^ (-(1 / 2 : ℝ)) := by
    have hcm_nn : 0 ≤ coeff_main := by dsimp [coeff_main]; positivity
    have h1 : coeff_main * (∑ n ∈ Finset.Ioc L_band R_band, (ArithmeticFunction.moebius n : ℝ) ^ 2) ≤
        (coeff_main * Y) * ((η + 2 * η ^ 2 + 5 * δ) * (6 / Real.pi ^ 2)) +
        (coeff_main * Y) * ((6 / Real.pi ^ 2 + 20 * Real.sqrt Y + 2) / Y) := by
      have hstep := mul_le_mul_of_nonneg_left hsqf_bd hcm_nn
      have heq : coeff_main * ((Y * (η + 2 * η ^ 2 + 5 * δ) + 1) * (6 / Real.pi ^ 2) + 20 * Real.sqrt Y + 2) =
          (coeff_main * Y) * ((η + 2 * η ^ 2 + 5 * δ) * (6 / Real.pi ^ 2)) +
          (coeff_main * Y) * ((6 / Real.pi ^ 2 + 20 * Real.sqrt Y + 2) / Y) := by field_simp [hY_pos.ne']; ring
      linarith only [hstep, heq]
    have h2 : (coeff_main * Y) * ((6 / Real.pi ^ 2 + 20 * Real.sqrt Y + 2) / Y) ≤ C_sqf_err * Y ^ (-(1 / 2 : ℝ)) := by
      have h6pi : (6 : ℝ) / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith only [Real.pi_gt_three]
      have hrt : 1 ≤ Real.sqrt Y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hY_ge1
      have hdiv : (6 / Real.pi ^ 2 + 20 * Real.sqrt Y + 2) / Y ≤ (1 + 20 + 2) * Y ^ (-(1 / 2 : ℝ)) := by
        have hrtY : Real.sqrt Y / Y = Y ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hY_pos]; norm_num
        rw [← hrtY, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith only [h6pi, hrt]) hY_pos.le
      rw [hcm_eq]
      calc _ ≤ ((1 + α) ^ 2 / (3 * κ ^ 2 * Real.exp (-η)) +
            (1 + α) * (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / Real.exp (-η)) *
            ((1 + 20 + 2) * Y ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = C_sqf_err * Y ^ (-(1 / 2 : ℝ)) := by dsimp [C_sqf_err]; ring
    have h3 : ((1 + α) ^ 2 / (3 * κ ^ 2 * Real.exp (-η))) * (5 * δ * (6 / Real.pi ^ 2)) ≤ C_del_err * Y ^ (-(1 / 2 : ℝ)) := by
      have hδ_half : δ ≤ Y ^ (-(1 / 2 : ℝ)) := hδ_le_pow.trans (Real.rpow_le_rpow_of_exponent_le hY_ge1 (by norm_num))
      calc _ ≤ ((1 + α) ^ 2 / (3 * κ ^ 2 * Real.exp (-η))) * (5 * Y ^ (-(1 / 2 : ℝ)) * (6 / Real.pi ^ 2)) := by gcongr
        _ = C_del_err * Y ^ (-(1 / 2 : ℝ)) := by dsimp [C_del_err]; ring
    have h4 : (coeff_main * Y) * ((η + 2 * η ^ 2 + 5 * δ) * (6 / Real.pi ^ 2)) =
        ((1 + α) ^ 2 / (3 * κ ^ 2 * Real.exp (-η))) * ((η + 2 * η ^ 2) * (6 / Real.pi ^ 2)) +
        ((1 + α) ^ 2 / (3 * κ ^ 2 * Real.exp (-η))) * (5 * δ * (6 / Real.pi ^ 2)) +
        ((1 + α) * (2 / Real.pi) * (4 / (2 * Real.pi * (M : ℝ)) + 8 * C_mv / (2 * Real.pi * (M : ℝ) ^ 2)) / Real.exp (-η)) *
          ((η + 2 * η ^ 2 + 5 * δ) * (6 / Real.pi ^ 2)) := by rw [hcm_eq]; ring
    linarith only [h1, h2, h3, h4, hcm_main_num, hcm_mv_num]
  -- Step 4: Final decay `C_tot * Y^{-1/2} ≤ ε' * η / 8`!
  have hdec : (C_tail + C_ph + C_uv_err + C_sqf_err + C_del_err) * Y ^ (-(1 / 2 : ℝ)) ≤ (ε' / 8) * η := by
    have h1 : (8 * C_tot / (ε' * η)) ^ 2 ≤ Y :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) hY_ge)
    have h2 : 8 * C_tot / (ε' * η) ≤ Y ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show (8 * C_tot / (ε' * η)) ^ 2 = (8 * C_tot / (ε' * η)) ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h; exact h
    have h3 : C_tot * Y ^ (-(1 / 2 : ℝ)) ≤ (ε' / 8) * η := by
      rw [Real.rpow_neg hY_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hY_pos _)]
      have h4 := (div_le_iff₀ (by positivity : 0 < ε' * η)).mp h2; linarith only [h4]
    exact (mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith only) (Real.rpow_nonneg hY_pos.le _)).trans h3
  have hfinal_ε : (2 / Real.pi ^ 2 + ε') * η ≤ (2 / Real.pi ^ 2 + ε) * η :=
    mul_le_mul_of_nonneg_right (by linarith only [hε'_le]) hη.le
  linarith only [hpart_le, hpl_sum, hlf_tot, huv_sum, hph_tot, huv_err_tot, hcm_tot, hdec, hfinal_ε]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: under `RiemannHypothesis ∧ ZeroHardGapStrictPureAH`, `macro_band_mult_l2_eventually_le`
instantiates cleanly at `H = 2`, `ε = 1/100`. -/
example (hRH : RiemannHypothesis) (hAH : ZeroHardGapStrictPureAH) :
    ∃ η_max : ℝ, 0 < η_max ∧
      ∀ {η : ℝ}, 0 < η → η ≤ η_max →
        ∃ a₀ : ℝ, ∀ a : ℝ, a₀ ≤ a →
          ∫ y in a..(a + η), (mobiusMultSum (Real.log (1 + ((2 : ℕ) : ℝ) / Real.exp a)) y) ^ 2 ≤
            (2 / Real.pi ^ 2 + 1 / 100) * η :=
  macro_band_mult_l2_eventually_le hRH hAH (H := 2) (by omega) (by norm_num)

end ZeroHardGapAH.ParityPerron
