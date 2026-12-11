/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.MacroBandL2Bound
import ZeroHardGapAH.ParityPerron.ShortSumAndUVTail
import ZeroHardGapAH.ParityLipschitz.MicroSawtoothAndSeals
import ZeroHardGapAH.ParityLipschitz.ParityToeplitzRefutation
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Unbridged Parity–Perron Bridge & Refutation

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s,
100% Chowla-free & `TT25`-free, zero Hard-Gap):
1. **`b22a_strict_pure_ah_implies_toep_ub` (Closing Referee-4 Seam 1):**
   Tiles `[0, X]` by an initial block `[0, ⌈δ_init X⌉)` plus geometric macro-bands
   `[⌈Y_k⌉, ⌊e^η Y_k⌋]` (`Y_k = δ_init X · e^{k η}`), applies
   `ShortSumAndUVTail.sum_mobiusShortSum_sq_le_integral_mult` +
   `MacroBandL2Bound.macro_band_mult_l2_eventually_le`, and proves that under `RiemannHypothesis`,
   ANY `ZeroHardGapStrictPureAH` realization satisfies:
     `∀ ε > 0, ∃ X₀, ∀ X ≥ X₀, H * mobiusShortVariance X H ≤ 2 / π² + ε ≤ C_toep_cL2 + ε`!
   (ZERO raw `h_toep_ub` hypothesis!)
2. **`b22a_chowla_free_zero_hardgap_strict_pure_ah_refutation_unbridged`:**
   Direct composition with `B22ParityAndLipschitz.chowla_free_zero_hardgap_strict_pure_ah_refutation`:
     `RiemannHypothesis → ZeroHardGapStrictPureAH → False`!
3. **`b22a_universal_w11_lipschitz_gamma_half_seal`:**
   Clean re-export confirming the verified exact `2 * Real.sqrt 2` constant in
   `B22ParityAndLipschitz.universal_w11_lipschitz_gamma_half_seal`.
   (The clean Table A master bundle `b22a_parity_perron_bridge_master_bundle` is exported by `Main`.)
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open MeasureTheory Real Set Filter
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.ParityLipschitz

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Elementary Geometric Tiling & Constant Helpers -/

private lemma two_div_pi_sq_le_C_toep_cL2 : 2 / Real.pi ^ 2 ≤ C_toep_cL2 := by
  unfold C_toep_cL2
  have hz5_pos : 0 < (riemannZeta 5).re := by
    rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, riemannZeta_nat_re_eq_tsum (by norm_num)]
    have hsum := summable_one_div_add_one_pow (k := 5) (by norm_num)
    have hle := hsum.le_tsum (0 : ℕ) (fun _ _ => by positivity)
    have h0 : (1 : ℝ) / (((0 + 1 : ℕ) : ℝ) ^ 5) = 1 := by norm_num
    linarith
  have hz10_pos : 0 < (riemannZeta 10).re := lt_trans zero_lt_one one_lt_riemannZeta_ten
  have h2_pos : 0 ≤ 2 * ((riemannZeta 5).re / (riemannZeta 10).re) / (3 * Real.pi ^ 2) := by positivity
  linarith

private lemma abs_mobiusShortSum_le (H x : ℕ) : |(mobiusShortSum H x : ℝ)| ≤ (H : ℝ) := by
  unfold mobiusShortSum
  push_cast
  calc |∑ k ∈ Finset.Icc 1 H, (mu (x + k) : ℝ)|
      ≤ ∑ k ∈ Finset.Icc 1 H, |(mu (x + k) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 H, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
        rcases mu_values (x + k) with h | h | h <;> simp [h]
    _ = (H : ℝ) := by simp

private lemma geom_exp_sum_mul_le {Z η : ℝ} {m : ℕ} (hZ : 0 < Z) (hη : 0 < η) :
    (∑ k ∈ Finset.range m, Real.exp η * (Z * Real.exp ((k : ℝ) * η))) * η ≤
      Real.exp η * (Z * Real.exp ((m : ℝ) * η)) := by
  have h1 : ∑ k ∈ Finset.range m, Real.exp η * (Z * Real.exp ((k : ℝ) * η)) =
      Real.exp η * Z * ∑ k ∈ Finset.range m, (Real.exp η) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul]; ring
  have hne : Real.exp η ≠ 1 := (Real.one_lt_exp_iff.mpr hη).ne'
  have hgeom : ∑ k ∈ Finset.range m, (Real.exp η) ^ k = (Real.exp η ^ m - 1) / (Real.exp η - 1) := by
    rw [geom_sum_eq hne]
  have hpow : Real.exp η ^ m = Real.exp ((m : ℝ) * η) := by rw [← Real.exp_nat_mul]
  have hden_ge : η ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
  have hden_pos : 0 < Real.exp η - 1 := by linarith
  have hnum_le : Real.exp ((m : ℝ) * η) - 1 ≤ Real.exp ((m : ℝ) * η) := by linarith
  have hnum_nn : 0 ≤ Real.exp ((m : ℝ) * η) - 1 := by
    linarith [Real.one_le_exp (show (0 : ℝ) ≤ (m : ℝ) * η by positivity)]
  rw [h1, hgeom, hpow]
  calc Real.exp η * Z * ((Real.exp ((m : ℝ) * η) - 1) / (Real.exp η - 1)) * η
      = Real.exp η * Z * (Real.exp ((m : ℝ) * η) - 1) * (η / (Real.exp η - 1)) := by ring
    _ ≤ Real.exp η * Z * Real.exp ((m : ℝ) * η) * 1 := by
        have hrat : η / (Real.exp η - 1) ≤ 1 := (div_le_one hden_pos).mpr hden_ge
        exact mul_le_mul (mul_le_mul_of_nonneg_left hnum_le (by positivity)) hrat (by positivity) (by positivity)
    _ = Real.exp η * (Z * Real.exp ((m : ℝ) * η)) := by ring

private lemma sum_union_le_add {α : Type*} [DecidableEq α] (s t : Finset α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_add (t a) (s.biUnion t) hf).trans (add_le_add le_rfl ih)

/-! ## 2. Closing Referee-4 Seam 1 (`b22a_strict_pure_ah_implies_toep_ub`) -/

set_option maxHeartbeats 600000 in
/-- **Perron/Plancherel + Narrow-Band Toeplitz Bridge (`b22a_strict_pure_ah_implies_toep_ub`):**
Under `RiemannHypothesis`, ANY `ZeroHardGapStrictPureAH` realization (wired directly to
`riemannZeta`, `chiFE`, `F0Phase`, and `B22PureAHBase.PerforatedConfig`, with ZERO fake
`h_toep_ub`, ZERO Hard-Gap, ZERO Chowla, and ZERO `TT25`) obeys the narrow-band Toeplitz `c_L = 2`
asymptotic upper bound `H * mobiusShortVariance X H ≤ C_toep_cL2 + ε` (in fact `≤ 2 / π² + ε`)! -/
theorem b22a_strict_pure_ah_implies_toep_ub (hRH : RiemannHypothesis)
    (hAH : ZeroHardGapStrictPureAH) {H : ℕ} (hH : 1 ≤ H) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (H : ℝ) * mobiusShortVariance X H ≤ C_toep_cL2 + ε := by
  intro ε hε
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  -- Obtain macro-band `L²` upper bound with margin `ε' / 4`!
  obtain ⟨η_max, hηmax, hband⟩ := macro_band_mult_l2_eventually_le hRH hAH hH (by positivity : 0 < ε' / 4)
  set η : ℝ := min (min (η_max / 2) (1 / (6 * (H : ℝ)))) (min (ε' / (100 * (H : ℝ))) (1 / 16))
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  have hη_half : η ≤ 1 / 2 := (le_trans (min_le_right _ _) (min_le_right _ _)).trans (by norm_num)
  have hη_16 : η ≤ 1 / 16 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hη_H : 6 * η * (H : ℝ) ≤ 1 := by
    have h1 : η ≤ 1 / (6 * (H : ℝ)) := le_trans (min_le_left _ _) (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : 0 < 6 * (H : ℝ))).mp h1
    linarith
  have hη_εH : η ≤ ε' / (100 * (H : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_ε' : η ≤ ε' / 100 := hη_εH.trans (div_le_div_of_nonneg_left hε'_pos.le (by norm_num) (by linarith))
  have hη_max2 : η ≤ η_max / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  set η_pad : ℝ := min η (ε' * η / 40)
  have hηpad_pos : 0 < η_pad := lt_min hη_pos (by positivity)
  have hηpad_le_η : η_pad ≤ η := min_le_left _ _
  have hηpad_le_ε : η_pad ≤ ε' * η / 40 := min_le_right _ _
  obtain ⟨a₀, ha₀⟩ := hband (η := η + η_pad) (by positivity) (by linarith)
  set δ_init : ℝ := min (ε' / (16 * (H : ℝ) ^ 2)) (1 / 2)
  have hδi_pos : 0 < δ_init := lt_min (by positivity) (by norm_num)
  have hδi_half : δ_init ≤ 1 / 2 := min_le_right _ _
  have hδi_ε : δ_init ≤ ε' / (16 * (H : ℝ) ^ 2) := min_le_left _ _
  set Y_min : ℝ := max (max (Real.exp a₀) (1 / η_pad)) (max (max (2 / η) (max (2 * (H : ℝ)) 16)) (40 / ε'))
  have hYmin_ge16 : (16 : ℝ) ≤ Y_min :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hYmin_pos : 0 < Y_min := lt_of_lt_of_le (by norm_num) hYmin_ge16
  set X_req : ℝ := max (Y_min / δ_init) (16 * (H : ℝ) ^ 2 / ε')
  refine ⟨Nat.ceil X_req + 1, ?_⟩
  intro X hX
  have hX_ge : X_req ≤ (X : ℝ) := (Nat.le_ceil X_req).trans (by exact_mod_cast (by omega : Nat.ceil X_req ≤ X))
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le (by positivity : 0 < Y_min / δ_init) (le_max_left _ _)) hX_ge
  set Z : ℝ := δ_init * (X : ℝ)
  have hZ_ge : Y_min ≤ Z := by
    have h1 : Y_min / δ_init ≤ (X : ℝ) := (le_max_left _ _).trans hX_ge
    have := (div_le_iff₀ hδi_pos).mp h1
    dsimp [Z]; linarith
  have hZ_pos : 0 < Z := lt_of_lt_of_le hYmin_pos hZ_ge
  have hZ_le_halfX : Z ≤ (X : ℝ) / 2 := by dsimp [Z]; nlinarith
  have hXZ_ge2 : 2 ≤ (X : ℝ) / Z := by rw [le_div_iff₀ hZ_pos]; linarith
  set m : ℕ := Nat.ceil (Real.log ((X : ℝ) / Z) / η)
  have hm_ge1 : 1 ≤ m := by
    have hlog_pos : 0 < Real.log ((X : ℝ) / Z) := Real.log_pos (by linarith)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hlog_pos hη_pos)).ne'
  have hm_ge : (X : ℝ) ≤ Z * Real.exp ((m : ℝ) * η) := by
    have h1 : Real.log ((X : ℝ) / Z) / η ≤ (m : ℝ) := Nat.le_ceil _
    have h2 : Real.log ((X : ℝ) / Z) ≤ (m : ℝ) * η := (div_le_iff₀ hη_pos).mp h1
    have h3 : (X : ℝ) / Z ≤ Real.exp ((m : ℝ) * η) := by
      rw [← Real.exp_log (div_pos hX_pos hZ_pos)]; exact Real.exp_le_exp.mpr h2
    rw [mul_comm]; exact (div_le_iff₀ hZ_pos).mp h3
  have hm_hi : Z * Real.exp ((m : ℝ) * η) ≤ Real.exp η * (X : ℝ) := by
    have hlt : ((m - 1 : ℕ) : ℝ) < Real.log ((X : ℝ) / Z) / η := by
      have hce := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith only [hXZ_ge2])) hη_pos.le)
      rw [Nat.cast_sub hm_ge1, Nat.cast_one]; dsimp [m]; linarith only [hce]
    have h1 : ((m - 1 : ℕ) : ℝ) * η < Real.log ((X : ℝ) / Z) := (lt_div_iff₀ hη_pos).mp hlt
    have h2 : Real.exp (((m - 1 : ℕ) : ℝ) * η) ≤ (X : ℝ) / Z := by
      rw [← Real.exp_log (div_pos hX_pos hZ_pos)]; exact Real.exp_le_exp.mpr h1.le
    have h3 : Z * Real.exp (((m - 1 : ℕ) : ℝ) * η) ≤ (X : ℝ) := by
      rw [mul_comm]; exact (le_div_iff₀ hZ_pos).mp h2
    have hsplit : Real.exp ((m : ℝ) * η) = Real.exp η * Real.exp (((m - 1 : ℕ) : ℝ) * η) := by
      rw [← Real.exp_add, Nat.cast_sub hm_ge1, Nat.cast_one]; congr 1; ring
    rw [hsplit]
    calc Z * (Real.exp η * Real.exp (((m - 1 : ℕ) : ℝ) * η))
        = Real.exp η * (Z * Real.exp (((m - 1 : ℕ) : ℝ) * η)) := by ring
      _ ≤ Real.exp η * (X : ℝ) := mul_le_mul_of_nonneg_left h3 (Real.exp_pos η).le
  -- Cover `Finset.range (X + 1)` by initial block `[0, ⌈Z⌉)` + `m` geometric macro-bands!
  let Y_band : ℕ → ℝ := fun k => Z * Real.exp ((k : ℝ) * η)
  let B_band : ℕ → Finset ℕ := fun k => Finset.Icc (Nat.ceil (Y_band k)) (Nat.floor (Real.exp η * Y_band k))
  have hcov : Finset.range (X + 1) ⊆ Finset.range (Nat.ceil Z) ∪ (Finset.range m).biUnion B_band := by
    intro x hx
    rw [Finset.mem_range] at hx
    rw [Finset.mem_union]
    by_cases hxZ : x < Nat.ceil Z
    · exact Or.inl (Finset.mem_range.mpr hxZ)
    · right
      push Not at hxZ
      have hx_geZ : Z ≤ (x : ℝ) := (Nat.le_ceil Z).trans (by exact_mod_cast hxZ)
      have hx_leX : (x : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show x ≤ X by omega)
      set k : ℕ := min (m - 1) (Nat.floor (Real.log ((x : ℝ) / Z) / η))
      rw [Finset.mem_biUnion]
      refine ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · apply Nat.ceil_le.mpr
        have hk_le : (k : ℝ) ≤ Real.log ((x : ℝ) / Z) / η :=
          (by exact_mod_cast min_le_right (m - 1) _ : (k : ℝ) ≤ (Nat.floor (Real.log ((x : ℝ) / Z) / η) : ℝ)).trans
            (Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hZ_pos).mpr hx_geZ)) hη_pos.le))
        have h1 : (k : ℝ) * η ≤ Real.log ((x : ℝ) / Z) := (le_div_iff₀ hη_pos).mp hk_le
        have h2 : Real.exp ((k : ℝ) * η) ≤ (x : ℝ) / Z := by
          rw [← Real.exp_log (div_pos (lt_of_lt_of_le hZ_pos hx_geZ) hZ_pos)]; exact Real.exp_le_exp.mpr h1
        dsimp [Y_band]; rw [mul_comm]; exact (le_div_iff₀ hZ_pos).mp h2
      · apply Nat.le_floor
        have heq_next : Real.exp η * Y_band k = Z * Real.exp (((k + 1 : ℕ) : ℝ) * η) := by
          dsimp [Y_band]; rw [show ((k + 1 : ℕ) : ℝ) * η = η + (k : ℝ) * η by push_cast; ring, Real.exp_add]; ring
        rw [heq_next]
        by_cases hkm : m - 1 ≤ Nat.floor (Real.log ((x : ℝ) / Z) / η)
        · have hk_eq : k = m - 1 := min_eq_left hkm
          have hk1 : k + 1 = m := by omega
          rw [hk1]; exact hx_leX.trans hm_ge
        · push Not at hkm
          have hk_eq : k = Nat.floor (Real.log ((x : ℝ) / Z) / η) := min_eq_right hkm.le
          have hlt : Real.log ((x : ℝ) / Z) / η < ((k + 1 : ℕ) : ℝ) := by
            rw [hk_eq]; push_cast; exact Nat.lt_floor_add_one _
          have h1 : Real.log ((x : ℝ) / Z) < ((k + 1 : ℕ) : ℝ) * η := (div_lt_iff₀ hη_pos).mp hlt
          have h2 : (x : ℝ) / Z ≤ Real.exp (((k + 1 : ℕ) : ℝ) * η) := by
            rw [← Real.exp_log (div_pos (lt_of_lt_of_le hZ_pos hx_geZ) hZ_pos)]; exact Real.exp_le_exp.mpr h1.le
          rw [mul_comm]; exact (div_le_iff₀ hZ_pos).mp h2
  -- Step 1: Bound initial block `[0, ⌈Z⌉)` by `(ε' / 8) * (X + 1)`!
  have hinit_bd : ∑ x ∈ Finset.range (Nat.ceil Z), ((mobiusShortSum H x : ℝ) ^ 2) ≤ (ε' / 8) * (((X + 1 : ℕ) : ℝ)) := by
    have h1 : ∑ x ∈ Finset.range (Nat.ceil Z), ((mobiusShortSum H x : ℝ) ^ 2) ≤ (Nat.ceil Z : ℝ) * (H : ℝ) ^ 2 := by
      calc _ ≤ ∑ _x ∈ Finset.range (Nat.ceil Z), (H : ℝ) ^ 2 := Finset.sum_le_sum fun x _ => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_mobiusShortSum_le H x) 2
        _ = (Nat.ceil Z : ℝ) * (H : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hceilZ : (Nat.ceil Z : ℝ) ≤ Z + 1 := (Nat.ceil_lt_add_one hZ_pos.le).le
    have hZH2 : Z * (H : ℝ) ^ 2 ≤ (ε' / 16) * (X : ℝ) := by
      have h := (le_div_iff₀ (by positivity : 0 < 16 * (H : ℝ) ^ 2)).mp hδi_ε
      dsimp [Z]; nlinarith
    have hH2_X : (H : ℝ) ^ 2 ≤ (ε' / 16) * (X : ℝ) := by
      have h := (div_le_iff₀ hε'_pos).mp ((le_max_right _ _).trans hX_ge)
      linarith
    push_cast; nlinarith
  -- Step 2: Bound each geometric macro-band `k < m` via `sum_mobiusShortSum_sq_le_integral_mult` + `ha₀`!
  have hband_each : ∀ k ∈ Finset.range m,
      ∑ x ∈ B_band k, ((mobiusShortSum H x : ℝ) ^ 2) ≤
        ((2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) / (1 - ε' / 20)) * (Real.exp η * Y_band k * η) := fun k _ => by
    set Yk : ℝ := Y_band k
    have hYk_geZ : Z ≤ Yk := le_mul_of_one_le_right hZ_pos.le (Real.one_le_exp (by positivity))
    have hYk_geYmin : Y_min ≤ Yk := hZ_ge.trans hYk_geZ
    have hYk_pos : 0 < Yk := lt_of_lt_of_le hYmin_pos hYk_geYmin
    have hYk_cond : max (2 / η) (max (2 * (H : ℝ)) 16) ≤ Yk :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans hYk_geYmin
    have hYk_a₀ : a₀ ≤ Real.log Yk := by
      have h1 : Real.exp a₀ ≤ Yk := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hYk_geYmin
      rw [← Real.log_exp a₀]; exact Real.log_le_log (Real.exp_pos a₀) h1
    have hYk_pad : 1 / Yk ≤ η_pad := by
      have h1 : 1 / η_pad ≤ Yk := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hYk_geYmin
      have := (div_le_iff₀ hηpad_pos).mp h1
      rw [div_le_iff₀ hYk_pos]; linarith
    have hYk_40 : 40 / ε' ≤ Yk := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hYk_geYmin
    have hdisc := sum_mobiusShortSum_sq_le_integral_mult hH hη_pos hη_half hη_H hYk_cond
    set Δk : ℝ := Real.log (1 + (H : ℝ) / Yk)
    have hΔk_eq : Δk = Real.log (1 + (H : ℝ) / Real.exp (Real.log Yk)) := by rw [Real.exp_log hYk_pos]
    have hmac := ha₀ (Real.log Yk) hYk_a₀
    rw [← hΔk_eq] at hmac
    have hmono_int : ∫ y in (Real.log Yk)..(Real.log Yk + η + 1 / Yk), (mobiusMultSum Δk y) ^ 2 ≤
        ∫ y in (Real.log Yk)..(Real.log Yk + (η + η_pad)), (mobiusMultSum Δk y) ^ 2 := by
      have hΔk_nn : 0 ≤ Δk := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (H : ℝ) / Yk by positivity])
      set M_bd : ℝ := (Nat.floor (Real.exp (Real.log Yk + (η + η_pad) + Δk)) : ℝ)
      have hint_big : IntegrableOn (fun y => (mobiusMultSum Δk y) ^ 2)
          (Set.Ioc (Real.log Yk) (Real.log Yk + (η + η_pad))) volume :=
        (integrableOn_const (hs := by simp) (C := M_bd ^ 2)).mono'
          ((measurable_mobiusMultSum Δk).pow_const 2).aestronglyMeasurable (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have h1 : |mobiusMultSum Δk y| ≤ M_bd :=
              (abs_mobiusMultSum_le hΔk_nn).trans (by dsimp [M_bd]; exact_mod_cast Nat.floor_mono (Real.exp_le_exp.mpr (by linarith only [hy.2])))
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
      rw [intervalIntegral.integral_of_le (by linarith only [hη_pos, show (0 : ℝ) < 1 / Yk by positivity] : Real.log Yk ≤ Real.log Yk + η + 1 / Yk),
          intervalIntegral.integral_of_le (by linarith only [hη_pos, hηpad_pos] : Real.log Yk ≤ Real.log Yk + (η + η_pad))]
      exact MeasureTheory.setIntegral_mono_set hint_big (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Set.Ioc_subset_Ioc le_rfl (by linarith only [hYk_pad])))
    have hden_ge : 1 - ε' / 20 ≤ (1 - 3 * η * (H : ℝ)) * (1 - 1 / (2 * Yk)) := by
      have h1 : 3 * η * (H : ℝ) ≤ 3 * ε' / 100 := by
        have h := (le_div_iff₀ (by positivity : 0 < 100 * (H : ℝ))).mp hη_εH; linarith only [h]
      have h2 : 1 / (2 * Yk) ≤ ε' / 80 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h := (div_le_iff₀ hε'_pos).mp hYk_40; linarith only [h]
      nlinarith only [h1, h2, hε'_pos, hε'_le1]
    have hnum_le : (2 / Real.pi ^ 2 + ε' / 4) * (η + η_pad) ≤ (2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) * η := by
      have h1 : η + η_pad ≤ (1 + ε' / 40) * η := by linarith only [hηpad_le_ε]
      calc (2 / Real.pi ^ 2 + ε' / 4) * (η + η_pad)
          ≤ (2 / Real.pi ^ 2 + ε' / 4) * ((1 + ε' / 40) * η) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) * η := by ring
    have hcomb : ((1 - 3 * η * (H : ℝ)) * (1 - 1 / (2 * Yk)) / (Real.exp η * Yk)) *
        (∑ x ∈ B_band k, ((mobiusShortSum H x : ℝ) ^ 2)) ≤ (2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) * η :=
      hdisc.trans ((hmono_int.trans hmac).trans hnum_le)
    have hsum_nn : 0 ≤ ∑ x ∈ B_band k, ((mobiusShortSum H x : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdiv_step : (1 - ε' / 20) * (∑ x ∈ B_band k, ((mobiusShortSum H x : ℝ) ^ 2)) ≤
        (2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) * (Real.exp η * Yk * η) := by
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ Real.exp η * Yk)
      have heq : Real.exp η * Yk * ((1 - 3 * η * (H : ℝ)) * (1 - 1 / (2 * Yk)) / (Real.exp η * Yk) *
          ∑ x ∈ B_band k, ((mobiusShortSum H x : ℝ) ^ 2)) =
          ((1 - 3 * η * (H : ℝ)) * (1 - 1 / (2 * Yk))) * ∑ x ∈ B_band k, ((mobiusShortSum H x : ℝ) ^ 2) := by
        field_simp [(Real.exp_pos η).ne', hYk_pos.ne']
      rw [heq] at hmul
      have hge := mul_le_mul_of_nonneg_right hden_ge hsum_nn
      linarith only [hge, hmul]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hε'_le1] : 0 < 1 - ε' / 20)]
    linarith only [hdiv_step]
  -- Step 3: Sum over all `m` geometric bands and bound by `(2 / π² + 7 ε' / 8) * X`!
  have hbands_tot : ∑ k ∈ Finset.range m, ∑ x ∈ B_band k, ((mobiusShortSum H x : ℝ) ^ 2) ≤
      (2 / Real.pi ^ 2 + 7 * ε' / 8) * (X : ℝ) := by
    have hsum_le : ∑ k ∈ Finset.range m, ∑ x ∈ B_band k, ((mobiusShortSum H x : ℝ) ^ 2) ≤
        ((2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) / (1 - ε' / 20)) *
          ((∑ k ∈ Finset.range m, Real.exp η * Y_band k) * η) := by
      calc _ ≤ ∑ k ∈ Finset.range m, ((2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) / (1 - ε' / 20)) * (Real.exp η * Y_band k * η) :=
            Finset.sum_le_sum hband_each
        _ = ((2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) / (1 - ε' / 20)) *
              ((∑ k ∈ Finset.range m, Real.exp η * Y_band k) * η) := by
            rw [← Finset.mul_sum, Finset.sum_mul]
    have hgeom_X : (∑ k ∈ Finset.range m, Real.exp η * Y_band k) * η ≤ (1 + 3 * ε' / 100) * (X : ℝ) := by
      have h1 := geom_exp_sum_mul_le (m := m) hZ_pos hη_pos
      have h2 : Real.exp η * (Z * Real.exp ((m : ℝ) * η)) ≤ Real.exp (2 * η) * (X : ℝ) := by
        calc Real.exp η * (Z * Real.exp ((m : ℝ) * η))
            ≤ Real.exp η * (Real.exp η * (X : ℝ)) := mul_le_mul_of_nonneg_left hm_hi (Real.exp_pos η).le
          _ = Real.exp (2 * η) * (X : ℝ) := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have h3 : Real.exp (2 * η) ≤ 1 + 3 * ε' / 100 :=
        (exp_le_one_add_two_sq (by positivity) (by linarith only [hη_16])).trans (by nlinarith only [hη_pos, hη_16, hη_ε', hε'_pos, hε'_le1])
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 hX_pos.le))
    have hconst : ((2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) / (1 - ε' / 20)) * (1 + 3 * ε' / 100) ≤
        2 / Real.pi ^ 2 + 7 * ε' / 8 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hε'_le1] : 0 < 1 - ε' / 20)]
      have h2pi : (2 : ℝ) / Real.pi ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]; nlinarith only [Real.pi_gt_three]
      have h2pi_nn : (0 : ℝ) ≤ 2 / Real.pi ^ 2 := by positivity
      have h1 : (1 + ε' / 40) * (1 + 3 * ε' / 100) ≤ 1 + ε' / 10 := by nlinarith only [hε'_pos, hε'_le1]
      have h2 : (2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 10) ≤ (2 / Real.pi ^ 2 + 7 * ε' / 8) * (1 - ε' / 20) := by
        nlinarith only [h2pi, h2pi_nn, hε'_pos, hε'_le1]
      calc (2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) * (1 + 3 * ε' / 100)
          = (2 / Real.pi ^ 2 + ε' / 4) * ((1 + ε' / 40) * (1 + 3 * ε' / 100)) := by ring
        _ ≤ (2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 10) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (2 / Real.pi ^ 2 + 7 * ε' / 8) * (1 - ε' / 20) := h2
    have hcoeff_nn : 0 ≤ (2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) / (1 - ε' / 20) :=
      div_nonneg (by positivity) (by linarith only [hε'_le1])
    calc _ ≤ ((2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) / (1 - ε' / 20)) * ((1 + 3 * ε' / 100) * (X : ℝ)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left hgeom_X hcoeff_nn)
      _ = (((2 / Real.pi ^ 2 + ε' / 4) * (1 + ε' / 40) / (1 - ε' / 20)) * (1 + 3 * ε' / 100)) * (X : ℝ) := by ring
      _ ≤ (2 / Real.pi ^ 2 + 7 * ε' / 8) * (X : ℝ) := mul_le_mul_of_nonneg_right hconst hX_pos.le
  -- Step 4: Combine initial block + geometric bands and divide by `(X + 1)`!
  have htot_sum : ∑ x ∈ Finset.range (X + 1), ((mobiusShortSum H x : ℝ) ^ 2) ≤
      (2 / Real.pi ^ 2 + ε') * (((X + 1 : ℕ) : ℝ)) := by
    have hsub_le : ∑ x ∈ Finset.range (X + 1), ((mobiusShortSum H x : ℝ) ^ 2) ≤
        (∑ x ∈ Finset.range (Nat.ceil Z), ((mobiusShortSum H x : ℝ) ^ 2)) +
        ∑ k ∈ Finset.range m, ∑ x ∈ B_band k, ((mobiusShortSum H x : ℝ) ^ 2) := by
      calc _ ≤ ∑ x ∈ Finset.range (Nat.ceil Z) ∪ (Finset.range m).biUnion B_band, ((mobiusShortSum H x : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => sq_nonneg _
        _ ≤ (∑ x ∈ Finset.range (Nat.ceil Z), ((mobiusShortSum H x : ℝ) ^ 2)) +
              ∑ x ∈ (Finset.range m).biUnion B_band, ((mobiusShortSum H x : ℝ) ^ 2) :=
            sum_union_le_add _ _ (fun _ => sq_nonneg _)
        _ ≤ (∑ x ∈ Finset.range (Nat.ceil Z), ((mobiusShortSum H x : ℝ) ^ 2)) +
              ∑ k ∈ Finset.range m, ∑ x ∈ B_band k, ((mobiusShortSum H x : ℝ) ^ 2) :=
            add_le_add le_rfl (sum_biUnion_le_sum _ _ (fun _ => sq_nonneg _))
    have hX_le_X1 : (X : ℝ) ≤ (((X + 1 : ℕ) : ℝ)) := by push_cast; linarith only
    have hbands_X1 : (2 / Real.pi ^ 2 + 7 * ε' / 8) * (X : ℝ) ≤ (2 / Real.pi ^ 2 + 7 * ε' / 8) * (((X + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hX_le_X1 (by positivity)
    linarith only [hsub_le, hinit_bd, hbands_tot, hbands_X1]
  have hvar_eq : (H : ℝ) * mobiusShortVariance X H =
      (∑ x ∈ Finset.range (X + 1), ((mobiusShortSum H x : ℝ) ^ 2)) / (((X + 1 : ℕ) : ℝ)) := by
    unfold mobiusShortVariance
    field_simp [hH_pos.ne', (show (((X + 1 : ℕ) : ℝ)) ≠ 0 by positivity)]
  rw [hvar_eq, div_le_iff₀ (by positivity : (0 : ℝ) < (((X + 1 : ℕ) : ℝ)))]
  exact htot_sum.trans (mul_le_mul_of_nonneg_right (by linarith only [two_div_pi_sq_le_C_toep_cL2, hε'_le]) (by positivity))

/-! ## 3. Unbridged Chowla-Free & `TT25`-Free Zero-Hard-Gap Strict Pure `AH` Refutation -/

/-- **100% Unbridged, Zero-Raw-`h_toep_ub`, 100% Chowla-Free & `TT25`-Free Zero-Hard-Gap Strict
Pure `AH` Refutation (`companion` Thm. 2(1), Closing Referee-4 Seam 1):**
Under `RiemannHypothesis`, NO `ZeroHardGapStrictPureAH` realization can exist!
Proven by direct composition of `b22a_strict_pure_ah_implies_toep_ub` (at squarefree `H = 2`) with
`B22ParityAndLipschitz.chowla_free_zero_hardgap_strict_pure_ah_refutation` — ZERO Hard-Gap,
ZERO Chowla, ZERO `TT25`, ZERO raw `h_toep_ub` hypothesis! -/
theorem b22a_chowla_free_zero_hardgap_strict_pure_ah_refutation_unbridged
    (hRH : RiemannHypothesis) (hAH : ZeroHardGapStrictPureAH) : False :=
  chowla_free_zero_hardgap_strict_pure_ah_refutation Nat.prime_two.squarefree (by omega)
    (b22a_strict_pure_ah_implies_toep_ub hRH hAH (by omega))

/-! ## 4. Exact `W^{1,1}` Micro-Sawtooth Constant Alignment (`2 * Real.sqrt 2`) -/

/-- **Exact `2 * Real.sqrt 2` Universal `W^{1,1}` Regularity Seal Re-Export (`companion` Thm. 2(2)(c)):**
Confirms and re-exports `B22ParityAndLipschitz.universal_w11_lipschitz_gamma_half_seal` with the
verified exact constant `2 * Real.sqrt 2` (consistent with `MicroSawtoothAndSeals.lean:352`). -/
theorem b22a_universal_w11_lipschitz_gamma_half_seal {ω ψ c_L : ℝ} (hω : 0 < ω) (hψ : 0 < ψ)
    (hratio : ψ / ω ≤ 1 / (4 * Real.pi)) (hcL : 0 ≤ c_L)
    {F F_α F_u : ℝ → ℝ → ℂ}
    (hF0_int : IntervalIntegrable (F 0) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hFcL_int : IntervalIntegrable (F c_L) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (heb_norm : IntervalIntegrable (fun u => ‖F 0 u - microSawtoothBoundary ω ψ u‖)
      volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (heb2 : IntervalIntegrable (fun u => ‖F 0 u - microSawtoothBoundary ω ψ u‖ ^ 2)
      volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hFcL_norm : IntervalIntegrable (fun u => ‖F c_L u‖) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hFcL2 : IntervalIntegrable (fun u => ‖F c_L u‖ ^ 2) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hF_u_int : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (F α) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hFu_int : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (F_u α) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hFα_int_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (F_α α) volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hdbar_norm : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (fun u => ‖-F_α α u + Complex.I * F_u α u‖)
        volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hdbar2 : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      IntervalIntegrable (fun u => ‖-F_α α u + Complex.I * F_u α u‖ ^ 2)
        volume (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hac_α : ∀ u ∈ Set.uIcc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)),
      AbsolutelyContinuousOnInterval (fun t => F t u) 0 c_L)
    (hderiv_α : ∀ u ∈ Set.uIcc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)),
      ∀ᵐ α, α ∈ Set.uIcc (0 : ℝ) c_L → HasDerivAt (fun t => F t u) (F_α α u) α)
    (hac_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      AbsolutelyContinuousOnInterval (F α) (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)))
    (hderiv_u : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      ∀ᵐ u, u ∈ Set.uIcc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) →
        HasDerivAt (fun v => F α v) (F_u α u) u)
    (hper : ∀ α ∈ Set.Icc (0 : ℝ) c_L,
      F α (3 * Real.pi / (4 * ω)) * Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * ((3 * Real.pi / (4 * ω) : ℝ) : ℂ)) =
      F α (-(Real.pi / (4 * ω))) * Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * ((-(Real.pi / (4 * ω)) : ℝ) : ℂ)))
    (hprod_int : IntegrableOn
      (fun p : ℝ × ℝ =>
        ((Real.exp (-(2 * ω * p.1)) : ℝ) : ℂ) * (-F_α p.1 p.2 + ((2 * ω : ℝ) : ℂ) * F p.1 p.2) *
          Complex.exp (Complex.I * ((2 * ω : ℝ) : ℂ) * (p.2 : ℂ)))
      (Set.Ioc (0 : ℝ) c_L ×ˢ Set.Ioc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))) (volume.prod volume))
    (hslice_α_int : ∀ u ∈ Set.Ioc (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)),
      IntervalIntegrable
        (fun α : ℝ => ((Real.exp (-(2 * ω * α)) : ℝ) : ℂ) * (-F_α α u + ((2 * ω : ℝ) : ℂ) * F α u))
        volume 0 c_L)
    (hbulk_int : IntervalIntegrable
      (fun α : ℝ => ‖((Real.exp (-(2 * ω * α)) : ℝ) : ℂ) *
        fourierNegCoeff (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) (2 * ω)
          (fun u => -F_α α u + Complex.I * F_u α u)‖) volume 0 c_L)
    (hE_int : IntervalIntegrable
      (fun α : ℝ => (Real.sqrt α)⁻¹ * Real.exp (-(ω * α)) *
        avgL2Norm (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω))
          (fun u => (1 / 2 : ℂ) * (-F_α α u + Complex.I * F_u α u))) volume 0 c_L) :
    let a_lo := -(Real.pi / (4 * ω))
    let b_hi := 3 * Real.pi / (4 * ω)
    let e_b : ℝ → ℂ := fun u => F 0 u - microSawtoothBoundary ω ψ u
    let dbarF : ℝ → ℝ → ℂ := fun α u => (1 / 2 : ℂ) * (-F_α α u + Complex.I * F_u α u)
    2 * Real.sqrt 2 * (ψ / Real.sqrt ω) ≤
      Real.sqrt ω * avgL2Norm a_lo b_hi e_b +
        Real.sqrt ω * Real.exp (-(2 * ω * c_L)) * avgL2Norm a_lo b_hi (F c_L) +
        Real.sqrt (2 / Real.exp 1) * dbarEnergy a_lo b_hi ω c_L dbarF :=
  universal_w11_lipschitz_gamma_half_seal hω hψ hratio hcL hF0_int hFcL_int heb_norm heb2 hFcL_norm hFcL2
    hF_u_int hFu_int hFα_int_u hdbar_norm hdbar2 hac_α hderiv_α hac_u hderiv_u hper hprod_int
    hslice_α_int hbulk_int hE_int

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: eventual `StrictPureAH_Nbar` from any `T_start ≥ 12` is unconditionally
refuted under `RiemannHypothesis` without Hard-Gap, Chowla, or `TT25`, and `2 / π² ≤ C_toep_cL2 < M_sqf`. -/
example :
    (RiemannHypothesis → (∃ T_start : ℝ, 12 ≤ T_start ∧ ∀ T : ℝ, T_start ≤ T → StrictPureAH_Nbar T_start T) → False) ∧
    2 / Real.pi ^ 2 ≤ C_toep_cL2 ∧ C_toep_cL2 < M_sqf :=
  ⟨fun hRH hGlob =>
    b22a_chowla_free_zero_hardgap_strict_pure_ah_refutation_unbridged hRH
      (strictPureAH_Nbar_implies_zeroHardGapStrictPureAH hGlob),
   two_div_pi_sq_le_C_toep_cL2, C_toep_cL2_lt_M_sqf.2.2⟩

end ZeroHardGapAH.ParityPerron
