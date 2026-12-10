/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BlockBumpAndShift
import Mathlib.Tactic

/-!
# companion Large-Λ — Multi-Block Disjoint-Grid Tilted Product Factorization (`MultiBlockGridLocAux`)

100% pure-Mathlib (`Bucket B = 0`), zero-`Δ`-loss, zero-`2^ℓ`-loss algebraic engine for multi-block
grid localization (used uniformly by Pillar A2 `LargeLambdaCor2` at `ℓ = 1` and Pillar B BFH
Lemmas 6.1, 6.2, 6.5 at `1 ≤ ℓ ≤ K`):
1. `blkWideInterval`, `blkActProb`, `blkBumpEps`, `blkDerivEps`, `blkConstBE`.
2. `sum_blkActProb_le_one`: disjointness gives `∑_{n ∈ I} P_r(Ŷ ∈ J(n)) ≤ 1`.
3. `sum_blkActProb_tilted_interval_le`: on block 0 (variance `≥ σ₀²`), summing `e^{λ u_n} P_r(Ŷ₀ ∈ J₀(n))`
   over `u_n ∈ [a, a + 4]` gives `≤ e^{2|λ|/Δ₀} blkConstBE(B_max) e^{2|λ| B_max} σ₀⁻¹ E_r[e^{λ Ŷ₀}]`.
4. `sum_blk_tilted_factor_le`: on any block `i`, `∑_{n ∈ I_i} e^{λ u_n} (c_i P_i(n) + ε_i) ≤ (c_i e^{2|λ|/Δ_i} + |I_i| e^{|λ| U_i} ε_i) E_r[e^{λ Ŷ_i}]`.
5. `sum_grid_prod_bound`: master zero-`2^ℓ`-loss sum of `∏_i (c_i P_i(n_i) + ε_i)` over all tuples
   `n ∈ Fintype.piFinset I_blk` with `∑_i u_{i, n_i} ∈ [u₀ - 2, u₀ + 2]`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT
open MicroWindow.Localization

namespace MicroWindow.LargeLambda

noncomputable section

/-- Disjoint closed widened grid interval `[u_n - (5/2) Δ⁻⁴, u_n + Δ⁻¹ + (5/2) Δ⁻⁴]`. -/
def blkWideInterval (Δ τ : ℝ) (n : ℤ) : Set ℝ :=
  Set.Icc (gridPoint Δ τ n - (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))
    (gridPoint Δ τ n + Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ))

/-- Active-window Steinhaus probability `P_r(Ŷ ∈ blkWideInterval Δ τ n)`. -/
def blkActProb (M : ℕ) (S : Finset ℕ) (hS : S ⊆ primesUpTo M) (v w : ℕ → ℂ)
    (Δ τ : ℝ) (n : ℤ) : ℝ :=
  ∫ ω : SteinhausSpace M,
    (if steinhausPrimeBlockSum M S hS v w ω ∈ blkWideInterval Δ τ n then (1 : ℝ) else 0)
    ∂(steinhausMeasure M)

/-- Uniform off-support + Hoeffding error for `bfhBumpSq Δ X` on `|u| ≤ U_max`. -/
def blkBumpEps (S : Finset ℕ) (v w : ℕ → ℂ) (Δ X a U_max : ℝ) : ℝ :=
  Real.exp (-Δ ^ 2) +
    8 * Δ ^ 32 * Real.exp ((4 * Real.pi * Δ ^ 8 + a) * U_max - a * (2 * X) +
      (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2))

/-- Uniform off-support + Hoeffding error for `prime_shift_block_mvt_bound_sq` on `|u| ≤ U_max`. -/
def blkDerivEps (S : Finset ℕ) (v w : ℕ → ℂ) (Δ X a U_max : ℝ) : ℝ :=
  2 * ((bfhBumpPoly Δ X).natDegree : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
    32 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8) *
      Real.exp ((4 * Real.pi * Δ ^ 8 + a) * U_max - a * (X - 1) +
        (4 * Real.pi * Δ ^ 8 + a) ^ 2 / 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2))

/-- Berry–Esseen constant for a 6-unit interval (`6 * (π² / 2) = 3 π²`). -/
def blkConstBE (B_max : ℝ) : ℝ :=
  3 * Real.pi ^ 2 * max 1 (2 * B_max) * Real.sqrt Real.pi

lemma blkActProb_nonneg (M : ℕ) (S : Finset ℕ) (hS : S ⊆ primesUpTo M) (v w : ℕ → ℂ)
    (Δ τ : ℝ) (n : ℤ) : 0 ≤ blkActProb M S hS v w Δ τ n :=
  MeasureTheory.integral_nonneg fun _ => by split_ifs <;> norm_num

lemma blkBumpEps_nonneg (S : Finset ℕ) (v w : ℕ → ℂ) {Δ : ℝ} (_hΔ : 0 ≤ Δ) (X a U_max : ℝ) :
    0 ≤ blkBumpEps S v w Δ X a U_max := by unfold blkBumpEps; positivity

lemma blkDerivEps_nonneg (S : Finset ℕ) (v w : ℕ → ℂ) {Δ : ℝ} (_hΔ : 0 ≤ Δ) (X a U_max : ℝ) :
    0 ≤ blkDerivEps S v w Δ X a U_max := by unfold blkDerivEps; positivity

lemma blkConstBE_nonneg (B_max : ℝ) : 0 ≤ blkConstBE B_max := by
  unfold blkConstBE
  have : (0 : ℝ) ≤ max 1 (2 * B_max) := le_trans zero_le_one (le_max_left _ _)
  positivity

private lemma delta_wide_radius_le {Δ : ℝ} (hΔ : 10 ≤ Δ) :
    Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ) ≤ 2 * Δ⁻¹ ∧ Δ⁻¹ + (5 / 2 : ℝ) * Δ ^ (-4 : ℤ) ≤ 1 := by
  have hΔ0 : 0 < Δ := by linarith
  have hd4 : Δ ^ (-4 : ℤ) ≤ (1 / 1000 : ℝ) * Δ⁻¹ := by
    rw [zpow_neg]; norm_cast
    have h1 : Δ ^ 4 = Δ ^ 3 * Δ := by ring
    rw [h1, mul_inv, mul_comm (Δ ^ 3)⁻¹ Δ⁻¹]
    have h3 : (1000 : ℝ) ≤ Δ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hΔ 3; norm_num at this; linarith
    have hinv : (Δ ^ 3)⁻¹ ≤ (1 / 1000 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h3
    nlinarith [inv_pos.mpr hΔ0]
  have hinv10 : Δ⁻¹ ≤ 1 / 10 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hΔ
  exact ⟨by linarith [inv_pos.mpr hΔ0], by linarith⟩

private lemma integrable_blkWide_ind {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) (Δ τ : ℝ) (n : ℤ) :
    Integrable (fun ω : SteinhausSpace M =>
      if steinhausPrimeBlockSum M S hS v w ω ∈ blkWideInterval Δ τ n then (1 : ℝ) else 0)
      (steinhausMeasure M) := by
  have hm : MeasurableSet {ω : SteinhausSpace M |
      steinhausPrimeBlockSum M S hS v w ω ∈ blkWideInterval Δ τ n} :=
    measurableSet_Icc.preimage (continuous_steinhausPrimeBlockSum S hS v w).measurable
  exact ((integrable_const (1 : ℝ)).indicator hm).congr
    (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])

private lemma integral_finset_sum_steinhaus {M : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SteinhausSpace M → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) (steinhausMeasure M)) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) (steinhausMeasure M) ∧
    ∫ ω, (∑ i ∈ s, f i ω) ∂(steinhausMeasure M) = ∑ i ∈ s, ∫ ω, f i ω ∂(steinhausMeasure M) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | cons a t ha ih =>
    have h1 := hf a (Finset.mem_cons_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    exact ⟨h1.add h2.1, by rw [MeasureTheory.integral_add h1 h2.1, h2.2]⟩

/-- Disjointness of widened grid intervals gives `∑_{n ∈ I} P_r(Ŷ ∈ J(n)) ≤ 1`. -/
lemma sum_blkActProb_le_one {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) {Δ : ℝ} (hΔ : 0 < Δ) (τ : ℝ) (I : Finset ℤ) :
    ∑ n ∈ I, blkActProb M S hS v w Δ τ n ≤ 1 := by
  unfold blkActProb
  obtain ⟨hint, hsum⟩ := integral_finset_sum_steinhaus I
    (fun n ω => if steinhausPrimeBlockSum M S hS v w ω ∈ blkWideInterval Δ τ n then (1 : ℝ) else 0)
    fun n _ => integrable_blkWide_ind S hS v w Δ τ n
  rw [← hsum]
  have hmono := MeasureTheory.integral_mono hint (integrable_const (1 : ℝ)) fun ω => by
    rw [Finset.sum_boole]; unfold blkWideInterval
    exact_mod_cast grid_disjoint_closed_card_le_one (τ := τ) (y := steinhausPrimeBlockSum M S hS v w ω) hΔ I
  simpa using hmono

/-- **Tilted Local Small-Ball Sum on Block 0 (Zero-`Δ`-Loss):**
For `I₀` whose grid points lie in `[a, a + 4]`, summing `e^{λ u_n} P_r(Ŷ₀ ∈ J₀(n))` yields
`≤ e^{2|λ|/Δ₀} · blkConstBE(B_max) · e^{2|λ| B_max} · σ₀⁻¹ · E_r[e^{λ Ŷ₀}]`. -/
theorem sum_blkActProb_tilted_interval_le {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) {Δ B_max σ₀ : ℝ} (hΔ : 10 ≤ Δ) (hBmax : 0 < B_max) (hσ₀ : 0 < σ₀)
    (hbdd : ∀ p ∈ S, ‖v p‖ + ‖w p‖ ≤ B_max)
    (hvar : σ₀ ^ 2 ≤ (1 / 2 : ℝ) * ∑ p ∈ S, (‖v p‖ ^ 2 + ‖w p‖ ^ 2))
    (τ a lam : ℝ) (I₀ : Finset ℤ) (hI₀ : ∀ n ∈ I₀, gridPoint Δ τ n ∈ Set.Icc a (a + 4)) :
    ∑ n ∈ I₀, Real.exp (lam * gridPoint Δ τ n) * blkActProb M S hS v w Δ τ n ≤
      Real.exp (2 * |lam| / Δ) * blkConstBE B_max * Real.exp (2 * |lam| * B_max) * σ₀⁻¹ *
        (∫ ω : SteinhausSpace M, Real.exp (lam * steinhausPrimeBlockSum M S hS v w ω)
          ∂(steinhausMeasure M)) := by
  set Ŷ := steinhausPrimeBlockSum M S hS v w
  set Z := ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ ω) ∂(steinhausMeasure M)
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one (steinhausPrimeBlockSum_integral_exp_ge_one S hS v w lam)
  have hY_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  obtain ⟨hr1, hr2⟩ := delta_wide_radius_le hΔ
  have hterm_le : ∀ n ∈ I₀,
      Real.exp (lam * gridPoint Δ τ n) * blkActProb M S hS v w Δ τ n ≤
        Real.exp (2 * |lam| / Δ) * ∫ ω : SteinhausSpace M,
          (if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0) ∂(steinhausMeasure M) := by
    intro n _
    unfold blkActProb
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    have hint1 : Integrable (fun ω => Real.exp (lam * gridPoint Δ τ n) *
        (if Ŷ ω ∈ blkWideInterval Δ τ n then (1 : ℝ) else 0)) (steinhausMeasure M) :=
      (integrable_blkWide_ind S hS v w Δ τ n).const_mul _
    have hm : MeasurableSet {ω : SteinhausSpace M | Ŷ ω ∈ blkWideInterval Δ τ n} :=
      measurableSet_Icc.preimage hY_cont.measurable
    have hint_e : Integrable (fun ω => Real.exp (lam * Ŷ ω)) (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul hY_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω => Real.exp (2 * |lam| / Δ) *
        (if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0)) (steinhausMeasure M) :=
      ((hint_e.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])).const_mul _
    refine MeasureTheory.integral_mono hint1 hint2 fun ω => ?_
    dsimp only; split_ifs with hmem
    · rw [mul_one, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiff : |gridPoint Δ τ n - Ŷ ω| ≤ 2 * Δ⁻¹ := by
        rw [abs_le]
        exact ⟨by linarith [hmem.2, hr1], by linarith [hmem.1, hr1, show (0 : ℝ) ≤ Δ⁻¹ by positivity]⟩
      have hprod : lam * (gridPoint Δ τ n - Ŷ ω) ≤ |lam| * (2 * Δ⁻¹) := by
        calc lam * (gridPoint Δ τ n - Ŷ ω) ≤ |lam * (gridPoint Δ τ n - Ŷ ω)| := le_abs_self _
          _ = |lam| * |gridPoint Δ τ n - Ŷ ω| := abs_mul _ _
          _ ≤ |lam| * (2 * Δ⁻¹) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      rw [div_eq_mul_inv]; linarith
    · simp
  have hint_ind : ∀ n : ℤ, Integrable (fun ω : SteinhausSpace M =>
      if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0) (steinhausMeasure M) := fun n => by
    have hm : MeasurableSet {ω : SteinhausSpace M | Ŷ ω ∈ blkWideInterval Δ τ n} :=
      measurableSet_Icc.preimage hY_cont.measurable
    have hint_e : Integrable (fun ω => Real.exp (lam * Ŷ ω)) (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul hY_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hint_e.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hint_unit : ∀ k : ℕ, Integrable (fun ω : SteinhausSpace M =>
      if Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1) then Real.exp (lam * Ŷ ω) else 0)
      (steinhausMeasure M) := fun k => by
    have hm : MeasurableSet {ω : SteinhausSpace M |
        Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1)} :=
      measurableSet_Icc.preimage hY_cont.measurable
    have hint_e : Integrable (fun ω => Real.exp (lam * Ŷ ω)) (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul hY_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hint_e.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hsum_le_6 : ∑ n ∈ I₀, ∫ ω, (if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0)
        ∂(steinhausMeasure M) ≤
      ∑ k ∈ Finset.range 6, ∫ ω,
        (if Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1) then Real.exp (lam * Ŷ ω) else 0)
        ∂(steinhausMeasure M) := by
    obtain ⟨hint1, hsum1⟩ := integral_finset_sum_steinhaus I₀
      (fun n ω => if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0)
      fun n _ => hint_ind n
    obtain ⟨hint2, hsum2⟩ := integral_finset_sum_steinhaus (Finset.range 6)
      (fun k ω => if Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1) then Real.exp (lam * Ŷ ω) else 0)
      fun k _ => hint_unit k
    rw [← hsum1, ← hsum2]
    refine MeasureTheory.integral_mono hint1 hint2 fun ω => ?_
    have hcard := grid_disjoint_closed_card_le_one (τ := τ) (y := Ŷ ω) (by linarith : 0 < Δ) I₀
    set act := I₀.filter (fun n => Ŷ ω ∈ blkWideInterval Δ τ n)
    have hlhs_eq : ∑ n ∈ I₀, (if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0) =
        (act.card : ℝ) * Real.exp (lam * Ŷ ω) := by
      rw [← Finset.sum_filter]; simp [act]
    rw [hlhs_eq]
    by_cases hact : act.card = 0
    · rw [hact, Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    · obtain ⟨n₀, hn₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hact)
      obtain ⟨hn₀I, hmem₀⟩ := Finset.mem_filter.mp hn₀
      have hgp := hI₀ n₀ hn₀I
      have hY_in : Ŷ ω ∈ Set.Icc (a - 1) (a + 5) :=
        ⟨by linarith [hmem₀.1, hgp.1, hr2, show (0 : ℝ) ≤ Δ⁻¹ by positivity],
         by linarith [hmem₀.2, hgp.2, hr2]⟩
      have hcard1 : (act.card : ℝ) ≤ 1 := by dsimp only [act]; unfold blkWideInterval; exact_mod_cast hcard
      have hk_ex : ∃ k ∈ Finset.range 6, Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1) := by
        set d : ℝ := Ŷ ω - (a - 1)
        have hd0 : 0 ≤ d := by linarith [hY_in.1]
        have hd6 : d ≤ 6 := by linarith [hY_in.2]
        by_cases hd_eq : d = 6
        · refine ⟨5, Finset.mem_range.mpr (by omega), ?_, ?_⟩ <;> push_cast <;> linarith
        · set k := ⌊d⌋₊
          have hk_lt : k < 6 := by
            have hle : (k : ℝ) ≤ d := Nat.floor_le hd0
            have hlt : (k : ℝ) < 6 := lt_of_le_of_lt hle (lt_of_le_of_ne hd6 hd_eq)
            exact_mod_cast hlt
          refine ⟨k, Finset.mem_range.mpr hk_lt, ?_, ?_⟩
          · linarith [Nat.floor_le hd0]
          · linarith [(Nat.lt_floor_add_one d).le]
      obtain ⟨k₀, hk₀, hY_k₀⟩ := hk_ex
      calc (act.card : ℝ) * Real.exp (lam * Ŷ ω)
          ≤ 1 * Real.exp (lam * Ŷ ω) := mul_le_mul_of_nonneg_right hcard1 (Real.exp_pos _).le
        _ = (if Ŷ ω ∈ Set.Icc (a - 1 + (k₀ : ℝ)) (a - 1 + (k₀ : ℝ) + 1) then Real.exp (lam * Ŷ ω) else 0) := by
            simp [hY_k₀]
        _ ≤ ∑ k ∈ Finset.range 6,
              (if Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1) then Real.exp (lam * Ŷ ω) else 0) :=
            Finset.single_le_sum
              (f := fun k : ℕ => if Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1) then Real.exp (lam * Ŷ ω) else 0)
              (fun k _ => by split_ifs <;> positivity) hk₀
  have hunit_bd : ∀ k : ℕ,
      ∫ ω, (if Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1) then Real.exp (lam * Ŷ ω) else 0)
          ∂(steinhausMeasure M) ≤
        ((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi *
          Real.exp (2 * |lam| * B_max) * σ₀⁻¹) * Z := fun k => by
    let f : ℕ → AddCircle (1 : ℝ) → ℝ := fun p x => (v p * fourier (1 : ℤ) x + w p * fourier (2 : ℤ) x).re
    have hY_eq : ∀ ω, Ŷ ω = ∑ p ∈ S.attach, f p.1 (ω ⟨p.1, hS p.2⟩) := fun ω => by
      unfold Ŷ steinhausPrimeBlockSum; rw [Complex.re_sum]
    have hvar' : σ₀ ^ 2 ≤ ∑ p ∈ S,
        ((∫ x : AddCircle (1 : ℝ), (f p x) ^ 2 ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) -
          (∫ x : AddCircle (1 : ℝ), f p x ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) ^ 2) := by
      refine hvar.trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [(haar_primeBlock_mean_and_var (v p) (w p)).1, (haar_primeBlock_mean_and_var (v p) (w p)).2]; ring
    have hsb := steinhaus_local_small_ball_general S hS f (lam := lam) hBmax hσ₀
      (fun p _ => Complex.continuous_re.comp
        ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
          (continuous_const.mul (fourier (2 : ℤ)).continuous)))
      (fun p hp x => (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul, norm_fourier_int' 1, norm_fourier_int' 2, mul_one, mul_one]; exact hbdd p hp)))
      hvar' (a - 1 + (k : ℝ))
    dsimp only at hsb
    have hdiv_eq : ∫ ω, (if Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1)
          then Real.exp (lam * Ŷ ω) / Z else 0) ∂(steinhausMeasure M) =
        (∫ ω, (if Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1)
          then Real.exp (lam * Ŷ ω) else 0) ∂(steinhausMeasure M)) / Z := by
      rw [← MeasureTheory.integral_div]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      dsimp only; split_ifs <;> simp
    have hsb' : (∫ ω, (if Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1)
          then Real.exp (lam * Ŷ ω) else 0) ∂(steinhausMeasure M)) / Z ≤
        (Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi *
          Real.exp (2 * |lam| * B_max) * σ₀⁻¹ := by
      rw [← hdiv_eq]
      have hZ_eq : Z = ∫ ω', Real.exp (lam * ∑ p ∈ S.attach, f p.1 (ω' ⟨p.1, hS p.2⟩)) ∂(steinhausMeasure M) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω' => by dsimp only; rw [hY_eq ω'])
      have heq_sb : (∫ ω, (if Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1)
            then Real.exp (lam * Ŷ ω) / Z else 0) ∂(steinhausMeasure M)) =
          ∫ ω, (if (∑ p ∈ S.attach, f p.1 (ω ⟨p.1, hS p.2⟩)) ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1)
            then Real.exp (lam * ∑ p ∈ S.attach, f p.1 (ω ⟨p.1, hS p.2⟩)) /
              (∫ ω', Real.exp (lam * ∑ p ∈ S.attach, f p.1 (ω' ⟨p.1, hS p.2⟩)) ∂(steinhausMeasure M))
            else 0) ∂(steinhausMeasure M) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => by dsimp only; rw [hY_eq ω, hZ_eq])
      rw [heq_sb]; exact hsb
    exact (div_le_iff₀ hZ_pos).mp hsb'
  calc ∑ n ∈ I₀, Real.exp (lam * gridPoint Δ τ n) * blkActProb M S hS v w Δ τ n
      ≤ ∑ n ∈ I₀, Real.exp (2 * |lam| / Δ) * ∫ ω,
          (if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0) ∂(steinhausMeasure M) :=
        Finset.sum_le_sum hterm_le
    _ = Real.exp (2 * |lam| / Δ) * ∑ n ∈ I₀, ∫ ω,
          (if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0) ∂(steinhausMeasure M) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (2 * |lam| / Δ) * ∑ k ∈ Finset.range 6, ∫ ω,
          (if Ŷ ω ∈ Set.Icc (a - 1 + (k : ℝ)) (a - 1 + (k : ℝ) + 1) then Real.exp (lam * Ŷ ω) else 0)
          ∂(steinhausMeasure M) :=
        mul_le_mul_of_nonneg_left hsum_le_6 (Real.exp_pos _).le
    _ ≤ Real.exp (2 * |lam| / Δ) * ∑ _k ∈ Finset.range 6,
          (((Real.pi ^ 2 / 2) * max 1 (2 * B_max) * Real.sqrt Real.pi *
            Real.exp (2 * |lam| * B_max) * σ₀⁻¹) * Z) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hunit_bd k) (Real.exp_pos _).le
    _ = Real.exp (2 * |lam| / Δ) * blkConstBE B_max * Real.exp (2 * |lam| * B_max) * σ₀⁻¹ * Z := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, blkConstBE]; push_cast; ring

/-- **Single-Block Tilted Factor Bound (`i ≠ 0`):**
`∑_{n ∈ I} e^{λ u_n} (c P_r(Ŷ ∈ J(n)) + ε) ≤ (c e^{2|λ|/Δ} + |I| e^{|λ| U_max} ε) E_r[e^{λ Ŷ}]`. -/
theorem sum_blk_tilted_factor_le {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) {Δ c ε U_max : ℝ} (hΔ : 10 ≤ Δ) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (τ lam : ℝ) (I : Finset ℤ) (hU : ∀ n ∈ I, |gridPoint Δ τ n| ≤ U_max) :
    ∑ n ∈ I, Real.exp (lam * gridPoint Δ τ n) * (c * blkActProb M S hS v w Δ τ n + ε) ≤
      (c * Real.exp (2 * |lam| / Δ) + (I.card : ℝ) * Real.exp (|lam| * U_max) * ε) *
        (∫ ω : SteinhausSpace M, Real.exp (lam * steinhausPrimeBlockSum M S hS v w ω)
          ∂(steinhausMeasure M)) := by
  set Ŷ := steinhausPrimeBlockSum M S hS v w
  set Z := ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ ω) ∂(steinhausMeasure M)
  have hZ1 : 1 ≤ Z := steinhausPrimeBlockSum_integral_exp_ge_one S hS v w lam
  have hY_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  obtain ⟨hr1, _⟩ := delta_wide_radius_le hΔ
  have h1 : ∑ n ∈ I, Real.exp (lam * gridPoint Δ τ n) * blkActProb M S hS v w Δ τ n ≤
      Real.exp (2 * |lam| / Δ) * Z := by
    have hint_ind : ∀ n : ℤ, Integrable (fun ω : SteinhausSpace M =>
        if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0) (steinhausMeasure M) := fun n => by
      have hm : MeasurableSet {ω : SteinhausSpace M | Ŷ ω ∈ blkWideInterval Δ τ n} :=
        measurableSet_Icc.preimage hY_cont.measurable
      have hint_e : Integrable (fun ω => Real.exp (lam * Ŷ ω)) (steinhausMeasure M) :=
        (Real.continuous_exp.comp (continuous_const.mul hY_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact (hint_e.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
    have hterm : ∀ n ∈ I, Real.exp (lam * gridPoint Δ τ n) * blkActProb M S hS v w Δ τ n ≤
        Real.exp (2 * |lam| / Δ) * ∫ ω,
          (if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0) ∂(steinhausMeasure M) := fun n _ => by
      unfold blkActProb
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono ((integrable_blkWide_ind S hS v w Δ τ n).const_mul _)
        ((hint_ind n).const_mul _) fun ω => ?_
      dsimp only; split_ifs with hmem
      · rw [mul_one, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hdiff : |gridPoint Δ τ n - Ŷ ω| ≤ 2 * Δ⁻¹ := by
          rw [abs_le]
          exact ⟨by linarith [hmem.2, hr1], by linarith [hmem.1, hr1, show (0 : ℝ) ≤ Δ⁻¹ by positivity]⟩
        have hprod : lam * (gridPoint Δ τ n - Ŷ ω) ≤ |lam| * (2 * Δ⁻¹) :=
          (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)))
        rw [div_eq_mul_inv]; linarith
      · simp
    obtain ⟨hint_s, hsum_s⟩ := integral_finset_sum_steinhaus I
      (fun n ω => if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0)
      fun n _ => hint_ind n
    calc ∑ n ∈ I, Real.exp (lam * gridPoint Δ τ n) * blkActProb M S hS v w Δ τ n
        ≤ ∑ n ∈ I, Real.exp (2 * |lam| / Δ) * ∫ ω,
            (if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0) ∂(steinhausMeasure M) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (2 * |lam| / Δ) * ∫ ω,
            (∑ n ∈ I, if Ŷ ω ∈ blkWideInterval Δ τ n then Real.exp (lam * Ŷ ω) else 0)
            ∂(steinhausMeasure M) := by
          rw [← Finset.mul_sum, ← hsum_s]
      _ ≤ Real.exp (2 * |lam| / Δ) * Z := by
          refine mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono hint_s
            ((Real.continuous_exp.comp (continuous_const.mul hY_cont)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun ω => ?_) (Real.exp_pos _).le
          have hcard := grid_disjoint_closed_card_le_one (τ := τ) (y := Ŷ ω) (by linarith : 0 < Δ) I
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have h1c : ((I.filter fun n => Ŷ ω ∈ blkWideInterval Δ τ n).card : ℝ) ≤ 1 := by
            unfold blkWideInterval; exact_mod_cast hcard
          nlinarith [Real.exp_pos (lam * Ŷ ω)]
  have h2 : ∑ n ∈ I, Real.exp (lam * gridPoint Δ τ n) * ε ≤
      (I.card : ℝ) * Real.exp (|lam| * U_max) * ε * Z := by
    have hsum_le : ∑ n ∈ I, Real.exp (lam * gridPoint Δ τ n) * ε ≤
        (I.card : ℝ) * Real.exp (|lam| * U_max) * ε := by
      calc ∑ n ∈ I, Real.exp (lam * gridPoint Δ τ n) * ε
          ≤ ∑ _n ∈ I, Real.exp (|lam| * U_max) * ε := Finset.sum_le_sum fun n hn =>
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans
              ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hU n hn) (abs_nonneg _))))) hε
        _ = (I.card : ℝ) * Real.exp (|lam| * U_max) * ε := by simp [mul_assoc]
    have hnn : 0 ≤ (I.card : ℝ) * Real.exp (|lam| * U_max) * ε := by positivity
    nlinarith
  have hsplit : ∑ n ∈ I, Real.exp (lam * gridPoint Δ τ n) * (c * blkActProb M S hS v w Δ τ n + ε) =
      c * (∑ n ∈ I, Real.exp (lam * gridPoint Δ τ n) * blkActProb M S hS v w Δ τ n) +
      ∑ n ∈ I, Real.exp (lam * gridPoint Δ τ n) * ε := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit]
  have hc1 := mul_le_mul_of_nonneg_left h1 hc
  linarith

/-- **Master Zero-`2^ℓ`-Loss Multi-Block Tilted Sum Bound (`sum_grid_prod_bound`):**
Bounds `∑_{n ∈ I_tot} ∏_{i : Fin ℓ} (c_i P_i(n_i) + ε_i)` over all grid tuples `n ∈ Fintype.piFinset I_blk`
satisfying `∑_i u_{i, n_i} ∈ [u₀ - 2, u₀ + 2]` by splitting ONLY on block `i₀ = 0`. -/
theorem sum_grid_prod_bound {ℓ M : ℕ} (hℓ : 1 ≤ ℓ)
    (S : Fin ℓ → Finset ℕ) (hSM : ∀ i, S i ⊆ primesUpTo M)
    (v w : Fin ℓ → ℕ → ℂ) (Δ c ε U_max : Fin ℓ → ℝ)
    (hΔ : ∀ i, 10 ≤ Δ i) (hc : ∀ i, 0 ≤ c i) (hε : ∀ i, 0 ≤ ε i)
    {B_max σ₀ : ℝ} (hBmax : 0 < B_max) (hσ₀ : 0 < σ₀)
    (hbdd0 : ∀ p ∈ S ⟨0, by omega⟩, ‖v ⟨0, by omega⟩ p‖ + ‖w ⟨0, by omega⟩ p‖ ≤ B_max)
    (hvar0 : σ₀ ^ 2 ≤ (1 / 2 : ℝ) * ∑ p ∈ S ⟨0, by omega⟩,
      (‖v ⟨0, by omega⟩ p‖ ^ 2 + ‖w ⟨0, by omega⟩ p‖ ^ 2))
    (τ u₀ lam : ℝ) (I_blk : Fin ℓ → Finset ℤ)
    (hU : ∀ i, ∀ n ∈ I_blk i, |gridPoint (Δ i) τ n| ≤ U_max i) :
    let i₀ : Fin ℓ := ⟨0, by omega⟩
    let I_tot : Finset (Fin ℓ → ℤ) := (Fintype.piFinset I_blk).filter
      (fun n => ∑ i : Fin ℓ, gridPoint (Δ i) τ (n i) ∈ Set.Icc (u₀ - 2) (u₀ + 2))
    ∑ n ∈ I_tot, ∏ i : Fin ℓ, (c i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ (n i) + ε i) ≤
      c i₀ * Real.exp (2 * |lam| + 2 * |lam| / Δ i₀) * blkConstBE B_max *
        Real.exp (2 * |lam| * B_max) * σ₀⁻¹ * Real.exp (-lam * u₀) *
        (∏ i : Fin ℓ, ∫ ω : SteinhausSpace M,
          Real.exp (lam * steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω) ∂(steinhausMeasure M)) *
        (∏ i ∈ Finset.univ.erase i₀,
          (c i * Real.exp (2 * |lam| / Δ i) + ((I_blk i).card : ℝ) * Real.exp (|lam| * U_max i) * ε i)) +
      ((I_blk i₀).card : ℝ) * ε i₀ *
        ∏ i ∈ Finset.univ.erase i₀, (c i + ((I_blk i).card : ℝ) * ε i) := by
  intro i₀ I_tot
  let g : Fin ℓ → ℤ → ℝ := fun i m => c i * blkActProb M (S i) (hSM i) (v i) (w i) (Δ i) τ m + ε i
  have hg_nn : ∀ i m, 0 ≤ g i m := fun i m =>
    add_nonneg (mul_nonneg (hc i) (blkActProb_nonneg M (S i) (hSM i) (v i) (w i) (Δ i) τ m)) (hε i)
  have hsplit : ∑ n ∈ I_tot, ∏ i : Fin ℓ, g i (n i) =
      (∑ n ∈ I_tot, c i₀ * blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀) *
        ∏ i ∈ Finset.univ.erase i₀, g i (n i)) +
      (∑ n ∈ I_tot, ε i₀ * ∏ i ∈ Finset.univ.erase i₀, g i (n i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (n i)) (Finset.mem_univ i₀)]
    dsimp only [g]; ring
  rw [hsplit]
  -- Part 2 (block 0 takes `ε i₀`, no tilt needed)
  have hpart2 : ∑ n ∈ I_tot, ε i₀ * ∏ i ∈ Finset.univ.erase i₀, g i (n i) ≤
      ((I_blk i₀).card : ℝ) * ε i₀ *
        ∏ i ∈ Finset.univ.erase i₀, (c i + ((I_blk i).card : ℝ) * ε i) := by
    have hsub : ∑ n ∈ I_tot, ε i₀ * ∏ i ∈ Finset.univ.erase i₀, g i (n i) ≤
        ∑ n ∈ Fintype.piFinset I_blk, ε i₀ * ∏ i ∈ Finset.univ.erase i₀, g i (n i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
        mul_nonneg (hε i₀) (Finset.prod_nonneg fun i _ => hg_nn i (n i))
    have hfact : ∑ n ∈ Fintype.piFinset I_blk, ε i₀ * ∏ i ∈ Finset.univ.erase i₀, g i (n i) =
        ((I_blk i₀).card : ℝ) * ε i₀ *
          ∏ i ∈ Finset.univ.erase i₀, ∑ m ∈ I_blk i, g i m := by
      have hrew : ∀ n : Fin ℓ → ℤ, ε i₀ * ∏ i ∈ Finset.univ.erase i₀, g i (n i) =
          ∏ i : Fin ℓ, (if i = i₀ then ε i₀ else g i (n i)) := fun n => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte]
        congr 1; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      simp_rw [hrew]
      rw [← Finset.prod_univ_sum (t := I_blk) (f := fun i m => if i = i₀ then ε i₀ else g i m),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      congr 1; exact Finset.prod_congr rfl fun i hi => Finset.sum_congr rfl fun m _ => by
        simp [(Finset.mem_erase.mp hi).1]
    have hε0 := hε i₀
    refine hsub.trans (hfact.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun m _ => hg_nn i m) fun i _ => ?_
    dsimp only [g]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hle1 := sum_blkActProb_le_one (S i) (hSM i) (v i) (w i) (Δ := Δ i) (by linarith only [hΔ i]) τ (I_blk i)
    nlinarith [hc i]
  -- Part 1 (block 0 takes `c i₀ * blkActProb`, tilt by `lam` and fiber over `n|_{i ≠ i₀}`)
  have hpart1 : ∑ n ∈ I_tot, c i₀ * blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀) *
        ∏ i ∈ Finset.univ.erase i₀, g i (n i) ≤
      c i₀ * Real.exp (2 * |lam| + 2 * |lam| / Δ i₀) * blkConstBE B_max *
        Real.exp (2 * |lam| * B_max) * σ₀⁻¹ * Real.exp (-lam * u₀) *
        (∏ i : Fin ℓ, ∫ ω : SteinhausSpace M,
          Real.exp (lam * steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω) ∂(steinhausMeasure M)) *
        (∏ i ∈ Finset.univ.erase i₀,
          (c i * Real.exp (2 * |lam| / Δ i) + ((I_blk i).card : ℝ) * Real.exp (|lam| * U_max i) * ε i)) := by
    have htilt_pt : ∀ n ∈ I_tot,
        c i₀ * blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀) *
          ∏ i ∈ Finset.univ.erase i₀, g i (n i) ≤
        c i₀ * Real.exp (2 * |lam|) * Real.exp (-lam * u₀) *
          (Real.exp (lam * gridPoint (Δ i₀) τ (n i₀)) *
            blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀)) *
          ∏ i ∈ Finset.univ.erase i₀, (Real.exp (lam * gridPoint (Δ i) τ (n i)) * g i (n i)) := by
      intro n hn
      have hsum_in := (Finset.mem_filter.mp hn).2
      have h1_le : 1 ≤ Real.exp (2 * |lam|) * Real.exp (-lam * u₀) *
          Real.exp (lam * ∑ i : Fin ℓ, gridPoint (Δ i) τ (n i)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine (Real.exp_zero ▸ Real.exp_le_exp.mpr ?_)
        have hdiff : |(∑ i : Fin ℓ, gridPoint (Δ i) τ (n i)) - u₀| ≤ 2 :=
          abs_le.mpr ⟨by linarith [hsum_in.1], by linarith [hsum_in.2]⟩
        have hbd : -(lam * ((∑ i : Fin ℓ, gridPoint (Δ i) τ (n i)) - u₀)) ≤ 2 * |lam| := by
          calc -(lam * ((∑ i : Fin ℓ, gridPoint (Δ i) τ (n i)) - u₀))
              ≤ |lam * ((∑ i : Fin ℓ, gridPoint (Δ i) τ (n i)) - u₀)| := neg_le_abs _
            _ = |lam| * |(∑ i : Fin ℓ, gridPoint (Δ i) τ (n i)) - u₀| := abs_mul _ _
            _ ≤ |lam| * 2 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
            _ = 2 * |lam| := mul_comm _ _
        linarith
      have hexp_prod : Real.exp (lam * ∑ i : Fin ℓ, gridPoint (Δ i) τ (n i)) =
          Real.exp (lam * gridPoint (Δ i₀) τ (n i₀)) *
            ∏ i ∈ Finset.univ.erase i₀, Real.exp (lam * gridPoint (Δ i) τ (n i)) := by
        rw [Finset.mul_sum, Real.exp_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hnn : 0 ≤ c i₀ * blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀) *
          ∏ i ∈ Finset.univ.erase i₀, g i (n i) :=
        mul_nonneg (mul_nonneg (hc i₀) (blkActProb_nonneg _ _ _ _ _ _ _ _))
          (Finset.prod_nonneg fun i _ => hg_nn i (n i))
      calc c i₀ * blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀) *
            ∏ i ∈ Finset.univ.erase i₀, g i (n i)
          ≤ (Real.exp (2 * |lam|) * Real.exp (-lam * u₀) *
              Real.exp (lam * ∑ i : Fin ℓ, gridPoint (Δ i) τ (n i))) *
            (c i₀ * blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀) *
              ∏ i ∈ Finset.univ.erase i₀, g i (n i)) := le_mul_of_one_le_left hnn h1_le
        _ = _ := by rw [hexp_prod, Finset.prod_mul_distrib]; ring
    -- Fiber `I_tot` by the rest coordinates `r : {i : Fin ℓ // i ≠ i₀} → ℤ`
    let Rest := {i : Fin ℓ // i ≠ i₀}
    let piRest : Finset (Rest → ℤ) := Fintype.piFinset (fun i : Rest => I_blk i.1)
    let proj : (Fin ℓ → ℤ) → (Rest → ℤ) := fun n i => n i.1
    have hmaps : ∀ n ∈ I_tot, proj n ∈ piRest := fun n hn => by
      rw [Fintype.mem_piFinset]; intro i
      exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn).1) i.1
    have hfib_sum : ∑ n ∈ I_tot,
          (Real.exp (lam * gridPoint (Δ i₀) τ (n i₀)) *
            blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀)) *
          (∏ i ∈ Finset.univ.erase i₀, (Real.exp (lam * gridPoint (Δ i) τ (n i)) * g i (n i))) ≤
        (Real.exp (2 * |lam| / Δ i₀) * blkConstBE B_max * Real.exp (2 * |lam| * B_max) * σ₀⁻¹ *
          (∫ ω : SteinhausSpace M,
            Real.exp (lam * steinhausPrimeBlockSum M (S i₀) (hSM i₀) (v i₀) (w i₀) ω) ∂(steinhausMeasure M))) *
        ∑ r ∈ piRest, ∏ i : Rest, (Real.exp (lam * gridPoint (Δ i.1) τ (r i)) * g i.1 (r i)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      set fib := I_tot.filter (fun n => proj n = r)
      have hprod_eq : ∀ n ∈ fib,
          ∏ i ∈ Finset.univ.erase i₀, (Real.exp (lam * gridPoint (Δ i) τ (n i)) * g i (n i)) =
          ∏ i : Rest, (Real.exp (lam * gridPoint (Δ i.1) τ (r i)) * g i.1 (r i)) := fun n hn => by
        have hpr : proj n = r := (Finset.mem_filter.mp hn).2
        refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          fun i hi => by
            have hni : n i = r ⟨i, (Finset.mem_erase.mp hi).1⟩ := congrFun hpr ⟨i, (Finset.mem_erase.mp hi).1⟩
            rw [hni]
      have hrew_fib : ∑ n ∈ fib,
          (Real.exp (lam * gridPoint (Δ i₀) τ (n i₀)) *
            blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀)) *
          (∏ i ∈ Finset.univ.erase i₀, (Real.exp (lam * gridPoint (Δ i) τ (n i)) * g i (n i))) =
        (∑ n ∈ fib, Real.exp (lam * gridPoint (Δ i₀) τ (n i₀)) *
            blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀)) *
          (∏ i : Rest, (Real.exp (lam * gridPoint (Δ i.1) τ (r i)) * g i.1 (r i))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun n hn => by rw [hprod_eq n hn]
      rw [hrew_fib]
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (hg_nn i.1 (r i)))
      have hinj0 : Set.InjOn (fun n : Fin ℓ → ℤ => n i₀) (fib : Set (Fin ℓ → ℤ)) := fun n₁ hn₁ n₂ hn₂ heq => by
        ext j
        by_cases hj : j = i₀
        · subst hj; exact heq
        · have h1 : proj n₁ ⟨j, hj⟩ = r ⟨j, hj⟩ := congrFun (Finset.mem_filter.mp hn₁).2 ⟨j, hj⟩
          have h2 : proj n₂ ⟨j, hj⟩ = r ⟨j, hj⟩ := congrFun (Finset.mem_filter.mp hn₂).2 ⟨j, hj⟩
          exact h1.trans h2.symm
      set I₀_fib := fib.image (fun n => n i₀)
      have hsum_img : ∑ n ∈ fib, Real.exp (lam * gridPoint (Δ i₀) τ (n i₀)) *
            blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀) =
          ∑ m ∈ I₀_fib, Real.exp (lam * gridPoint (Δ i₀) τ m) *
            blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ m := by
        rw [Finset.sum_image (fun x hx y hy h => hinj0 hx hy h)]
      rw [hsum_img]
      set a_r : ℝ := u₀ - 2 - ∑ i : Rest, gridPoint (Δ i.1) τ (r i)
      refine sum_blkActProb_tilted_interval_le (S i₀) (hSM i₀) (v i₀) (w i₀)
        (hΔ i₀) hBmax hσ₀ hbdd0 hvar0 τ a_r lam I₀_fib fun m hm => ?_
      obtain ⟨n, hn_fib, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hn_tot, hpr⟩ := Finset.mem_filter.mp hn_fib
      have hsum_in := (Finset.mem_filter.mp hn_tot).2
      have hsum_split : ∑ i : Fin ℓ, gridPoint (Δ i) τ (n i) =
          gridPoint (Δ i₀) τ (n i₀) + ∑ i : Rest, gridPoint (Δ i.1) τ (r i) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          fun i hi => by
            have heq : r ⟨i, (Finset.mem_erase.mp hi).1⟩ = n i := (congrFun hpr ⟨i, (Finset.mem_erase.mp hi).1⟩).symm
            rw [heq]
      exact ⟨by dsimp only [a_r]; linarith [hsum_in.1, hsum_split],
             by dsimp only [a_r]; linarith [hsum_in.2, hsum_split]⟩
    have hrest_fact : ∑ r ∈ piRest, ∏ i : Rest, (Real.exp (lam * gridPoint (Δ i.1) τ (r i)) * g i.1 (r i)) ≤
        (∏ i ∈ Finset.univ.erase i₀, ∫ ω : SteinhausSpace M,
          Real.exp (lam * steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω) ∂(steinhausMeasure M)) *
        (∏ i ∈ Finset.univ.erase i₀,
          (c i * Real.exp (2 * |lam| / Δ i) + ((I_blk i).card : ℝ) * Real.exp (|lam| * U_max i) * ε i)) := by
      have hpf : ∑ r ∈ piRest, ∏ i : Rest, (Real.exp (lam * gridPoint (Δ i.1) τ (r i)) * g i.1 (r i)) =
          ∏ i ∈ Finset.univ.erase i₀, ∑ m ∈ I_blk i, Real.exp (lam * gridPoint (Δ i) τ m) * g i m := by
        dsimp only [piRest]
        rw [← Finset.prod_univ_sum (t := fun i : Rest => I_blk i.1)
          (f := fun i m => Real.exp (lam * gridPoint (Δ i.1) τ m) * g i.1 m)]
        refine Finset.prod_bij (fun i _ => i.1)
          (fun i _ => Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hpf, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun m _ =>
        mul_nonneg (Real.exp_pos _).le (hg_nn i m)) fun i _ => ?_
      have h1 := sum_blk_tilted_factor_le (S i) (hSM i) (v i) (w i)
        (hΔ i) (hc i) (hε i) τ lam (I_blk i) (hU i)
      linarith [mul_comm (c i * Real.exp (2 * |lam| / Δ i) + ((I_blk i).card : ℝ) * Real.exp (|lam| * U_max i) * ε i)
        (∫ ω : SteinhausSpace M, Real.exp (lam * steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω)
          ∂(steinhausMeasure M))]
    refine (Finset.sum_le_sum htilt_pt).trans ?_
    have hrew_sum : ∑ n ∈ I_tot, c i₀ * Real.exp (2 * |lam|) * Real.exp (-lam * u₀) *
          (Real.exp (lam * gridPoint (Δ i₀) τ (n i₀)) * blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀)) *
          ∏ i ∈ Finset.univ.erase i₀, Real.exp (lam * gridPoint (Δ i) τ (n i)) * g i (n i) =
        c i₀ * Real.exp (2 * |lam|) * Real.exp (-lam * u₀) *
          ∑ n ∈ I_tot, Real.exp (lam * gridPoint (Δ i₀) τ (n i₀)) *
            blkActProb M (S i₀) (hSM i₀) (v i₀) (w i₀) (Δ i₀) τ (n i₀) *
            ∏ i ∈ Finset.univ.erase i₀, Real.exp (lam * gridPoint (Δ i) τ (n i)) * g i (n i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hrew_sum]
    have hZ0_nn : 0 ≤ Real.exp (2 * |lam| / Δ i₀) * blkConstBE B_max * Real.exp (2 * |lam| * B_max) * σ₀⁻¹ *
        (∫ ω : SteinhausSpace M,
          Real.exp (lam * steinhausPrimeBlockSum M (S i₀) (hSM i₀) (v i₀) (w i₀) ω) ∂(steinhausMeasure M)) := by
      have := blkConstBE_nonneg B_max
      have := steinhausPrimeBlockSum_integral_exp_ge_one (S i₀) (hSM i₀) (v i₀) (w i₀) lam
      positivity
    have hstep := hfib_sum.trans (mul_le_mul_of_nonneg_left hrest_fact hZ0_nn)
    have hprod_all : (∫ ω : SteinhausSpace M,
        Real.exp (lam * steinhausPrimeBlockSum M (S i₀) (hSM i₀) (v i₀) (w i₀) ω) ∂(steinhausMeasure M)) *
      (∏ i ∈ Finset.univ.erase i₀, ∫ ω : SteinhausSpace M,
        Real.exp (lam * steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω) ∂(steinhausMeasure M)) =
      ∏ i : Fin ℓ, ∫ ω : SteinhausSpace M,
        Real.exp (lam * steinhausPrimeBlockSum M (S i) (hSM i) (v i) (w i) ω) ∂(steinhausMeasure M) :=
      Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)
    have hmul := mul_le_mul_of_nonneg_left hstep
      (show 0 ≤ c i₀ * Real.exp (2 * |lam|) * Real.exp (-lam * u₀) by
        have := hc i₀; positivity)
    refine hmul.trans_eq ?_
    rw [Real.exp_add, ← hprod_all]; ring
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_blkActProb_le_one` for `S = {3}, Δ = 10, I = {0, 1}`. -/
example :
    ∑ n ∈ ({(0 : ℤ), 1} : Finset ℤ),
      blkActProb 3 {3} (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_three⟩)
        (fun _ => 1) (fun _ => 0) 10 0 n ≤ 1 :=
  sum_blkActProb_le_one {3} _ (fun _ => 1) (fun _ => 0) (by norm_num) 0 {0, 1}

end MicroWindow.LargeLambda
