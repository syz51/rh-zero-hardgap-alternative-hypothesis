/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.RatSteinhaus
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# companion Localization — Phase-Averaging Grid Cover & Hoeffding / Cubic MGF Bounds

100% pure-Mathlib formalization of the phase-averaging grid cover (`S01` §2 proof of Prop. 2.2)
and Hoeffding / cubic sub-Gaussian MGF bounds (`this-series`, Wave 2A-1):
1. `gridStep`, `gridPoint`, `gridCovered`: phase-shifted localization grids
   `u_i = (n_i + τ)(Δ_i⁻¹ + 6 Δ_i⁻⁴)`.
2. `phase_averaging_grid_cover_sum` & `phase_averaging_grid_cover_integral`: for any finite family
   with `∑_i 6 Δ_i⁻³ ≤ 1/2`, proves existence of `τ ∈ [0, 1)` covering any nonnegative finite sum
   or `[T, 2T]` integral with factor `≤ 4` (via finite uniform phase averaging at `N = 4 ℓ`).
3. `grid_widened_intervals_disjoint` & `grid_widened_closed_card_le_two`: widened intervals
   `[u_n - 3 Δ⁻⁴, u_n + Δ⁻¹ + 3 Δ⁻⁴]` have open interiors pairwise disjoint and closed multiplicity `≤ 2`.
4. `hoeffding_mgf_bound` & `steinhaus_hoeffding_mgf_bound`: exact Hoeffding MGF bound
   `E[exp(t X)] ≤ exp(t² M² / 2)` for zero-mean `|X| ≤ M` (`a.e.`) and independent Steinhaus sums.
5. `steinhaus_cubic_mgf_bound`: third-order MGF bound `E[exp(λ S)] ≤ exp(½ λ² σ² + ½ |λ|³ M₃)`
   for bounded zero-mean independent Steinhaus prime sums (`|λ| B_max ≤ 1`).
-/

set_option autoImplicit false

open scoped BigOperators NNReal Classical
open Complex Real Finset MeasureTheory ProbabilityTheory Set
open MicroWindow.RationalMVT

namespace MicroWindow.Localization

noncomputable section

/-! ## 1. Phase-Averaging Grid Cover (`S01` §2) -/

/-- Grid step `s(Δ) = Δ⁻¹ + 6 Δ⁻⁴`. -/
def gridStep (Δ : ℝ) : ℝ := Δ⁻¹ + 6 * Δ ^ (-4 : ℤ)

/-- Grid node `u(Δ, τ, n) = (n + τ) * (Δ⁻¹ + 6 Δ⁻⁴)`. -/
def gridPoint (Δ τ : ℝ) (n : ℤ) : ℝ := ((n : ℝ) + τ) * gridStep Δ

/-- Active-strip covering predicate: `∃ n : ℤ, y ∈ [u_n, u_n + Δ⁻¹]`. -/
def gridCovered (Δ τ y : ℝ) : Prop :=
  ∃ n : ℤ, y - gridPoint Δ τ n ∈ Set.Icc 0 Δ⁻¹

lemma gridStep_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < gridStep Δ := by
  unfold gridStep
  have h1 : 0 < Δ⁻¹ := inv_pos.mpr hΔ
  have h2 : 0 < Δ ^ (-4 : ℤ) := zpow_pos hΔ _
  linarith

/-- Widened intervals `[u_n - 3 Δ⁻⁴, u_n + Δ⁻¹ + 3 Δ⁻⁴]` are strictly ordered by `n`,
so any two distinct `n₁, n₂ : ℤ` have disjoint open interiors and at most 2 closed intervals
can contain any point `y : ℝ`. -/
lemma grid_widened_intervals_disjoint {Δ τ : ℝ} (hΔ : 0 < Δ) {n₁ n₂ : ℤ} (hne : n₁ ≠ n₂) :
    Disjoint (Set.Ioo (gridPoint Δ τ n₁ - 3 * Δ ^ (-4 : ℤ))
        (gridPoint Δ τ n₁ + Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)))
      (Set.Ioo (gridPoint Δ τ n₂ - 3 * Δ ^ (-4 : ℤ))
        (gridPoint Δ τ n₂ + Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))) := by
  have hstep : gridStep Δ = Δ⁻¹ + 6 * Δ ^ (-4 : ℤ) := rfl
  have hpos : 0 < gridStep Δ := gridStep_pos hΔ
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : (1 : ℝ) ≤ (n₂ : ℝ) - (n₁ : ℝ) := by
      have : n₁ + 1 ≤ n₂ := by omega
      have : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast this
      linarith
    have hgap : gridPoint Δ τ n₁ + gridStep Δ ≤ gridPoint Δ τ n₂ := by
      unfold gridPoint; nlinarith
    linarith [hy1.2, hy2.1, hstep]
  · have hdiff : (1 : ℝ) ≤ (n₁ : ℝ) - (n₂ : ℝ) := by
      have : n₂ + 1 ≤ n₁ := by omega
      have : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast this
      linarith
    have hgap : gridPoint Δ τ n₂ + gridStep Δ ≤ gridPoint Δ τ n₁ := by
      unfold gridPoint; nlinarith
    linarith [hy2.2, hy1.1, hstep]

lemma grid_widened_closed_card_le_two {Δ τ y : ℝ} (hΔ : 0 < Δ) (s : Finset ℤ) :
    (s.filter fun n => y ∈ Set.Icc (gridPoint Δ τ n - 3 * Δ ^ (-4 : ℤ))
      (gridPoint Δ τ n + Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))).card ≤ 2 := by
  have hstep : gridStep Δ = Δ⁻¹ + 6 * Δ ^ (-4 : ℤ) := rfl
  have hpos : 0 < gridStep Δ := gridStep_pos hΔ
  set t := s.filter fun n => y ∈ Set.Icc (gridPoint Δ τ n - 3 * Δ ^ (-4 : ℤ))
    (gridPoint Δ τ n + Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
  by_cases hempty : t = ∅
  · simp [hempty]
  · have hne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    set n₀ := t.min' hne
    have hn₀ : n₀ ∈ t := Finset.min'_mem t hne
    have hsub : t ⊆ ({n₀, n₀ + 1} : Finset ℤ) := by
      intro n hn
      have hge : n₀ ≤ n := Finset.min'_le t n hn
      have hy0 := (Finset.mem_filter.mp hn₀).2
      have hyn := (Finset.mem_filter.mp hn).2
      have hle : n ≤ n₀ + 1 := by
        by_contra hgt; push Not at hgt
        have hdiff : (2 : ℝ) ≤ (n : ℝ) - (n₀ : ℝ) := by
          have : n₀ + 2 ≤ n := by omega
          have : (n₀ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hgap : gridPoint Δ τ n₀ + 2 * gridStep Δ ≤ gridPoint Δ τ n := by
          unfold gridPoint; nlinarith
        linarith [hy0.2, hyn.1, hstep]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- Elementary discrete uniform phase count: out of `N ≥ 1` uniformly spaced shifts `k / N`,
at most `N * ε + 1` fail to fall into `[0, 1 - ε]` modulo `1`. -/
private lemma card_uncovered_uniform_phases {N : ℕ} (hN : 1 ≤ N) (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (((Finset.range N).filter fun k : ℕ =>
      1 - ε < Int.fract (x - (k : ℝ) / (N : ℝ))).card : ℝ) ≤ (N : ℝ) * ε + 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set q : ℤ := ⌊(N : ℝ) * x⌋
  set r : ℝ := Int.fract ((N : ℝ) * x)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hNx : (N : ℝ) * x = (q : ℝ) + r := by
    dsimp only [q, r]; rw [Int.fract, add_sub_cancel]
  -- Define the bijection `k ↦ b(k) = ((q - k) % N).toNat` on `Finset.range N`
  let b : ℕ → ℕ := fun k => ((q - (k : ℤ)) % (N : ℤ)).toNat
  have hb_lt : ∀ k : ℕ, b k < N := fun k => by
    dsimp only [b]
    have hmod_nn : 0 ≤ (q - (k : ℤ)) % (N : ℤ) := Int.emod_nonneg _ (by omega)
    have hmod_lt : (q - (k : ℤ)) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega
  have hb_fract : ∀ k : ℕ, Int.fract (x - (k : ℝ) / (N : ℝ)) = ((b k : ℝ) + r) / (N : ℝ) := fun k => by
    set a : ℤ := (q - (k : ℤ)) / (N : ℤ)
    have hdiv : q - (k : ℤ) = (N : ℤ) * a + (b k : ℤ) := by
      have hmod_nn : 0 ≤ (q - (k : ℤ)) % (N : ℤ) := Int.emod_nonneg _ (by omega)
      have hb_cast : (b k : ℤ) = (q - (k : ℤ)) % (N : ℤ) := Int.toNat_of_nonneg hmod_nn
      rw [hb_cast]; exact (Int.mul_ediv_add_emod (q - (k : ℤ)) (N : ℤ)).symm
    have hx_eq : x - (k : ℝ) / (N : ℝ) = (a : ℝ) + ((b k : ℝ) + r) / (N : ℝ) := by
      have hdivR : (q : ℝ) - (k : ℝ) = (N : ℝ) * (a : ℝ) + (b k : ℝ) := by exact_mod_cast hdiv
      field_simp [hNpos.ne']
      linarith [hNx, hdivR]
    rw [hx_eq, Int.fract_intCast_add]
    have h0 : 0 ≤ ((b k : ℝ) + r) / (N : ℝ) := div_nonneg (by positivity) hNpos.le
    have h1 : ((b k : ℝ) + r) / (N : ℝ) < 1 := by
      rw [div_lt_one hNpos]
      have hbltR : (b k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hb_lt k
      linarith
    exact Int.fract_eq_self.mpr ⟨h0, h1⟩
  -- `b` is injective on `Finset.range N`
  have hb_inj : Set.InjOn b (Finset.range N : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ < N := Finset.mem_range.mp hk₁
    have h2 : k₂ < N := Finset.mem_range.mp hk₂
    have hmod_eq : (q - (k₁ : ℤ)) % (N : ℤ) = (q - (k₂ : ℤ)) % (N : ℤ) := by
      have hn1 : 0 ≤ (q - (k₁ : ℤ)) % (N : ℤ) := Int.emod_nonneg _ (by omega)
      have hn2 : 0 ≤ (q - (k₂ : ℤ)) % (N : ℤ) := Int.emod_nonneg _ (by omega)
      dsimp only [b] at heq
      have := congrArg (fun n : ℕ => (n : ℤ)) heq
      rwa [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2] at this
    have hdvd : (N : ℤ) ∣ ((k₂ : ℤ) - (k₁ : ℤ)) := by
      have hsub : ((q - (k₁ : ℤ)) - (q - (k₂ : ℤ))) % (N : ℤ) = 0 :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_eq
      rw [show (q - (k₁ : ℤ)) - (q - (k₂ : ℤ)) = (k₂ : ℤ) - (k₁ : ℤ) by ring] at hsub
      exact Int.dvd_of_emod_eq_zero hsub
    obtain ⟨m, hm⟩ := hdvd
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hle : m ≤ -1 := by omega
        have hN0 : (0 : ℤ) ≤ (N : ℤ) := by omega
        have : (N : ℤ) * m ≤ -(N : ℤ) := by nlinarith
        omega
      · have hge : 1 ≤ m := by omega
        have hN0 : (0 : ℤ) ≤ (N : ℤ) := by omega
        have : (N : ℤ) ≤ (N : ℤ) * m := by nlinarith
        omega
    have hk_eq : (k₂ : ℤ) - (k₁ : ℤ) = 0 := by rw [hm, hm0, mul_zero]
    omega
  -- Image of filtered `k` lands in `Icc (N - 1 - ⌊N * ε⌋₊) (N - 1)`
  set F : Finset ℕ := (Finset.range N).filter fun k : ℕ => 1 - ε < Int.fract (x - (k : ℝ) / (N : ℝ))
  have himg : F.image b ⊆ Finset.Icc (N - 1 - ⌊(N : ℝ) * ε⌋₊) (N - 1) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hlt := (Finset.mem_filter.mp hk).2
    rw [hb_fract k, lt_div_iff₀ hNpos] at hlt
    have hfl : (N : ℝ) * ε < (⌊(N : ℝ) * ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hblt : b k ≤ N - 1 := by have := hb_lt k; omega
    have hb_ge : N - 1 - ⌊(N : ℝ) * ε⌋₊ ≤ b k := by
      by_contra hsmall; push Not at hsmall
      have hnat : b k + 1 + ⌊(N : ℝ) * ε⌋₊ ≤ N - 1 := by omega
      have hreal : (b k : ℝ) + 1 + (⌊(N : ℝ) * ε⌋₊ : ℝ) ≤ (N : ℝ) - 1 := by
        have : ((b k + 1 + ⌊(N : ℝ) * ε⌋₊ : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hN, Nat.cast_one] at this
        push_cast at this; exact this
      nlinarith
    exact Finset.mem_Icc.mpr ⟨hb_ge, hblt⟩
  have hcard_eq : (F.image b).card = F.card :=
    Finset.card_image_of_injOn (hb_inj.mono (Finset.filter_subset _ _))
  have hcard_le : F.card ≤ ⌊(N : ℝ) * ε⌋₊ + 1 := by
    rw [← hcard_eq]
    refine (Finset.card_le_card himg).trans ?_
    rw [Nat.card_Icc]
    omega
  have hcast : (F.card : ℝ) ≤ (⌊(N : ℝ) * ε⌋₊ : ℝ) + 1 := by exact_mod_cast hcard_le
  linarith [Nat.floor_le (mul_nonneg hNpos.le hε)]

/-- Pointwise phase-averaging lower bound: for `ℓ ≥ 1`, `Δ_i > 0` with `∑ 6 Δ_i⁻³ ≤ 1/2`,
at least `1/4` of the `N = 4 ℓ` uniform phases `τ_k = k / (4 ℓ)` cover ANY `y : Fin ℓ → ℝ`. -/
theorem phase_averaging_pointwise_lb {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Δ : Fin ℓ → ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hsum : ∑ i : Fin ℓ, 6 * (Δ i) ^ (-3 : ℤ) ≤ 1 / 2)
    (y : Fin ℓ → ℝ) :
    let N := 4 * ℓ
    (N : ℝ) / 4 ≤ ∑ k ∈ Finset.range N,
      (if ∀ i : Fin ℓ, gridCovered (Δ i) ((k : ℝ) / (N : ℝ)) (y i) then (1 : ℝ) else 0) := by
  intro N
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let bad (i : Fin ℓ) : Finset ℕ :=
    (Finset.range N).filter fun k : ℕ => ¬gridCovered (Δ i) ((k : ℝ) / (N : ℝ)) (y i)
  have hbad_sub : ∀ i : Fin ℓ,
      bad i ⊆ (Finset.range N).filter fun k : ℕ =>
        1 - 6 * (Δ i) ^ (-3 : ℤ) < Int.fract (y i / gridStep (Δ i) - (k : ℝ) / (N : ℝ)) := by
    intro i k hk
    obtain ⟨hkR, hnot⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hkR, ?_⟩
    by_contra hle; push Not at hle
    apply hnot
    -- Set `n = ⌊y_i / s_i - k / N⌋`!
    set s := gridStep (Δ i)
    have hs_pos : 0 < s := gridStep_pos (hΔ i)
    set n : ℤ := ⌊y i / s - (k : ℝ) / (N : ℝ)⌋
    refine ⟨n, ?_, ?_⟩
    · have h0 := Int.fract_nonneg (y i / s - (k : ℝ) / (N : ℝ))
      unfold gridPoint
      rw [Int.fract] at h0
      have hmul := mul_nonneg h0 hs_pos.le
      have heq : (y i / s - (k : ℝ) / (N : ℝ) - (n : ℝ)) * s = y i - ((n : ℝ) + (k : ℝ) / (N : ℝ)) * s := by
        field_simp [hs_pos.ne']; ring
      linarith
    · have hfrac_le : Int.fract (y i / s - (k : ℝ) / (N : ℝ)) ≤ (Δ i)⁻¹ / s := by
        have hstep_eq : s = (Δ i)⁻¹ + 6 * (Δ i) ^ (-4 : ℤ) := rfl
        have hratio : 1 - 6 * (Δ i) ^ (-3 : ℤ) ≤ (Δ i)⁻¹ / s := by
          rw [le_div_iff₀ hs_pos, hstep_eq]
          have hpow : (Δ i) ^ (-3 : ℤ) * (Δ i)⁻¹ = (Δ i) ^ (-4 : ℤ) := by
            rw [← zpow_neg_one, ← zpow_add₀ (hΔ i).ne']; norm_num
          have hnn : 0 ≤ 6 * (Δ i) ^ (-3 : ℤ) * (6 * (Δ i) ^ (-4 : ℤ)) := by
            have := zpow_pos (hΔ i) (-3); have := zpow_pos (hΔ i) (-4); positivity
          nlinarith [hpow]
        linarith
      unfold gridPoint
      rw [Int.fract] at hfrac_le
      have hmul := mul_le_mul_of_nonneg_right hfrac_le hs_pos.le
      have heq1 : (y i / s - (k : ℝ) / (N : ℝ) - (n : ℝ)) * s = y i - ((n : ℝ) + (k : ℝ) / (N : ℝ)) * s := by
        field_simp [hs_pos.ne']; ring
      have heq2 : (Δ i)⁻¹ / s * s = (Δ i)⁻¹ := div_mul_cancel₀ _ hs_pos.ne'
      linarith
  have hbad_card : ∀ i : Fin ℓ, ((bad i).card : ℝ) ≤ (N : ℝ) * (6 * (Δ i) ^ (-3 : ℤ)) + 1 := fun i =>
    (Nat.cast_le.mpr (Finset.card_le_card (hbad_sub i))).trans
      (card_uncovered_uniform_phases hN1 (y i / gridStep (Δ i)) (by have := zpow_pos (hΔ i) (-3); positivity))
  set U := Finset.univ.biUnion bad
  have hU_card : (U.card : ℝ) ≤ 3 * (N : ℝ) / 4 := by
    have h1 : (U.card : ℝ) ≤ ∑ i : Fin ℓ, ((bad i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ i : Fin ℓ, ((bad i).card : ℝ) ≤
        ∑ i : Fin ℓ, ((N : ℝ) * (6 * (Δ i) ^ (-3 : ℤ)) + 1) :=
      Finset.sum_le_sum fun i _ => hbad_card i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    have hN4 : (ℓ : ℝ) = (N : ℝ) / 4 := by dsimp only [N]; push_cast; ring
    nlinarith [h1, h2, hsum, hN4]
  set G : Finset ℕ := (Finset.range N).filter fun k : ℕ => ∀ i : Fin ℓ, gridCovered (Δ i) ((k : ℝ) / (N : ℝ)) (y i)
  have hsum_G : ∑ k ∈ Finset.range N,
      (if ∀ i : Fin ℓ, gridCovered (Δ i) ((k : ℝ) / (N : ℝ)) (y i) then (1 : ℝ) else 0) = (G.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcover : Finset.range N ⊆ G ∪ U := by
    intro k hk
    by_cases hall : ∀ i : Fin ℓ, gridCovered (Δ i) ((k : ℝ) / (N : ℝ)) (y i)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, hall⟩)
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨hk, hi⟩⟩)
  have hcard_tot : N ≤ G.card + U.card := by
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ ≤ (G ∪ U).card := Finset.card_le_card hcover
      _ ≤ G.card + U.card := Finset.card_union_le G U
  have hcard_totR : (N : ℝ) ≤ (G.card : ℝ) + (U.card : ℝ) := by exact_mod_cast hcard_tot
  rw [hsum_G]; linarith

/-- **Phase-Averaging Grid Cover (Finite Sum Form — for Discrete RH Zero Average `E₀`):**
For any finite set `Z`, nonnegative weights `w : Z → ℝ`, and `ℓ ≥ 1` with `∑ 6 Δ_i⁻³ ≤ 1/2`,
there exists `τ ∈ [0, 1)` such that `∑_{z ∈ Z} w z ≤ 4 ∑_{z ∈ Z} 1_{covered(τ)}(Y z) w z`. -/
theorem phase_averaging_grid_cover_sum {ι : Type*} (Z : Finset ι) (w : ι → ℝ)
    (hw : ∀ z ∈ Z, 0 ≤ w z) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Δ : Fin ℓ → ℝ)
    (hΔ : ∀ i, 0 < Δ i) (hsum : ∑ i : Fin ℓ, 6 * (Δ i) ^ (-3 : ℤ) ≤ 1 / 2)
    (Y : Fin ℓ → ι → ℝ) :
    ∃ τ ∈ Set.Ico (0 : ℝ) 1,
      ∑ z ∈ Z, w z ≤ 4 * ∑ z ∈ Z,
        (if ∀ i : Fin ℓ, gridCovered (Δ i) τ (Y i z) then w z else 0) := by
  classical
  set N := 4 * ℓ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let S : ℕ → ℝ := fun k => ∑ z ∈ Z,
    (if ∀ i : Fin ℓ, gridCovered (Δ i) ((k : ℝ) / (N : ℝ)) (Y i z) then w z else 0)
  have havg : ((N : ℝ) / 4) * (∑ z ∈ Z, w z) ≤ ∑ k ∈ Finset.range N, S k := by
    dsimp only [S]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have hpt := phase_averaging_pointwise_lb hℓ Δ hΔ hsum (fun i => Y i z)
    have hmul := mul_le_mul_of_nonneg_right hpt (hw z hz)
    rw [Finset.sum_mul] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
    split_ifs <;> simp
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range N) S hne
  have hsum_le : ∑ k ∈ Finset.range N, S k ≤ (N : ℝ) * S k₀ := by
    calc ∑ k ∈ Finset.range N, S k
        ≤ ∑ _k ∈ Finset.range N, S k₀ := Finset.sum_le_sum fun k hk => hmax k hk
      _ = (N : ℝ) * S k₀ := by simp
  refine ⟨(k₀ : ℝ) / (N : ℝ), ⟨by positivity, (div_lt_one hNpos).mpr (by exact_mod_cast Finset.mem_range.mp hk₀)⟩, ?_⟩
  have hle : ((N : ℝ) / 4) * (∑ z ∈ Z, w z) ≤ (N : ℝ) * S k₀ := havg.trans hsum_le
  nlinarith

/-- **Phase-Averaging Grid Cover (Continuous Integral Form — for Continuous Average `E`):**
For any `T ≤ U`, nonnegative `F : ℝ → ℝ`, and `ℓ ≥ 1` with `∑ 6 Δ_i⁻³ ≤ 1/2`,
if `F` and each covered restriction are interval-integrable on `[T, U]`, then
there exists `τ ∈ [0, 1)` such that
`∫ t in T..U, F t ≤ 4 * ∫ t in T..U, (if ∀ i, gridCovered (Δ i) τ (Y i t) then F t else 0)`. -/
theorem phase_averaging_grid_cover_integral {T U : ℝ} (hTU : T ≤ U)
    (F : ℝ → ℝ) (hF_nn : ∀ t, 0 ≤ F t) (hF_int : IntervalIntegrable F volume T U)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Δ : Fin ℓ → ℝ) (hΔ : ∀ i, 0 < Δ i)
    (hsum : ∑ i : Fin ℓ, 6 * (Δ i) ^ (-3 : ℤ) ≤ 1 / 2) (Y : Fin ℓ → ℝ → ℝ)
    (hcov_int : ∀ τ : ℝ, IntervalIntegrable
      (fun t => if ∀ i : Fin ℓ, gridCovered (Δ i) τ (Y i t) then F t else 0) volume T U) :
    ∃ τ ∈ Set.Ico (0 : ℝ) 1,
      ∫ t in T..U, F t ≤ 4 * ∫ t in T..U,
        (if ∀ i : Fin ℓ, gridCovered (Δ i) τ (Y i t) then F t else 0) := by
  classical
  set N := 4 * ℓ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let f (k : ℕ) (t : ℝ) : ℝ :=
    if ∀ i : Fin ℓ, gridCovered (Δ i) ((k : ℝ) / (N : ℝ)) (Y i t) then F t else 0
  let S : ℕ → ℝ := fun k => ∫ t in T..U, f k t
  have hsum_int : ∀ (s : Finset ℕ),
      IntervalIntegrable (fun t => ∑ k ∈ s, f k t) volume T U ∧
        ∫ t in T..U, (∑ k ∈ s, f k t) = ∑ k ∈ s, S k := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨intervalIntegrable_const, by simp⟩
    | cons c u _ ih =>
      have hc : IntervalIntegrable (f c) volume T U := hcov_int ((c : ℝ) / (N : ℝ))
      simp_rw [Finset.sum_cons]
      exact ⟨hc.add ih.1, by rw [intervalIntegral.integral_add hc ih.1, ih.2]⟩
  have havg : ((N : ℝ) / 4) * (∫ t in T..U, F t) ≤ ∑ k ∈ Finset.range N, S k := by
    rw [← intervalIntegral.integral_const_mul, ← (hsum_int (Finset.range N)).2]
    refine intervalIntegral.integral_mono_on hTU (hF_int.const_mul _) (hsum_int (Finset.range N)).1 fun t _ => ?_
    have hpt := phase_averaging_pointwise_lb hℓ Δ hΔ hsum (fun i => Y i t)
    have hmul := mul_le_mul_of_nonneg_right hpt (hF_nn t)
    rw [Finset.sum_mul] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun k _ => ?_)
    dsimp only [f]; split_ifs <;> simp
  have hne : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range N) S hne
  have hsum_le : ∑ k ∈ Finset.range N, S k ≤ (N : ℝ) * S k₀ := by
    calc ∑ k ∈ Finset.range N, S k
        ≤ ∑ _k ∈ Finset.range N, S k₀ := Finset.sum_le_sum fun k hk => hmax k hk
      _ = (N : ℝ) * S k₀ := by simp
  refine ⟨(k₀ : ℝ) / (N : ℝ), ⟨by positivity, (div_lt_one hNpos).mpr (by exact_mod_cast Finset.mem_range.mp hk₀)⟩, ?_⟩
  have hle : ((N : ℝ) / 4) * (∫ t in T..U, F t) ≤ (N : ℝ) * S k₀ := havg.trans hsum_le
  nlinarith

/-! ## 2. Hoeffding's Lemma & Cubic MGF Bound for Independent Steinhaus Sums -/

/-- **Hoeffding's Lemma (`hoeffding_mgf_bound`):**
For any probability measure `μ` and zero-mean `X : Ω → ℝ` (`∫ X ∂μ = 0`) with `|X ω| ≤ M` (`a.e.`),
`E[exp(t X)] ≤ exp(t² M² / 2)` for ALL `t ∈ ℝ`. -/
theorem hoeffding_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) {M : ℝ} (hM : 0 ≤ M)
    (hmean : ∫ ω, X ω ∂μ = 0) (hbdd : ∀ᵐ ω ∂μ, |X ω| ≤ M) (t : ℝ) :
    ∫ ω, Real.exp (t * X ω) ∂μ ≤ Real.exp (t ^ 2 * M ^ 2 / 2) := by
  have hIcc : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-M) M := hbdd.mono fun ω hω => abs_le.mp hω
  have hsub := hasSubgaussianMGF_of_mem_Icc hX hIcc
  have hmgf := hsub.mgf_le t
  simp only [mgf, hmean, sub_zero] at hmgf
  refine hmgf.trans_eq (congrArg Real.exp ?_)
  have hnorm : ‖M - -M‖ = 2 * M := by
    rw [Real.norm_eq_abs, show M - -M = 2 * M by ring, abs_of_nonneg (by linarith)]
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, hnorm]
  ring

/-- **Independent Steinhaus Hoeffding Bound (`steinhaus_hoeffding_mgf_bound`):**
For `S(ω) = ∑_{p ∈ B} f_p(ω_p)` with continuous zero-mean `f_p : AddCircle 1 → ℝ` bounded by `M_p`,
`E_r[exp(t S)] ≤ exp((t² / 2) ∑_{p ∈ B} M_p²)` for ALL `t ∈ ℝ`. -/
theorem steinhaus_hoeffding_mgf_bound {M : ℕ} (B : Finset ℕ) (hB : B ⊆ primesUpTo M)
    (f : ℕ → AddCircle (1 : ℝ) → ℝ) (Bnd : ℕ → ℝ)
    (hcont : ∀ p ∈ B, Continuous (f p))
    (hBnd : ∀ p ∈ B, 0 ≤ Bnd p)
    (hmean : ∀ p ∈ B, ∫ x : AddCircle (1 : ℝ), f p x ∂(@AddCircle.haarAddCircle (1 : ℝ) _) = 0)
    (hbdd : ∀ p ∈ B, ∀ x : AddCircle (1 : ℝ), |f p x| ≤ Bnd p) (t : ℝ) :
    ∫ ω : SteinhausSpace M,
        Real.exp (t * ∑ p ∈ B.attach, f p.1 (ω ⟨p.1, hB p.2⟩)) ∂(steinhausMeasure M) ≤
      Real.exp ((t ^ 2 / 2) * ∑ p ∈ B, (Bnd p) ^ 2) := by
  have hfact : ∀ ω : SteinhausSpace M,
      Real.exp (t * ∑ p ∈ B.attach, f p.1 (ω ⟨p.1, hB p.2⟩)) =
        ∏ q : {q : ℕ // q ∈ primesUpTo M},
          (if q.1 ∈ B then Real.exp (t * f q.1 (ω q)) else 1) := fun ω => by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter]
    refine Finset.prod_bij (fun p _ => (⟨p.1, hB p.2⟩ : {q : ℕ // q ∈ primesUpTo M})) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
    · intro p₁ _ p₂ _ h
      exact Subtype.ext (congrArg (fun x : {q : ℕ // q ∈ primesUpTo M} => x.1) h)
    · intro q hq
      have hqB : q.1 ∈ B := (Finset.mem_filter.mp hq).2
      exact ⟨⟨q.1, hqB⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · intro p _; rfl
  simp_rw [hfact]
  unfold steinhausMeasure
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (q : {q : ℕ // q ∈ primesUpTo M}) (x : AddCircle (1 : ℝ)) =>
      if q.1 ∈ B then Real.exp (t * f q.1 x) else 1)]
  have hprod_le :
      ∏ q : {q : ℕ // q ∈ primesUpTo M},
        ∫ x : AddCircle (1 : ℝ), (if q.1 ∈ B then Real.exp (t * f q.1 x) else 1)
          ∂(@AddCircle.haarAddCircle (1 : ℝ) _) ≤
      ∏ q : {q : ℕ // q ∈ primesUpTo M},
        (if q.1 ∈ B then Real.exp (t ^ 2 * (Bnd q.1) ^ 2 / 2) else 1) := by
    refine Finset.prod_le_prod₀ (fun q _ => MeasureTheory.integral_nonneg fun x => by
      split_ifs <;> positivity) fun q _ => ?_
    by_cases hqB : q.1 ∈ B
    · simp only [hqB, ↓reduceIte]
      exact hoeffding_mgf_bound (hcont q.1 hqB).measurable.aemeasurable (hBnd q.1 hqB)
        (hmean q.1 hqB) (Filter.Eventually.of_forall (hbdd q.1 hqB)) t
    · simp [hqB]
  refine hprod_le.trans_eq ?_
  rw [← Finset.prod_filter, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
  · intro q hq; exact (Finset.mem_filter.mp hq).2
  · intro q₁ _ q₂ _ h; exact Subtype.ext h
  · intro p hp; exact ⟨⟨p, hB hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  · intro q _; congr 1; ring

/-- Elementary third-order exponential upper bound: for `|y| ≤ 1`,
`exp y ≤ 1 + y + y² / 2 + |y|³ / 2`. -/
lemma exp_le_quadratic_add_cubic {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + |y| ^ 3 / 2 := by
  have h1 := Real.exp_bound (x := y) hy (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h1
  have hle := (abs_le.mp h1).2
  have hconst : ((3 : ℕ).succ : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℝ)) ≤ 1 / 2 := by
    norm_num [Nat.factorial]
  have h3 : |y| ^ 3 * (((3 : ℕ).succ : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℝ))) ≤ |y| ^ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left hconst (pow_nonneg (abs_nonneg y) 3)
    linarith
  linarith

/-- **Independent Steinhaus Third-Order MGF Bound (`steinhaus_cubic_mgf_bound`):**
For continuous zero-mean `f_p : AddCircle 1 → ℝ` with `|f_p| ≤ B_max` and `|λ| * B_max ≤ 1`,
`E_r[exp(λ S)] ≤ exp((λ² / 2) ∑ Var_0(f_p) + (|λ|³ / 2) ∑ E_0[|f_p|³])`. -/
theorem steinhaus_cubic_mgf_bound {M : ℕ} (B : Finset ℕ) (hB : B ⊆ primesUpTo M)
    (f : ℕ → AddCircle (1 : ℝ) → ℝ) {B_max lam : ℝ}
    (hcont : ∀ p ∈ B, Continuous (f p))
    (hmean : ∀ p ∈ B, ∫ x : AddCircle (1 : ℝ), f p x ∂(@AddCircle.haarAddCircle (1 : ℝ) _) = 0)
    (hbdd : ∀ p ∈ B, ∀ x : AddCircle (1 : ℝ), |f p x| ≤ B_max)
    (hlam : |lam| * B_max ≤ 1) :
    ∫ ω : SteinhausSpace M,
        Real.exp (lam * ∑ p ∈ B.attach, f p.1 (ω ⟨p.1, hB p.2⟩)) ∂(steinhausMeasure M) ≤
      Real.exp ((lam ^ 2 / 2) *
          (∑ p ∈ B, ∫ x : AddCircle (1 : ℝ), (f p x) ^ 2 ∂(@AddCircle.haarAddCircle (1 : ℝ) _)) +
        (|lam| ^ 3 / 2) *
          (∑ p ∈ B, ∫ x : AddCircle (1 : ℝ), |f p x| ^ 3 ∂(@AddCircle.haarAddCircle (1 : ℝ) _))) := by
  have hfact : ∀ ω : SteinhausSpace M,
      Real.exp (lam * ∑ p ∈ B.attach, f p.1 (ω ⟨p.1, hB p.2⟩)) =
        ∏ q : {q : ℕ // q ∈ primesUpTo M},
          (if q.1 ∈ B then Real.exp (lam * f q.1 (ω q)) else 1) := fun ω => by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter]
    refine Finset.prod_bij (fun p _ => (⟨p.1, hB p.2⟩ : {q : ℕ // q ∈ primesUpTo M})) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
    · intro p₁ _ p₂ _ h
      exact Subtype.ext (congrArg (fun x : {q : ℕ // q ∈ primesUpTo M} => x.1) h)
    · intro q hq
      have hqB : q.1 ∈ B := (Finset.mem_filter.mp hq).2
      exact ⟨⟨q.1, hqB⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · intro p _; rfl
  simp_rw [hfact]
  unfold steinhausMeasure
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (q : {q : ℕ // q ∈ primesUpTo M}) (x : AddCircle (1 : ℝ)) =>
      if q.1 ∈ B then Real.exp (lam * f q.1 x) else 1)]
  let μ := @AddCircle.haarAddCircle (1 : ℝ) _
  have h1factor : ∀ p ∈ B,
      ∫ x : AddCircle (1 : ℝ), Real.exp (lam * f p x) ∂μ ≤
        Real.exp ((lam ^ 2 / 2) * (∫ x, (f p x) ^ 2 ∂μ) + (|lam| ^ 3 / 2) * (∫ x, |f p x| ^ 3 ∂μ)) := by
    intro p hp
    have hci : Continuous (f p) := hcont p hp
    have hint_e : Integrable (fun x => Real.exp (lam * f p x)) μ :=
      (Real.continuous_exp.comp (continuous_const.mul hci)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint1 : Integrable (fun x => lam * f p x) μ :=
      (continuous_const.mul hci).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x => (lam * f p x) ^ 2 / 2) μ :=
      (((continuous_const.mul hci).pow 2).div_const 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint3 : Integrable (fun x => |lam * f p x| ^ 3 / 2) μ :=
      ((((continuous_const.mul hci).abs).pow 3).div_const 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ x, Real.exp (lam * f p x) ≤
        1 + lam * f p x + (lam * f p x) ^ 2 / 2 + |lam * f p x| ^ 3 / 2 := fun x =>
      exp_le_quadratic_add_cubic (by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hbdd p hp x) (abs_nonneg _)).trans hlam)
    have hint12 : Integrable (fun x => 1 + lam * f p x) μ :=
      (integrable_const (1 : ℝ)).add hint1
    have hint123 : Integrable (fun x => 1 + lam * f p x + (lam * f p x) ^ 2 / 2) μ :=
      hint12.add hint2
    have hint1234 : Integrable (fun x => 1 + lam * f p x + (lam * f p x) ^ 2 / 2 + |lam * f p x| ^ 3 / 2) μ :=
      hint123.add hint3
    have hmono := MeasureTheory.integral_mono hint_e hint1234 hpt
    rw [MeasureTheory.integral_add hint123 hint3,
      MeasureTheory.integral_add hint12 hint2,
      MeasureTheory.integral_add (integrable_const (1 : ℝ)) hint1,
      MeasureTheory.integral_const, probReal_univ, one_smul,
      MeasureTheory.integral_const_mul, hmean p hp, mul_zero, add_zero] at hmono
    have heq2 : ∫ x, (lam * f p x) ^ 2 / 2 ∂μ = (lam ^ 2 / 2) * ∫ x, (f p x) ^ 2 ∂μ := by
      have hfun : (fun x => (lam * f p x) ^ 2 / 2) = fun x => (lam ^ 2 / 2) * (f p x) ^ 2 := by
        ext x; ring
      rw [hfun, MeasureTheory.integral_const_mul]
    have heq3 : ∫ x, |lam * f p x| ^ 3 / 2 ∂μ = (|lam| ^ 3 / 2) * ∫ x, |f p x| ^ 3 ∂μ := by
      have hfun : (fun x => |lam * f p x| ^ 3 / 2) = fun x => (|lam| ^ 3 / 2) * |f p x| ^ 3 := by
        ext x; rw [abs_mul, mul_pow]; ring
      rw [hfun, MeasureTheory.integral_const_mul]
    rw [heq2, heq3] at hmono
    have hexp := Real.add_one_le_exp
      ((lam ^ 2 / 2) * ∫ x, (f p x) ^ 2 ∂μ + (|lam| ^ 3 / 2) * ∫ x, |f p x| ^ 3 ∂μ)
    exact hmono.trans (by linarith)
  have hprod_le :
      ∏ q : {q : ℕ // q ∈ primesUpTo M},
        ∫ x : AddCircle (1 : ℝ), (if q.1 ∈ B then Real.exp (lam * f q.1 x) else 1) ∂μ ≤
      ∏ q : {q : ℕ // q ∈ primesUpTo M},
        (if q.1 ∈ B then
          Real.exp ((lam ^ 2 / 2) * (∫ x, (f q.1 x) ^ 2 ∂μ) + (|lam| ^ 3 / 2) * (∫ x, |f q.1 x| ^ 3 ∂μ))
        else 1) := by
    refine Finset.prod_le_prod₀ (fun q _ => MeasureTheory.integral_nonneg fun x => by
      split_ifs <;> positivity) fun q _ => ?_
    by_cases hqB : q.1 ∈ B
    · simp only [hqB, ↓reduceIte]; exact h1factor q.1 hqB
    · simp [hqB]
  refine hprod_le.trans_eq ?_
  rw [← Finset.prod_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
  refine Finset.prod_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
  · intro q hq; exact (Finset.mem_filter.mp hq).2
  · intro q₁ _ q₂ _ h; exact Subtype.ext h
  · intro p hp; exact ⟨⟨p, hB hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  · intro q _; rfl

end

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness #1: Hoeffding's lemma on a Dirac point mass at `0` with `M = 1, t = 2`. -/
example :
    ∫ _ : Unit, Real.exp ((2 : ℝ) * (0 : ℝ)) ∂(Measure.dirac ()) ≤ Real.exp ((2 : ℝ) ^ 2 * 1 ^ 2 / 2) :=
  hoeffding_mgf_bound aemeasurable_const zero_le_one (by simp)
    (Filter.Eventually.of_forall fun _ => by norm_num) 2

/-- Non-vacuity witness #2: Phase-averaging grid cover on a 1-block grid at `Δ = 10`. -/
example :
    ∃ τ ∈ Set.Ico (0 : ℝ) 1,
      ∑ _z ∈ ({(0 : ℝ)} : Finset ℝ), (1 : ℝ) ≤
        4 * ∑ z ∈ ({(0 : ℝ)} : Finset ℝ),
          (if ∀ i : Fin 1, gridCovered ((fun _ => (10 : ℝ)) i) τ ((fun _ x => x) i z) then (1 : ℝ) else 0) :=
  phase_averaging_grid_cover_sum {0} (fun _ => 1) (fun _ _ => zero_le_one) le_rfl
    (fun _ => 10) (fun _ => by norm_num) (by norm_num) (fun _ x => x)

end MicroWindow.Localization
