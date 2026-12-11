/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.InvZetaAndMellinTails
import HardGapBarrier1.HadamardBFH.T2A_FarZeros
import HardGapBarrier1.HadamardBFH.T2A_HadamardShiftPart2
import FormalMath.Zeta23.RvM.LocalCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — 100% Zero-Hard-Gap RH-Only Good Cap Heights

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
Proves `exists_good_cap_height_rh`: under `RiemannHypothesis` alone (ZERO Hard-Gap, ZERO Chowla,
ZERO `TT25`), for every `A ≥ 16` there exists a zero-free height `u ∈ [A, A + 1]` with
`‖invZeta (σ + i u)‖ ≤ C_cap * A ^ (1 / 16)` uniformly for ALL `σ ∈ [1 / 2, 5 / 4]`, via discrete
finite-set Markov averaging over zero-free grid midpoints + `hadamard_zeta_ratio_stirling` +
`far_zeros_log_sum_le` + `zetaZeroConfig_local_count`.
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open ZeroHardGapAH.PureAHBase
open HardGapBarrier1.HadamardBFH

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Elementary Algebraic Helpers & Universal Right-Strip `χ` Bound -/

private lemma half_log_one_add_sq_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * Real.log (1 + t ^ 2) ≤ 2 * Real.sqrt t := by
  have h1 : (1 / 2 : ℝ) * Real.log (1 + t ^ 2) ≤ 2 * Real.log (1 + Real.sqrt t) := by
    have h4 : (1 + Real.sqrt t) ^ 4 = 1 + 4 * Real.sqrt t + 6 * Real.sqrt t ^ 2 +
        4 * Real.sqrt t ^ 2 * Real.sqrt t + (Real.sqrt t ^ 2) ^ 2 := by ring
    have hlog := Real.log_le_log (by positivity)
      (by rw [h4, Real.sq_sqrt ht]; nlinarith [Real.sqrt_nonneg t, sq_nonneg t] : 1 + t ^ 2 ≤ (1 + Real.sqrt t) ^ 4)
    rw [Real.log_pow] at hlog; norm_num at hlog; linarith
  linarith [Real.log_le_sub_one_of_pos (by linarith [Real.sqrt_nonneg t] : (0 : ℝ) < 1 + Real.sqrt t)]

private lemma sum_inv_sqrt_half_le (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 : ℝ) / Real.sqrt ((m : ℝ) + 1 / 2) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : (1 : ℝ) / Real.sqrt ((n : ℝ) + 1 / 2) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      have hpos : 0 < Real.sqrt ((n : ℝ) + 1 / 2) := Real.sqrt_pos.mpr (by positivity)
      have h1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by nlinarith
      have hle_sum : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) + 1 / 2) := by
        have hsq_l : (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) ^ 2 =
            2 * (n : ℝ) + 1 + 2 * Real.sqrt (((n + 1 : ℕ) : ℝ) * (n : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]; nlinarith
        have hsq_r : (2 * Real.sqrt ((n : ℝ) + 1 / 2)) ^ 2 = 4 * (n : ℝ) + 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hsq_p : (2 * Real.sqrt (((n + 1 : ℕ) : ℝ) * (n : ℝ))) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; nlinarith
        have hprod : 2 * Real.sqrt (((n + 1 : ℕ) : ℝ) * (n : ℝ)) ≤ 2 * (n : ℝ) + 1 := by
          nlinarith [Real.sqrt_nonneg (((n + 1 : ℕ) : ℝ) * (n : ℝ))]
        nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ), hpos]
      rw [div_le_iff₀ hpos]
      have hdiff_nn : 0 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by push_cast; linarith))
      nlinarith
    linarith

private lemma sum_Icc_inv_sq_le_two (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  have haux : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          rw [show 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) by
            field_simp [hk_pos.ne', hk1_pos.ne']; push_cast; ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by push_cast; nlinarith)
        linarith [ih hk1]
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · have := haux M (Nat.one_le_iff_ne_zero.mpr hM0)
    have hnn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

/-! ## 2. 100% Zero-Hard-Gap RH-Only Good Cap Height (`exists_good_cap_height_rh`) -/

private lemma sum_mult_window_le {A₀ a b : ℝ}
    (hloc : ∀ t : ℝ, (Zeta23.zetaZeroConfig.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (_hA₀ : 0 ≤ A₀) {F : Finset Zeta23.zetaZeroConfig.carrier}
    (hF : ∀ ρ ∈ F, a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b) (hab : b ≤ a + 1) :
    ∑ ρ ∈ F, (Zeta23.zeroMult (ρ : ℂ) : ℝ) ≤ A₀ * Real.log (|a| + 3) := by
  have hW := Zeta23.zetaZeroConfig.window_finite a (a + 1)
  have hsub : F.image (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ)) ⊆ hW.toFinset := by
    intro z hz
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1, h2⟩ := hF ρ hρ
    exact hW.mem_toFinset.mpr ⟨ρ.2, h1, h2.trans hab⟩
  have hinj : ∑ ρ ∈ F, (Zeta23.zeroMult (ρ : ℂ) : ℝ) =
      ∑ z ∈ F.image (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ)), (Zeta23.zeroMult z : ℝ) :=
    (Finset.sum_image (f := fun z : ℂ => (Zeta23.zeroMult z : ℝ))
      (g := fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ)) (fun _ _ _ _ h => Subtype.ext h)).symm
  have hN_eq : ∑ z ∈ hW.toFinset, (Zeta23.zeroMult z : ℝ) = (Zeta23.zetaZeroConfig.N a (a + 1) : ℝ) := by
    rw [Zeta23.ZeroConfig.N, finsum_mem_eq_finite_toFinset_sum _ hW]; push_cast; rfl
  calc ∑ ρ ∈ F, (Zeta23.zeroMult (ρ : ℂ) : ℝ)
      = ∑ z ∈ F.image (fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ)), (Zeta23.zeroMult z : ℝ) := hinj
    _ ≤ ∑ z ∈ hW.toFinset, (Zeta23.zeroMult z : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
    _ = (Zeta23.zetaZeroConfig.N a (a + 1) : ℝ) := hN_eq
    _ ≤ A₀ * Real.log (|a| + 3) := hloc a

private lemma zeta_ne_zero_gt_half (hRH : RiemannHypothesis) {σ u : ℝ} (hσ : 1 / 2 < σ) (hu : 0 < u) :
    riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := by
  by_cases h1 : 1 ≤ σ
  · exact riemannZeta_ne_zero_of_one_le_re (by simp [h1])
  · intro h0
    have hre := hRH _ h0
      (fun ⟨n, hn⟩ => by have := congrArg Complex.im hn; simp at this; linarith)
      (fun h => by have := congrArg Complex.im h; simp at this; linarith)
    simp at hre; linarith

set_option maxHeartbeats 1200000 in
/-- **100% Zero-Hard-Gap RH-Only Good Cap Height (`exists_good_cap_height_rh`):**
Under `RiemannHypothesis` alone (ZERO Hard-Gap, ZERO Chowla, ZERO `TT25`), for every `A ≥ 16`
there exists a zero-free height `u ∈ [A, A + 1]` such that
`‖invZeta (σ + i u)‖ ≤ C_cap * A ^ (1 / 16)` uniformly for ALL `σ ∈ [1 / 2, 5 / 4]`. -/
theorem exists_good_cap_height_rh (hRH : RiemannHypothesis) :
    ∃ C_cap : ℝ, 0 < C_cap ∧
      ∀ {A : ℝ}, 16 ≤ A →
        ∃ u : ℝ, A ≤ u ∧ u ≤ A + 1 ∧
          riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) ≠ 0 ∧
          ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 5 / 4 →
            ‖invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ C_cap * A ^ (1 / 16 : ℝ) := by
  classical
  obtain ⟨A₀, hA₀_ge1, hloc⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  obtain ⟨C_far, hC_far, hfar⟩ := far_zeros_log_sum_le
  set β₁ : ℝ := (1 / (20000 * A₀)) ^ 2
  have hβ₁_pos : 0 < β₁ := by positivity
  have hβ₁_le : β₁ ≤ 1 / 2 := by
    have h1 : 1 / (20000 * A₀) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc β₁ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ 1 / 2 := by norm_num
  have hsqrt_β₁ : Real.sqrt β₁ = 1 / (20000 * A₀) := Real.sqrt_sq (by positivity)
  obtain ⟨C_rh, hC_rh, hrh⟩ := norm_invZeta_ge_half_add_le hRH hβ₁_pos hβ₁_le
  set C_cap : ℝ := (2 * C_rh) * Real.exp (C_far + 20)
  refine ⟨C_cap, by positivity, fun {A} hA16 => ?_⟩
  have hA_pos : 0 < A := by linarith
  have hW_all := Zeta23.zetaZeroConfig.window_finite (A / 2 - 1) (3 * A + 1)
  let S_all : Finset Zeta23.zetaZeroConfig.carrier :=
    hW_all.toFinset.attach.map
      ⟨fun z => ⟨z.1, (hW_all.mem_toFinset.mp z.2).1⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  let F_near : Finset Zeta23.zetaZeroConfig.carrier :=
    S_all.filter fun ρ => (ρ : ℂ).im ∈ Set.Icc (A - 1) (A + 2)
  let F_mid : Finset Zeta23.zetaZeroConfig.carrier :=
    S_all.filter fun ρ => (ρ : ℂ).im ∈ Set.Icc (A / 2) (3 * A) ∧ (ρ : ℂ).im ∉ Set.Icc (A - 1) (A + 2)
  have hS_cov : ∀ ρ : Zeta23.zetaZeroConfig.carrier, (ρ : ℂ).im ∈ Set.Icc (A / 2) (3 * A) → ρ ∈ S_all := by
    intro ρ hρ
    have hmem : (ρ : ℂ) ∈ hW_all.toFinset := hW_all.mem_toFinset.mpr ⟨ρ.2, by linarith [hρ.1], by linarith [hρ.2]⟩
    exact Finset.mem_map.mpr ⟨⟨(ρ : ℂ), hmem⟩, Finset.mem_attach _ _, rfl⟩
  set N : ℕ := 2 * (F_near.card + 1)
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let u_pt : ℕ → ℝ := fun k => A + (2 * (k : ℝ) + 1) / (2 * (N : ℝ))
  let G : Finset ℕ := (Finset.range N).filter fun k => ∀ ρ ∈ F_near, 1 / (2 * (N : ℝ)) ≤ |u_pt k - (ρ : ℂ).im|
  have hG_card : (N : ℝ) / 2 ≤ (G.card : ℝ) := by
    let B : Finset ℕ := (Finset.range N).filter fun k => ∃ ρ ∈ F_near, |u_pt k - (ρ : ℂ).im| < 1 / (2 * (N : ℝ))
    have hdisj : Disjoint G B := Finset.disjoint_filter.mpr fun k _ h1 ⟨ρ, hρ, hlt⟩ => not_le.mpr hlt (h1 ρ hρ)
    have hunion : G ∪ B = Finset.range N := by
      ext k; simp only [G, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
      · intro hk
        by_cases h : ∀ ρ ∈ F_near, 1 / (2 * (N : ℝ)) ≤ |u_pt k - (ρ : ℂ).im|
        · exact Or.inl ⟨hk, h⟩
        · push Not at h; exact Or.inr ⟨hk, h⟩
    have hB_le : B.card ≤ F_near.card := by
      have hch : ∀ k : ℕ, k ∈ B → ∃ ρ ∈ F_near, |u_pt k - (ρ : ℂ).im| < 1 / (2 * (N : ℝ)) :=
        fun k hk => (Finset.mem_filter.mp hk).2
      rw [← Finset.card_attach (s := B)]
      let g : {k // k ∈ B} → Zeta23.zetaZeroConfig.carrier := fun k => (hch k.1 k.2).choose
      have hg_maps : Set.MapsTo g (B.attach : Set {k // k ∈ B}) (F_near : Set Zeta23.zetaZeroConfig.carrier) :=
        fun k _ => (hch k.1 k.2).choose_spec.1
      have hg_inj : Set.InjOn g (B.attach : Set {k // k ∈ B}) := by
        intro k₁ _ k₂ _ heq
        by_contra hne
        have hk_ne : k₁.1 ≠ k₂.1 := fun h => hne (Subtype.ext h)
        have h1 := (hch k₁.1 k₁.2).choose_spec.2
        have h2 := (hch k₂.1 k₂.2).choose_spec.2
        rw [show (hch k₁.1 k₁.2).choose = (hch k₂.1 k₂.2).choose from heq] at h1
        have htri : |u_pt k₁.1 - u_pt k₂.1| < 1 / (N : ℝ) := by
          calc |u_pt k₁.1 - u_pt k₂.1| = |(u_pt k₁.1 - ((hch k₂.1 k₂.2).choose : ℂ).im) -
                (u_pt k₂.1 - ((hch k₂.1 k₂.2).choose : ℂ).im)| := by ring_nf
            _ ≤ _ := abs_sub _ _
            _ < 1 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) := add_lt_add h1 h2
            _ = 1 / (N : ℝ) := by ring
        have hge : 1 / (N : ℝ) ≤ |u_pt k₁.1 - u_pt k₂.1| := by
          have hd : u_pt k₁.1 - u_pt k₂.1 = ((k₁.1 : ℝ) - (k₂.1 : ℝ)) / (N : ℝ) := by
            dsimp only [u_pt]; field_simp [hNr_pos.ne']; ring
          rw [hd, abs_div, abs_of_pos hNr_pos]
          refine div_le_div_of_nonneg_right ?_ hNr_pos.le
          rcases Nat.lt_or_gt_of_ne hk_ne with h | h
          · have : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast h
            rw [abs_of_nonpos (by linarith)]; linarith
          · have : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast h
            rw [abs_of_nonneg (by linarith)]; linarith
        linarith
      exact Finset.card_le_card_of_injOn g hg_maps hg_inj
    have hsum_card : G.card + B.card = N := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    have hG_nat : F_near.card + 2 ≤ G.card := by omega
    have h1 : (N : ℝ) = 2 * ((F_near.card : ℝ) + 1) := by dsimp only [N]; push_cast; ring
    have h2 : (F_near.card : ℝ) + 2 ≤ (G.card : ℝ) := by exact_mod_cast hG_nat
    linarith
  have hG_ne : G.Nonempty := Finset.card_pos.mp (by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; rw [h0, Nat.cast_zero] at hG_card; linarith)
  have hnear_one : ∀ ρ ∈ F_near,
      ∑ k ∈ G, (1 / 2 : ℝ) * Real.log (1 + β₁ ^ 2 / (u_pt k - (ρ : ℂ).im) ^ 2) ≤
        32 * Real.sqrt β₁ * (N : ℝ) := by
    intro ρ hρ
    have hρI := (Finset.mem_filter.mp hρ).2
    let bucket : ℕ → ℕ := fun k => Nat.floor ((N : ℝ) * |u_pt k - (ρ : ℂ).im|)
    have hmaps : ∀ k ∈ G, bucket k ∈ Finset.range (3 * N + 2) := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hu_lo : A ≤ u_pt k := by dsimp only [u_pt]; linarith [show (0 : ℝ) ≤ (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) by positivity]
      have hu_hi : u_pt k ≤ A + 1 := by
        dsimp only [u_pt]
        have : 2 * (k : ℝ) + 1 ≤ 2 * (N : ℝ) := by
          have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
          linarith
        linarith [(div_le_one (by positivity)).mpr this]
      have habs : |u_pt k - (ρ : ℂ).im| ≤ 2 := abs_le.mpr ⟨by linarith [hρI.2], by linarith [hρI.1]⟩
      rw [Finset.mem_range]
      have hfl : (bucket k : ℝ) ≤ (N : ℝ) * 2 :=
        (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left habs hNr_pos.le)
      have hfl_n : bucket k ≤ 2 * N := by exact_mod_cast (by push_cast; linarith : (bucket k : ℝ) ≤ ((2 * N : ℕ) : ℝ))
      omega
    have hfib_card : ∀ m : ℕ, (G.filter fun k => bucket k = m).card ≤ 2 := fun m => by
      have hside : ∀ (s : ℝ), s = 1 ∨ s = -1 →
          ((G.filter fun k => bucket k = m).filter fun k => 0 ≤ s * (u_pt k - (ρ : ℂ).im)).card ≤ 1 := by
        intro s hs
        refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
        by_contra hne
        have h1 := Finset.mem_filter.mp hk₁; have h2 := Finset.mem_filter.mp hk₂
        have hb : ∀ {k : ℕ}, k ∈ G.filter (fun k => bucket k = m) → 0 ≤ s * (u_pt k - (ρ : ℂ).im) →
            (m : ℝ) ≤ (N : ℝ) * (s * (u_pt k - (ρ : ℂ).im)) ∧ (N : ℝ) * (s * (u_pt k - (ρ : ℂ).im)) < (m : ℝ) + 1 := by
          intro k hk hsg
          have habs_s : |u_pt k - (ρ : ℂ).im| = s * (u_pt k - (ρ : ℂ).im) := by
            rcases hs with rfl | rfl
            · rw [one_mul] at hsg ⊢; exact abs_of_nonneg hsg
            · rw [neg_one_mul, neg_sub] at hsg ⊢; exact (abs_of_nonpos (by linarith)).trans (by ring)
          have hfl1 := Nat.floor_le (by positivity : 0 ≤ (N : ℝ) * |u_pt k - (ρ : ℂ).im|)
          have hfl2 := Nat.lt_floor_add_one ((N : ℝ) * |u_pt k - (ρ : ℂ).im|)
          rw [show Nat.floor _ = m from (Finset.mem_filter.mp hk).2, habs_s] at hfl1 hfl2
          exact ⟨hfl1, hfl2⟩
        obtain ⟨hd1, hd1'⟩ := hb h1.1 h1.2; obtain ⟨hd2, hd2'⟩ := hb h2.1 h2.2
        have hdiff : (N : ℝ) * (u_pt k₁ - u_pt k₂) = (k₁ : ℝ) - (k₂ : ℝ) := by
          dsimp only [u_pt]; field_simp [hNr_pos.ne']; ring
        have hk_sep : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) ∨ (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · exact Or.inl (by exact_mod_cast h)
          · exact Or.inr (by exact_mod_cast h)
        rcases hs with rfl | rfl <;> rcases hk_sep with h | h <;> nlinarith
      let Fp := (G.filter fun k => bucket k = m).filter fun k => 0 ≤ (1 : ℝ) * (u_pt k - (ρ : ℂ).im)
      let Fm := (G.filter fun k => bucket k = m).filter fun k => 0 ≤ (-1 : ℝ) * (u_pt k - (ρ : ℂ).im)
      have hsub : G.filter (fun k => bucket k = m) ⊆ Fp ∪ Fm := fun k hk => by
        rcases le_or_gt (ρ : ℂ).im (u_pt k) with h | h
        · exact Finset.mem_union_left Fm (Finset.mem_filter.mpr ⟨hk, by linarith⟩)
        · exact Finset.mem_union_right Fp (Finset.mem_filter.mpr ⟨hk, by linarith⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le Fp Fm).trans
        (Nat.add_le_add (hside 1 (Or.inl rfl)) (hside (-1) (Or.inr rfl))))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ m ∈ Finset.range (3 * N + 2), ∑ k ∈ G.filter (fun k => bucket k = m),
            (1 / 2 : ℝ) * Real.log (1 + β₁ ^ 2 / (u_pt k - (ρ : ℂ).im) ^ 2)
        ≤ ∑ m ∈ Finset.range (3 * N + 2), 4 * Real.sqrt β₁ * Real.sqrt (2 * (N : ℝ)) *
            (1 / Real.sqrt ((m : ℝ) + 1 / 2)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hterm : ∀ k ∈ G.filter (fun k => bucket k = m),
              (1 / 2 : ℝ) * Real.log (1 + β₁ ^ 2 / (u_pt k - (ρ : ℂ).im) ^ 2) ≤
                2 * Real.sqrt β₁ * Real.sqrt (2 * (N : ℝ)) * (1 / Real.sqrt ((m : ℝ) + 1 / 2)) := by
            intro k hk
            have hkG := (Finset.mem_filter.mp hk).1
            have hbm : bucket k = m := (Finset.mem_filter.mp hk).2
            have hd_min : 1 / (2 * (N : ℝ)) ≤ |u_pt k - (ρ : ℂ).im| := (Finset.mem_filter.mp hkG).2 ρ hρ
            have hd_pos : 0 < |u_pt k - (ρ : ℂ).im| := lt_of_lt_of_le (by positivity) hd_min
            have hdist_ge : ((m : ℝ) + 1 / 2) / (2 * (N : ℝ)) ≤ |u_pt k - (ρ : ℂ).im| := by
              rcases eq_or_ne m 0 with rfl | hm0
              · simp only [Nat.cast_zero, zero_add]
                exact (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hd_min
              · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
                have hfl : (m : ℝ) ≤ (N : ℝ) * |u_pt k - (ρ : ℂ).im| := by rw [← hbm]; exact Nat.floor_le (by positivity)
                rw [div_le_iff₀ (by positivity)]; linarith
            rw [show β₁ ^ 2 / (u_pt k - (ρ : ℂ).im) ^ 2 = (β₁ / |u_pt k - (ρ : ℂ).im|) ^ 2 by rw [div_pow, sq_abs]]
            have h1 := half_log_one_add_sq_le_two_sqrt (div_nonneg hβ₁_pos.le hd_pos.le)
            have h2 : β₁ / |u_pt k - (ρ : ℂ).im| ≤ β₁ * (2 * (N : ℝ)) / ((m : ℝ) + 1 / 2) := by
              rw [div_le_div_iff₀ hd_pos (by positivity)]
              have := (div_le_iff₀ (by positivity)).mp hdist_ge; nlinarith
            have h3 : Real.sqrt (β₁ / |u_pt k - (ρ : ℂ).im|) ≤
                Real.sqrt β₁ * Real.sqrt (2 * (N : ℝ)) * (1 / Real.sqrt ((m : ℝ) + 1 / 2)) := by
              calc Real.sqrt (β₁ / |u_pt k - (ρ : ℂ).im|)
                  ≤ Real.sqrt (β₁ * (2 * (N : ℝ)) / ((m : ℝ) + 1 / 2)) := Real.sqrt_le_sqrt h2
                _ = Real.sqrt β₁ * Real.sqrt (2 * (N : ℝ)) / Real.sqrt ((m : ℝ) + 1 / 2) := by
                    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hβ₁_pos.le]
                _ = Real.sqrt β₁ * Real.sqrt (2 * (N : ℝ)) * (1 / Real.sqrt ((m : ℝ) + 1 / 2)) := by ring
            linarith
          calc ∑ k ∈ G.filter (fun k => bucket k = m), _
              ≤ ∑ _k ∈ G.filter (fun k => bucket k = m),
                  (2 * Real.sqrt β₁ * Real.sqrt (2 * (N : ℝ)) * (1 / Real.sqrt ((m : ℝ) + 1 / 2))) :=
                Finset.sum_le_sum hterm
            _ = ((G.filter (fun k => bucket k = m)).card : ℝ) *
                  (2 * Real.sqrt β₁ * Real.sqrt (2 * (N : ℝ)) * (1 / Real.sqrt ((m : ℝ) + 1 / 2))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * (2 * Real.sqrt β₁ * Real.sqrt (2 * (N : ℝ)) * (1 / Real.sqrt ((m : ℝ) + 1 / 2))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card m) (by positivity)
            _ = 4 * Real.sqrt β₁ * Real.sqrt (2 * (N : ℝ)) * (1 / Real.sqrt ((m : ℝ) + 1 / 2)) := by ring
      _ = 4 * Real.sqrt β₁ * Real.sqrt (2 * (N : ℝ)) *
            ∑ m ∈ Finset.range (3 * N + 2), (1 : ℝ) / Real.sqrt ((m : ℝ) + 1 / 2) := by rw [← Finset.mul_sum]
      _ ≤ 4 * Real.sqrt β₁ * Real.sqrt (2 * (N : ℝ)) * (2 * Real.sqrt ((3 * N + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_half_le (3 * N + 2)) (by positivity)
      _ ≤ 32 * Real.sqrt β₁ * (N : ℝ) := by
          have hprod : Real.sqrt (2 * (N : ℝ)) * Real.sqrt ((3 * N + 2 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
            rw [← Real.sqrt_mul (by positivity)]
            have hle : 2 * (N : ℝ) * ((3 * N + 2 : ℕ) : ℝ) ≤ (4 * (N : ℝ)) ^ 2 := by
              have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
              push_cast; nlinarith
            exact (Real.sqrt_le_sqrt hle).trans (by rw [Real.sqrt_sq (by positivity)])
          nlinarith [Real.sqrt_nonneg β₁]
  -- Total multiplicity of `F_near` is `≤ 4 * A₀ * log (A + 5)` (4 unit windows!)
  have hnear_mult : ∑ ρ ∈ F_near, (Zeta23.zeroMult (ρ : ℂ) : ℝ) ≤ 4 * A₀ * Real.log (A + 5) := by
    let F1 := F_near.filter fun ρ : Zeta23.zetaZeroConfig.carrier => (ρ : ℂ).im ≤ A - 1
    let F2 := F_near.filter fun ρ : Zeta23.zetaZeroConfig.carrier => A - 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ A
    let F3 := F_near.filter fun ρ : Zeta23.zetaZeroConfig.carrier => A < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ A + 1
    let F4 := F_near.filter fun ρ : Zeta23.zetaZeroConfig.carrier => A + 1 < (ρ : ℂ).im
    have hsub : F_near ⊆ F1 ∪ (F2 ∪ (F3 ∪ F4)) := fun ρ hρ => by
      by_cases h1 : (ρ : ℂ).im ≤ A - 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, h1⟩)
      · push Not at h1
        by_cases h2 : (ρ : ℂ).im ≤ A
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, h1, h2⟩))
        · push Not at h2
          by_cases h3 : (ρ : ℂ).im ≤ A + 1
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, h2, h3⟩)))
          · push Not at h3
            exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, h3⟩)))
    have hsum_u : ∀ X Y : Finset Zeta23.zetaZeroConfig.carrier,
        ∑ ρ ∈ X ∪ Y, (Zeta23.zeroMult (ρ : ℂ) : ℝ) ≤
          (∑ ρ ∈ X, (Zeta23.zeroMult (ρ : ℂ) : ℝ)) + ∑ ρ ∈ Y, (Zeta23.zeroMult (ρ : ℂ) : ℝ) := fun X Y => by
      have := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult (ρ : ℂ) : ℝ))
      have hnn : 0 ≤ ∑ ρ ∈ X ∩ Y, (Zeta23.zeroMult (ρ : ℂ) : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
    have h1 := sum_mult_window_le hloc (by linarith) (F := F1) (a := A - 2) (b := A - 1)
      (fun ρ hρ => ⟨by linarith [(Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2.1], (Finset.mem_filter.mp hρ).2⟩) (by linarith)
    have h2 := sum_mult_window_le hloc (by linarith) (F := F2) (a := A - 1) (b := A)
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2) (by linarith)
    have h3 := sum_mult_window_le hloc (by linarith) (F := F3) (a := A) (b := A + 1)
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2) (by linarith)
    have h4 := sum_mult_window_le hloc (by linarith) (F := F4) (a := A + 1) (b := A + 2)
      (fun ρ hρ => ⟨(Finset.mem_filter.mp hρ).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2.2⟩) (by linarith)
    have hl1 : Real.log (|A - 2| + 3) ≤ Real.log (A + 5) := Real.log_le_log (by positivity) (by rw [abs_of_pos (by linarith)]; linarith)
    have hl2 : Real.log (|A - 1| + 3) ≤ Real.log (A + 5) := Real.log_le_log (by positivity) (by rw [abs_of_pos (by linarith)]; linarith)
    have hl3 : Real.log (|A| + 3) ≤ Real.log (A + 5) := Real.log_le_log (by positivity) (by rw [abs_of_pos (by linarith)]; linarith)
    have hl4 : Real.log (|A + 1| + 3) ≤ Real.log (A + 5) := Real.log_le_log (by positivity) (by rw [abs_of_pos (by linarith)]; linarith)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult (ρ : ℂ) : ℝ)) hsub fun _ _ _ => Nat.cast_nonneg _
    nlinarith [hsum_u F1 (F2 ∪ (F3 ∪ F4)), hsum_u F2 (F3 ∪ F4), hsum_u F3 F4, hA₀_ge1]
  have hsum_G : ∑ k ∈ G, ∑ ρ ∈ F_near,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + β₁ ^ 2 / (u_pt k - (ρ : ℂ).im) ^ 2)) ≤
      ∑ _k ∈ G, ((1 / 64 : ℝ) * Real.log (A + 5)) := by
    rw [Finset.sum_comm]
    calc ∑ ρ ∈ F_near, ∑ k ∈ G, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
            ((1 / 2 : ℝ) * Real.log (1 + β₁ ^ 2 / (u_pt k - (ρ : ℂ).im) ^ 2))
        = ∑ ρ ∈ F_near, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
            ∑ k ∈ G, (1 / 2 : ℝ) * Real.log (1 + β₁ ^ 2 / (u_pt k - (ρ : ℂ).im) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ ρ ∈ F_near, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * (32 * Real.sqrt β₁ * (N : ℝ)) :=
          Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left (hnear_one ρ hρ) (Nat.cast_nonneg _)
      _ = (∑ ρ ∈ F_near, (Zeta23.zeroMult (ρ : ℂ) : ℝ)) * (32 * Real.sqrt β₁ * (N : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * A₀ * Real.log (A + 5)) * (32 * Real.sqrt β₁ * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hnear_mult (by positivity)
      _ ≤ (G.card : ℝ) * ((1 / 64 : ℝ) * Real.log (A + 5)) := by
          rw [hsqrt_β₁]
          have hlog_nn : 0 ≤ Real.log (A + 5) := Real.log_nonneg (by linarith)
          have hsimp : (4 * A₀ * Real.log (A + 5)) * (32 * (1 / (20000 * A₀)) * (N : ℝ)) =
              (128 / 20000 : ℝ) * (N : ℝ) * Real.log (A + 5) := by field_simp [(by linarith : A₀ ≠ 0)]; ring
          rw [hsimp]; nlinarith [hG_card]
      _ = ∑ _k ∈ G, ((1 / 64 : ℝ) * Real.log (A + 5)) := by rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨k₀, hk₀G, hk₀_le⟩ := Finset.exists_le_of_sum_le hG_ne hsum_G
  set u₀ : ℝ := u_pt k₀
  have hk₀N : k₀ < N := Finset.mem_range.mp (Finset.mem_filter.mp hk₀G).1
  have hu₀_lo : A ≤ u₀ := by dsimp only [u₀, u_pt]; linarith [show (0 : ℝ) ≤ (2 * (k₀ : ℝ) + 1) / (2 * (N : ℝ)) by positivity]
  have hu₀_hi : u₀ ≤ A + 1 := by
    dsimp only [u₀, u_pt]
    have : 2 * (k₀ : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (k₀ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk₀N
      linarith
    linarith [(div_le_one (by positivity)).mpr this]
  have hζ_half_ne : riemannZeta ((1 / 2 : ℂ) + (u₀ : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hnt : Zeta23.IsNontrivialZero ((1 / 2 : ℂ) + (u₀ : ℂ) * Complex.I) := ⟨h0, by simp, by simp; norm_num⟩
    let ρ₀ : Zeta23.zetaZeroConfig.carrier := ⟨(1 / 2 : ℂ) + (u₀ : ℂ) * Complex.I, by rw [Zeta23.zetaZeroConfig_carrier]; exact hnt⟩
    have hρ₀S : ρ₀ ∈ S_all := hS_cov ρ₀ ⟨by simp [ρ₀]; linarith, by simp [ρ₀]; linarith⟩
    have hρ₀N : ρ₀ ∈ F_near := Finset.mem_filter.mpr ⟨hρ₀S, by simp [ρ₀]; exact ⟨by linarith, by linarith⟩⟩
    have hd := (Finset.mem_filter.mp hk₀G).2 ρ₀ hρ₀N
    rw [show u_pt k₀ = u₀ from rfl, show (ρ₀ : ℂ).im = u₀ by simp [ρ₀], sub_self, abs_zero] at hd
    linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
  -- Bound the mid-zero sum `F_mid` at `u₀` via unit shells `m = ⌊|u₀ - γ|⌋ ≥ 1`!
  have hmid_le : ∑ ρ ∈ F_mid, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
      ((1 / 2 : ℝ) * Real.log (1 + β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2)) ≤ (1 / 128 : ℝ) * Real.log (3 * A + 6) := by
    set M_mid : ℕ := Nat.ceil (3 * A) + 1
    let sh : Zeta23.zetaZeroConfig.carrier → ℕ := fun ρ => Nat.floor |u₀ - (ρ : ℂ).im|
    have hdist1 : ∀ ρ ∈ F_mid, 1 ≤ |u₀ - (ρ : ℂ).im| := fun ρ hρ => by
      have hnot := (Finset.mem_filter.mp hρ).2.2
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    have hmaps : ∀ ρ ∈ F_mid, sh ρ ∈ Finset.Icc 1 M_mid := fun ρ hρ => by
      have hI := (Finset.mem_filter.mp hρ).2.1
      have h1 : 1 ≤ sh ρ := Nat.le_floor (hdist1 ρ hρ)
      have h2 : |u₀ - (ρ : ℂ).im| ≤ 3 * A := abs_le.mpr ⟨by linarith [hI.2], by linarith [hI.1]⟩
      have h3 : sh ρ ≤ Nat.ceil (3 * A) := by
        have hfl : (sh ρ : ℝ) ≤ (Nat.ceil (3 * A) : ℝ) := (Nat.floor_le (abs_nonneg _)).trans (h2.trans (Nat.le_ceil _))
        exact_mod_cast hfl
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ m ∈ Finset.Icc 1 M_mid, ∑ ρ ∈ F_mid.filter (fun ρ => sh ρ = m),
            (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2))
        ≤ ∑ m ∈ Finset.Icc 1 M_mid, ((1 / 2 : ℝ) * (β₁ ^ 2 / (m : ℝ) ^ 2)) * (3 * A₀ * Real.log (3 * A + 6)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          let Fm := F_mid.filter (fun ρ => sh ρ = m)
          have hFm_dist : ∀ ρ ∈ Fm, (m : ℝ) ≤ |u₀ - (ρ : ℂ).im| ∧ |u₀ - (ρ : ℂ).im| < (m : ℝ) + 1 := fun ρ hρ => by
            have hsh : sh ρ = m := (Finset.mem_filter.mp hρ).2
            exact ⟨hsh ▸ Nat.floor_le (abs_nonneg _), hsh ▸ Nat.lt_floor_add_one _⟩
          have hterm : ∀ ρ ∈ Fm, (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
              ((1 / 2 : ℝ) * Real.log (1 + β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2)) ≤
              (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ((1 / 2 : ℝ) * (β₁ ^ 2 / (m : ℝ) ^ 2)) := fun ρ hρ => by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hlog : Real.log (1 + β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2) ≤ β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2 := by
              have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2); linarith
            have hsq : (m : ℝ) ^ 2 ≤ (u₀ - (ρ : ℂ).im) ^ 2 := by
              rw [← sq_abs (u₀ - (ρ : ℂ).im)]; exact pow_le_pow_left₀ hm_pos.le (hFm_dist ρ hρ).1 2
            have hdiv : β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2 ≤ β₁ ^ 2 / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hm_pos 2) hsq
            linarith
          have hmult_m : ∑ ρ ∈ Fm, (Zeta23.zeroMult (ρ : ℂ) : ℝ) ≤ 3 * A₀ * Real.log (3 * A + 6) := by
            let A1 := Fm.filter fun ρ : Zeta23.zetaZeroConfig.carrier => u₀ + (m : ℝ) - 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ u₀ + (m : ℝ)
            let A2 := Fm.filter fun ρ : Zeta23.zetaZeroConfig.carrier => u₀ + (m : ℝ) < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ u₀ + (m : ℝ) + 1
            let A3 := Fm.filter fun ρ : Zeta23.zetaZeroConfig.carrier => u₀ - (m : ℝ) - 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ u₀ - (m : ℝ)
            have hsub3 : Fm ⊆ A1 ∪ (A2 ∪ A3) := fun ρ hρ => by
              obtain ⟨hlo, hhi⟩ := hFm_dist ρ hρ
              rcases lt_or_ge u₀ (ρ : ℂ).im with hgt | hle
              · rw [abs_of_neg (by linarith)] at hlo hhi
                rcases eq_or_lt_of_le hlo with heq | hlt
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, by linarith, by linarith⟩)
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, by linarith, by linarith⟩))
              · rw [abs_of_nonneg (by linarith)] at hlo hhi
                exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, by linarith, by linarith⟩))
            have hsum_u : ∀ X Y : Finset Zeta23.zetaZeroConfig.carrier,
                ∑ ρ ∈ X ∪ Y, (Zeta23.zeroMult (ρ : ℂ) : ℝ) ≤
                  (∑ ρ ∈ X, (Zeta23.zeroMult (ρ : ℂ) : ℝ)) + ∑ ρ ∈ Y, (Zeta23.zeroMult (ρ : ℂ) : ℝ) := fun X Y => by
              have := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult (ρ : ℂ) : ℝ))
              have hnn : (0 : ℝ) ≤ ∑ ρ ∈ X ∩ Y, (Zeta23.zeroMult (ρ : ℂ) : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
              linarith
            -- If `Fm` is empty, sum is 0; if nonempty, `m ≤ 2 A + 1` so `|u₀ ± m ± 1| + 3 ≤ 3 A + 6`
            by_cases hFm_emp : Fm = ∅
            · rw [hFm_emp, Finset.sum_empty]; have := Real.log_nonneg (show (1 : ℝ) ≤ 3 * A + 6 by linarith); positivity
            · obtain ⟨ρ₁, hρ₁⟩ := Finset.nonempty_iff_ne_empty.mpr hFm_emp
              have hρ₁I := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ₁).1).2.1
              have hm_le : (m : ℝ) ≤ 2 * A + 1 :=
                (hFm_dist ρ₁ hρ₁).1.trans (abs_le.mpr ⟨by linarith [hρ₁I.2], by linarith [hρ₁I.1]⟩)
              have h1 := sum_mult_window_le hloc (by linarith) (F := A1) (a := u₀ + (m : ℝ) - 1) (b := u₀ + (m : ℝ))
                (fun ρ hρ => (Finset.mem_filter.mp hρ).2) (by linarith)
              have h2 := sum_mult_window_le hloc (by linarith) (F := A2) (a := u₀ + (m : ℝ)) (b := u₀ + (m : ℝ) + 1)
                (fun ρ hρ => (Finset.mem_filter.mp hρ).2) (by linarith)
              have h3 := sum_mult_window_le hloc (by linarith) (F := A3) (a := u₀ - (m : ℝ) - 1) (b := u₀ - (m : ℝ))
                (fun ρ hρ => (Finset.mem_filter.mp hρ).2) (by linarith)
              have hl1 : Real.log (|u₀ + (m : ℝ) - 1| + 3) ≤ Real.log (3 * A + 6) :=
                Real.log_le_log (by positivity) (by rw [abs_of_nonneg (by linarith)]; linarith)
              have hl2 : Real.log (|u₀ + (m : ℝ)| + 3) ≤ Real.log (3 * A + 6) :=
                Real.log_le_log (by positivity) (by rw [abs_of_nonneg (by linarith)]; linarith)
              have hl3 : Real.log (|u₀ - (m : ℝ) - 1| + 3) ≤ Real.log (3 * A + 6) := by
                have habs3 : |u₀ - (m : ℝ) - 1| ≤ 3 * A + 3 := abs_le.mpr ⟨by linarith, by linarith⟩
                exact Real.log_le_log (by positivity) (by linarith)
              have hle := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult (ρ : ℂ) : ℝ)) hsub3 fun _ _ _ => Nat.cast_nonneg _
              nlinarith [hsum_u A1 (A2 ∪ A3), hsum_u A2 A3, hA₀_ge1]
          calc ∑ ρ ∈ Fm, _ ≤ ∑ ρ ∈ Fm, (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ((1 / 2 : ℝ) * (β₁ ^ 2 / (m : ℝ) ^ 2)) :=
                Finset.sum_le_sum hterm
            _ = ((1 / 2 : ℝ) * (β₁ ^ 2 / (m : ℝ) ^ 2)) * ∑ ρ ∈ Fm, (Zeta23.zeroMult (ρ : ℂ) : ℝ) := by
                rw [← Finset.sum_mul, mul_comm]
            _ ≤ ((1 / 2 : ℝ) * (β₁ ^ 2 / (m : ℝ) ^ 2)) * (3 * A₀ * Real.log (3 * A + 6)) :=
                mul_le_mul_of_nonneg_left hmult_m (by positivity)
      _ = ((1 / 2 : ℝ) * β₁ ^ 2 * (3 * A₀ * Real.log (3 * A + 6))) *
            ∑ m ∈ Finset.Icc 1 M_mid, (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ((1 / 2 : ℝ) * β₁ ^ 2 * (3 * A₀ * Real.log (3 * A + 6))) * 2 :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two M_mid) (by
            have := Real.log_nonneg (show (1 : ℝ) ≤ 3 * A + 6 by linarith); positivity)
      _ ≤ (1 / 128 : ℝ) * Real.log (3 * A + 6) := by
          have hβA : 3 * β₁ ^ 2 * A₀ ≤ 1 / 128 := by
            have h1 : β₁ ≤ 1 / (20000 * A₀) := by
              dsimp only [β₁]; rw [sq]; exact mul_le_of_le_one_left (by positivity)
                ((div_le_one (by positivity)).mpr (by linarith))
            have h2 : β₁ ^ 2 ≤ (1 / (20000 * A₀)) ^ 2 := pow_le_pow_left₀ hβ₁_pos.le h1 2
            have h3 : (1 / (20000 * A₀)) ^ 2 * A₀ ≤ 1 / 20000 ^ 2 := by
              rw [div_pow, one_pow, mul_pow, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_nonneg (A₀ - 1)]
            nlinarith
          have hlog_nn : 0 ≤ Real.log (3 * A + 6) := Real.log_nonneg (by linarith)
          nlinarith
  -- Now verify `‖invZeta (σ + i u₀)‖ ≤ C_cap * A^(1/16)` for ALL `σ ∈ [1/2, 5/4]`!
  refine ⟨u₀, hu₀_lo, hu₀_hi, hζ_half_ne, fun σ hσ1 hσ2 => ?_⟩
  have hu₀_ge16 : 16 ≤ u₀ := by linarith
  have hrh_pt : ∀ σ' : ℝ, 1 / 2 + β₁ ≤ σ' →
      ‖invZeta ((σ' : ℂ) + (u₀ : ℂ) * Complex.I)‖ ≤ 2 * C_rh * A ^ (1 / 32 : ℝ) := fun σ' hσ' => by
    have h1 := hrh (u := u₀) hσ'
    rw [abs_of_pos (by linarith)] at h1
    have h2 : (u₀ + 2) ^ (1 / 32 : ℝ) ≤ 2 * A ^ (1 / 32 : ℝ) := by
      have hle : u₀ + 2 ≤ 2 * A := by linarith
      calc (u₀ + 2) ^ (1 / 32 : ℝ) ≤ (2 * A) ^ (1 / 32 : ℝ) := Real.rpow_le_rpow (by linarith) hle (by norm_num)
        _ = (2 : ℝ) ^ (1 / 32 : ℝ) * A ^ (1 / 32 : ℝ) := Real.mul_rpow (by norm_num) hA_pos.le
        _ ≤ 2 * A ^ (1 / 32 : ℝ) := by
            have h2p : (2 : ℝ) ^ (1 / 32 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [Real.rpow_one] at h2p; gcongr
    exact h1.trans (by nlinarith)
  have hA_mono : A ^ (1 / 32 : ℝ) ≤ A ^ (1 / 16 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  by_cases hσ_ge : 1 / 2 + β₁ ≤ σ
  · have h1 := hrh_pt σ hσ_ge
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (C_far + 20) := Real.one_le_exp (by positivity)
    dsimp only [C_cap]
    calc ‖invZeta ((σ : ℂ) + (u₀ : ℂ) * Complex.I)‖
        ≤ 2 * C_rh * A ^ (1 / 32 : ℝ) := h1
      _ ≤ 2 * C_rh * A ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left hA_mono (by positivity)
      _ ≤ 2 * C_rh * Real.exp (C_far + 20) * A ^ (1 / 16 : ℝ) := by
          have : 0 ≤ 2 * C_rh * A ^ (1 / 16 : ℝ) := by positivity
          nlinarith
  · push Not at hσ_ge
    set α : ℝ := σ - 1 / 2
    set δ : ℝ := β₁ - α
    have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
    have hδ_pos : 0 < δ := by dsimp only [α, δ]; linarith
    have hζσ_ne : riemannZeta ((σ : ℂ) + (u₀ : ℂ) * Complex.I) ≠ 0 := by
      rcases eq_or_lt_of_le hσ1 with rfl | hgt
      · simpa using hζ_half_ne
      · exact zeta_ne_zero_gt_half hRH hgt (by linarith)
    have hσ_eq : ((1 / 2 + α : ℝ) : ℂ) + (u₀ : ℂ) * Complex.I = (σ : ℂ) + (u₀ : ℂ) * Complex.I := by
      dsimp only [α]; push_cast; ring
    have hβ_eq : ((1 / 2 + α + δ : ℝ) : ℂ) + (u₀ : ℂ) * Complex.I =
        ((1 / 2 + β₁ : ℝ) : ℂ) + (u₀ : ℂ) * Complex.I := by
      dsimp only [α, δ]; push_cast; ring
    obtain ⟨hsumm, hst⟩ := hadamard_zeta_ratio_stirling hRH (t := u₀) (α := α) (δ := δ)
      (by linarith) hα_nn hδ_pos (by dsimp only [α, δ]; linarith) (by rwa [hσ_eq])
    rw [hσ_eq, hβ_eq] at hst
    have hst_hi := (abs_le.mp hst).2
    -- Split the Hadamard zero sum into `S_all` (`F_near ∪ F_mid`) and `γ ∉ [A/2, 3 A]` (`far_zeros_log_sum_le`)!
    obtain ⟨hsumm_far, hfar_le⟩ := hfar (T₀ := A) (t := u₀) (α := α) (δ := δ)
      (by linarith [Real.pi_lt_four]) hu₀_lo (by linarith) hα_nn hδ_pos
    let h_term : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log (((α + δ) ^ 2 + (u₀ - (ρ : ℂ).im) ^ 2) / (α ^ 2 + (u₀ - (ρ : ℂ).im) ^ 2)))
    let h_far : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      if (ρ : ℂ).im ∈ Set.Icc (A / 2) (3 * A) then 0 else h_term ρ
    let h_in : Zeta23.zetaZeroConfig.carrier → ℝ := fun ρ =>
      if (ρ : ℂ).im ∈ Set.Icc (A / 2) (3 * A) then h_term ρ else 0
    have h_split : ∑' ρ, h_term ρ = (∑' ρ, h_in ρ) + ∑' ρ, h_far ρ := by
      have hin_summ : Summable h_in :=
        (hsumm.sub hsumm_far).congr fun ρ => by dsimp only [h_in, h_far, h_term]; split_ifs <;> ring
      rw [← hin_summ.tsum_add hsumm_far]
      exact tsum_congr fun ρ => by dsimp only [h_in, h_far, h_term]; split_ifs <;> ring
    have hin_eq_fin : ∑' ρ, h_in ρ = ∑ ρ ∈ S_all, h_in ρ :=
      tsum_eq_sum fun ρ hnot => by
        dsimp only [h_in]; rw [ite_eq_right]; intro hmem; exact hnot (hS_cov ρ hmem)
    have hterm_le : ∀ ρ : Zeta23.zetaZeroConfig.carrier, (ρ : ℂ).im ≠ u₀ →
        h_term ρ ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2)) := by
      intro ρ hne
      have hd_pos : 0 < (u₀ - (ρ : ℂ).im) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
      have hden_pos : 0 < α ^ 2 + (u₀ - (ρ : ℂ).im) ^ 2 := by positivity
      have hrat : ((α + δ) ^ 2 + (u₀ - (ρ : ℂ).im) ^ 2) / (α ^ 2 + (u₀ - (ρ : ℂ).im) ^ 2) ≤
          1 + β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2 := by
        have hβs : α + δ = β₁ := by dsimp only [α, δ]; ring
        rw [hβs, div_le_iff₀ hden_pos]
        have hrhs : (1 + β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2) * (α ^ 2 + (u₀ - (ρ : ℂ).im) ^ 2) =
            β₁ ^ 2 + (u₀ - (ρ : ℂ).im) ^ 2 + α ^ 2 + α ^ 2 * β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2 := by
          field_simp [hd_pos.ne']; ring
        rw [hrhs]; have : 0 ≤ α ^ 2 + α ^ 2 * β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2 := by positivity
        linarith
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hrat) (by norm_num)
    have hin_le : ∑ ρ ∈ S_all, h_in ρ ≤ (1 / 64 : ℝ) * Real.log (A + 5) + (1 / 128 : ℝ) * Real.log (3 * A + 6) := by
      have hdisj : Disjoint F_near F_mid := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1
      have hsub_in : ∀ ρ ∈ S_all, ρ ∉ F_near ∪ F_mid → h_in ρ = 0 := fun ρ hρ hnot => by
        simp only [F_near, F_mid, Finset.mem_union, Finset.mem_filter, not_or] at hnot
        dsimp only [h_in]; rw [ite_eq_right]; intro hI
        by_cases hn : (ρ : ℂ).im ∈ Set.Icc (A - 1) (A + 2)
        · exact hnot.1 ⟨hρ, hn⟩
        · exact hnot.2 ⟨hρ, hI, hn⟩
      rw [← Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hsub_in,
          Finset.sum_union hdisj]
      have h1 : ∑ ρ ∈ F_near, h_in ρ ≤ (1 / 64 : ℝ) * Real.log (A + 5) := by
        refine (Finset.sum_le_sum fun ρ hρ => ?_).trans hk₀_le
        dsimp only [h_in]; split_ifs
        · exact hterm_le ρ fun heq => by
            have hd := (Finset.mem_filter.mp hk₀G).2 ρ hρ
            rw [show u_pt k₀ = u₀ from rfl, heq, sub_self, abs_zero] at hd
            linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
        · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ β₁ ^ 2 / (u₀ - (ρ : ℂ).im) ^ 2 by positivity])))
      have h2 : ∑ ρ ∈ F_mid, h_in ρ ≤ (1 / 128 : ℝ) * Real.log (3 * A + 6) := by
        refine (Finset.sum_le_sum fun ρ hρ => ?_).trans hmid_le
        dsimp only [h_in]; rw [ite_eq_left (Finset.mem_filter.mp hρ).2.1]
        exact hterm_le ρ fun heq => by
          have hnot := (Finset.mem_filter.mp hρ).2.2
          rw [heq] at hnot
          exact hnot ⟨by linarith, by linarith⟩
      linarith
    have hfar_bd : ∑' ρ, h_far ρ ≤ C_far := by
      have hlogA_le : Real.log A / A ≤ 1 := by
        rw [div_le_one hA_pos]; linarith [Real.log_le_sub_one_of_pos hA_pos]
      have hδfac : δ * (2 * α + δ) ≤ 1 := by
        have h1 : 2 * α + δ ≤ 2 * β₁ := by dsimp only [α, δ]; linarith
        nlinarith [hβ₁_le]
      have hlogA_nn : 0 ≤ Real.log A / A := div_nonneg (Real.log_nonneg (by linarith)) hA_pos.le
      calc ∑' ρ, h_far ρ ≤ C_far * (δ * (2 * α + δ)) * (Real.log A / A) := hfar_le
        _ ≤ C_far * 1 * 1 := by gcongr
        _ = C_far := by ring
    have hlog_ratio : Real.log (‖riemannZeta (((1 / 2 + β₁ : ℝ) : ℂ) + (u₀ : ℂ) * Complex.I)‖ /
        ‖riemannZeta ((σ : ℂ) + (u₀ : ℂ) * Complex.I)‖) ≤ (3 / 128 : ℝ) * Real.log A + C_far + 20 := by
      have hl1 : Real.log (A + 5) ≤ Real.log A + 1 := by
        have : Real.log (A + 5) ≤ Real.log A + Real.log 2 := by
          rw [← Real.log_mul hA_pos.ne' (by norm_num)]; exact Real.log_le_log (by linarith) (by linarith)
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hl2 : Real.log (3 * A + 6) ≤ Real.log A + 3 := by
        have : Real.log (3 * A + 6) ≤ Real.log A + Real.log 4 := by
          rw [← Real.log_mul hA_pos.ne' (by norm_num)]; exact Real.log_le_log (by linarith) (by linarith)
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hst_nn : 0 ≤ (δ / 2) * Real.log (u₀ / (2 * Real.pi)) :=
        mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four])))
      have herr_st : 13 * δ / u₀ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [hβ₁_le]
      linarith [hst_hi, h_split, hin_eq_fin, hin_le, hfar_bd]
    -- Exponentiate `log (‖ζ(1/2+β₁+iu₀)‖ / ‖ζ(σ+iu₀)‖)` and multiply by `‖invZeta(1/2+β₁+iu₀)‖`!
    have hζβ_ne : riemannZeta (((1 / 2 + β₁ : ℝ) : ℂ) + (u₀ : ℂ) * Complex.I) ≠ 0 :=
      zeta_ne_zero_gt_half hRH (by linarith) (by linarith)
    have hrat_exp : ‖riemannZeta (((1 / 2 + β₁ : ℝ) : ℂ) + (u₀ : ℂ) * Complex.I)‖ /
        ‖riemannZeta ((σ : ℂ) + (u₀ : ℂ) * Complex.I)‖ ≤ Real.exp (C_far + 20) * A ^ (3 / 128 : ℝ) := by
      have hpos : 0 < ‖riemannZeta (((1 / 2 + β₁ : ℝ) : ℂ) + (u₀ : ℂ) * Complex.I)‖ /
          ‖riemannZeta ((σ : ℂ) + (u₀ : ℂ) * Complex.I)‖ := div_pos (norm_pos_iff.mpr hζβ_ne) (norm_pos_iff.mpr hζσ_ne)
      rw [← Real.exp_log hpos, Real.rpow_def_of_pos hA_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hinv_eq : ‖invZeta ((σ : ℂ) + (u₀ : ℂ) * Complex.I)‖ =
        ‖invZeta (((1 / 2 + β₁ : ℝ) : ℂ) + (u₀ : ℂ) * Complex.I)‖ *
          (‖riemannZeta (((1 / 2 + β₁ : ℝ) : ℂ) + (u₀ : ℂ) * Complex.I)‖ /
            ‖riemannZeta ((σ : ℂ) + (u₀ : ℂ) * Complex.I)‖) := by
      rw [invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith)),
          invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith)), norm_inv, norm_inv,
          ← mul_div_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hζβ_ne), one_div]
    rw [hinv_eq]
    have hprod_A : A ^ (1 / 32 : ℝ) * A ^ (3 / 128 : ℝ) ≤ A ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_add hA_pos]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc _ ≤ (2 * C_rh * A ^ (1 / 32 : ℝ)) * (Real.exp (C_far + 20) * A ^ (3 / 128 : ℝ)) :=
          mul_le_mul (hrh_pt (1 / 2 + β₁) le_rfl) hrat_exp (by positivity) (by positivity)
      _ = C_cap * (A ^ (1 / 32 : ℝ) * A ^ (3 / 128 : ℝ)) := by dsimp only [C_cap]; ring
      _ ≤ C_cap * A ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left hprod_A (by positivity)
end
/-- Concrete witness: `exists_good_cap_height_rh` produces a zero-free height `u ∈ [16, 17]`. -/
example (hRH : RiemannHypothesis) :
    ∃ u : ℝ, 16 ≤ u ∧ u ≤ 17 ∧ riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨_, _, hcap⟩ := exists_good_cap_height_rh hRH
  obtain ⟨u, h1, h2, hne, _⟩ := hcap (A := 16) le_rfl
  exact ⟨u, h1, by linarith, hne⟩
end ZeroHardGapAH.ParityPerron
