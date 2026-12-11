/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.LowFreqAndMirrorBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Right-Strip `chiFE` Bounds & Lower-Cap `L²` Bound

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. `norm_chiFE_conj_eq`, `norm_chiFE_right_half_le`, `invZeta_sub_mirror_left_eq`,
   `norm_invZeta_sub_mirror_weighted_le`: universal right-half-plane
   `‖chiFE (1/2 + α + i u)‖ ≤ 2 e⁴` (`α ≥ 0, u ≥ 12`), functional-equation reflection rewrite
   on the left half-plane, and weighted integrand cap bound.
2. `lower_cap_remaining_l2_bound`: `L²(t ∈ [0, T_U^*])` bounds for the two remaining `u = +T₀` cap
   segments (`σ ∈ [1/2 - c_L, 9/16]` full integrand and `σ ∈ [9/16, 5/4]` mirror only) via 1st
   Plancherel in `t` and Fubini/Cauchy–Schwarz in `σ`.
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open Zeta23.XiPrime Zeta23.XiPrime.Hardy
open ZeroHardGapAH.PureAHBase

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Universal Right-Half-Plane `χ` Bound & Functional-Equation Rewrite -/

/-- Exact Schwarz reflection for `‖chiFE‖` off the real axis. -/
lemma norm_chiFE_conj_eq {s : ℂ} (_hs : s.im ≠ 0) :
    ‖chiFE (conj s)‖ = ‖chiFE s‖ := by
  rw [chiFE_def, chiFE_def, show 1 - conj s = conj (1 - s) by simp,
      Zeta23.RvM.Gammaℝ_conj, Zeta23.RvM.Gammaℝ_conj, norm_div, norm_div,
      Complex.norm_conj, Complex.norm_conj]

private lemma norm_chiFE_sub_two_eq {w : ℂ} (hw : w.im ≠ 0) :
    ‖chiFE (w - 2)‖ = (‖w - 2‖ / (2 * Real.pi)) * (‖1 - w‖ / (2 * Real.pi)) * ‖chiFE w‖ := by
  have hw2 : (w - 2).im ≠ 0 := by simpa using hw
  have h1w : (1 - w).im ≠ 0 := by simpa using hw
  have hΓ_step : ∀ z : ℂ, z.im ≠ 0 → Complex.Gammaℝ (z + 2) = (z / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ z := by
    intro z hz
    have hne0 : z / 2 ≠ 0 := div_ne_zero (ne_zero_of_im_ne_zero hz) two_ne_zero
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, show (z + 2) / 2 = z / 2 + 1 by ring,
        Complex.Gamma_add_one (z / 2) hne0, show -(z + 2) / 2 = -z / 2 + (-1 : ℂ) by ring,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.cpow_neg_one]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hΓ1 : Complex.Gammaℝ (1 - (w - 2)) = ((1 - w) / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ (1 - w) := by
    rw [show 1 - (w - 2) = (1 - w) + 2 by ring]; exact hΓ_step (1 - w) h1w
  have hΓ2 : Complex.Gammaℝ w = ((w - 2) / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ (w - 2) := by
    have h := hΓ_step (w - 2) hw2; simpa using h
  have hchi : chiFE (w - 2) = ((w - 2) / (2 * (Real.pi : ℂ))) * ((1 - w) / (2 * (Real.pi : ℂ))) * chiFE w := by
    rw [chiFE_def, chiFE_def, hΓ1, hΓ2]
    field_simp [Gammaℝ_ne_zero_of_im_ne_zero hw2, ne_zero_of_im_ne_zero hw2,
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hchi, norm_mul, norm_mul, norm_div, norm_div, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

/-- Universal right-half-plane upper bound `‖chiFE (1/2 + α + i u)‖ ≤ 2 * exp 4` for ALL `α ≥ 0, u ≥ 12`. -/
theorem norm_chiFE_right_half_le {α u : ℝ} (hα : 0 ≤ α) (hu : 12 ≤ u) :
    ‖chiFE (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 2 * Real.exp 4 := by
  have hfac2 : (1 + ((2 : ℝ) + 2) ^ 2 / u ^ 2) ^ (2 + 1) ≤ 2 := by
    have h1 : 1 + ((2 : ℝ) + 2) ^ 2 / u ^ 2 ≤ 10 / 9 := by
      have : 144 ≤ u ^ 2 := by nlinarith
      have : 16 / u ^ 2 ≤ 16 / 144 := div_le_div_of_nonneg_left (by norm_num) (by positivity) this
      norm_num at this ⊢; linarith
    calc _ ≤ (10 / 9 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ ≤ 2 := by norm_num
  have hstep_dec : ∀ (γ : ℝ),
      ‖chiFE (((1 / 2 + (γ + 2) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        ‖chiFE (((1 / 2 + γ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := fun γ => by
    set w : ℂ := ((1 / 2 + (γ + 2) : ℝ) : ℂ) + (u : ℂ) * Complex.I
    have hchi_eq := norm_chiFE_sub_two_eq (w := w) (by simp [w]; linarith)
    have hw2_ge : 1 ≤ ‖w - 2‖ / (2 * Real.pi) := by
      rw [one_le_div (by positivity)]
      have h1 : u ≤ ‖w - 2‖ := by
        have h := Complex.abs_im_le_norm (w - 2)
        have him : |(w - 2).im| = u := by simp [w, abs_of_pos (by linarith : 0 < u)]
        linarith
      linarith [Real.pi_lt_four]
    have h1w_ge : 1 ≤ ‖1 - w‖ / (2 * Real.pi) := by
      rw [one_le_div (by positivity)]
      have h1 : u ≤ ‖1 - w‖ := by
        have h := Complex.abs_im_le_norm (1 - w)
        have him : |(1 - w).im| = u := by simp [w, abs_of_pos (by linarith : 0 < u)]
        linarith
      linarith [Real.pi_lt_four]
    have hw2_eq : w - 2 = ((1 / 2 + γ : ℝ) : ℂ) + (u : ℂ) * Complex.I := by dsimp only [w]; push_cast; ring
    have hprod_ge : 1 ≤ (‖w - 2‖ / (2 * Real.pi)) * (‖1 - w‖ / (2 * Real.pi)) :=
      one_le_mul_of_one_le_of_one_le hw2_ge h1w_ge
    rw [hw2_eq] at hchi_eq hprod_ge
    nlinarith [norm_nonneg (chiFE w)]
  have hind : ∀ (m : ℕ) (γ : ℝ), 0 ≤ γ → γ ≤ (2 * m : ℝ) + 3 / 4 →
      ‖chiFE (((1 / 2 + γ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 2 * Real.exp 4 := by
    intro m
    induction m with
    | zero =>
      intro γ hlo hhi
      have hch := norm_chiFE_left_strip_le 2 (α := -γ) (u := u) (by linarith) (by linarith) hu
      have heq : (((1 / 2 - -γ : ℝ) : ℂ) + (u : ℂ) * Complex.I) =
          ((1 / 2 + γ : ℝ) : ℂ) + (u : ℂ) * Complex.I := by push_cast; ring
      rw [heq] at hch
      have hpow : (u / (2 * Real.pi)) ^ (-γ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four])) (by linarith)
      calc _ ≤ Real.exp 4 * (1 + ((2 : ℝ) + 2) ^ 2 / u ^ 2) ^ (2 + 1) * 1 :=
            hch.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ ≤ Real.exp 4 * 2 * 1 := by gcongr
        _ = 2 * Real.exp 4 := by ring
    | succ k ih =>
      intro γ hlo hhi
      by_cases hle : γ ≤ (2 * k : ℝ) + 3 / 4
      · exact ih γ hlo hle
      · push Not at hle
        by_cases hk0 : k = 0
        · subst hk0
          set w : ℂ := ((1 / 2 + γ : ℝ) : ℂ) + (u : ℂ) * Complex.I
          have hchi_eq := norm_chiFE_sub_two_eq (w := w) (by simp [w]; linarith)
          have hw2_ge : u / (2 * Real.pi) ≤ ‖w - 2‖ / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (by
              have h := Complex.abs_im_le_norm (w - 2)
              have him : |(w - 2).im| = u := by simp [w, abs_of_pos (by linarith : 0 < u)]
              linarith) (by positivity)
          have h1w_ge : u / (2 * Real.pi) ≤ ‖1 - w‖ / (2 * Real.pi) :=
            div_le_div_of_nonneg_right (by
              have h := Complex.abs_im_le_norm (1 - w)
              have him : |(1 - w).im| = u := by simp [w, abs_of_pos (by linarith : 0 < u)]
              linarith) (by positivity)
          have hw2_rw : w - 2 = ((1 / 2 - (2 - γ) : ℝ) : ℂ) + (u : ℂ) * Complex.I := by dsimp only [w]; push_cast; ring
          have hch := norm_chiFE_left_strip_le 2 (α := 2 - γ) (u := u) (by push_cast at hhi ⊢; linarith)
            (by push_cast at hle ⊢; linarith) hu
          rw [← hw2_rw] at hch
          have hu2pi : 0 < u / (2 * Real.pi) := by positivity
          have hpow_eq : (u / (2 * Real.pi)) ^ (2 - γ) = (u / (2 * Real.pi)) * (u / (2 * Real.pi)) * (u / (2 * Real.pi)) ^ (-γ) := by
            calc (u / (2 * Real.pi)) ^ (2 - γ) = (u / (2 * Real.pi)) ^ ((2 : ℝ) + (-γ)) := by ring_nf
              _ = (u / (2 * Real.pi)) ^ (2 : ℝ) * (u / (2 * Real.pi)) ^ (-γ) := Real.rpow_add hu2pi _ _
              _ = (u / (2 * Real.pi)) * (u / (2 * Real.pi)) * (u / (2 * Real.pi)) ^ (-γ) := by
                  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          have hpow_le1 : (u / (2 * Real.pi)) ^ (-γ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four])) (by linarith)
          have hprod_lb : (u / (2 * Real.pi)) * (u / (2 * Real.pi)) * ‖chiFE w‖ ≤ ‖chiFE (w - 2)‖ := by
            rw [hchi_eq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul hw2_ge h1w_ge (by positivity) (by positivity)) (norm_nonneg _)
          have hprod_ub : ‖chiFE (w - 2)‖ ≤ (u / (2 * Real.pi)) * (u / (2 * Real.pi)) * (2 * Real.exp 4) := by
            calc ‖chiFE (w - 2)‖
                ≤ Real.exp 4 * (1 + ((2 : ℝ) + 2) ^ 2 / u ^ 2) ^ (2 + 1) * (u / (2 * Real.pi)) ^ (2 - γ) := hch
              _ ≤ Real.exp 4 * 2 * ((u / (2 * Real.pi)) * (u / (2 * Real.pi)) * 1) := by rw [hpow_eq]; gcongr
              _ = (u / (2 * Real.pi)) * (u / (2 * Real.pi)) * (2 * Real.exp 4) := by ring
          exact le_of_mul_le_mul_left (hprod_lb.trans hprod_ub) (by positivity)
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
          have hrew : ((1 / 2 + γ : ℝ) : ℂ) + (u : ℂ) * Complex.I =
              ((1 / 2 + ((γ - 2) + 2) : ℝ) : ℂ) + (u : ℂ) * Complex.I := by push_cast; ring
          rw [hrew]
          exact (hstep_dec (γ - 2)).trans (ih (γ - 2) (by linarith) (by push_cast at hhi; linarith))
  set m : ℕ := Nat.ceil (α / 2) + 1
  have hm_ge : α ≤ (2 * m : ℝ) + 3 / 4 := by
    have h1 : α / 2 ≤ (Nat.ceil (α / 2) : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (Nat.ceil (α / 2) : ℝ) + 1 := by dsimp only [m]; push_cast; rfl
    linarith
  exact hind m α hα hm_ge

/-- Functional-equation rewrite for `invZeta - F₀ χ² invZeta` off the real axis. -/
lemma invZeta_sub_mirror_left_eq {θ₀ σ u : ℝ} (hu : u ≠ 0) :
    let s : ℂ := (σ : ℂ) + (u : ℂ) * Complex.I
    invZeta s - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 * invZeta s =
      ((chiFE s)⁻¹ - F0Phase (fun _ => θ₀) 0 * chiFE s) * invZeta (1 - s) := by
  intro s
  have hsim : s.im ≠ 0 := by simp [s, hu]
  have hs1 : s ≠ 1 := ne_one_of_im_ne_zero hsim
  have h1s1 : (1 - s) ≠ 1 := ne_one_of_im_ne_zero (im_one_sub_ne_zero hsim)
  rw [invZeta_eq_inv hs1, invZeta_eq_inv h1s1, zeta_eq_chiFE_mul hsim, mul_inv]
  have hchi_ne : chiFE s ≠ 0 := chiFE_ne_zero hsim
  field_simp [hchi_ne]

/-! ## 2. Pointwise Integrand Bounds Along Zero-Free Horizontal Caps -/

lemma norm_invZeta_sub_mirror_weighted_le {θ₀ u M a b σ : ℝ} {c_L : ℕ}
    (hu12 : 12 ≤ u) (ha0 : 0 ≤ a) (hab : a ≤ b) (hu_le : u ≤ 2 * Real.pi * Real.exp a)
    (hM5 : 5 ≤ M)
    (hζ_bd : ∀ σ' ∈ Set.Icc (1 / 2 : ℝ) (5 / 4), ‖invZeta ((σ' : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M)
    (hσ1 : 1 / 2 - (c_L : ℝ) ≤ σ) (hσ2 : σ ≤ 5 / 4) :
    let s : ℂ := (σ : ℂ) + (u : ℂ) * Complex.I
    let C_χ : ℝ := Real.exp 4 * (1 + ((c_L : ℝ) + 2) ^ 2 / 144) ^ (c_L + 1)
    ‖invZeta s - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 * invZeta s‖ *
        max (Real.exp (σ * a)) (Real.exp (σ * b)) ≤
      (2 * C_χ + 4 * Real.exp 8 + 1) * M * Real.exp (max σ (1 / 2) * b) := by
  intro s C_χ
  have hu_pos : 0 < u := by linarith
  have hF0 : ‖F0Phase (fun _ => θ₀) 0‖ = 1 := norm_F0Phase (fun _ => θ₀) 0
  have hCχ_ge : 2 * Real.exp 4 ≤ 4 * Real.exp 8 := by
    have he4 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have he8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 4]
  by_cases hhalf : 1 / 2 ≤ σ
  · have hmax_exp : max (Real.exp (σ * a)) (Real.exp (σ * b)) = Real.exp (σ * b) :=
      max_eq_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab (by linarith)))
    have hmax_s : max σ (1 / 2) = σ := max_eq_left hhalf
    rw [hmax_exp, hmax_s]
    have hζ : ‖invZeta s‖ ≤ M := hζ_bd σ ⟨hhalf, hσ2⟩
    have hχ : ‖chiFE s‖ ≤ 2 * Real.exp 4 := by
      have hrew : s = ((1 / 2 + (σ - 1 / 2) : ℝ) : ℂ) + (u : ℂ) * Complex.I := by dsimp only [s]; push_cast; ring
      rw [hrew]; exact norm_chiFE_right_half_le (by linarith) hu12
    have hχ2 : ‖chiFE s ^ 2‖ ≤ 4 * Real.exp 8 := by
      rw [norm_pow]
      calc ‖chiFE s‖ ^ 2 ≤ (2 * Real.exp 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hχ 2
        _ = 4 * Real.exp 8 := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hsub : ‖invZeta s - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 * invZeta s‖ ≤ (1 + 4 * Real.exp 8) * M := by
      calc ‖invZeta s - F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 * invZeta s‖
          ≤ ‖invZeta s‖ + ‖F0Phase (fun _ => θ₀) 0 * chiFE s ^ 2 * invZeta s‖ := norm_sub_le _ _
        _ = ‖invZeta s‖ + ‖chiFE s ^ 2‖ * ‖invZeta s‖ := by rw [norm_mul, norm_mul, hF0, one_mul]
        _ ≤ M + (4 * Real.exp 8) * M := add_le_add hζ (mul_le_mul hχ2 hζ (norm_nonneg _) (by positivity))
        _ = (1 + 4 * Real.exp 8) * M := by ring
    have hCχ_nn : 0 ≤ C_χ := by positivity
    calc _ ≤ ((1 + 4 * Real.exp 8) * M) * Real.exp (σ * b) := mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le
      _ ≤ (2 * C_χ + 4 * Real.exp 8 + 1) * M * Real.exp (σ * b) := by
          have : 0 ≤ M * Real.exp (σ * b) := by positivity
          nlinarith
  · push Not at hhalf
    have hmax_s : max σ (1 / 2) = 1 / 2 := max_eq_right hhalf.le
    rw [hmax_s, invZeta_sub_mirror_left_eq (by linarith : u ≠ 0)]
    -- Bound `‖invZeta (1 - s)‖ ≤ M` via Schwarz reflection + `norm_inv_riemannZeta_le_five`!
    have h1s_bd : ‖invZeta (1 - s)‖ ≤ M := by
      have h1s_conj : 1 - s = conj (((1 - σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [s]
      have h1s_norm : ‖invZeta (1 - s)‖ = ‖invZeta (((1 - σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
        rw [invZeta_eq_inv (ne_one_of_im_ne_zero (by simp [s]; linarith)),
            invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith)),
            h1s_conj, _root_.riemannZeta_conj, norm_inv, norm_inv, Complex.norm_conj]
      rw [h1s_norm]
      by_cases h125 : 1 - σ ≤ 5 / 4
      · exact hζ_bd (1 - σ) ⟨by linarith, h125⟩
      · push Not at h125
        rw [invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith))]
        exact (norm_inv_riemannZeta_le_five (by simp; linarith)).trans hM5
    -- Bound `‖(chiFE s)⁻¹‖ = ‖chiFE (1 - s)‖ ≤ 2 e⁴`!
    have hchi_inv : ‖(chiFE s)⁻¹‖ ≤ 2 * Real.exp 4 := by
      have hsim : s.im ≠ 0 := by simp [s]; linarith
      have hinv_eq : (chiFE s)⁻¹ = chiFE (1 - s) := by
        have := chiFE_mul_chiFE_one_sub hsim
        exact inv_eq_of_mul_eq_one_right this
      have h1s_conj : 1 - s = conj (((1 - σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [s]
      rw [hinv_eq, h1s_conj, norm_chiFE_conj_eq (by simp; linarith)]
      have hrew : ((1 - σ : ℝ) : ℂ) + (u : ℂ) * Complex.I =
          ((1 / 2 + (1 / 2 - σ) : ℝ) : ℂ) + (u : ℂ) * Complex.I := by push_cast; ring
      rw [hrew]; exact norm_chiFE_right_half_le (by linarith) hu12
    -- Bound `‖chiFE s‖ ≤ C_χ * (u / (2π))^{1/2 - σ}`!
    have hchi_le : ‖chiFE s‖ ≤ C_χ * (u / (2 * Real.pi)) ^ (1 / 2 - σ) := by
      have hrew : s = ((1 / 2 - (1 / 2 - σ) : ℝ) : ℂ) + (u : ℂ) * Complex.I := by dsimp only [s]; push_cast; ring
      rw [hrew]
      have h1 := norm_chiFE_left_strip_le c_L (α := 1 / 2 - σ) (u := u) (by linarith) (by linarith) hu12
      have hfac_mono : (1 + ((c_L : ℝ) + 2) ^ 2 / u ^ 2) ^ (c_L + 1) ≤ (1 + ((c_L : ℝ) + 2) ^ 2 / 144) ^ (c_L + 1) := by
        gcongr; nlinarith
      exact h1.trans (by dsimp only [C_χ]; gcongr)
    -- Bound `max (e^{σ a}) (e^{σ b}) * (u / (2π))^{1/2 - σ} ≤ e^{(1/2) b}` and `max (e^{σ a}) (e^{σ b}) ≤ e^{(1/2) b}`!
    have hmax_le1 : max (Real.exp (σ * a)) (Real.exp (σ * b)) ≤ Real.exp ((1 / 2 : ℝ) * b) := by
      refine max_le (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
      · calc σ * a ≤ (1 / 2 : ℝ) * a := mul_le_mul_of_nonneg_right hhalf.le ha0
          _ ≤ (1 / 2 : ℝ) * b := mul_le_mul_of_nonneg_left hab (by norm_num)
      · exact mul_le_mul_of_nonneg_right hhalf.le (by linarith)
    have hmax_pow : max (Real.exp (σ * a)) (Real.exp (σ * b)) * (u / (2 * Real.pi)) ^ (1 / 2 - σ) ≤
        Real.exp ((1 / 2 : ℝ) * b) := by
      have hfor_y : ∀ y : ℝ, a ≤ y → y ≤ b → Real.exp (σ * y) * (u / (2 * Real.pi)) ^ (1 / 2 - σ) ≤
          Real.exp ((1 / 2 : ℝ) * b) := fun y hay hyb => by
        have h1 : u / (2 * Real.pi) ≤ Real.exp y :=
          (div_le_iff₀ (by positivity)).mpr (by
            rw [mul_comm]; exact hu_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hay) (by positivity)))
        have h2 : (u / (2 * Real.pi)) ^ (1 / 2 - σ) ≤ (Real.exp y) ^ (1 / 2 - σ) :=
          Real.rpow_le_rpow (by positivity) h1 (by linarith)
        rw [← Real.exp_mul] at h2
        calc Real.exp (σ * y) * (u / (2 * Real.pi)) ^ (1 / 2 - σ)
            ≤ Real.exp (σ * y) * Real.exp (y * (1 / 2 - σ)) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = Real.exp ((1 / 2 : ℝ) * y) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp ((1 / 2 : ℝ) * b) := Real.exp_le_exp.mpr (by linarith)
      rw [max_mul_of_nonneg _ _ (by positivity)]
      exact max_le (hfor_y a le_rfl hab) (hfor_y b hab le_rfl)
    rw [norm_mul]
    calc ‖(chiFE s)⁻¹ - F0Phase (fun _ => θ₀) 0 * chiFE s‖ * ‖invZeta (1 - s)‖ *
            max (Real.exp (σ * a)) (Real.exp (σ * b))
        ≤ (‖(chiFE s)⁻¹‖ + ‖chiFE s‖) * M * max (Real.exp (σ * a)) (Real.exp (σ * b)) := by
          have htri : ‖(chiFE s)⁻¹ - F0Phase (fun _ => θ₀) 0 * chiFE s‖ ≤ ‖(chiFE s)⁻¹‖ + ‖chiFE s‖ := by
            calc _ ≤ ‖(chiFE s)⁻¹‖ + ‖F0Phase (fun _ => θ₀) 0 * chiFE s‖ := norm_sub_le _ _
              _ = _ := by rw [norm_mul, hF0, one_mul]
          gcongr
      _ ≤ (2 * Real.exp 4 * max (Real.exp (σ * a)) (Real.exp (σ * b)) +
            C_χ * (max (Real.exp (σ * a)) (Real.exp (σ * b)) * (u / (2 * Real.pi)) ^ (1 / 2 - σ))) * M := by
          have h1 : (‖(chiFE s)⁻¹‖ + ‖chiFE s‖) * M * max (Real.exp (σ * a)) (Real.exp (σ * b)) =
              (‖(chiFE s)⁻¹‖ * max (Real.exp (σ * a)) (Real.exp (σ * b)) +
                ‖chiFE s‖ * max (Real.exp (σ * a)) (Real.exp (σ * b))) * M := by ring
          rw [h1]
          refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by linarith)
          · exact mul_le_mul_of_nonneg_right hchi_inv (by positivity)
          · calc ‖chiFE s‖ * max (Real.exp (σ * a)) (Real.exp (σ * b))
                ≤ (C_χ * (u / (2 * Real.pi)) ^ (1 / 2 - σ)) * max (Real.exp (σ * a)) (Real.exp (σ * b)) :=
                  mul_le_mul_of_nonneg_right hchi_le (by positivity)
              _ = C_χ * (max (Real.exp (σ * a)) (Real.exp (σ * b)) * (u / (2 * Real.pi)) ^ (1 / 2 - σ)) := by ring
      _ ≤ (2 * Real.exp 4 * Real.exp ((1 / 2 : ℝ) * b) + C_χ * Real.exp ((1 / 2 : ℝ) * b)) * M := by
          gcongr
      _ ≤ (2 * C_χ + 4 * Real.exp 8 + 1) * M * Real.exp ((1 / 2 : ℝ) * b) := by
          have : 0 ≤ M * Real.exp ((1 / 2 : ℝ) * b) := by positivity
          have : 0 ≤ C_χ := by positivity
          nlinarith

/-! ## 3. Lower-Cap Remaining Bounds (`u = T₀`) & Upper-Cap Bound (`u = T_U'`) -/

private lemma hor_cap_plancherel_l2 {Δ a b r σ₁ σ₂ u T_U_star B : ℝ}
    (hr : 0 < r) (h2r : 2 * r ≤ b - a) (hσ : σ₁ ≤ σ₂) (hu_pos : 0 < u) (hTU : 0 ≤ T_U_star)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hσ2_le : σ₂ ≤ 5 / 4) (_hB : 0 ≤ B)
    {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Set.Icc σ₁ σ₂))
    (hg_bd : ∀ σ ∈ Set.Icc σ₁ σ₂, ‖g σ‖ * max (Real.exp (σ * a)) (Real.exp (σ * b)) ≤ B) :
    (1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star,
        ‖(Complex.I / (2 * Real.pi)) *
          ∫ σ in σ₁..σ₂, g σ * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      ((σ₂ - σ₁) ^ 2 * (b - a) * (2 * Real.exp (5 / 4)) ^ 2 / (2 * Real.pi ^ 2)) * (B ^ 2 / u ^ 2) := by
  have hab : a ≤ b := by linarith
  -- Continuity of `K(t, σ + i u)` jointly in `(t, σ)`
  have hK_cont : Continuous (fun p : ℝ × ℝ =>
      shortIntervalMellinKernel Δ a b (macroBump a b r) p.1 ((p.2 : ℂ) + (u : ℂ) * Complex.I)) := by
    unfold shortIntervalMellinKernel bumpMellinTransform
    have hE : Continuous (fun p : ℝ × ℝ => shortIntervalDiffFactor Δ ((p.2 : ℂ) + (u : ℂ) * Complex.I)) :=
      (differentiable_shortIntervalDiffFactor Δ).continuous.comp
        ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
    have hM : Continuous (fun p : ℝ × ℝ => ∫ y in a..b, (macroBump a b r y : ℂ) *
        Complex.exp ((((p.2 : ℂ) + (u : ℂ) * Complex.I) - (p.1 : ℂ) * Complex.I) * (y : ℂ))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((Complex.continuous_ofReal.comp ((continuous_macroBump hr h2r).comp continuous_snd)).mul (by fun_prop)) a b
    exact hE.mul hM
  -- Pointwise Cauchy–Schwarz in `σ ∈ [σ₁, σ₂]` for each `t`
  have hcs_t : ∀ t : ℝ,
      ‖∫ σ in σ₁..σ₂, g σ * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
        (σ₂ - σ₁) * ∫ σ in σ₁..σ₂, ‖g σ‖ ^ 2 *
          ‖shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := fun t => by
    rcases eq_or_lt_of_le hσ with rfl | hσ_lt
    · simp
    · have hlen_pos : 0 < σ₂ - σ₁ := sub_pos.mpr hσ_lt
      let h_σ : ℝ → ℝ := fun σ => ‖g σ‖ * ‖shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖
      have hh_cont : ContinuousOn h_σ (Set.Icc σ₁ σ₂) :=
        hg_cont.norm.mul ((hK_cont.comp (continuous_const.prodMk continuous_id)).norm.continuousOn)
      have h1 : ‖∫ σ in σ₁..σ₂, g σ * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          ∫ σ in σ₁..σ₂, h_σ σ := by
        calc _ ≤ ∫ σ in σ₁..σ₂, ‖g σ * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hσ
          _ = ∫ σ in σ₁..σ₂, h_σ σ := intervalIntegral.integral_congr fun σ _ => norm_mul _ _
      set m : ℝ := (∫ σ in σ₁..σ₂, h_σ σ) / (σ₂ - σ₁)
      have hnn : 0 ≤ ∫ σ in σ₁..σ₂, (h_σ σ - m) ^ 2 := intervalIntegral.integral_nonneg hσ fun _ _ => sq_nonneg _
      have h1i : IntervalIntegrable (fun σ => h_σ σ ^ 2) volume σ₁ σ₂ :=
        (hh_cont.pow 2).intervalIntegrable_of_Icc hσ
      have h2i : IntervalIntegrable (fun σ => (2 * m) * h_σ σ) volume σ₁ σ₂ :=
        (hh_cont.intervalIntegrable_of_Icc hσ).const_mul (2 * m)
      have hrew : ∫ σ in σ₁..σ₂, (h_σ σ - m) ^ 2 = ∫ σ in σ₁..σ₂, (h_σ σ ^ 2 - (2 * m) * h_σ σ + m ^ 2) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      rw [hrew, intervalIntegral.integral_add (h1i.sub h2i) intervalIntegrable_const,
          intervalIntegral.integral_sub h1i h2i, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul] at hnn
      have hm_eq : m * (σ₂ - σ₁) = ∫ σ in σ₁..σ₂, h_σ σ := div_mul_cancel₀ _ hlen_pos.ne'
      have hsq : (∫ σ in σ₁..σ₂, h_σ σ) ^ 2 ≤ (σ₂ - σ₁) * ∫ σ in σ₁..σ₂, h_σ σ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hnn hlen_pos.le]
      have hmul_sq : ∫ σ in σ₁..σ₂, h_σ σ ^ 2 = ∫ σ in σ₁..σ₂, ‖g σ‖ ^ 2 *
          ‖shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 :=
        intervalIntegral.integral_congr fun _ _ => mul_pow _ _ 2
      rw [hmul_sq] at hsq
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hsq
  -- Product integrability for Fubini on `[0, T_U^*] × [σ₁, σ₂]`
  let H : ℝ × ℝ → ℝ := fun p => ‖g p.2‖ ^ 2 *
    ‖shortIntervalMellinKernel Δ a b (macroBump a b r) p.1 ((p.2 : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
  have hH_cont : ContinuousOn H (Set.Icc 0 T_U_star ×ˢ Set.Icc σ₁ σ₂) :=
    ((hg_cont.comp continuousOn_snd (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T_U_star ×ˢ Set.Icc σ₁ σ₂) => hp.2)).norm.pow 2).mul
      (hK_cont.norm.pow 2).continuousOn
  have hH_int : Integrable H ((volume.restrict (Set.Ioc 0 T_U_star)).prod (volume.restrict (Set.Ioc σ₁ σ₂))) := by
    obtain ⟨M_H, hMH⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T_U_star)).prod
      (isCompact_Icc (a := σ₁) (b := σ₂))).exists_bound_of_continuousOn hH_cont
    have hconst : Integrable (fun _ : ℝ × ℝ => M_H * (1 : ℝ))
        ((volume.restrict (Set.Ioc 0 T_U_star)).prod (volume.restrict (Set.Ioc σ₁ σ₂))) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_H)).mul_prod
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
    refine hconst.mono' ?_ ?_
    · rw [Measure.prod_restrict]
      exact (hH_cont.mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioc)
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      simpa only [mul_one] using hMH p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
  -- For each fixed `σ ∈ [σ₁, σ₂]`, apply 1st Plancherel (`exact_plancherel_interval_le`) in `t ∈ [0, T_U^*]`!
  have hpl_σ : ∀ σ ∈ Set.Icc σ₁ σ₂,
      ∫ t in (0 : ℝ)..T_U_star, H (t, σ) ≤
        2 * Real.pi * (b - a) * (2 * Real.exp (5 / 4)) ^ 2 * (B ^ 2 / u ^ 2) := fun σ hσI => by
    have hE_bd : ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 2 * Real.exp (5 / 4) / u := by
      have h1 := norm_shortIntervalDiffFactor_le_div Δ (s := (σ : ℂ) + (u : ℂ) * Complex.I) (by simp; linarith)
      have hre : ((σ : ℂ) + (u : ℂ) * Complex.I).re = σ := by simp
      have him : ((σ : ℂ) + (u : ℂ) * Complex.I).im = u := by simp
      have hexp_le : Real.exp (σ * Δ) + 1 ≤ 2 * Real.exp (5 / 4) := by
        have h1e : (1 : ℝ) ≤ Real.exp (5 / 4) := Real.one_le_exp (by norm_num)
        have hσe : Real.exp (σ * Δ) ≤ Real.exp (5 / 4) := Real.exp_le_exp.mpr (by
          by_cases hσ0 : 0 ≤ σ
          · calc σ * Δ ≤ (5 / 4 : ℝ) * 1 := mul_le_mul (hσI.2.trans hσ2_le) hΔ1 hΔ0 (by norm_num)
              _ = 5 / 4 := mul_one _
          · linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hσ0) hΔ0])
        linarith
      rw [hre, him, abs_of_pos hu_pos] at h1
      exact h1.trans (div_le_div_of_nonneg_right hexp_le hu_pos.le)
    let f_y : ℝ → ℂ := fun y => (macroBump a b r y : ℂ) * Complex.exp (((σ : ℂ) + (u : ℂ) * Complex.I) * (y : ℂ))
    have hf_cont : Continuous f_y := (Complex.continuous_ofReal.comp (continuous_macroBump hr h2r)).mul (by fun_prop)
    have hf_bd : ∀ y ∈ Set.Icc a b, ‖f_y y‖ ≤ max (Real.exp (σ * a)) (Real.exp (σ * b)) := fun y hy => by
      dsimp only [f_y]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hmb := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r
      rw [abs_of_nonneg hmb.1]
      have hre : (((σ : ℂ) + (u : ℂ) * Complex.I) * (y : ℂ)).re = σ * y := by simp
      rw [hre]
      have hexp : Real.exp (σ * y) ≤ max (Real.exp (σ * a)) (Real.exp (σ * b)) := by
        by_cases hσ0 : 0 ≤ σ
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hσ0)).trans (le_max_right _ _)
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hσ0))).trans (le_max_left _ _)
      exact (mul_le_mul hmb.2 hexp (Real.exp_pos _).le zero_le_one).trans (by rw [one_mul])
    have hpl := exact_plancherel_interval_le (a := a) (b := b) (c := 0) (d := T_U_star) hab hTU
      (by positivity : 0 ≤ max (Real.exp (σ * a)) (Real.exp (σ * b))) hf_cont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono hf_bd)
    have hft_eq : ∀ t : ℝ, ‖shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 =
        ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 *
          ‖∫ y in a..b, f_y y * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2 := fun t => by
      unfold shortIntervalMellinKernel bumpMellinTransform; rw [norm_mul, mul_pow]
      have harg : ∀ y : ℝ, (((σ : ℂ) + (u : ℂ) * Complex.I) - (t : ℂ) * Complex.I) * (y : ℂ) =
          ((σ : ℂ) + (u : ℂ) * Complex.I) * (y : ℂ) + -(Complex.I * (t : ℂ) * (y : ℂ)) := fun y => by ring
      have hint_eq : ∫ y in a..b, (macroBump a b r y : ℂ) *
            Complex.exp ((((σ : ℂ) + (u : ℂ) * Complex.I) - (t : ℂ) * Complex.I) * (y : ℂ)) =
          ∫ y in a..b, f_y y * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) :=
        intervalIntegral.integral_congr fun y _ => by dsimp only [f_y]; rw [harg y, Complex.exp_add, ← mul_assoc]
      rw [hint_eq]
    have hfy_int : ∫ y in a..b, ‖f_y y‖ ^ 2 ≤ (b - a) * (max (Real.exp (σ * a)) (Real.exp (σ * b))) ^ 2 := by
      have h1 := intervalIntegral.integral_mono_on hab ((hf_cont.norm.pow 2).intervalIntegrable a b)
        (intervalIntegrable_const (μ := volume)) (fun y hy => pow_le_pow_left₀ (norm_nonneg _) (hf_bd y hy) 2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1; exact h1
    have hH_rew : ∫ t in (0 : ℝ)..T_U_star, H (t, σ) =
        ‖g σ‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 *
          ∫ t in (0 : ℝ)..T_U_star, ‖∫ y in a..b, f_y y * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2 := by
      dsimp only [H]; simp_rw [hft_eq, ← mul_assoc, intervalIntegral.integral_const_mul]
    rw [hH_rew]
    have hE2 : ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤ (2 * Real.exp (5 / 4)) ^ 2 / u ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hE_bd 2
    have hgB2 : ‖g σ‖ ^ 2 * (max (Real.exp (σ * a)) (Real.exp (σ * b))) ^ 2 ≤ B ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hg_bd σ hσI) 2
    calc ‖g σ‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 *
          ∫ t in (0 : ℝ)..T_U_star, ‖∫ y in a..b, f_y y * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2
        ≤ ‖g σ‖ ^ 2 * ((2 * Real.exp (5 / 4)) ^ 2 / u ^ 2) *
            (2 * Real.pi * ((b - a) * (max (Real.exp (σ * a)) (Real.exp (σ * b))) ^ 2)) := by
          have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T_U_star, ‖∫ y in a..b, f_y y * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2 :=
            intervalIntegral.integral_nonneg hTU fun _ _ => sq_nonneg _
          have hpl_bd : ∫ t in (0 : ℝ)..T_U_star, ‖∫ y in a..b, f_y y * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2 ≤
              2 * Real.pi * ((b - a) * (max (Real.exp (σ * a)) (Real.exp (σ * b))) ^ 2) :=
            hpl.trans (mul_le_mul_of_nonneg_left hfy_int (by positivity))
          gcongr
      _ = 2 * Real.pi * (b - a) * (2 * Real.exp (5 / 4)) ^ 2 *
            ((‖g σ‖ ^ 2 * (max (Real.exp (σ * a)) (Real.exp (σ * b))) ^ 2) / u ^ 2) := by ring
      _ ≤ 2 * Real.pi * (b - a) * (2 * Real.exp (5 / 4)) ^ 2 * (B ^ 2 / u ^ 2) := by gcongr
  -- Assemble Fubini + prefactor `‖I / (2π)‖² * (1 / π) = 1 / (4 π³)`!
  have hnorm_fac : ∀ t : ℝ,
      ‖(Complex.I / (2 * Real.pi)) *
        ∫ σ in σ₁..σ₂, g σ * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 =
      (1 / (2 * Real.pi)) ^ 2 *
        ‖∫ σ in σ₁..σ₂, g σ * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := fun t => by
    rw [norm_mul, mul_pow, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  simp_rw [hnorm_fac, intervalIntegral.integral_const_mul]
  have hcont_lhs : ContinuousOn (fun t => ‖∫ σ in σ₁..σ₂, g σ *
      shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2) (Set.Icc 0 T_U_star) := by
    have hcont_int : ContinuousOn (fun t => ∫ σ in σ₁..σ₂, g σ *
        shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)) (Set.Icc 0 T_U_star) := by
      have hprod : ContinuousOn (fun p : ℝ × ℝ => g p.2 *
          shortIntervalMellinKernel Δ a b (macroBump a b r) p.1 ((p.2 : ℂ) + (u : ℂ) * Complex.I))
          (Set.Icc 0 T_U_star ×ˢ Set.Icc σ₁ σ₂) :=
        (hg_cont.comp continuousOn_snd (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T_U_star ×ˢ Set.Icc σ₁ σ₂) => hp.2)).mul
          hK_cont.continuousOn
      obtain ⟨M_p, hMp⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T_U_star)).prod
        (isCompact_Icc (a := σ₁) (b := σ₂))).exists_bound_of_continuousOn hprod
      intro t₀ ht₀
      refine (intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => M_p)
        (Eventually.of_forall fun _ =>
          ((hg_cont.mul ((hK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn)).mono
            (by rw [Set.uIoc_of_le hσ]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc)
        ?_ intervalIntegrable_const ?_)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        refine Eventually.of_forall fun σ hσm => ?_
        rw [Set.uIoc_of_le hσ] at hσm
        exact hMp (t, σ) ⟨ht, Set.Ioc_subset_Icc_self hσm⟩
      · refine Eventually.of_forall fun σ _ => ?_
        exact (continuous_const.mul (hK_cont.comp (continuous_id.prodMk continuous_const))).continuousWithinAt
    exact hcont_int.norm.pow 2
  have hint_t : IntervalIntegrable (fun t => (σ₂ - σ₁) * ∫ σ in σ₁..σ₂, H (t, σ)) volume 0 T_U_star := by
    have h1 : IntegrableOn (fun t => ∫ σ in Set.Ioc σ₁ σ₂, H (t, σ)) (Set.Ioc 0 T_U_star) volume := hH_int.integral_prod_left
    have h2 : IntervalIntegrable (fun t => ∫ σ in σ₁..σ₂, H (t, σ)) volume 0 T_U_star :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hTU).mpr
        (h1.congr (Eventually.of_forall fun _ => (intervalIntegral.integral_of_le hσ).symm))
    exact h2.const_mul (σ₂ - σ₁)
  have hmono := intervalIntegral.integral_mono_on hTU (hcont_lhs.intervalIntegrable_of_Icc hTU) hint_t (fun t _ => hcs_t t)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hswap : ∫ t in (0 : ℝ)..T_U_star, ∫ σ in σ₁..σ₂, H (t, σ) =
      ∫ σ in Set.Ioc σ₁ σ₂, ∫ t in (0 : ℝ)..T_U_star, H (t, σ) := by
    rw [intervalIntegral.integral_of_le hTU]
    simp_rw [intervalIntegral.integral_of_le hσ, intervalIntegral.integral_of_le hTU]
    exact MeasureTheory.integral_integral_swap hH_int
  have hbound_σ : ∫ σ in Set.Ioc σ₁ σ₂, ∫ t in (0 : ℝ)..T_U_star, H (t, σ) ≤
      (σ₂ - σ₁) * (2 * Real.pi * (b - a) * (2 * Real.exp (5 / 4)) ^ 2 * (B ^ 2 / u ^ 2)) := by
    calc ∫ σ in Set.Ioc σ₁ σ₂, ∫ t in (0 : ℝ)..T_U_star, H (t, σ)
        ≤ ∫ _σ in Set.Ioc σ₁ σ₂, (2 * Real.pi * (b - a) * (2 * Real.exp (5 / 4)) ^ 2 * (B ^ 2 / u ^ 2)) := by
          refine MeasureTheory.setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun σ hσm => hpl_σ σ (Set.Ioc_subset_Icc_self hσm)
          exact hH_int.integral_prod_right.congr (Eventually.of_forall fun _ => (intervalIntegral.integral_of_le hTU).symm)
      _ = (σ₂ - σ₁) * (2 * Real.pi * (b - a) * (2 * Real.exp (5 / 4)) ^ 2 * (B ^ 2 / u ^ 2)) := by
          rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hσ), smul_eq_mul]
  have htot : ∫ t in (0 : ℝ)..T_U_star,
      ‖∫ σ in σ₁..σ₂, g σ * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      (σ₂ - σ₁) ^ 2 * (2 * Real.pi * (b - a) * (2 * Real.exp (5 / 4)) ^ 2 * (B ^ 2 / u ^ 2)) := by
    calc _ ≤ (σ₂ - σ₁) * ∫ t in (0 : ℝ)..T_U_star, ∫ σ in σ₁..σ₂, H (t, σ) := hmono
      _ = (σ₂ - σ₁) * ∫ σ in Set.Ioc σ₁ σ₂, ∫ t in (0 : ℝ)..T_U_star, H (t, σ) := by rw [hswap]
      _ ≤ (σ₂ - σ₁) * ((σ₂ - σ₁) * (2 * Real.pi * (b - a) * (2 * Real.exp (5 / 4)) ^ 2 * (B ^ 2 / u ^ 2))) :=
          mul_le_mul_of_nonneg_left hbound_σ (sub_nonneg.mpr hσ)
      _ = _ := by ring
  calc (1 / Real.pi) * ((1 / (2 * Real.pi)) ^ 2 *
        ∫ t in (0 : ℝ)..T_U_star, ‖∫ σ in σ₁..σ₂, g σ * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2)
      ≤ (1 / Real.pi) * ((1 / (2 * Real.pi)) ^ 2 *
          ((σ₂ - σ₁) ^ 2 * (2 * Real.pi * (b - a) * (2 * Real.exp (5 / 4)) ^ 2 * (B ^ 2 / u ^ 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot (by positivity)) (by positivity)
    _ = ((σ₂ - σ₁) ^ 2 * (b - a) * (2 * Real.exp (5 / 4)) ^ 2 / (2 * Real.pi ^ 2)) * (B ^ 2 / u ^ 2) := by
        field_simp [Real.pi_ne_zero]

set_option maxHeartbeats 400000 in
/-- **Lower-Cap Remaining `L²` Bounds at `u = T₀` (`lower_cap_remaining_l2_bound`):**
After the `[9/16, 5/4]` `+invZeta` piece cancels identically with `central_band_cauchy_shift_eq`,
bounds BOTH remaining pieces at `u = T₀` (`σ ∈ [1/2 - c_L, 9/16]` full integrand and
`σ ∈ [9/16, 5/4]` mirror only) by 1st Plancherel in `t`! -/
theorem lower_cap_remaining_l2_bound (hRH : RiemannHypothesis) (c_L : ℕ)
    {Δ a b r T₀ T_U_star M θ₀ : ℝ}
    (hr : 0 < r) (h2r : 2 * r ≤ b - a) (ha0 : 0 ≤ a) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hTU : 0 ≤ T_U_star) (hT₀12 : 12 ≤ T₀) (hT₀_lo : 2 * Real.pi * Real.exp (b / 2) ≤ T₀)
    (hT₀_hi : T₀ ≤ 2 * Real.pi * Real.exp a) (hM5 : 5 ≤ M)
    (hζ_ne : riemannZeta ((1 / 2 : ℂ) + (T₀ : ℂ) * Complex.I) ≠ 0)
    (hζ_bd : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4), ‖invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ ≤ M) :
    let C_χ : ℝ := Real.exp 4 * (1 + ((c_L : ℝ) + 2) ^ 2 / 144) ^ (c_L + 1)
    let C_lo : ℝ := ((c_L : ℝ) + 1 / 16) ^ 2 * (2 * Real.exp (5 / 4)) ^ 2 / (2 * Real.pi ^ 2) *
      (2 * C_χ + 4 * Real.exp 8 + 1) ^ 2
    let C_mir : ℝ := (11 / 16 : ℝ) ^ 2 * (2 * Real.exp (5 / 4)) ^ 2 / (2 * Real.pi ^ 2) * (4 * Real.exp 8) ^ 2
    ((1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star,
        ‖(Complex.I / (2 * Real.pi)) * ∫ σ in (1 / 2 - (c_L : ℝ))..(9 / 16 : ℝ),
          (invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I) -
            F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 *
              invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ ^ 2 ≤
      C_lo * (b - a) * M ^ 2 * Real.exp ((9 / 8 : ℝ) * b) / T₀ ^ 2) ∧
    ((1 / Real.pi) * ∫ t in (0 : ℝ)..T_U_star,
        ‖(Complex.I / (2 * Real.pi)) * ∫ σ in (9 / 16 : ℝ)..(5 / 4 : ℝ),
          (F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 *
            invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ ^ 2 ≤
      C_mir * (b - a) * M ^ 2 * Real.exp b / T₀ ^ 2) := by
  intro C_χ C_lo C_mir
  have hab : a ≤ b := by linarith
  have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (T₀ : ℂ) * Complex.I) := Complex.continuous_ofReal.add continuous_const
  have hζ_ne_all : ∀ σ : ℝ, riemannZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ≠ 0 := fun σ => by
    by_cases hhalf : σ = 1 / 2
    · subst hhalf; simpa using hζ_ne
    · by_cases hpos : 0 < σ
      · exact riemannZeta_ne_zero_off_half hRH (by simp [hpos]) (by simpa using hhalf) (by simp; linarith)
      · rw [zeta_eq_chiFE_mul (by simp; linarith)]
        exact mul_ne_zero (chiFE_ne_zero (by simp; linarith))
          (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  have hinv_cont : Continuous (fun σ : ℝ => invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) := by
    have hrew : (fun σ : ℝ => invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) =
        fun (σ : ℝ) => (riemannZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I))⁻¹ := by
      ext σ; exact invZeta_eq_inv (ne_one_of_im_ne_zero (by simp; linarith))
    rw [hrew]
    refine Continuous.inv₀ (continuous_iff_continuousAt.mpr fun σ =>
      ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta (ne_one_of_im_ne_zero (by simp; linarith))).continuousAt hline.continuousAt) hζ_ne_all
  have hχ_cont : Continuous (fun σ : ℝ => chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun σ =>
      ContinuousAt.comp (g := chiFE) (chiFE_analyticAt (by simp; linarith)).continuousAt hline.continuousAt
  have hg1_cont : Continuous (fun σ : ℝ => invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I) -
      F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 * invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) :=
    hinv_cont.sub ((continuous_const.mul (hχ_cont.pow 2)).mul hinv_cont)
  have hg2_cont : Continuous (fun σ : ℝ => F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 *
      invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)) :=
    (continuous_const.mul (hχ_cont.pow 2)).mul hinv_cont
  constructor
  · have h1 := hor_cap_plancherel_l2 (Δ := Δ) (a := a) (b := b) (r := r) (σ₁ := 1 / 2 - (c_L : ℝ))
      (σ₂ := 9 / 16) (u := T₀) (T_U_star := T_U_star)
      (B := (2 * C_χ + 4 * Real.exp 8 + 1) * M * Real.exp ((9 / 16 : ℝ) * b))
      (g := fun σ : ℝ => invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I) -
        F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 * invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I))
      hr h2r (by linarith [Nat.cast_nonneg (α := ℝ) c_L]) (by linarith) hTU hΔ0 hΔ1 (by norm_num) (by positivity)
      hg1_cont.continuousOn
      (fun σ hσ => by
        have hbd := norm_invZeta_sub_mirror_weighted_le (θ₀ := θ₀) (c_L := c_L) hT₀12 ha0 hab hT₀_hi hM5 hζ_bd hσ.1 (by linarith [hσ.2])
        have hm : max σ (1 / 2) ≤ 9 / 16 := max_le hσ.2 (by norm_num)
        exact hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm (by linarith))) (by positivity)))
    refine h1.trans (le_of_eq ?_)
    dsimp only [C_lo]
    have hexp98 : Real.exp ((9 / 16 : ℝ) * b) ^ 2 = Real.exp ((9 / 8 : ℝ) * b) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [show (9 / 16 : ℝ) - (1 / 2 - (c_L : ℝ)) = (c_L : ℝ) + 1 / 16 by ring, mul_pow, mul_pow, hexp98]
    ring
  · have h2 := hor_cap_plancherel_l2 (Δ := Δ) (a := a) (b := b) (r := r) (σ₁ := 9 / 16) (σ₂ := 5 / 4)
      (u := T₀) (T_U_star := T_U_star) (B := (4 * Real.exp 8) * M * Real.exp (b / 2))
      (g := fun σ : ℝ => F0Phase (fun _ => θ₀) 0 * chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2 *
        invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I))
      hr h2r (by norm_num) (by linarith) hTU hΔ0 hΔ1 le_rfl (by positivity)
      hg2_cont.continuousOn
      (fun σ hσ => by
        have hF0 : ‖F0Phase (fun _ => θ₀) 0‖ = 1 := norm_F0Phase (fun _ => θ₀) 0
        have hζ : ‖invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ ≤ M := hζ_bd σ ⟨by linarith [hσ.1], hσ.2⟩
        have hch := norm_chiFE_left_strip_le 0 (α := 1 / 2 - σ) (u := T₀) (by linarith [hσ.2]) (by linarith [hσ.1]) hT₀12
        have hrew : ((1 / 2 - (1 / 2 - σ) : ℝ) : ℂ) + (T₀ : ℂ) * Complex.I = (σ : ℂ) + (T₀ : ℂ) * Complex.I := by push_cast; ring
        rw [hrew] at hch
        have hfac : (1 + ((0 : ℝ) + 2) ^ 2 / T₀ ^ 2) ^ (0 + 1) ≤ 2 := by
          have : 4 / T₀ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
          simp only [zero_add, pow_one]; linarith
        have hχ_bd : ‖chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ ≤ (2 * Real.exp 4) * (T₀ / (2 * Real.pi)) ^ (1 / 2 - σ) := by
          have hmul : Real.exp 4 * (1 + ((0 : ℝ) + 2) ^ 2 / T₀ ^ 2) ^ (0 + 1) ≤ 2 * Real.exp 4 := by
            have := mul_le_mul_of_nonneg_left hfac (Real.exp_pos 4).le; linarith
          exact hch.trans (mul_le_mul_of_nonneg_right hmul (by positivity))
        have hχ2_bd : ‖chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2‖ ≤ (4 * Real.exp 8) * (T₀ / (2 * Real.pi)) ^ (1 - 2 * σ) := by
          rw [norm_pow]
          calc _ ≤ ((2 * Real.exp 4) * (T₀ / (2 * Real.pi)) ^ (1 / 2 - σ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hχ_bd 2
            _ = (4 * Real.exp 8) * (T₀ / (2 * Real.pi)) ^ (1 - 2 * σ) := by
                rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((T₀ / (2 * Real.pi)) ^ _),
                    ← Real.rpow_mul (by positivity)]; ring_nf
        have hmax_exp : max (Real.exp (σ * a)) (Real.exp (σ * b)) = Real.exp (σ * b) :=
          max_eq_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab (by linarith [hσ.1])))
        have hpow_exp : (T₀ / (2 * Real.pi)) ^ (1 - 2 * σ) * Real.exp (σ * b) ≤ Real.exp (b / 2) := by
          have hT : Real.exp (b / 2) ≤ T₀ / (2 * Real.pi) := (le_div_iff₀ (by positivity)).mpr (by linarith)
          have h1 : (T₀ / (2 * Real.pi)) ^ (1 - 2 * σ) ≤ (Real.exp (b / 2)) ^ (1 - 2 * σ) :=
            Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hT (by linarith [hσ.1])
          rw [← Real.exp_mul] at h1
          calc _ ≤ Real.exp ((b / 2) * (1 - 2 * σ)) * Real.exp (σ * b) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = Real.exp (b / 2) := by rw [← Real.exp_add]; congr 1; ring
        rw [hmax_exp, norm_mul, norm_mul, hF0, one_mul]
        calc ‖chiFE ((σ : ℂ) + (T₀ : ℂ) * Complex.I) ^ 2‖ * ‖invZeta ((σ : ℂ) + (T₀ : ℂ) * Complex.I)‖ * Real.exp (σ * b)
            ≤ ((4 * Real.exp 8) * (T₀ / (2 * Real.pi)) ^ (1 - 2 * σ)) * M * Real.exp (σ * b) := by gcongr
          _ = (4 * Real.exp 8) * M * ((T₀ / (2 * Real.pi)) ^ (1 - 2 * σ) * Real.exp (σ * b)) := by ring
          _ ≤ (4 * Real.exp 8) * M * Real.exp (b / 2) := by gcongr)
    refine h2.trans (le_of_eq ?_)
    dsimp only [C_mir]
    have hexpb : Real.exp (b / 2) ^ 2 = Real.exp b := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [show (5 / 4 : ℝ) - 9 / 16 = 11 / 16 by norm_num, mul_pow, mul_pow, hexpb]
    ring


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: universal right-strip `‖chiFE (1/2 + 20 i)‖ ≤ 2 e⁴`. -/
example : ‖chiFE (((1 / 2 + (0 : ℝ) : ℝ) : ℂ) + ((20 : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * Real.exp 4 :=
  norm_chiFE_right_half_le le_rfl (by norm_num)

end ZeroHardGapAH.ParityPerron
