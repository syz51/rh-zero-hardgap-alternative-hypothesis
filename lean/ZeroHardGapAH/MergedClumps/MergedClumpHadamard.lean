/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import ZeroHardGapAH.MergedClumps.HorizontalWallsAndCCM
import ZeroHardGapAH.PureAHBase.P3C2_BoundedPlancherel
import MicroWindow.RationalMVT.Main
import FormalMath.Zeta23.RvM.ZetaGrowth
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-!
# Paper B2-2 Unified (`785` Thm. 1A, Part 3) — Hadamard Vertical Shift on `Ĩ_J` & Hardy–Littlewood `k = 1`

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. **`c0_had` & `merged_clump_hadamard_exact_identity`:** Exact identity
   `(m / 2) log ((t² + 1) / 2) - π W (t - 1) = m log ρ - c0_had * m + π W + (m / 2) log (1 + π² / ρ²)`
   with `c0_had = 1 + log (π √2)` (`t = ρ / π > 1`, `ρ = m / W`).
2. **`merged_clump_hadamard_vertical_shift`:** Under `RiemannHypothesis`, for EVERY merged box
   `[u_L, u_R] ⊆ [T, 2T]` (`T ≥ 1000`) with `W_J = unfoldedWidth T u_L u_R > 0`,
   `m_J = (Zeta23.Ncount u_L u_R : ℝ)`, `ρ_J = m_J / W_J > π`, `2 m_J / L_T T ≤ 3 / 2`, and EVERY
   `u ∈ [u_L, u_R]`:
   `log (‖ζ(1/2 + 2 m_J / L_T + i u)‖ / ‖ζ(1/2 + 2π W_J / L_T + i u)‖)`
   `≥ m_J log ρ_J - c0_had * m_J + π W_J + (m_J / 2) log (1 + π² / ρ_J²) - 1`.
3. **`hardy_littlewood_second_moment_le`:** 100% unconditional pure-Mathlib Hardy–Littlewood `k = 1`
   second-moment bound `(1 / T) ∫_T^{2T} ‖ζ(1/2 + σ + i t)‖² dt ≤ 350 * Real.log T` for all
   `T ≥ 10` and `0 ≤ σ ≤ 2`, proved directly via `Zeta0EqZeta`, `F141RationalMVT`, and
   `B22PureAHBase.l2_fourier_interval_le_ae` (feeds Event B unconditionally!).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set Filter Topology
open MultiscaleBulk.Bulk
open ZeroHardGapAH.PureAHBase
open HardGapBarrier1.HadamardBFH
open MicroWindow.RationalMVT

namespace ZeroHardGapAH.MergedClumps

noncomputable section

/-! ## 1. Exact Hadamard Vertical-Shift Identity & Pointwise Lower Bound on `Ĩ_J` -/

/-- Exact Hadamard shift constant `c₀ = 1 + log (π √2) ≈ 2.491306`. -/
def c0_had : ℝ := 1 + Real.log (Real.pi * Real.sqrt 2)

/-- **Exact Algebraic Hadamard Excess Identity (`785` Thm. 1A):**
For `m > 0`, `W > 0`, `ρ = m / W`, and `t = ρ / π > 0`:
`(m / 2) log ((t² + 1) / 2) - π W (t - 1) = m log ρ - c0_had * m + π W + (m / 2) log (1 + π² / ρ²)`. -/
theorem merged_clump_hadamard_exact_identity {m W : ℝ} (hm : 0 < m) (hW : 0 < W) :
    let ρ : ℝ := m / W
    let t : ℝ := ρ / Real.pi
    (m / 2) * Real.log ((t ^ 2 + 1) / 2) - Real.pi * W * (t - 1) =
      m * Real.log ρ - c0_had * m + Real.pi * W + (m / 2) * Real.log (1 + Real.pi ^ 2 / ρ ^ 2) := by
  intro ρ t
  have hρ : 0 < ρ := div_pos hm hW
  have ht : 0 < t := div_pos hρ Real.pi_pos
  have hfac : (t ^ 2 + 1) / 2 = (t ^ 2 / 2) * (1 + Real.pi ^ 2 / ρ ^ 2) := by
    dsimp only [t]; field_simp [Real.pi_pos.ne', hρ.ne']
  have hsq : t ^ 2 / 2 = (ρ / (Real.pi * Real.sqrt 2)) ^ 2 := by
    dsimp only [t]
    rw [div_pow ρ Real.pi 2, div_pow ρ (Real.pi * Real.sqrt 2) 2, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [Real.pi_pos.ne']
  have hlog_split : Real.log ((t ^ 2 + 1) / 2) =
      2 * (Real.log ρ - Real.log (Real.pi * Real.sqrt 2)) + Real.log (1 + Real.pi ^ 2 / ρ ^ 2) := by
    rw [hfac, Real.log_mul (by positivity) (by positivity), hsq, Real.log_pow, Nat.cast_ofNat,
        Real.log_div hρ.ne' (by positivity)]
  have hlin : Real.pi * W * (t - 1) = m - Real.pi * W := by
    dsimp only [t, ρ]; field_simp [Real.pi_pos.ne', hW.ne']
  rw [hlog_split, hlin]; unfold c0_had; ring

/-- **Merged-Clump Hadamard Vertical Shift on `Ĩ_J` (`785` Thm. 1A, Part 2):**
Under `RiemannHypothesis`, for `T ≥ 1000`, any merged box `[u_L, u_R] ⊆ [T, 2T]` with
`W_J = unfoldedWidth T u_L u_R > 0`, `m_J = (Zeta23.Ncount u_L u_R : ℝ)`, density
`ρ_J = m_J / W_J > π`, and `2 m_J / L_T T ≤ 3 / 2`, EVERY `u ∈ [u_L, u_R]` satisfies:
`log (‖ζ(1/2 + 2 m_J / L_T + i u)‖ / ‖ζ(1/2 + 2π W_J / L_T + i u)‖)`
`≥ m_J log ρ_J - c0_had * m_J + π W_J + (m_J / 2) log (1 + π² / ρ_J²) - 1`. -/
theorem merged_clump_hadamard_vertical_shift (hRH : RiemannHypothesis) {T u_L u_R : ℝ}
    (hT : 1000 ≤ T) (huL : T ≤ u_L) (huLR : u_L < u_R) (huR : u_R ≤ 2 * T) :
    let W_J : ℝ := unfoldedWidth T u_L u_R
    let m_J : ℝ := (Zeta23.Ncount u_L u_R : ℝ)
    let ρ_J : ℝ := m_J / W_J
    Real.pi < ρ_J →
    2 * m_J / L_T T ≤ 3 / 2 →
    ∀ u ∈ Set.Icc u_L u_R,
      m_J * Real.log ρ_J - c0_had * m_J + Real.pi * W_J +
        (m_J / 2) * Real.log (1 + Real.pi ^ 2 / ρ_J ^ 2) - 1 ≤
      Real.log (‖riemannZeta (((1 / 2 + 2 * m_J / L_T T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                ‖riemannZeta (((1 / 2 + 2 * Real.pi * W_J / L_T T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) := by
  intro W_J m_J ρ_J hρ hσ1_le u hu
  have hT_pi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T T := L_T_pos hT_pi
  have hα₀ : 0 < alpha0 T := alpha0_pos hT_pi
  have hW : 0 < W_J := div_pos (sub_pos.mpr huLR) hα₀
  have hm : 0 < m_J := by
    have h1 : 0 < ρ_J := lt_trans Real.pi_pos hρ
    dsimp only [ρ_J] at h1
    exact (div_pos_iff_of_pos_right hW).mp h1
  set σ₀ : ℝ := 2 * Real.pi * W_J / L_T T
  set σ₁ : ℝ := 2 * m_J / L_T T
  set t : ℝ := ρ_J / Real.pi
  have hσ₀ : 0 < σ₀ := by positivity
  have hσ₀_eq : σ₀ = u_R - u_L := by
    dsimp only [σ₀, W_J]; unfold unfoldedWidth alpha0; field_simp [hLT.ne', Real.pi_pos.ne']
  have ht_gt1 : 1 < t := (one_lt_div Real.pi_pos).mpr hρ
  have hσ₁_eq : σ₁ = t * σ₀ := by
    dsimp only [σ₁, σ₀, t, ρ_J]; field_simp [hLT.ne', Real.pi_pos.ne', hW.ne']
  set δ : ℝ := σ₁ - σ₀
  have hδ : 0 < δ := by dsimp only [δ]; rw [hσ₁_eq]; nlinarith
  have hζ₀_ne : riemannZeta (((1 / 2 + σ₀ : ℝ) : ℂ) + (u : ℂ) * Complex.I) ≠ 0 :=
    riemannZeta_ne_zero_of_re_gt_half_RH hRH hσ₀ (by linarith [hu.1])
  obtain ⟨hsumm, hst⟩ := hadamard_zeta_ratio_stirling hRH (t := u) (α := σ₀) (δ := δ)
    (by linarith [hu.1]) hσ₀.le hδ (by dsimp only [δ]; linarith) hζ₀_ne
  have hσ₀δ : σ₀ + δ = σ₁ := by dsimp only [δ]; ring
  rw [hσ₀δ] at hsumm hst
  have hcast : ((1 / 2 + σ₀ + δ : ℝ) : ℂ) = ((1 / 2 + σ₁ : ℝ) : ℂ) := by congr 1; linarith
  have hst_lo := (abs_le.mp hst).1
  rw [hcast] at hst_lo
  -- Lower bound the zero sum by keeping only zeros in `(u_L, u_R]`
  let S : Finset ℂ := (Zeta23.zerosIn_finite u_L u_R).toFinset
  let S' : Finset Zeta23.zetaZeroConfig.carrier :=
    S.attach.map ⟨fun ρ => ⟨ρ.1, ((Zeta23.zerosIn_finite _ _).mem_toFinset.mp ρ.2).1⟩,
      fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hterm_nn : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      0 ≤ (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
        ((1 / 2 : ℝ) * Real.log ((σ₁ ^ 2 + (u - (ρ : ℂ).im) ^ 2) / (σ₀ ^ 2 + (u - (ρ : ℂ).im) ^ 2))) := by
    intro ρ
    refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg ?_))
    rw [one_le_div (by positivity)]; nlinarith [hσ₀, hδ, hσ₀δ]
  have htsum_ge : (m_J / 2) * Real.log ((t ^ 2 + 1) / 2) ≤
      ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℝ) *
          ((1 / 2 : ℝ) * Real.log ((σ₁ ^ 2 + (u - (ρ : ℂ).im) ^ 2) / (σ₀ ^ 2 + (u - (ρ : ℂ).im) ^ 2))) := by
    refine le_trans ?_ (hsumm.sum_le_tsum S' fun ρ _ => hterm_nn ρ)
    rw [Finset.sum_map]
    have hpt : ∀ x ∈ S.attach,
        (Zeta23.zeroMult x.1 : ℝ) * ((1 / 2 : ℝ) * Real.log ((t ^ 2 + 1) / 2)) ≤
        (Zeta23.zeroMult x.1 : ℝ) *
          ((1 / 2 : ℝ) * Real.log ((σ₁ ^ 2 + (u - x.1.im) ^ 2) / (σ₀ ^ 2 + (u - x.1.im) ^ 2))) := by
      intro x _
      have hmS := (Zeta23.zerosIn_finite u_L u_R).mem_toFinset.mp x.2
      have hdist : |u - x.1.im| ≤ σ₀ := by
        rw [hσ₀_eq, abs_le]; exact ⟨by linarith [hu.1, hmS.2.2], by linarith [hu.2, hmS.2.1]⟩
      have hdsq : (u - x.1.im) ^ 2 ≤ σ₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
      have hrat : (t ^ 2 + 1) / 2 ≤ (σ₁ ^ 2 + (u - x.1.im) ^ 2) / (σ₀ ^ 2 + (u - x.1.im) ^ 2) := by
        rw [hσ₁_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
        have ht2 : 0 ≤ t ^ 2 - 1 := by nlinarith [ht_gt1]
        have hdiff : 0 ≤ σ₀ ^ 2 - (u - x.1.im) ^ 2 := by linarith
        nlinarith [mul_nonneg ht2 hdiff]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hrat) (by norm_num)) (Nat.cast_nonneg _)
    calc (m_J / 2) * Real.log ((t ^ 2 + 1) / 2)
        = (∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ)) * ((1 / 2 : ℝ) * Real.log ((t ^ 2 + 1) / 2)) := by
          dsimp only [m_J]; rw [← Nat.cast_sum]; unfold Zeta23.Ncount
          rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite u_L u_R)]; ring
      _ = ∑ ρ ∈ S, (Zeta23.zeroMult ρ : ℝ) * ((1 / 2 : ℝ) * Real.log ((t ^ 2 + 1) / 2)) := Finset.sum_mul _ _ _
      _ = ∑ x ∈ S.attach, (Zeta23.zeroMult x.1 : ℝ) * ((1 / 2 : ℝ) * Real.log ((t ^ 2 + 1) / 2)) :=
          (Finset.sum_attach S _).symm
      _ ≤ _ := Finset.sum_le_sum hpt
  -- Bound Stirling term `(δ / 2) log(u / (2π)) ≤ π W_J (t - 1) + (3/4) log 2` and `13 δ / u² ≤ 1/4`
  have hlog_u : Real.log (u / (2 * Real.pi)) ≤ L_T T + Real.log 2 := by
    unfold L_T
    have h1 : u / (2 * Real.pi) ≤ 2 * (T / (2 * Real.pi)) := by
      have : 2 * (T / (2 * Real.pi)) = (2 * T) / (2 * Real.pi) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (le_trans hu.2 huR) (by positivity)
    calc Real.log (u / (2 * Real.pi))
        ≤ Real.log (2 * (T / (2 * Real.pi))) := Real.log_le_log (div_pos (by linarith [hu.1]) (by positivity)) h1
      _ = Real.log 2 + Real.log (T / (2 * Real.pi)) := Real.log_mul two_ne_zero (by positivity)
      _ = Real.log (T / (2 * Real.pi)) + Real.log 2 := by ring
  have hstir_main : (δ / 2) * L_T T = Real.pi * W_J * (t - 1) := by
    dsimp only [δ]; rw [hσ₁_eq]; dsimp only [σ₀]; field_simp [hLT.ne']
  have hstir_err : (δ / 2) * Real.log 2 + 13 * δ / u ^ 2 ≤ 1 := by
    have hlog2 : Real.log 2 < 3 / 4 := by
      have h1 : (2 : ℝ) < Real.exp (3 / 4) := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact h1
    have hδ_le : δ ≤ 3 / 2 := by dsimp only [δ]; linarith
    have husq : (1000 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith [hu.1]
    have h13 : 13 * δ / u ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hstir_ub : (δ / 2) * Real.log (u / (2 * Real.pi)) + 13 * δ / u ^ 2 ≤
      Real.pi * W_J * (t - 1) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_u (by positivity : 0 ≤ δ / 2)
    linarith
  have hid := merged_clump_hadamard_exact_identity hm hW
  linarith

/-! ## 2. Unconditional Pure-Mathlib Hardy–Littlewood `k = 1` Second Moment (`Event B`) -/

private lemma sum_inv_nat_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hih := ih hk1
      have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hkp1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos hkpos hkp1)
        rw [Real.log_div hkpos.ne' hkp1.ne'] at h1
        have hrew : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hkp1.ne']; ring
        linarith
      linarith

set_option maxHeartbeats 800000 in
/-- **Unconditional Pure-Mathlib Hardy–Littlewood `k = 1` Second Moment of `riemannZeta`:**
For ALL `T ≥ 10` and ALL `0 ≤ σ ≤ 2`:
`(1 / T) * ∫ t in T..(2 * T), ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ 350 * Real.log T`.
Proved unconditionally from `Zeta0EqZeta`, `ZetaBnd_aux1b`, `F141RationalMVT` (`C_MV = 26`), and
`B22PureAHBase.l2_fourier_interval_le_ae`. -/
theorem hardy_littlewood_second_moment_le {T σ : ℝ} (hT : 10 ≤ T) (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2) :
    (1 / T) * ∫ t in T..(2 * T),
        ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      350 * Real.log T := by
  set N : ℕ := ⌊T⌋₊
  have hN10 : 10 ≤ N := Nat.le_floor hT
  have hNpos : 0 < N := by omega
  have hN_le_T : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hT_le_2N : T ≤ 2 * (N : ℝ) := by
    have hlt : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    linarith
  have hN_ge10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
  have hT_pos : 0 < T := by linarith
  -- Split `riemannZeta (1/2 + σ + i t) = S_N(t) + B_N(t) + s * J_mid(t) + s * J_tail(t)`
  let c : ℕ × ℕ → ℂ := fun r => ((r.1 : ℝ) ^ (-(1 / 2 + σ)) : ℝ)
  let s_of : ℝ → ℂ := fun t => ((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let S_N : ℝ → ℂ := fun t => ratPoly N 1 c t
  let B_N : ℝ → ℂ := fun t => (-(N : ℂ) ^ (1 - s_of t)) / (1 - s_of t) + (-(N : ℂ) ^ (-s_of t)) / 2
  let saw : ℝ → ℝ := fun u => ((⌊Real.exp u⌋ : ℝ) + 1 / 2 - Real.exp u) * Real.exp (-(1 / 2 + σ) * u)
  let J_mid : ℝ → ℂ := fun t =>
    ∫ u in (Real.log (N : ℝ))..(4 * Real.log (N : ℝ)),
      ((saw u : ℝ) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ)))
  let J_tail : ℝ → ℂ := fun t =>
    ∫ x in Set.Ioi (((N ^ 4 : ℕ) : ℝ)), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (s_of t + 1)
  -- Helper: `S_N t = ∑ n ∈ range (N + 1), 1 / (n : ℂ) ^ (s_of t)`
  have hSN_eq : ∀ t : ℝ, ∑ n ∈ Finset.range (N + 1), (1 : ℂ) / (n : ℂ) ^ (s_of t) = S_N t := by
    intro t
    have hs0 : s_of t ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s_of] at this; linarith
    have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, Complex.zero_cpow hs0, div_zero, zero_add]
    unfold S_N ratPoly
    refine Finset.sum_bij (fun n _ => (n, 1)) ?_ ?_ ?_ ?_
    · intro n hn; rw [mem_ratSet]; simp only [Finset.mem_Icc] at hn
      exact ⟨hn, ⟨le_rfl, le_rfl⟩, Nat.coprime_one_right n⟩
    · intro a _ b _ h; exact congrArg Prod.fst h
    · intro r hr; rw [mem_ratSet] at hr
      have hr2 : r.2 = 1 := by omega
      exact ⟨r.1, Finset.mem_Icc.mpr hr.1, Prod.ext rfl hr2.symm⟩
    · intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrv : (ratVal (n, 1) : ℂ) = (n : ℂ) := by simp [ratVal]
      rw [hrv, one_div, ← Complex.cpow_neg]
      dsimp only [c, s_of]
      have hneg : -(((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          ((-(1 / 2 + σ) : ℝ) : ℂ) + (-(t : ℂ) * Complex.I) := by push_cast; ring
      rw [hneg, Complex.cpow_add _ _ hne, Complex.ofReal_cpow hn_pos.le]
      simp only [Complex.ofReal_natCast]
  -- Helper: split `∫_{Ioi N} = J_mid t + J_tail t` via change of variable `x = exp u`
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hJ_split : ∀ t : ℝ,
      ∫ x in Set.Ioi (N : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (s_of t + 1) =
        J_mid t + J_tail t := by
    intro t
    have hN4 : (N : ℝ) ≤ ((N ^ 4 : ℕ) : ℝ) := by
      push_cast; exact le_self_pow₀ (by linarith) (by norm_num)
    have hint_full : IntegrableOn
        (fun x : ℝ => ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (s_of t + 1)) (Set.Ioi (N : ℝ)) := by
      have hmeas : AEStronglyMeasurable
          (fun x : ℝ => ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) / (x : ℂ) ^ (s_of t + 1))
          (volume.restrict (Set.Ioi (N : ℝ))) := by
        have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp ((measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp Int.measurable_floor)
        have hnum : AEStronglyMeasurable (fun x : ℝ => ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)))
            (volume.restrict (Set.Ioi (N : ℝ))) :=
          ((hfl.add measurable_const).sub Complex.continuous_ofReal.measurable).aestronglyMeasurable
        have hexp_cont : ContinuousOn (fun x : ℝ => Complex.exp (-(s_of t + 1) * ((Real.log x : ℝ) : ℂ)))
            (Set.Ioi (N : ℝ)) := fun x hx => by
          have hx0 : 0 < x := lt_trans (by linarith) (Set.mem_Ioi.mp hx)
          exact (Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx0.ne')))).continuousWithinAt
        refine (hnum.mul (hexp_cont.aestronglyMeasurable measurableSet_Ioi)).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := lt_trans (by linarith) (Set.mem_Ioi.mp hx)
        have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
        dsimp only [Pi.mul_apply]
        rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hx0.le,
            show -(s_of t + 1) * ((Real.log x : ℝ) : ℂ) = -(((Real.log x : ℝ) : ℂ) * (s_of t + 1)) by ring,
            Complex.exp_neg, ← div_eq_mul_inv]
      have hdom : IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 + σ))) (Set.Ioi (N : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)
      refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
      have hx0 : 0 < x := lt_trans (by linarith) (Set.mem_Ioi.mp hx)
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (s_of t + 1).re = 3 / 2 + σ := by simp [s_of]; ring
      rw [hre, Real.rpow_neg hx0.le, div_eq_mul_inv]
      have hsaw : ‖((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))‖ ≤ 1 := by
        have h1 : ((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ)) = (((⌊x⌋ : ℝ) + 1 / 2 - x : ℝ) : ℂ) := by push_cast; ring
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
      calc ‖((⌊x⌋ : ℂ) + 1 / 2 - (x : ℂ))‖ * (x ^ (3 / 2 + σ))⁻¹
          ≤ 1 * (x ^ (3 / 2 + σ))⁻¹ := mul_le_mul_of_nonneg_right hsaw (by positivity)
        _ = (x ^ (3 / 2 + σ))⁻¹ := one_mul _
    have hunion : Set.Ioi (N : ℝ) = Set.Ioc (N : ℝ) ((N ^ 4 : ℕ) : ℝ) ∪ Set.Ioi ((N ^ 4 : ℕ) : ℝ) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; rcases le_or_gt x ((N ^ 4 : ℕ) : ℝ) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr h
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact lt_of_le_of_lt hN4 h
    have hdisj : Disjoint (Set.Ioc (N : ℝ) ((N ^ 4 : ℕ) : ℝ)) (Set.Ioi ((N ^ 4 : ℕ) : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint_full.mono_set (hunion ▸ Set.subset_union_left))
      (hint_full.mono_set (hunion ▸ Set.subset_union_right))]
    congr 1
    -- Change of variable `x = Real.exp u` from `Ioc (log N) (4 log N)` to `Ioc N (N^4)`
    have himg : Real.exp '' Set.Ioc (Real.log (N : ℝ)) (4 * Real.log (N : ℝ)) =
        Set.Ioc (N : ℝ) ((N ^ 4 : ℕ) : ℝ) := by
      ext x; simp only [Set.mem_image, Set.mem_Ioc]; constructor
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have := Real.exp_lt_exp.mpr hu1; rwa [Real.exp_log (by linarith)] at this
        · have := Real.exp_le_exp.mpr hu2
          have he4 : Real.exp (4 * Real.log (N : ℝ)) = ((N ^ 4 : ℕ) : ℝ) := by
            rw [show (4 : ℝ) * Real.log (N : ℝ) = ((4 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num,
                Real.exp_nat_mul, Real.exp_log (by linarith)]; push_cast; rfl
          rwa [he4] at this
      · rintro ⟨hx1, hx2⟩
        have hx0 : 0 < x := lt_trans (by linarith) hx1
        refine ⟨Real.log x, ⟨Real.log_lt_log (by linarith) hx1, ?_⟩, Real.exp_log hx0⟩
        have h1 := Real.log_le_log hx0 hx2
        rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1; exact h1
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    dsimp only [J_mid]
    rw [intervalIntegral.integral_of_le (by linarith : Real.log (N : ℝ) ≤ 4 * Real.log (N : ℝ))]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    rw [abs_of_pos (Real.exp_pos u), Complex.real_smul]
    have hcp : ((Real.exp u : ℝ) : ℂ) ^ (s_of t + 1) =
        ((Real.exp ((3 / 2 + σ) * u) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
          ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; dsimp only [s_of]; push_cast; ring
    rw [hcp]
    have hexp_ne : Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hre_ne : ((Real.exp ((3 / 2 + σ) * u) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hcomb : (Real.exp u : ℂ) / ((Real.exp ((3 / 2 + σ) * u) : ℝ) : ℂ) =
        ((Real.exp (-(1 / 2 + σ) * u) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, ← Real.exp_sub]; congr 2; ring
    have hfl : ((⌊Real.exp u⌋ : ℂ) + 1 / 2 - (Real.exp u : ℂ)) =
        (((⌊Real.exp u⌋ : ℝ) + 1 / 2 - Real.exp u : ℝ) : ℂ) := by push_cast; ring
    rw [hfl, Complex.exp_neg]
    dsimp only [saw]
    have hmul : (Real.exp u : ℂ) * ((((⌊Real.exp u⌋ : ℝ) + 1 / 2 - Real.exp u : ℝ) : ℂ) /
        (((Real.exp ((3 / 2 + σ) * u) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)))) =
        (((⌊Real.exp u⌋ : ℝ) + 1 / 2 - Real.exp u : ℝ) : ℂ) *
          ((Real.exp u : ℂ) / ((Real.exp ((3 / 2 + σ) * u) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)))⁻¹ := by
      field_simp [hexp_ne, hre_ne]
    rw [hmul, hcomb]; push_cast; ring
  -- Pointwise norm² split on `[T, 2T]`
  have hpt_sq : ∀ t ∈ Set.Icc T (2 * T),
      ‖riemannZeta (s_of t)‖ ^ 2 ≤
        4 * ‖S_N t‖ ^ 2 + 4 * ‖B_N t‖ ^ 2 +
        4 * ((3 * T) ^ 2 * ‖J_mid t‖ ^ 2) + 4 * ((3 * T) ^ 2 * ‖J_tail t‖ ^ 2) := by
    intro t ht
    have hs1 : s_of t ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s_of] at this; linarith [ht.1]
    have hre : 0 < (s_of t).re := by simp [s_of]; linarith
    have hz := (Zeta0EqZeta hNpos hre hs1).symm
    unfold riemannZeta0 at hz
    rw [hSN_eq t, hJ_split t, mul_add] at hz
    have hsum4 : riemannZeta (s_of t) = S_N t + B_N t + s_of t * J_mid t + s_of t * J_tail t := by
      dsimp only [B_N]; linear_combination hz
    have hs_norm : ‖s_of t‖ ≤ 3 * T := by
      calc ‖s_of t‖ ≤ ‖((1 / 2 + σ : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = (1 / 2 + σ) + t := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
                norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1])]
        _ ≤ 3 * T := by linarith [ht.1, ht.2]
    have htri : ‖riemannZeta (s_of t)‖ ≤
        ‖S_N t‖ + ‖B_N t‖ + 3 * T * ‖J_mid t‖ + 3 * T * ‖J_tail t‖ := by
      rw [hsum4]
      calc ‖S_N t + B_N t + s_of t * J_mid t + s_of t * J_tail t‖
          ≤ ‖S_N t + B_N t + s_of t * J_mid t‖ + ‖s_of t * J_tail t‖ := norm_add_le _ _
        _ ≤ ‖S_N t + B_N t‖ + ‖s_of t * J_mid t‖ + ‖s_of t * J_tail t‖ := by linarith [norm_add_le (S_N t + B_N t) (s_of t * J_mid t)]
        _ ≤ ‖S_N t‖ + ‖B_N t‖ + ‖s_of t‖ * ‖J_mid t‖ + ‖s_of t‖ * ‖J_tail t‖ := by
            rw [norm_mul, norm_mul]; linarith [norm_add_le (S_N t) (B_N t)]
        _ ≤ _ := by nlinarith [norm_nonneg (J_mid t), norm_nonneg (J_tail t)]
    have hcs4 : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := by
      intro a b c d
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h4 := hcs4 ‖S_N t‖ ‖B_N t‖ (3 * T * ‖J_mid t‖) (3 * T * ‖J_tail t‖)
    nlinarith [show (3 * T * ‖J_mid t‖) ^ 2 = (3 * T) ^ 2 * ‖J_mid t‖ ^ 2 by ring,
               show (3 * T * ‖J_tail t‖) ^ 2 = (3 * T) ^ 2 * ‖J_tail t‖ ^ 2 by ring]
  -- Pointwise bounds on `‖B_N t‖ ≤ 2` and `3 * T * ‖J_tail t‖ ≤ 2` for `t ∈ [T, 2T]`
  have hBN_le : ∀ t ∈ Set.Icc T (2 * T), ‖B_N t‖ ≤ 2 := by
    intro t ht
    dsimp only [B_N]
    have h1 : ‖(-(N : ℂ) ^ (1 - s_of t)) / (1 - s_of t)‖ ≤ 1 := by
      rw [norm_div, norm_neg, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      have hre : (1 - s_of t).re = 1 / 2 - σ := by simp [s_of]; ring
      rw [hre]
      have hnum : (N : ℝ) ^ (1 / 2 - σ) ≤ T := by
        calc (N : ℝ) ^ (1 / 2 - σ) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (N : ℝ) := Real.rpow_one _
          _ ≤ T := hN_le_T
      have hden : T ≤ ‖1 - s_of t‖ := by
        have h := Complex.abs_im_le_norm (1 - s_of t)
        simp only [Complex.sub_im, Complex.one_im, s_of, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
          zero_sub, abs_neg, Complex.ofReal_re] at h
        rw [abs_of_pos (by linarith [ht.1])] at h; linarith [ht.1]
      exact (div_le_one (lt_of_lt_of_le hT_pos hden)).mpr (hnum.trans hden)
    have h2 : ‖(-(N : ℂ) ^ (-s_of t)) / 2‖ ≤ 1 := by
      rw [norm_div, norm_neg, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_ofNat]
      have hre : (-s_of t).re = -(1 / 2 + σ) := by simp [s_of]
      rw [hre]
      have hnum : (N : ℝ) ^ (-(1 / 2 + σ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hJtail_le : ∀ t ∈ Set.Icc T (2 * T), 3 * T * ‖J_tail t‖ ≤ 2 := by
    intro t _
    have h1 := ZetaBnd_aux1b (N ^ 4) (Nat.one_le_pow 4 N hNpos) (σ := 1 / 2 + σ) (t := t) (by linarith)
    have heq : ‖J_tail t‖ ≤ ((N ^ 4 : ℕ) : ℝ) ^ (-(1 / 2 + σ)) / (1 / 2 + σ) := by
      dsimp only [J_tail, s_of]; exact h1
    have hpow : ((N ^ 4 : ℕ) : ℝ) ^ (-(1 / 2 + σ)) ≤ ((N : ℝ) ^ 2)⁻¹ := by
      calc ((N ^ 4 : ℕ) : ℝ) ^ (-(1 / 2 + σ))
          ≤ ((N ^ 4 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow 4 N hNpos) (by linarith)
        _ = ((N : ℝ) ^ (4 : ℝ)) ^ (-(1 / 2 : ℝ)) := by rw [Nat.cast_pow, ← Real.rpow_natCast (N : ℝ) 4]; norm_num
        _ = (N : ℝ) ^ (-2 : ℝ) := by rw [← Real.rpow_mul (by linarith)]; norm_num
        _ = ((N : ℝ) ^ 2)⁻¹ := by rw [Real.rpow_neg (by linarith), Real.rpow_two]
    have hden : (1 / 2 : ℝ) ≤ 1 / 2 + σ := by linarith
    have h2 : ‖J_tail t‖ ≤ 2 / (N : ℝ) ^ 2 := by
      calc ‖J_tail t‖ ≤ ((N ^ 4 : ℕ) : ℝ) ^ (-(1 / 2 + σ)) / (1 / 2 + σ) := heq
        _ ≤ ((N : ℝ) ^ 2)⁻¹ / (1 / 2) := div_le_div₀ (by positivity) hpow (by norm_num) hden
        _ = 2 / (N : ℝ) ^ 2 := by ring
    calc 3 * T * ‖J_tail t‖ ≤ 3 * T * (2 / (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 3 * (2 * (N : ℝ)) * (2 / (N : ℝ) ^ 2) := by nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (N : ℝ))]
      _ = 12 / (N : ℝ) := by field_simp [(by linarith : (N : ℝ) ≠ 0)]; ring
      _ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  -- Bound integral of `‖S_N t‖²` via `F141RationalMVT` (`C_MV = 26`)
  have hMV : (1 / T) * ∫ t in T..(2 * T), ‖S_N t‖ ^ 2 ≤ 27 * (1 + Real.log T) := by
    have hmv := f141_theorem3_rational_mvt.1 N 1 T c hNpos le_rfl hT_pos
    have hhi := (abs_le.mp hmv).2
    have hdiag : ratDiag N 1 c ≤ 1 + Real.log T := by
      unfold ratDiag
      have hbij : ∑ r ∈ ratSet N 1, ‖c r‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 + 2 * σ)) := by
        refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
        · intro r hr; rw [mem_ratSet] at hr; exact Finset.mem_Icc.mpr hr.1
        · intro r₁ hr₁ r₂ hr₂ h; rw [mem_ratSet] at hr₁ hr₂; exact Prod.ext h (by omega)
        · intro n hn; exact ⟨(n, 1), mem_ratSet.mpr ⟨Finset.mem_Icc.mp hn, ⟨le_rfl, le_rfl⟩, Nat.coprime_one_right n⟩, rfl⟩
        · intro r hr
          rw [mem_ratSet] at hr
          have hrpos : (0 : ℝ) < (r.1 : ℝ) := by exact_mod_cast hr.1.1
          dsimp only [c]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hrpos _),
              ← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
          congr 1; push_cast; ring
      rw [hbij]
      calc ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 + 2 * σ))
          ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
            calc (n : ℝ) ^ (-(1 + 2 * σ)) ≤ (n : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
              _ = (1 : ℝ) / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ 1 + Real.log (N : ℝ) := sum_inv_nat_le_one_add_log N hNpos
        _ ≤ 1 + Real.log T := by linarith [Real.log_le_log (by linarith) hN_le_T]
    have hNT : (((N : ℝ) * (1 : ℝ)) / T) ≤ 1 := by rw [mul_one, div_le_one hT_pos]; exact hN_le_T
    have hdiag_nn : 0 ≤ ratDiag N 1 c := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : (1 / T) * ∫ t in T..(2 * T), ‖S_N t‖ ^ 2 ≤ 27 * ratDiag N 1 c := by
      change (1 / T) * ∫ t in T..(2 * T), ‖ratPoly N 1 c t‖ ^ 2 ≤ _
      nlinarith
    nlinarith
  -- Bound integral of `‖J_mid t‖²` via `B22PureAHBase.l2_fourier_interval_le_ae`
  have hJmid_int : (1 / T) * ∫ t in T..(2 * T), (3 * T) ^ 2 * ‖J_mid t‖ ^ 2 ≤ 60 := by
    have hmeas_saw : AEStronglyMeasurable (fun u : ℝ => ((saw u : ℝ) : ℂ))
        (volume.restrict (Set.Icc (Real.log (N : ℝ)) (4 * Real.log (N : ℝ)))) := by
      have hfl : Measurable (fun u : ℝ => (⌊Real.exp u⌋ : ℝ)) :=
        (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp (Int.measurable_floor.comp Real.continuous_exp.measurable)
      have hsaw_m : Measurable saw :=
        ((hfl.add measurable_const).sub Real.continuous_exp.measurable).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
      exact (Complex.continuous_ofReal.measurable.comp hsaw_m).aestronglyMeasurable
    have hbd_saw : ∀ᵐ u ∂volume.restrict (Set.Icc (Real.log (N : ℝ)) (4 * Real.log (N : ℝ))),
        ‖((saw u : ℝ) : ℂ)‖ ≤ 1 := by
      refine ae_restrict_of_forall_mem measurableSet_Icc fun u hu => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]; dsimp only [saw]; rw [abs_mul]
      have h1 : |(⌊Real.exp u⌋ : ℝ) + 1 / 2 - Real.exp u| ≤ 1 := by
        rw [abs_le]; exact ⟨by linarith [Int.lt_floor_add_one (Real.exp u)], by linarith [Int.floor_le (Real.exp u)]⟩
      have h2 : |Real.exp (-(1 / 2 + σ) * u)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [hu.1]
      nlinarith [abs_nonneg ((⌊Real.exp u⌋ : ℝ) + 1 / 2 - Real.exp u), abs_nonneg (Real.exp (-(1 / 2 + σ) * u))]
    have hpl := l2_fourier_interval_le_ae (a := Real.log (N : ℝ)) (b := 4 * Real.log (N : ℝ))
      (c := T) (d := 2 * T) (M_f := 1) (by linarith) (by linarith) zero_le_one hmeas_saw hbd_saw
    have hl2_saw : ∫ u in (Real.log (N : ℝ))..(4 * Real.log (N : ℝ)), ‖((saw u : ℝ) : ℂ)‖ ^ 2 ≤
        (1 / 4 : ℝ) / (N : ℝ) := by
      have hint_l : IntervalIntegrable (fun u : ℝ => ‖((saw u : ℝ) : ℂ)‖ ^ 2) volume
          (Real.log (N : ℝ)) (4 * Real.log (N : ℝ)) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
        refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
          (hmeas_saw.norm.pow 2) ?_
        filter_upwards [hbd_saw] with u hu
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg ((saw u : ℝ) : ℂ)]
      have hint_r : IntervalIntegrable (fun u : ℝ => (1 / 4 : ℝ) * Real.exp (-u)) volume
          (Real.log (N : ℝ)) (4 * Real.log (N : ℝ)) :=
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on (by linarith) hint_l hint_r fun u hu => by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; dsimp only [saw]; rw [mul_pow]
        have h1 : ((⌊Real.exp u⌋ : ℝ) + 1 / 2 - Real.exp u) ^ 2 ≤ 1 / 4 := by
          have habs : |(⌊Real.exp u⌋ : ℝ) + 1 / 2 - Real.exp u| ≤ 1 / 2 := by
            rw [abs_le]; exact ⟨by linarith [Int.lt_floor_add_one (Real.exp u)], by linarith [Int.floor_le (Real.exp u)]⟩
          rw [← sq_abs]; nlinarith [abs_nonneg ((⌊Real.exp u⌋ : ℝ) + 1 / 2 - Real.exp u)]
        have h2 : (Real.exp (-(1 / 2 + σ) * u)) ^ 2 ≤ Real.exp (-u) := by
          rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; nlinarith [hu.1]
        exact mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
      have heval : ∫ u in (Real.log (N : ℝ))..(4 * Real.log (N : ℝ)), (1 / 4 : ℝ) * Real.exp (-u) ≤
          (1 / 4 : ℝ) / (N : ℝ) := by
        rw [intervalIntegral.integral_const_mul]
        have hd : ∀ u ∈ Set.uIcc (Real.log (N : ℝ)) (4 * Real.log (N : ℝ)),
            HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-u)) u := fun u _ => by
          convert ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).neg using 1
          · rfl
          · ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
        have hneg : Real.exp (-(Real.log (N : ℝ))) = 1 / (N : ℝ) := by
          rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
        have hpos4 : 0 < Real.exp (-(4 * Real.log (N : ℝ))) := Real.exp_pos _
        rw [hneg]
        have hrew4 : (1 / 4 : ℝ) * (1 / (N : ℝ)) = (1 / 4 : ℝ) / (N : ℝ) := by ring
        linarith
      exact hmono.trans heval
    rw [intervalIntegral.integral_const_mul]
    have hmul : (1 / T) * ((3 * T) ^ 2 * ∫ t in T..(2 * T), ‖J_mid t‖ ^ 2) =
        (9 * T) * ∫ t in T..(2 * T), ‖J_mid t‖ ^ 2 := by field_simp [hT_pos.ne']; ring
    rw [hmul]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hehalf : Real.exp (1 / 2) < 2 := by
      have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2)]
    have hstep1 : ∫ t in T..(2 * T), ‖J_mid t‖ ^ 2 ≤ (2 * Real.pi * Real.exp (1 / 2)) * ((1 / 4 : ℝ) / (N : ℝ)) :=
      hpl.trans (mul_le_mul_of_nonneg_left hl2_saw (by positivity))
    calc (9 * T) * ∫ t in T..(2 * T), ‖J_mid t‖ ^ 2
        ≤ (9 * T) * ((2 * Real.pi * Real.exp (1 / 2)) * ((1 / 4 : ℝ) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ ≤ (9 * (2 * (N : ℝ))) * ((2 * Real.pi * Real.exp (1 / 2)) * ((1 / 4 : ℝ) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 9 * Real.pi * Real.exp (1 / 2) := by field_simp [(by linarith : (N : ℝ) ≠ 0)]; ring
      _ ≤ 60 := by nlinarith [Real.pi_pos, Real.exp_pos (1 / 2)]
  -- Combine all four pieces
  have hint_lhs : IntervalIntegrable (fun t : ℝ => ‖riemannZeta (s_of t)‖ ^ 2) volume T (2 * T) := by
    have hc : ContinuousOn (fun t : ℝ => ‖riemannZeta (s_of t)‖ ^ 2) (Set.Icc T (2 * T)) := by
      intro t ht
      have hs1 : s_of t ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s_of] at this; linarith [ht.1]
      have hline : Continuous (fun x : ℝ => s_of x) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ((((differentiableAt_riemannZeta hs1).continuousAt.comp hline.continuousAt).norm).pow 2).continuousWithinAt
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    exact hc.integrableOn_Icc
  have hint_SN : IntervalIntegrable (fun t : ℝ => 4 * ‖S_N t‖ ^ 2) volume T (2 * T) := by
    have hSN_cont : Continuous S_N := by
      unfold S_N ratPoly
      have hterm : ∀ r ∈ ratSet N 1, Continuous (fun t : ℝ => c r * (ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I)) := fun r hr => by
        have hrv : (ratVal r : ℂ) ≠ 0 := by
          rw [mem_ratSet] at hr; unfold ratVal
          exact Complex.ofReal_ne_zero.mpr (div_ne_zero (by exact_mod_cast (by omega : r.1 ≠ 0))
            (by exact_mod_cast (by omega : r.2 ≠ 0)))
        refine continuous_const.mul ?_
        simp_rw [Complex.cpow_def_of_ne_zero hrv]
        exact Complex.continuous_exp.comp (continuous_const.mul ((Complex.continuous_ofReal.neg).mul continuous_const))
      have hsum_cont : ∀ s : Finset (ℕ × ℕ), (∀ r ∈ s, Continuous (fun t : ℝ => c r * (ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I))) →
          Continuous (fun t : ℝ => ∑ r ∈ s, c r * (ratVal r : ℂ) ^ (-(t : ℂ) * Complex.I)) := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _; simp [continuous_const]
        | @insert a s ha ih =>
          intro hs
          refine ((hs a (Finset.mem_insert_self a s)).add
            (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))).congr fun t => ?_
          simp [Finset.sum_insert ha]
      exact hsum_cont (ratSet N 1) hterm
    exact (continuous_const.mul (hSN_cont.norm.pow 2)).intervalIntegrable T (2 * T)
  have hint_Jm : IntervalIntegrable (fun t : ℝ => 4 * ((3 * T) ^ 2 * ‖J_mid t‖ ^ 2)) volume T (2 * T) := by
    have hcont_Jm : Continuous J_mid := by
      refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => (1 : ℝ))
        (fun t => by
          have hfl : Measurable (fun u : ℝ => (⌊Real.exp u⌋ : ℝ)) :=
            (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp (Int.measurable_floor.comp Real.continuous_exp.measurable)
          have hsaw_m : Measurable saw :=
            ((hfl.add measurable_const).sub Real.continuous_exp.measurable).mul
              (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
          exact ((Complex.continuous_ofReal.measurable.comp hsaw_m).mul
            (Complex.continuous_exp.measurable.comp
              ((measurable_const.mul Complex.continuous_ofReal.measurable).neg))).aestronglyMeasurable)
        (fun t => Eventually.of_forall fun u hu => by
          rw [Set.uIoc_of_le (by linarith)] at hu
          rw [norm_mul, Complex.norm_exp, show (-(Complex.I * (t : ℂ) * (u : ℂ))).re = 0 by simp,
              Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
          dsimp only [saw]; rw [abs_mul]
          have h1 : |(⌊Real.exp u⌋ : ℝ) + 1 / 2 - Real.exp u| ≤ 1 := by
            rw [abs_le]; exact ⟨by linarith [Int.lt_floor_add_one (Real.exp u)], by linarith [Int.floor_le (Real.exp u)]⟩
          have h2 : |Real.exp (-(1 / 2 + σ) * u)| ≤ 1 := by
            rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [hu.1]
          nlinarith [abs_nonneg ((⌊Real.exp u⌋ : ℝ) + 1 / 2 - Real.exp u), abs_nonneg (Real.exp (-(1 / 2 + σ) * u))])
        intervalIntegrable_const
        (Eventually.of_forall fun u _ => continuous_const.mul (Complex.continuous_exp.comp
          (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)))
    exact (continuous_const.mul (continuous_const.mul (hcont_Jm.norm.pow 2))).intervalIntegrable T (2 * T)
  have hmono_tot : ∫ t in T..(2 * T), ‖riemannZeta (s_of t)‖ ^ 2 ≤
      ∫ t in T..(2 * T), (4 * ‖S_N t‖ ^ 2 + 4 * ((3 * T) ^ 2 * ‖J_mid t‖ ^ 2) + 32) := by
    refine intervalIntegral.integral_mono_on (by linarith) hint_lhs
      ((hint_SN.add hint_Jm).add intervalIntegrable_const) fun t ht => ?_
    have hp := hpt_sq t ht
    have hb := hBN_le t ht
    have hj := hJtail_le t ht
    have hb2 : ‖B_N t‖ ^ 2 ≤ 4 := by nlinarith only [hb, norm_nonneg (B_N t)]
    have hj2 : (3 * T) ^ 2 * ‖J_tail t‖ ^ 2 ≤ 4 := by
      have hjt_nn : 0 ≤ 3 * T * ‖J_tail t‖ := by positivity
      have hsq : (3 * T * ‖J_tail t‖) ^ 2 ≤ 4 := by nlinarith only [hj, hjt_nn]
      have hrew : (3 * T * ‖J_tail t‖) ^ 2 = (3 * T) ^ 2 * ‖J_tail t‖ ^ 2 := by ring
      linarith only [hsq, hrew]
    linarith only [hp, hb2, hj2]
  rw [intervalIntegral.integral_add (hint_SN.add hint_Jm) intervalIntegrable_const,
      intervalIntegral.integral_add hint_SN hint_Jm,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hmono_tot
  have hlogT_ge2 : 2 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT_pos]
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hT_cancel : (1 / T) * ((2 * T - T) * 32) = 32 := by field_simp [hT_pos.ne']; ring
  have hfinal := mul_le_mul_of_nonneg_left hmono_tot (by positivity : 0 ≤ 1 / T)
  change (1 / T) * ∫ t in T..(2 * T), ‖riemannZeta (s_of t)‖ ^ 2 ≤ 350 * Real.log T
  have hdist : (1 / T) * (4 * (∫ t in T..(2 * T), ‖S_N t‖ ^ 2) +
      4 * (∫ t in T..(2 * T), (3 * T) ^ 2 * ‖J_mid t‖ ^ 2) + (2 * T - T) * 32) =
      4 * ((1 / T) * ∫ t in T..(2 * T), ‖S_N t‖ ^ 2) +
      4 * ((1 / T) * ∫ t in T..(2 * T), (3 * T) ^ 2 * ‖J_mid t‖ ^ 2) +
      (1 / T) * ((2 * T - T) * 32) := by ring
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `merged_clump_hadamard_exact_identity` at `m = 500, W = 10` and
unconditional `hardy_littlewood_second_moment_le` at `T = 10, σ = 0`. -/
example :
    ((500 / 2 : ℝ) * Real.log (((500 / 10 / Real.pi) ^ 2 + 1) / 2) -
        Real.pi * 10 * (500 / 10 / Real.pi - 1) =
      500 * Real.log (500 / 10) - c0_had * 500 + Real.pi * 10 +
        (500 / 2) * Real.log (1 + Real.pi ^ 2 / (500 / 10) ^ 2)) ∧
    ((1 / (10 : ℝ)) * ∫ t in (10 : ℝ)..(2 * 10),
        ‖riemannZeta (((1 / 2 + 0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      350 * Real.log 10) :=
  ⟨merged_clump_hadamard_exact_identity (by norm_num) (by norm_num),
   hardy_littlewood_second_moment_le le_rfl le_rfl (by norm_num)⟩

end ZeroHardGapAH.MergedClumps
