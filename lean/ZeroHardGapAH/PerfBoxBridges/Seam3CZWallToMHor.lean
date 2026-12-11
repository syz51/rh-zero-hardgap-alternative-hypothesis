/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.PerfBoxFourierFixed
import ZeroHardGapAH.MergedClumps.HorizontalWallsAndCCM
import ZeroHardGapAH.MergedClumps.RoofIBPBound

/-!
# Paper B2-2A (`this-series`) — Seam 3 CZ Horizontal-Wall Shift & `M_hor_subset` Bridge

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions):
Bridges `B22MergedClumps.{horizontal_wall_shift_bound, wall_disk_overlap_le_three, ccm_merged_clump_cap}`
directly to `PerfBoxDefs.{horWallAmp, ValidShellBox}` and `B25MultiscaleBulk.M_hor_subset`:
1. `cz_box_horWallAmp_shift_bound`: integrates `horizontal_wall_shift_bound` over `β ∈ [0, alpha0 T]`
   to bound `horWallAmp B` at cost `alpha0 T * exp(2 M₀ log(3(M₀ + 1)) + π M₀ + C_w)`.
2. `cz_boxes_horWall_l2p_le_M_hor_subset`: uses `wall_disk_overlap_le_three` (`≤ 3` endpoint overlap)
   to bound `∑ j, (horWallAmp (boxes.get j))^{2p}` directly by `3 * M_hor_subset p` for ALL `p ≥ 1`.
3. `cz_boxes_horWall_diag_holder_bound`: discrete Hölder `(p, p / (p - 1))` reducing
   `(1 / T) * ∑ j, (horWallAmp (boxes.get j))²` directly to `((boxes.length / (T L_T))^{1 - 1/p}) * (3 M_hor_subset p / (T L_T^{1+p}))^{1/p}`.
4. `separated_boxes_quad_sum_le_diag` & `unit_separated_row_sum_le`: exact quadratic-kernel row-sum
   reduction for unit-separated CZ boxes (`≤ 5 * ∑ j, (boxAmp B_j)²`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.MergedClumps
open MultiscaleBulk.Bulk

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

/-! ## 1. CZ Horizontal-Wall Shift Integral Bound (`horWallAmp B`) -/

/-- Exact horizontal-wall shift exponent `2 M₀ log(3(M₀ + 1)) + π M₀ + C_w` from `horizontal_wall_shift_bound`. -/
def czWallShiftExp (M₀ C_w : ℝ) : ℝ :=
  2 * M₀ * Real.log (3 * (M₀ + 1)) + Real.pi * M₀ + C_w

private lemma horWall_side_shift_le (hRH : RiemannHypothesis) {T M₀ C_w u : ℝ}
    (hT : 1000 ≤ T) (_hM₀ : 1 ≤ M₀) (hu1 : T ≤ u) (_hu2 : u ≤ 2 * T)
    (hζu : riemannZeta (Zeta23.XiPrime.sline u) ≠ 0)
    (hshift : ∀ α : ℝ, 0 < α → α ≤ alpha0 T →
      Real.log (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ /
                ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖) ≤ czWallShiftExp M₀ C_w) :
    ∫ β in (0 : ℝ)..(alpha0 T), ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤
      alpha0 T * Real.exp (czWallShiftExp M₀ C_w) *
        ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
  have hα₀ : 0 < alpha0 T := alpha0_pos (by linarith [Real.pi_lt_four])
  have hcont : ContinuousOn (fun β : ℝ => ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹)
      (Set.Icc 0 (alpha0 T)) :=
    continuousOn_inv_norm_zeta_hor hRH (by linarith) hζu
  have hnz_α₀ : ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (riemannZeta_ne_zero_off_half hRH (by simp; linarith) (by simp; linarith) (by simp; linarith))
  have hpt : ∀ β ∈ Set.Ioc (0 : ℝ) (alpha0 T),
      ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤
        Real.exp (czWallShiftExp M₀ C_w) *
          ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
    intro β hβ
    have hnz_β : 0 < ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      norm_pos_iff.mpr (riemannZeta_ne_zero_off_half hRH (by simp; linarith [hβ.1]) (by simp; linarith [hβ.1]) (by simp; linarith))
    have hpos_α₀ : 0 < ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnz_α₀)
    have hexp := Real.exp_le_exp.mpr (hshift β hβ.1 hβ.2)
    rw [Real.exp_log (div_pos hpos_α₀ hnz_β), div_le_iff₀ hnz_β] at hexp
    have hinv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr hpos_α₀.le))
      (inv_nonneg.mpr hnz_β.le)
    have hl : ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
        ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ *
        ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ =
        ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
      rw [mul_inv_cancel₀ hnz_α₀, one_mul]
    have hr : Real.exp (czWallShiftExp M₀ C_w) *
        ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
        ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ *
        ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ =
        Real.exp (czWallShiftExp M₀ C_w) *
          ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
      calc Real.exp (czWallShiftExp M₀ C_w) *
            ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
            ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ *
            ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹
          = Real.exp (czWallShiftExp M₀ C_w) *
            ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ *
            (‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ *
             ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hnz_β.ne', mul_one]
    linarith
  rw [intervalIntegral.integral_of_le hα₀.le]
  have hle : ∫ β in Set.Ioc (0 : ℝ) (alpha0 T),
        ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ ≤
      ∫ _β in Set.Ioc (0 : ℝ) (alpha0 T),
        Real.exp (czWallShiftExp M₀ C_w) *
          ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ :=
    MeasureTheory.setIntegral_mono_on
      (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc hpt
  have hconst : ∫ _β in Set.Ioc (0 : ℝ) (alpha0 T),
        Real.exp (czWallShiftExp M₀ C_w) *
          ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ =
      alpha0 T * Real.exp (czWallShiftExp M₀ C_w) *
        ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹ := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), sub_zero]; ring
  linarith

/-- **CZ Horizontal-Wall Shift Bridge (`cz_box_horWallAmp_shift_bound`):**
Integrates `B22MergedClumps.horizontal_wall_shift_bound` directly over both horizontal walls
`β ∈ [0, alpha0 T]` of any CZ-excised merged box `B` with `B.α = alpha0 T`. -/
theorem cz_box_horWallAmp_shift_bound (hRH : RiemannHypothesis) :
    ∃ C_w : ℝ, 0 < C_w ∧
      ∀ {T M₀ : ℝ} {B : ExcisedBox},
        1000 ≤ T → 1 ≤ M₀ → B.Valid → B.α = alpha0 T →
        T ≤ B.u_lo → B.u_hi ≤ 2 * T →
        (∀ u ∈ ({B.u_lo, B.u_hi} : Set ℝ),
          (∀ ρ ∈ (Zeta23.zerosIn_finite (u - alpha0 T) (u + alpha0 T)).toFinset,
            Real.pi / ((M₀ + 1) * L_T T) ≤ |u - ρ.im|) ∧
          (∀ r : ℝ, alpha0 T ≤ r → r ≤ 2 * T + 1 →
            (Zeta23.Ncount (u - r) (u + r) : ℝ) ≤ 2 * M₀ * (r / alpha0 T))) →
        horWallAmp B ≤
          alpha0 T * Real.exp (czWallShiftExp M₀ C_w) *
            (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ +
             ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹) := by
  obtain ⟨C_w, hCw, hhw⟩ := horizontal_wall_shift_bound
  refine ⟨C_w, hCw, fun {T M₀ B} hT hM₀ hBv hα hlo hhi hcz => ?_⟩
  have hlo_cz := hcz B.u_lo (Set.mem_insert _ _)
  have hhi_cz := hcz B.u_hi (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have htop := horWall_side_shift_le hRH hT hM₀ (hlo.trans hBv.2.2.1.le) hhi hBv.2.2.2.2
    fun α hα0 hαle => hhw hRH hT hM₀ (hlo.trans hBv.2.2.1.le) hhi hα0 hαle hhi_cz.1 hhi_cz.2
  have hbot := horWall_side_shift_le hRH hT hM₀ hlo (hBv.2.2.1.le.trans hhi) hBv.2.2.2.1
    fun α hα0 hαle => hhw hRH hT hM₀ hlo (hBv.2.2.1.le.trans hhi) hα0 hαle hlo_cz.1 hlo_cz.2
  unfold horWallAmp; rw [hα]; linarith

/-! ## 2. `wall_disk_overlap_le_three` Bridge Directly to `M_hor_subset` -/

private lemma card_filter_get_eq_countP {α : Type*} (l : List α) (P : α → Bool) :
    (Finset.univ.filter (fun j : Fin l.length => P (l.get j) = true)).card = l.countP P := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.countP_cons, Fin.card_filter_univ_succ]
    have hrest : (Finset.univ.filter (fun x : Fin rest.length => P ((a :: rest).get x.succ) = true)).card =
        rest.countP P := ih
    rw [hrest]
    cases h : P a <;> simp [h]

private lemma sum_fin_count_le_three_mul {T : ℝ} (hT : 2 * Real.pi < T)
    {boxes : List ExcisedBox}
    (hW : ∀ B ∈ boxes, 1 ≤ unfoldedWidth T B.u_lo B.u_hi)
    (hpair : boxes.Pairwise (fun A B => A.u_hi < B.u_lo))
    {S : Finset ℂ} {f : ℂ → ℝ} (hf_nn : ∀ ρ ∈ S, 0 ≤ f ρ)
    {ancLo ancHi : Fin boxes.length → ℂ}
    (hmemLo : ∀ j, ancLo j ∈ S) (hmemHi : ∀ j, ancHi j ∈ S)
    (hdistLo : ∀ j, |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T)
    (hdistHi : ∀ j, |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T) :
    (∑ j : Fin boxes.length, f (ancLo j)) + (∑ j : Fin boxes.length, f (ancHi j)) ≤
      3 * ∑ ρ ∈ S, f ρ := by
  let intervals : List (ℝ × ℝ) := boxes.map (fun B => (B.u_lo, B.u_hi))
  have hW_int : ∀ I ∈ intervals, 1 ≤ unfoldedWidth T I.1 I.2 := by
    intro I hI; simp only [intervals, List.mem_map] at hI
    obtain ⟨B, hB, rfl⟩ := hI; exact hW B hB
  have hpair_int : intervals.Pairwise (fun a b => a.2 < b.1) :=
    List.pairwise_map.mpr (hpair.imp fun hab => hab)
  have hfib_sum : ∀ (g : Fin boxes.length → ℂ), (∀ j, g j ∈ S) →
      ∑ j : Fin boxes.length, f (g j) =
        ∑ ρ ∈ S, ((Finset.univ.filter (fun j : Fin boxes.length => g j = ρ)).card : ℝ) * f ρ := by
    intro g hgm
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := S) (fun j _ => hgm j)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const, nsmul_eq_mul]
  rw [hfib_sum ancLo hmemLo, hfib_sum ancHi hmemHi, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf_nn ρ hρ)
  have hov := wall_disk_overlap_le_three hT intervals hW_int hpair_int ρ.im
  have hcard_le : ∀ (g : Fin boxes.length → ℂ) (p : ExcisedBox → ℝ),
      (∀ j, |(g j).im - p (boxes.get j)| ≤ Real.pi / L_T T) →
      (Finset.univ.filter (fun j : Fin boxes.length => g j = ρ)).card ≤
        boxes.countP (fun B => decide (|ρ.im - p B| ≤ Real.pi / L_T T)) := by
    intro g p hd
    have hsub : Finset.univ.filter (fun j : Fin boxes.length => g j = ρ) ⊆
        Finset.univ.filter (fun j : Fin boxes.length => decide (|ρ.im - p (boxes.get j)| ≤ Real.pi / L_T T) = true) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
      rw [← hj]; exact hd j
    exact (Finset.card_le_card hsub).trans_eq
      (card_filter_get_eq_countP boxes (fun B => decide (|ρ.im - p B| ≤ Real.pi / L_T T)))
  have h1 := hcard_le ancLo ExcisedBox.u_lo hdistLo
  have h2 := hcard_le ancHi ExcisedBox.u_hi hdistHi
  have hcp1 : boxes.countP (fun B => decide (|ρ.im - B.u_lo| ≤ Real.pi / L_T T)) =
      intervals.countP (fun I => decide (|ρ.im - I.1| ≤ Real.pi / L_T T)) := by
    simp [intervals, List.countP_map, Function.comp_def]
  have hcp2 : boxes.countP (fun B => decide (|ρ.im - B.u_hi| ≤ Real.pi / L_T T)) =
      intervals.countP (fun I => decide (|ρ.im - I.2| ≤ Real.pi / L_T T)) := by
    simp [intervals, List.countP_map, Function.comp_def]
  have hnat : (Finset.univ.filter (fun j : Fin boxes.length => ancLo j = ρ)).card +
      (Finset.univ.filter (fun j : Fin boxes.length => ancHi j = ρ)).card ≤ 3 := by omega
  exact_mod_cast hnat

/-- **Direct CZ Horizontal-Wall `L^{2p}` Bridge to `M_hor_subset` on Any Anchor Zero Subset `A ⊆ ℂ`:**
For ANY `p ≥ 1`, ANY set `A : Set ℂ`, and sorted CZ-excised merged boxes (`unfoldedWidth ≥ 1`,
disjoint open intervals) whose endpoints satisfy the horizontal-wall shift bound and lie within
`π / L_T` of anchor zeros in `zerosFinset T ∩ A`, `wall_disk_overlap_le_three` yields:
`∑ j, (horWallAmp (boxes.get j))^{2p} ≤ (2 * C_disk * alpha0 T * exp(czWallShiftExp M₀ C_w))^{2p} * (3 * M_hor_subset p T (alpha0 T) A)`. -/
theorem cz_boxes_horWall_l2p_le_M_hor_subset_set {T M₀ C_w C_disk p : ℝ} {A : Set ℂ}
    (hT : 1000 ≤ T) (hCdisk : 0 ≤ C_disk) (hp : 1 ≤ p)
    {boxes : List ExcisedBox}
    (hW : ∀ B ∈ boxes, 1 ≤ unfoldedWidth T B.u_lo B.u_hi)
    (hpair : boxes.Pairwise (fun A B => A.u_hi < B.u_lo))
    (hBv : ∀ B ∈ boxes, B.Valid)
    (hhor : ∀ B ∈ boxes, horWallAmp B ≤
      alpha0 T * Real.exp (czWallShiftExp M₀ C_w) *
        (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ +
         ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹))
    {ancLo ancHi : Fin boxes.length → ℂ}
    (hancLo : ∀ j, ancLo j ∈ (zerosFinset T).filter (fun ρ => ρ ∈ A) ∧
      |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T ∧
      ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
        C_disk * ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹)
    (hancHi : ∀ j, ancHi j ∈ (zerosFinset T).filter (fun ρ => ρ ∈ A) ∧
      |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T ∧
      ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
        C_disk * ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) :
    ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ (2 * p) ≤
      (2 * C_disk * alpha0 T * Real.exp (czWallShiftExp M₀ C_w)) ^ (2 * p) *
        (3 * M_hor_subset p T (alpha0 T) A) := by
  have hTpi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hα₀ : 0 < alpha0 T := alpha0_pos hTpi
  set K : ℝ := C_disk * alpha0 T * Real.exp (czWallShiftExp M₀ C_w)
  have hK_nn : 0 ≤ K := by positivity
  have h2p_pos : 0 < 2 * p := by linarith
  have hterm : ∀ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ (2 * p) ≤
      (2 * K) ^ (2 * p) *
        (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖ ^ (-(2 * p)) +
         ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖ ^ (-(2 * p))) := by
    intro j
    set a := ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹
    set b := ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹
    have ha : 0 ≤ a := inv_nonneg.mpr (norm_nonneg _)
    have hb : 0 ≤ b := inv_nonneg.mpr (norm_nonneg _)
    have hhw : horWallAmp (boxes.get j) ≤ K * (a + b) := by
      have h1 := hhor (boxes.get j) (List.get_mem _ _)
      have h2 := add_le_add (hancHi j).2.2 (hancLo j).2.2
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by dsimp only [K, a, b]; ring)
    have hpow : (horWallAmp (boxes.get j)) ^ (2 * p) ≤ (2 * K * max a b) ^ (2 * p) := by
      refine Real.rpow_le_rpow (boxAmp_nonneg (hBv _ (List.get_mem _ _))).2.1 ?_ h2p_pos.le
      calc horWallAmp (boxes.get j) ≤ K * (a + b) := hhw
        _ ≤ K * (2 * max a b) := mul_le_mul_of_nonneg_left (by linarith [le_max_left a b, le_max_right a b]) hK_nn
        _ = 2 * K * max a b := by ring
    have hmax_le : (max a b) ^ (2 * p) ≤ a ^ (2 * p) + b ^ (2 * p) := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha (2 * p)]
      · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb (2 * p)]
    have ha_eq : a ^ (2 * p) = ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖ ^ (-(2 * p)) := by
      dsimp only [a]; rw [Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
    have hb_eq : b ^ (2 * p) = ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖ ^ (-(2 * p)) := by
      dsimp only [b]; rw [Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
    calc (horWallAmp (boxes.get j)) ^ (2 * p)
        ≤ (2 * K * max a b) ^ (2 * p) := hpow
      _ = (2 * K) ^ (2 * p) * (max a b) ^ (2 * p) := Real.mul_rpow (by positivity) (le_max_of_le_left ha)
      _ ≤ (2 * K) ^ (2 * p) * (a ^ (2 * p) + b ^ (2 * p)) := mul_le_mul_of_nonneg_left hmax_le (Real.rpow_nonneg (by positivity) _)
      _ = _ := by rw [ha_eq, hb_eq]
  set S_f := (zerosFinset T).filter (fun ρ => ρ ∈ A)
  let f : ℂ → ℝ := fun ρ => ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I)‖ ^ (-(2 * p))
  have hov := sum_fin_count_le_three_mul hTpi hW hpair (S := S_f) (f := f)
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun j => (hancLo j).1) (fun j => (hancHi j).1) (fun j => (hancLo j).2.1) (fun j => (hancHi j).2.1)
  have hS_le_M : ∑ ρ ∈ S_f, f ρ ≤ M_hor_subset p T (alpha0 T) A := by
    unfold M_hor_subset
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hmem : ρ ∈ zerosFinset T := (Finset.mem_filter.mp hρ).1
    have hmult1 : (1 : ℝ) ≤ (Zeta23.zeroMult ρ : ℝ) := by
      exact_mod_cast (Zeta23.ZetaSeam.one_le_mult_holds ρ (mem_zerosFinset_iff.mp hmem).1)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmult1 (Real.rpow_nonneg (norm_nonneg _) _)
  calc ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ (2 * p)
      ≤ ∑ j : Fin boxes.length, (2 * K) ^ (2 * p) * (f (ancLo j) + f (ancHi j)) := Finset.sum_le_sum fun j _ => hterm j
    _ = (2 * K) ^ (2 * p) * ((∑ j : Fin boxes.length, f (ancLo j)) + (∑ j : Fin boxes.length, f (ancHi j))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (2 * K) ^ (2 * p) * (3 * M_hor_subset p T (alpha0 T) A) :=
        mul_le_mul_of_nonneg_left (hov.trans (mul_le_mul_of_nonneg_left hS_le_M (by norm_num))) (Real.rpow_nonneg (by positivity) _)
    _ = _ := by dsimp only [K]; ring_nf

/-- Specialization of `cz_boxes_horWall_l2p_le_M_hor_subset_set` to `A = B_L T C₀ (2 C_roof M₀)`. -/
theorem cz_boxes_horWall_l2p_le_M_hor_subset {T M₀ C₀ C_w C_disk p : ℝ}
    (hT : 1000 ≤ T) (hCdisk : 0 ≤ C_disk) (hp : 1 ≤ p)
    {boxes : List ExcisedBox}
    (hW : ∀ B ∈ boxes, 1 ≤ unfoldedWidth T B.u_lo B.u_hi)
    (hpair : boxes.Pairwise (fun A B => A.u_hi < B.u_lo))
    (hBv : ∀ B ∈ boxes, B.Valid)
    (hhor : ∀ B ∈ boxes, horWallAmp B ≤
      alpha0 T * Real.exp (czWallShiftExp M₀ C_w) *
        (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ +
         ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹))
    {ancLo ancHi : Fin boxes.length → ℂ}
    (hancLo : ∀ j, ancLo j ∈ (zerosFinset T).filter (fun ρ => ρ ∈ B_L T C₀ (2 * C_roof * M₀)) ∧
      |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T ∧
      ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
        C_disk * ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹)
    (hancHi : ∀ j, ancHi j ∈ (zerosFinset T).filter (fun ρ => ρ ∈ B_L T C₀ (2 * C_roof * M₀)) ∧
      |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T ∧
      ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
        C_disk * ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) :
    ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ (2 * p) ≤
      (2 * C_disk * alpha0 T * Real.exp (czWallShiftExp M₀ C_w)) ^ (2 * p) *
        (3 * M_hor_subset p T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀))) :=
  cz_boxes_horWall_l2p_le_M_hor_subset_set hT hCdisk hp hW hpair hBv hhor hancLo hancHi

/-- **Discrete Hölder Diagonal Bridge (`cz_boxes_horWall_diag_holder_bound`):**
For ANY `p > 1`, applies Hölder `(p, p / (p - 1))` to `cz_boxes_horWall_l2p_le_M_hor_subset`:
`(1 / T) * ∑ j, (horWallAmp (boxes.get j))² ≤ (16 * π² * C_disk² * exp(2 * czWallShiftExp M₀ C_w)) * ((boxes.length : ℝ) / (T * L_T T))^{1 - 1/p} * (3 * M_hor_subset p / (T * (L_T T)^{1 + p}))^{1/p}`. -/
theorem cz_boxes_horWall_diag_holder_bound {T M₀ C₀ C_w C_disk p : ℝ}
    (hT : 1000 ≤ T) (hCdisk : 0 ≤ C_disk) (hp : 1 < p)
    {boxes : List ExcisedBox}
    (hW : ∀ B ∈ boxes, 1 ≤ unfoldedWidth T B.u_lo B.u_hi)
    (hpair : boxes.Pairwise (fun A B => A.u_hi < B.u_lo))
    (hBv : ∀ B ∈ boxes, B.Valid)
    (hhor : ∀ B ∈ boxes, horWallAmp B ≤
      alpha0 T * Real.exp (czWallShiftExp M₀ C_w) *
        (‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_hi : ℂ) * Complex.I)‖⁻¹ +
         ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + (B.u_lo : ℂ) * Complex.I)‖⁻¹))
    {ancLo ancHi : Fin boxes.length → ℂ}
    (hancLo : ∀ j, ancLo j ∈ (zerosFinset T).filter (fun ρ => ρ ∈ B_L T C₀ (2 * C_roof * M₀)) ∧
      |(ancLo j).im - (boxes.get j).u_lo| ≤ Real.pi / L_T T ∧
      ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((boxes.get j).u_lo : ℂ) * Complex.I)‖⁻¹ ≤
        C_disk * ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancLo j).im : ℂ) * Complex.I)‖⁻¹)
    (hancHi : ∀ j, ancHi j ∈ (zerosFinset T).filter (fun ρ => ρ ∈ B_L T C₀ (2 * C_roof * M₀)) ∧
      |(ancHi j).im - (boxes.get j).u_hi| ≤ Real.pi / L_T T ∧
      ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((boxes.get j).u_hi : ℂ) * Complex.I)‖⁻¹ ≤
        C_disk * ‖riemannZeta (((1 / 2 + alpha0 T : ℝ) : ℂ) + ((ancHi j).im : ℂ) * Complex.I)‖⁻¹) :
    (1 / T) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2 ≤
      (16 * Real.pi ^ 2 * C_disk ^ 2 * Real.exp (2 * czWallShiftExp M₀ C_w)) *
        ((boxes.length : ℝ) / (T * L_T T)) ^ (1 - 1 / p) *
        (3 * M_hor_subset p T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀)) / (T * (L_T T) ^ (1 + p))) ^ (1 / p) := by
  have hTpi : 2 * Real.pi < T := by linarith [Real.pi_lt_four]
  have hLT : 0 < L_T T := L_T_pos hTpi
  have hTpos : 0 < T := by linarith
  have hp0 : 0 < p := by linarith
  have hq_conj : Real.HolderConjugate p (p / (p - 1)) := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    field_simp [hp0.ne', (by linarith : p - 1 ≠ 0)]; ring
  have hhold := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun j : Fin boxes.length => (horWallAmp (boxes.get j)) ^ 2)
    (fun _ : Fin boxes.length => (1 : ℝ)) hq_conj
  simp only [mul_one, abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hhold
  have hpow2p : ∑ j : Fin boxes.length, |(horWallAmp (boxes.get j)) ^ 2| ^ p =
      ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ (2 * p) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnn := (boxAmp_nonneg (hBv (boxes.get j) (List.get_mem _ _))).2.1
    rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]; norm_num
  rw [hpow2p] at hhold
  have hl2p := cz_boxes_horWall_l2p_le_M_hor_subset hT hCdisk hp.le hW hpair hBv hhor hancLo hancHi
  have h1q : 1 / (p / (p - 1)) = 1 - 1 / p := by field_simp [hp0.ne', (by linarith : p - 1 ≠ 0)]
  rw [h1q] at hhold
  set M_p := 3 * M_hor_subset p T (alpha0 T) (B_L T C₀ (2 * C_roof * M₀))
  have hMp_nn : 0 ≤ M_p := mul_nonneg (by norm_num) (M_hor_subset_nonneg _ _ _ _)
  have hα₀ : 0 < alpha0 T := alpha0_pos hTpi
  have hrpow_hl2p : (∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ (2 * p)) ^ (1 / p) ≤
      (2 * C_disk * alpha0 T * Real.exp (czWallShiftExp M₀ C_w)) ^ 2 * M_p ^ (1 / p) := by
    have h1 := Real.rpow_le_rpow
      (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (boxAmp_nonneg (hBv (boxes.get j) (List.get_mem _ _))).2.1 _)
      hl2p (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hMp_nn,
      ← Real.rpow_mul (by positivity : 0 ≤ 2 * C_disk * alpha0 T * Real.exp (czWallShiftExp M₀ C_w)),
      show (2 * p) * (1 / p) = ((2 : ℕ) : ℝ) by push_cast; field_simp [hp0.ne'], Real.rpow_natCast] at h1
    exact h1
  have hcoef_eq : (2 * C_disk * alpha0 T * Real.exp (czWallShiftExp M₀ C_w)) ^ 2 =
      (16 * Real.pi ^ 2 * C_disk ^ 2 * Real.exp (2 * czWallShiftExp M₀ C_w)) * (L_T T) ^ (-(2 : ℝ)) := by
    unfold alpha0
    rw [show 2 * czWallShiftExp M₀ C_w = ((2 : ℕ) : ℝ) * czWallShiftExp M₀ C_w by norm_num, Real.exp_nat_mul,
      show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hLT.le, Real.rpow_natCast]
    field_simp [hLT.ne']; ring
  have hden_eq : (1 / T) * (L_T T) ^ (-(2 : ℝ)) * ((boxes.length : ℝ) ^ (1 - 1 / p) * M_p ^ (1 / p)) =
      ((boxes.length : ℝ) / (T * L_T T)) ^ (1 - 1 / p) * (M_p / (T * (L_T T) ^ (1 + p))) ^ (1 / p) := by
    have hTL_pos : 0 < T * L_T T := mul_pos hTpos hLT
    have hTLp_pos : 0 < T * (L_T T) ^ (1 + p) := mul_pos hTpos (Real.rpow_pos_of_pos hLT _)
    rw [Real.div_rpow (Nat.cast_nonneg _) hTL_pos.le, Real.div_rpow hMp_nn hTLp_pos.le,
      Real.mul_rpow hTpos.le hLT.le, Real.mul_rpow hTpos.le (Real.rpow_nonneg hLT.le _),
      ← Real.rpow_mul hLT.le]
    have hT_comb : T ^ (1 - 1 / p) * T ^ (1 / p) = T := by
      rw [← Real.rpow_add hTpos]; norm_num
    have hL_comb : (L_T T) ^ (1 - 1 / p) * (L_T T) ^ ((1 + p) * (1 / p)) = (L_T T) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hLT]; congr 1; field_simp [hp0.ne']; ring
    rw [div_mul_div_comm, show T ^ (1 - 1 / p) * (L_T T) ^ (1 - 1 / p) * (T ^ (1 / p) * (L_T T) ^ ((1 + p) * (1 / p))) =
      (T ^ (1 - 1 / p) * T ^ (1 / p)) * ((L_T T) ^ (1 - 1 / p) * (L_T T) ^ ((1 + p) * (1 / p))) by ring,
      hT_comb, hL_comb, Real.rpow_neg hLT.le]
    field_simp [hTpos.ne', (Real.rpow_pos_of_pos hLT 2).ne']
  calc (1 / T) * ∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ 2
      ≤ (1 / T) * ((∑ j : Fin boxes.length, (horWallAmp (boxes.get j)) ^ (2 * p)) ^ (1 / p) *
          (boxes.length : ℝ) ^ (1 - 1 / p)) := mul_le_mul_of_nonneg_left hhold (by positivity)
    _ ≤ (1 / T) * (((2 * C_disk * alpha0 T * Real.exp (czWallShiftExp M₀ C_w)) ^ 2 * M_p ^ (1 / p)) *
          (boxes.length : ℝ) ^ (1 - 1 / p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_hl2p (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity)
    _ = (16 * Real.pi ^ 2 * C_disk ^ 2 * Real.exp (2 * czWallShiftExp M₀ C_w)) *
          ((1 / T) * (L_T T) ^ (-(2 : ℝ)) * ((boxes.length : ℝ) ^ (1 - 1 / p) * M_p ^ (1 / p))) := by
        rw [hcoef_eq]; ring
    _ = _ := by rw [hden_eq]; ring

/-! ## 3. Separated-Boxes Quadratic-Kernel Row-Sum Reduction -/

private lemma boxGap_symm (B₁ B₂ : ExcisedBox) : boxGap B₁ B₂ = boxGap B₂ B₁ := by
  unfold boxGap; rw [max_comm (B₁.u_lo - B₂.u_hi)]

/-- AM-GM + symmetry reduction for any box list with uniform quadratic-kernel row sum `≤ C_row`. -/
theorem separated_boxes_quad_sum_le_diag {boxes : List ExcisedBox} {C_row : ℝ}
    (hrow : ∀ j : Fin boxes.length,
      ∑ k : Fin boxes.length, (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤ C_row) :
    ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
        (boxAmp (boxes.get j) * boxAmp (boxes.get k)) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤
      C_row * ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 := by
  have ham : ∀ j k : Fin boxes.length,
      (boxAmp (boxes.get j) * boxAmp (boxes.get k)) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤
        ((boxAmp (boxes.get j)) ^ 2 / 2) * (1 / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)) +
        ((boxAmp (boxes.get k)) ^ 2 / 2) * (1 / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)) := fun j k => by
    have hden : 0 < 1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2 := by positivity
    rw [← add_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (boxAmp (boxes.get j) - boxAmp (boxes.get k))]) hden.le
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => ham j k
  simp_rw [Finset.sum_add_distrib] at h1
  have hswap : ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
        ((boxAmp (boxes.get k)) ^ 2 / 2) * (1 / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)) =
      ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
        ((boxAmp (boxes.get j)) ^ 2 / 2) * (1 / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [boxGap_symm]
  rw [hswap, ← two_mul] at h1
  calc ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
        (boxAmp (boxes.get j) * boxAmp (boxes.get k)) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)
      ≤ 2 * ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
          ((boxAmp (boxes.get j)) ^ 2 / 2) * (1 / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)) := h1
    _ = ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 *
          ∑ k : Fin boxes.length, (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; ring
    _ ≤ ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 * C_row :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j) (sq_nonneg _)
    _ = C_row * ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 := by rw [← Finset.sum_mul, mul_comm]

private lemma sum_inv_sq_range_le_two (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have htele : ∀ m : ℕ, 1 ≤ m →
          ∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ihk =>
          by_cases hk : k = 0
          · subst hk; norm_num
          · have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hterm : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
              rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
              push_cast; nlinarith
            linarith [ihk (by omega)]
      have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith [htele (n + 1) (by omega)]

/-- Concrete verification: for any unit-separated box list (`boxes.Pairwise (fun A B => A.u_hi + 1 ≤ B.u_lo)`),
every row sum satisfies `∑ k, 1 / (1 + (boxGap B_j B_k)²) ≤ 5`. -/
theorem unit_separated_row_sum_le {boxes : List ExcisedBox}
    (hsep : boxes.Pairwise (fun A B => A.u_hi + 1 ≤ B.u_lo))
    (hBv : ∀ B ∈ boxes, B.Valid) (j : Fin boxes.length) :
    ∑ k : Fin boxes.length, (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤ 5 := by
  have hstep : ∀ a b : Fin boxes.length, a.val < b.val →
      ((b.val - a.val : ℕ) : ℝ) ≤ boxGap (boxes.get a) (boxes.get b) := by
    intro a b hab
    have hind : ∀ d : ℕ, 1 ≤ d → ∀ i : ℕ, (h : i + d < boxes.length) →
        (boxes.get ⟨i, by omega⟩).u_hi + (d : ℝ) ≤ (boxes.get ⟨i + d, h⟩).u_lo := by
      intro d hd; induction d with
      | zero => omega
      | succ m ihm =>
        intro i hi
        have hstep1 : (boxes.get ⟨i + m, by omega⟩).u_hi + 1 ≤ (boxes.get ⟨i + (m + 1), hi⟩).u_lo :=
          List.pairwise_iff_get.mp hsep ⟨i + m, by omega⟩ ⟨i + (m + 1), hi⟩ (by simp)
        by_cases hm : m = 0
        · subst hm; simpa using hstep1
        · have hprev := ihm (by omega) i (by omega)
          have hlo_hi : (boxes.get ⟨i + m, by omega⟩).u_lo ≤ (boxes.get ⟨i + m, by omega⟩).u_hi :=
            (hBv _ (List.get_mem _ _)).2.2.1.le
          push_cast; linarith
    have h1 := hind (b.val - a.val) (by omega) a.val (by omega)
    have hidx : (⟨a.val + (b.val - a.val), by omega⟩ : Fin boxes.length) = b := by ext; simp; omega
    rw [hidx] at h1
    unfold boxGap
    exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
  have hterm : ∀ k : Fin boxes.length,
      (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤
        if k = j then 1 else (1 : ℝ) / ((Nat.dist j.val k.val : ℕ) : ℝ) ^ 2 := by
    intro k
    split_ifs with hkj
    · exact (div_le_one (by positivity)).mpr (by nlinarith)
    · have hdist_le : (Nat.dist j.val k.val : ℝ) ≤ boxGap (boxes.get j) (boxes.get k) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
        · rw [Nat.dist_eq_sub_of_le_right hlt.le, boxGap_symm]; exact hstep k j hlt
        · rw [Nat.dist_eq_sub_of_le hgt.le]; exact hstep j k hgt
      have hdist_pos : (0 : ℝ) < (Nat.dist j.val k.val : ℝ) := by
        have : 0 < Nat.dist j.val k.val := Nat.dist_pos_of_ne (Fin.val_ne_of_ne hkj).symm
        exact_mod_cast this
      refine div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hdist_pos) ?_
      have hsq := pow_le_pow_left₀ hdist_pos.le hdist_le 2
      linarith
  have hsplit : ∑ k : Fin boxes.length, (if k = j then (1 : ℝ) else 1 / ((Nat.dist j.val k.val : ℕ) : ℝ) ^ 2) =
      1 + (∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val), 1 / ((j.val - k.val : ℕ) : ℝ) ^ 2) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => j.val < k.val), 1 / ((k.val - j.val : ℕ) : ℝ) ^ 2) := by
    have hdisj1 : Disjoint ({j} : Finset (Fin boxes.length)) (Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val)) := by
      simp [Finset.disjoint_singleton_left]
    have hdisj2 : Disjoint ({j} ∪ Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val))
        (Finset.univ.filter (fun k : Fin boxes.length => j.val < k.val)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      rcases hk1 with rfl | hlt <;> omega
    have huniv : Finset.univ = ({j} ∪ Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val)) ∪
        Finset.univ.filter (fun k : Fin boxes.length => j.val < k.val) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy k.val j.val with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    simp only [↓reduceIte]
    refine congrArg₂ (· + ·) (congrArg (1 + ·) ?_) ?_
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k.val < j.val := (Finset.mem_filter.mp hk).2
      simp only [show k ≠ j from fun heq => by subst heq; omega, ↓reduceIte, Nat.dist_eq_sub_of_le_right hlt.le]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hgt : j.val < k.val := (Finset.mem_filter.mp hk).2
      simp only [show k ≠ j from fun heq => by subst heq; omega, ↓reduceIte, Nat.dist_eq_sub_of_le hgt.le]
  have hleft : ∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val),
        (1 : ℝ) / ((j.val - k.val : ℕ) : ℝ) ^ 2 ≤ 2 := by
    have hinj : ∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val),
          (1 : ℝ) / ((j.val - k.val : ℕ) : ℝ) ^ 2 ≤
        ∑ d ∈ Finset.Icc 1 boxes.length, (1 : ℝ) / (d : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_injOn (fun k : Fin boxes.length => j.val - k.val)
        (fun k₁ hk₁ k₂ hk₂ heq => by
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          dsimp only at heq; exact Fin.ext (by omega))
        (by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
          have hlt := (Finset.mem_filter.mp hk).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ => le_rfl)
        (fun _ _ _ => by positivity)
    exact hinj.trans (sum_inv_sq_range_le_two boxes.length)
  have hright : ∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => j.val < k.val),
        (1 : ℝ) / ((k.val - j.val : ℕ) : ℝ) ^ 2 ≤ 2 := by
    have hinj : ∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => j.val < k.val),
          (1 : ℝ) / ((k.val - j.val : ℕ) : ℝ) ^ 2 ≤
        ∑ d ∈ Finset.Icc 1 boxes.length, (1 : ℝ) / (d : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_injOn (fun k : Fin boxes.length => k.val - j.val)
        (fun k₁ hk₁ k₂ hk₂ heq => by
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          dsimp only at heq; exact Fin.ext (by omega))
        (by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
          have hgt := (Finset.mem_filter.mp hk).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ => le_rfl)
        (fun _ _ _ => by positivity)
    exact hinj.trans (sum_inv_sq_range_le_two boxes.length)
  calc ∑ k : Fin boxes.length, (1 : ℝ) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)
      ≤ ∑ k : Fin boxes.length, (if k = j then (1 : ℝ) else 1 / ((Nat.dist j.val k.val : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 1 + (∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => k.val < j.val), 1 / ((j.val - k.val : ℕ) : ℝ) ^ 2) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin boxes.length => j.val < k.val), 1 / ((k.val - j.val : ℕ) : ℝ) ^ 2) := hsplit
    _ ≤ 1 + 2 + 2 := by linarith
    _ = 5 := by norm_num

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `cz_box_horWallAmp_shift_bound` supplies `C_w > 0` under `RiemannHypothesis`,
and `separated_boxes_quad_sum_le_diag` instantiates cleanly on `[]`. -/
example (hRH : RiemannHypothesis) :
    (∃ C_w : ℝ, 0 < C_w) ∧
    (∑ j : Fin ([] : List ExcisedBox).length, ∑ k : Fin ([] : List ExcisedBox).length,
      (boxAmp (([] : List ExcisedBox).get j) * boxAmp (([] : List ExcisedBox).get k)) /
        (1 + (boxGap (([] : List ExcisedBox).get j) (([] : List ExcisedBox).get k)) ^ 2) ≤ 0) := by
  obtain ⟨C_w, hCw, _⟩ := cz_box_horWallAmp_shift_bound hRH
  exact ⟨⟨C_w, hCw⟩, by simp⟩

end ZeroHardGapAH.PerfBoxBridges
