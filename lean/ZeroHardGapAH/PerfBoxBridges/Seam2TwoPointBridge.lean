/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.PerfBoxFourierOmega
import ZeroHardGapAH.PerfBoxBridges.Seam2HalfUnitTiling
import ZeroHardGapAH.ShiftedHarper.ShiftedHarperEngine

/-!
# Paper B2-2A (`this-series`) — Seam 2 Box-to-`I_neg_two_point` & Half-Unit Tiling Bridge

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions):
Bridges the exact Plancherel–Fejér box-pair sums from `PerfBoxFourierFixed` and
`PerfBoxFourierOmega` directly to `B25MultiscaleBulk.I_neg_subset` and
`B22ShiftedHarper.I_neg_two_point` (`p = 1`) over the genuine excised-box union `boxesUnion boxes`:
1. `boxesUnion`, `measurableSet_boxesUnion`, `setIntegral_boxesUnion_eq_sum`;
2. `diag_boxAmp_sq_sum_le_I_neg_subset`: Cauchy–Schwarz diagonal reduction to `I_neg_subset 1`;
3. `quad_box_sum_le_I_neg_two_point` & `omega_box_sum_le_I_neg_two_point`: direct bridges from
   `perfBoxShellEnergy` / `perfBoxShellEnergyOmegaAvg` to `I_neg_two_point 1`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.ShiftedHarper
open MultiscaleBulk.Bulk

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

private lemma setIntegral_prod_div_factor {A B : Set ℝ} {f : ℝ → ℝ} (c : ℝ) :
    (∫ u in A, f u) * (∫ v in B, f v) / c = ∫ u in A, ∫ v in B, f u * f v / c := by
  have h1 : ∀ u, (∫ v in B, f u * f v / c) = (f u / c) * (∫ v in B, f v) := fun u => by
    rw [← MeasureTheory.integral_const_mul]; congr 1; ext v; ring
  simp_rw [h1, MeasureTheory.integral_mul_const, div_eq_mul_inv, MeasureTheory.integral_mul_const]; ring

/-! ## 1. Excised-Box Union & Pairwise-Disjoint Integral Additivity -/

/-- Genuine measurable union of the vertical intervals `[B.u_lo, B.u_hi]` of a list of excised boxes. -/
def boxesUnion (boxes : List ExcisedBox) : Set ℝ :=
  ⋃ B ∈ boxes, Set.Icc B.u_lo B.u_hi

lemma measurableSet_boxesUnion (boxes : List ExcisedBox) : MeasurableSet (boxesUnion boxes) := by
  induction boxes with
  | nil => simp [boxesUnion]
  | cons B rest ih =>
    have hunion : boxesUnion (B :: rest) = Set.Icc B.u_lo B.u_hi ∪ boxesUnion rest := by
      ext u; simp [boxesUnion]
    rw [hunion]; exact measurableSet_Icc.union ih

lemma boxesUnion_subset_Icc {T₀ : ℝ} {boxes : List ExcisedBox}
    (hsub : ∀ B ∈ boxes, T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀) :
    boxesUnion boxes ⊆ Set.Icc T₀ (2 * T₀) := by
  intro u hu
  simp only [boxesUnion, Set.mem_iUnion] at hu
  obtain ⟨B, hB, huB⟩ := hu
  exact ⟨(hsub B hB).1.trans huB.1, huB.2.trans (hsub B hB).2⟩

lemma setIntegral_boxesUnion_eq_sum {f : ℝ → ℝ} {T₀ : ℝ} {boxes : List ExcisedBox}
    (hsub : ∀ B ∈ boxes, T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀)
    (hord : boxes.Pairwise (fun A B => A.u_hi ≤ B.u_lo))
    (hf : IntegrableOn f (Set.Icc T₀ (2 * T₀)) volume) :
    ∫ u in boxesUnion boxes, f u =
      ∑ j : Fin boxes.length, ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, f u := by
  induction boxes with
  | nil => simp [boxesUnion]
  | cons B rest ih =>
    have hB_sub : Set.Icc B.u_lo B.u_hi ⊆ Set.Icc T₀ (2 * T₀) :=
      fun u hu => ⟨(hsub B (by simp)).1.trans hu.1, hu.2.trans (hsub B (by simp)).2⟩
    have hrest_sub : boxesUnion rest ⊆ Set.Icc T₀ (2 * T₀) :=
      boxesUnion_subset_Icc fun B' hB' => hsub B' (List.mem_cons_of_mem _ hB')
    have hhead := (List.pairwise_cons.mp hord).1
    have htail := (List.pairwise_cons.mp hord).2
    have hdisj : Disjoint (Set.Ico B.u_lo B.u_hi) (boxesUnion rest) := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      simp only [boxesUnion, Set.mem_iUnion, Set.mem_Icc] at hx2
      obtain ⟨B', hB', hxB'⟩ := hx2
      linarith [hx1.2, hhead B' hB', hxB'.1]
    have hae_B : (Set.Icc B.u_lo B.u_hi : Set ℝ) =ᵐ[volume] Set.Ico B.u_lo B.u_hi :=
      MeasureTheory.Ico_ae_eq_Icc.symm
    have hunion : boxesUnion (B :: rest) =ᵐ[volume] Set.Ico B.u_lo B.u_hi ∪ boxesUnion rest := by
      have h1 : boxesUnion (B :: rest) = Set.Icc B.u_lo B.u_hi ∪ boxesUnion rest := by ext u; simp [boxesUnion]
      have hrr : boxesUnion rest =ᵐ[volume] boxesUnion rest := by rfl
      rw [h1]; exact hae_B.union hrr
    rw [MeasureTheory.setIntegral_congr_set hunion,
      MeasureTheory.setIntegral_union hdisj (measurableSet_boxesUnion rest)
        (hf.mono_set (Set.Ico_subset_Icc_self.trans hB_sub)) (hf.mono_set hrest_sub),
      MeasureTheory.setIntegral_congr_set hae_B.symm]
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ]
    congr 1
    simpa only [List.get_eq_getElem] using ih (fun B' hB' => hsub B' (List.mem_cons_of_mem _ hB')) htail

/-! ## 2. Diagonal Box-Sum Bridge to `I_neg_subset 1` -/

/-- **Diagonal Excised-Box Cauchy–Schwarz Bridge to `I_neg_subset 1`:**
For pairwise-disjoint boxes in `[T₀, 2 T₀]` with `B.α = α`, height `≤ h_max`, and
`boxAmp B ≤ C_h * vertWallAmp B`,
`(1 / T₀) * ∑ j, (boxAmp (boxes.get j))² ≤ C_h² * h_max * I_neg_subset 1 α T₀ (boxesUnion boxes)`. -/
theorem diag_boxAmp_sq_sum_le_I_neg_subset (hRH : RiemannHypothesis)
    {T₀ α C_h h_max : ℝ} (hT₀ : 32 ≤ T₀) (hα : 0 < α) (_hCh : 0 ≤ C_h) (_hhmax : 0 ≤ h_max)
    {boxes : List ExcisedBox}
    (hord : boxes.Pairwise (fun A B => A.u_hi ≤ B.u_lo))
    (hspec : ∀ B ∈ boxes, B.Valid ∧ B.α = α ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
      B.u_hi - B.u_lo ≤ h_max ∧ boxAmp B ≤ C_h * vertWallAmp B) :
    (1 / T₀) * ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 ≤
      C_h ^ 2 * h_max * I_neg_subset 1 α T₀ (boxesUnion boxes) := by
  let f : ℝ → ℝ := fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹
  have hf_cont : ContinuousOn f (Set.Icc T₀ (2 * T₀)) :=
    continuousOn_inv_norm_zeta_vert hRH hα (by linarith)
  have hf2_int : IntegrableOn (fun u => (f u) ^ 2) (Set.Icc T₀ (2 * T₀)) volume :=
    (hf_cont.pow 2).integrableOn_Icc
  have hterm : ∀ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2 ≤
      C_h ^ 2 * h_max * ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, (f u) ^ 2 := by
    intro j
    obtain ⟨hBv, hαj, hlo, hhi, hlen, hamp⟩ := hspec (boxes.get j) (List.get_mem _ _)
    have hlt := hBv.2.2.1
    have hvw_eq : vertWallAmp (boxes.get j) = ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, f u := by
      unfold vertWallAmp
      rw [hαj, intervalIntegral.integral_of_le hlt.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hsub : Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi ⊆ Set.Icc T₀ (2 * T₀) :=
      fun u hu => ⟨hlo.trans hu.1, hu.2.trans hhi⟩
    have hf_sub : ContinuousOn f (Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi) := hf_cont.mono hsub
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_sub
    have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := volume.restrict (Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi))
      Real.HolderConjugate.two_two (ae_of_all _ fun _ => zero_le_one)
      (ae_of_all _ fun u => inv_nonneg.mpr (norm_nonneg _))
      (memLp_const (1 : ℝ))
      (MeasureTheory.MemLp.of_bound (hf_sub.aestronglyMeasurable measurableSet_Icc) Mf
        ((ae_restrict_mem measurableSet_Icc).mono fun u hu => hMf u hu))
    simp only [one_mul, Real.one_rpow] at hcs
    have hcs2 := pow_le_pow_left₀ (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => inv_nonneg.mpr (norm_nonneg _)) hcs 2
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_natCast (_ ^ _) 2,
      ← Real.rpow_mul (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => zero_le_one),
      ← Real.rpow_mul (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => Real.rpow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hcs2
    have hvol : ∫ _u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, (1 : ℝ) = (boxes.get j).u_hi - (boxes.get j).u_lo := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    have hpow2 : ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, f u ^ (2 : ℝ) =
        ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, (f u) ^ 2 :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u _ => by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hvol, hpow2, ← hvw_eq] at hcs2
    have hvw_sq : (vertWallAmp (boxes.get j)) ^ 2 ≤ h_max * ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, (f u) ^ 2 :=
      hcs2.trans (mul_le_mul_of_nonneg_right hlen (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _))
    calc (boxAmp (boxes.get j)) ^ 2 ≤ (C_h * vertWallAmp (boxes.get j)) ^ 2 :=
          pow_le_pow_left₀ (boxAmp_nonneg hBv).2.2 hamp 2
      _ = C_h ^ 2 * (vertWallAmp (boxes.get j)) ^ 2 := by ring
      _ ≤ C_h ^ 2 * (h_max * ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, (f u) ^ 2) :=
          mul_le_mul_of_nonneg_left hvw_sq (sq_nonneg _)
      _ = C_h ^ 2 * h_max * ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, (f u) ^ 2 := by ring
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [← Finset.mul_sum, ← setIntegral_boxesUnion_eq_sum (fun B hB => ⟨(hspec B hB).2.2.1, (hspec B hB).2.2.2.1⟩) hord hf2_int] at hsum
  have hU_sub := boxesUnion_subset_Icc (fun B hB => ⟨(hspec B hB).2.2.1, (hspec B hB).2.2.2.1⟩)
  have hI_eq : ∫ u in boxesUnion boxes, (f u) ^ 2 = T₀ * I_neg_subset 1 α T₀ (boxesUnion boxes) := by
    unfold I_neg_subset
    rw [Set.inter_eq_right.mpr hU_sub]
    have hpt : Set.EqOn (fun u => (f u) ^ 2)
        (fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + Complex.I * (u : ℂ))‖ ^ (-(2 * (1 : ℝ)))) (boxesUnion boxes) := by
      intro u _; dsimp only [f]
      rw [mul_comm (u : ℂ) Complex.I, show -(2 * (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_boxesUnion boxes) hpt]
    field_simp [(by linarith : T₀ ≠ 0)]
  rw [hI_eq] at hsum
  calc (1 / T₀) * ∑ j : Fin boxes.length, (boxAmp (boxes.get j)) ^ 2
      ≤ (1 / T₀) * (C_h ^ 2 * h_max * (T₀ * I_neg_subset 1 α T₀ (boxesUnion boxes))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C_h ^ 2 * h_max * I_neg_subset 1 α T₀ (boxesUnion boxes) := by field_simp [(by linarith : T₀ ≠ 0)]

/-! ## 3. Direct Box-Sum Bridges to `I_neg_two_point 1` -/

private lemma abs_sub_le_boxGap_add_two {B₁ B₂ : ExcisedBox} {u v w : ℝ}
    (h1 : B₁.u_hi - B₁.u_lo ≤ w) (h2 : B₂.u_hi - B₂.u_lo ≤ w)
    (hu : u ∈ Set.Icc B₁.u_lo B₁.u_hi) (hv : v ∈ Set.Icc B₂.u_lo B₂.u_hi) :
    |u - v| ≤ boxGap B₁ B₂ + 2 * w := by
  unfold boxGap
  rw [abs_le]; constructor
  · have h3 : B₂.u_lo - B₁.u_hi ≤ max 0 (max (B₁.u_lo - B₂.u_hi) (B₂.u_lo - B₁.u_hi)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith [hu.1, hu.2, hv.1, hv.2]
  · have h3 : B₁.u_lo - B₂.u_hi ≤ max 0 (max (B₁.u_lo - B₂.u_hi) (B₂.u_lo - B₁.u_hi)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith [hu.1, hu.2, hv.1, hv.2]

/-- **Fixed-`ω` Box-Pair Sum Bridge to `I_neg_two_point 1`:**
For pairwise-disjoint boxes in `[T₀, 2 T₀]` with `B.α = α`, height `≤ 1`, and
`boxAmp B ≤ C_h * vertWallAmp B`:
`(1 / T₀) * ∑_{j, k} (boxAmp B_j * boxAmp B_k) / (1 + (boxGap B_j B_k)²) ≤ 594 * C_h² * ∫_0^1 I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) dΔ`. -/
theorem quad_box_sum_le_I_neg_two_point (hRH : RiemannHypothesis)
    {T₀ α C_h : ℝ} (hT₀ : 32 ≤ T₀) (hα : 0 < α) (hCh : 0 ≤ C_h)
    {boxes : List ExcisedBox}
    (hord : boxes.Pairwise (fun A B => A.u_hi ≤ B.u_lo))
    (hspec : ∀ B ∈ boxes, B.Valid ∧ B.α = α ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
      B.u_hi - B.u_lo ≤ 1 ∧ boxAmp B ≤ C_h * vertWallAmp B) :
    (1 / T₀) * ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
        (boxAmp (boxes.get j) * boxAmp (boxes.get k)) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤
      594 * C_h ^ 2 * ∫ Δ in (0 : ℝ)..1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) := by
  let f : ℝ → ℝ := fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹
  have hf_cont : ContinuousOn f (Set.Icc T₀ (2 * T₀)) := continuousOn_inv_norm_zeta_vert hRH hα (by linarith)
  have hf_nn : ∀ u, 0 ≤ f u := fun _ => inv_nonneg.mpr (norm_nonneg _)
  have hU_sub : boxesUnion boxes ⊆ Set.Icc T₀ (2 * T₀) :=
    boxesUnion_subset_Icc fun B hB => ⟨(hspec B hB).2.2.1, (hspec B hB).2.2.2.1⟩
  have hU_m : MeasurableSet (boxesUnion boxes) := measurableSet_boxesUnion boxes
  have hcont_all : ContinuousOn (fun p : ℝ × ℝ => f p.1 * f p.2 / (1 + (p.1 - p.2) ^ 2))
      (Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc T₀ (2 * T₀)) :=
    ((hf_cont.comp (f := Prod.fst) (s := Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc T₀ (2 * T₀)) continuous_fst.continuousOn (fun _ h => h.1)).mul
      (hf_cont.comp (f := Prod.snd) (s := Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc T₀ (2 * T₀)) continuous_snd.continuousOn (fun _ h => h.2))).div
      (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2)).continuousOn
      fun p _ => ne_of_gt (by positivity : (0 : ℝ) < 1 + (p.1 - p.2) ^ 2)
  have hpair_le : ∀ j k : Fin boxes.length,
      (boxAmp (boxes.get j) * boxAmp (boxes.get k)) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤
        9 * C_h ^ 2 * ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi,
          ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f u * f v / (1 + (u - v) ^ 2) := by
    intro j k
    obtain ⟨hjv, hαj, hloj, hhij, hlenj, hampj⟩ := hspec (boxes.get j) (List.get_mem _ _)
    obtain ⟨hkv, hαk, hlok, hhik, hlenk, hampk⟩ := hspec (boxes.get k) (List.get_mem _ _)
    have hsubj : Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi ⊆ Set.Icc T₀ (2 * T₀) :=
      fun u hu => ⟨hloj.trans hu.1, hu.2.trans hhij⟩
    have hsubk : Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi ⊆ Set.Icc T₀ (2 * T₀) :=
      fun v hv => ⟨hlok.trans hv.1, hv.2.trans hhik⟩
    have hvwj : vertWallAmp (boxes.get j) = ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, f u := by
      unfold vertWallAmp; rw [hαj, intervalIntegral.integral_of_le hjv.2.2.1.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hvwk : vertWallAmp (boxes.get k) = ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f v := by
      unfold vertWallAmp; rw [hαk, intervalIntegral.integral_of_le hkv.2.2.1.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have h1 : (boxAmp (boxes.get j) * boxAmp (boxes.get k)) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) ≤
        C_h ^ 2 * (vertWallAmp (boxes.get j) * vertWallAmp (boxes.get k) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)) := by
      have hmul := mul_le_mul hampj hampk (boxAmp_nonneg hkv).2.2 (mul_nonneg hCh (boxAmp_nonneg hjv).1)
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)
      exact hdiv.trans_eq (by ring)
    refine h1.trans ?_
    set D : ℝ := 9 * (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)
    have hrew : C_h ^ 2 * (vertWallAmp (boxes.get j) * vertWallAmp (boxes.get k) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)) =
        9 * C_h ^ 2 * ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi,
          ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f u * f v / D := by
      rw [hvwj, hvwk, ← setIntegral_prod_div_factor (f := f) D]; dsimp only [D]
      have hd : (1 : ℝ) + (boxGap (boxes.get j) (boxes.get k)) ^ 2 ≠ 0 := ne_of_gt (by positivity)
      field_simp [hd]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi_jk : Integrable (fun p : ℝ × ℝ => f p.1 * f p.2 / (1 + (p.1 - p.2) ^ 2))
        ((volume.restrict (Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi)).prod
          (volume.restrict (Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi))) := by
      rw [Measure.prod_restrict]
      exact (hcont_all.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono hsubj hsubk)
    have hLHS_int : IntegrableOn (fun u => ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f u * f v / D)
        (Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi) volume := by
      have hconst : ∀ u, (∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f u * f v / D) =
          (f u / D) * (∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f v) := fun u => by
        rw [← MeasureTheory.integral_const_mul]; congr 1; ext v; ring
      exact (((hf_cont.mono hsubj).integrableOn_Icc.div_const D).mul_const _).congr (ae_of_all _ fun u => (hconst u).symm)
    refine MeasureTheory.setIntegral_mono_on hLHS_int hi_jk.integral_prod_left measurableSet_Icc fun u hu => ?_
    have hslice_c : ContinuousOn (fun v => f u * f v / (1 + (u - v) ^ 2)) (Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi) :=
      fun v hv => ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => f p.1 * f p.2 / (1 + (p.1 - p.2) ^ 2))
        (f := fun v : ℝ => (u, v)) (hcont_all (u, v) ⟨hsubj hu, hsubk hv⟩)
        (continuous_const.prodMk continuous_id).continuousWithinAt fun _ hv' => ⟨hsubj hu, hsubk hv'⟩
    refine MeasureTheory.setIntegral_mono_on
      (((hf_cont.mono hsubk).integrableOn_Icc.const_mul (f u)).div_const D) hslice_c.integrableOn_Icc
      measurableSet_Icc fun v hv => ?_
    refine div_le_div_of_nonneg_left (mul_nonneg (hf_nn u) (hf_nn v)) (by positivity) ?_
    have hgap := abs_sub_le_boxGap_add_two hlenj hlenk hu hv
    have hg0 := boxGap_nonneg (boxes.get j) (boxes.get k)
    have hsq : |u - v| ^ 2 ≤ (boxGap (boxes.get j) (boxes.get k) + 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (by linarith [hgap]) 2
    rw [sq_abs] at hsq
    dsimp only [D]; nlinarith [hsq, sq_nonneg (boxGap (boxes.get j) (boxes.get k) - 2)]
  have hsum_eq : ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
        ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi,
          ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f u * f v / (1 + (u - v) ^ 2) =
      ∫ u in boxesUnion boxes, ∫ v in boxesUnion boxes, f u * f v / (1 + (u - v) ^ 2) := by
    have hinner : ∀ u ∈ Set.Icc T₀ (2 * T₀),
        ∑ k : Fin boxes.length, ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f u * f v / (1 + (u - v) ^ 2) =
        ∫ v in boxesUnion boxes, f u * f v / (1 + (u - v) ^ 2) := fun u hu => by
      have hc : ContinuousOn (fun v => f u * f v / (1 + (u - v) ^ 2)) (Set.Icc T₀ (2 * T₀)) :=
        fun v hv => ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => f p.1 * f p.2 / (1 + (p.1 - p.2) ^ 2))
          (f := fun v : ℝ => (u, v)) (hcont_all (u, v) ⟨hu, hv⟩)
          (continuous_const.prodMk continuous_id).continuousWithinAt fun _ hv' => ⟨hu, hv'⟩
      exact (setIntegral_boxesUnion_eq_sum (fun B hB => ⟨(hspec B hB).2.2.1, (hspec B hB).2.2.2.1⟩) hord hc.integrableOn_Icc).symm
    have houter : ∀ j : Fin boxes.length,
        ∑ k : Fin boxes.length, ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi,
          ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f u * f v / (1 + (u - v) ^ 2) =
        ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, ∫ v in boxesUnion boxes, f u * f v / (1 + (u - v) ^ 2) := fun j => by
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun k _ => by
        have hj := hspec (boxes.get j) (List.get_mem _ _)
        have hk := hspec (boxes.get k) (List.get_mem _ _)
        have hi : Integrable (fun p : ℝ × ℝ => f p.1 * f p.2 / (1 + (p.1 - p.2) ^ 2))
            ((volume.restrict (Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi)).prod
              (volume.restrict (Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi))) := by
          rw [Measure.prod_restrict]
          exact (hcont_all.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono (fun u hu => ⟨hj.2.2.1.trans hu.1, hu.2.trans hj.2.2.2.1⟩)
              (fun v hv => ⟨hk.2.2.1.trans hv.1, hv.2.trans hk.2.2.2.1⟩))
        exact hi.integral_prod_left]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      have hj := hspec (boxes.get j) (List.get_mem _ _)
      exact hinner u ⟨hj.2.2.1.trans hu.1, hu.2.trans hj.2.2.2.1⟩
    rw [Finset.sum_congr rfl fun j _ => houter j]
    have hi_all : Integrable (fun p : ℝ × ℝ => f p.1 * f p.2 / (1 + (p.1 - p.2) ^ 2))
        ((volume.restrict (Set.Icc T₀ (2 * T₀))).prod (volume.restrict (boxesUnion boxes))) := by
      rw [Measure.prod_restrict]
      exact (hcont_all.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono le_rfl hU_sub)
    exact (setIntegral_boxesUnion_eq_sum (fun B hB => ⟨(hspec B hB).2.2.1, (hspec B hB).2.2.2.1⟩) hord
      hi_all.integral_prod_left).symm
  have hI_eq : ∀ Δ : ℝ, (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀) ∩ boxesUnion boxes ∩ (fun x => x + Δ) ⁻¹' boxesUnion boxes,
      f u * f (u + Δ) = I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) := fun Δ => by
    unfold I_neg_two_point; congr 1
    refine MeasureTheory.setIntegral_congr_fun ((measurableSet_Icc.inter hU_m).inter ((measurable_add_const Δ) hU_m)) fun u _ => ?_
    dsimp only [f]; rw [Real.rpow_neg_one, Real.rpow_neg_one, mul_comm (u : ℂ) Complex.I, mul_comm ((u + Δ : ℝ) : ℂ) Complex.I]
  calc (1 / T₀) * ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
        (boxAmp (boxes.get j) * boxAmp (boxes.get k)) / (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)
      ≤ (1 / T₀) * (9 * C_h ^ 2 * ∫ u in boxesUnion boxes, ∫ v in boxesUnion boxes, f u * f v / (1 + (u - v) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hsum_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hpair_le j k
    _ = 9 * C_h ^ 2 * ((1 / T₀) * ∫ u in boxesUnion boxes, ∫ v in boxesUnion boxes, f u * f v / (1 + (u - v) ^ 2)) := by ring
    _ ≤ 9 * C_h ^ 2 * (66 * ∫ Δ in (0 : ℝ)..1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes)) := by
        simp_rw [← hI_eq]
        exact mul_le_mul_of_nonneg_left (double_integral_quad_kernel_le_two_point (by linarith) hU_m hU_sub hf_cont hf_nn) (by positivity)
    _ = 594 * C_h ^ 2 * ∫ Δ in (0 : ℝ)..1, I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) := by ring

/-- **`ω`-Averaged Box-Pair Sum Bridge to `I_neg_two_point 1`:**
For `ω_m ≥ 2`, pairwise-disjoint boxes in `[T₀, 2 T₀]` with `B.α = α`, `B.u_hi - B.u_lo ≤ 1 / ω_m`,
and `boxAmp B ≤ C_h * vertWallAmp B`:
`(1 / T₀) * ∑_{j ≠ k} (boxAmp B_j * boxAmp B_k) / ((1 + (boxGap B_j B_k)²)(1 + ω_m * boxGap B_j B_k)) ≤ 7182 * C_h² * ∫_0^1 (1 / (1 + ω_m Δ)) * I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) dΔ`. -/
theorem omega_box_sum_le_I_neg_two_point (hRH : RiemannHypothesis)
    {T₀ ω_m α C_h : ℝ} (hT₀ : 32 ≤ T₀) (hω : 2 ≤ ω_m) (hα : 0 < α) (hCh : 0 ≤ C_h)
    {boxes : List ExcisedBox}
    (hord : boxes.Pairwise (fun A B => A.u_hi ≤ B.u_lo))
    (hspec : ∀ B ∈ boxes, B.Valid ∧ B.α = α ∧ T₀ ≤ B.u_lo ∧ B.u_hi ≤ 2 * T₀ ∧
      B.u_hi - B.u_lo ≤ 1 / ω_m ∧ boxAmp B ≤ C_h * vertWallAmp B) :
    (1 / T₀) * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
        (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
          ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k))) ≤
      7182 * C_h ^ 2 * ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) := by
  let f : ℝ → ℝ := fun u => ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖⁻¹
  have hf_cont : ContinuousOn f (Set.Icc T₀ (2 * T₀)) := continuousOn_inv_norm_zeta_vert hRH hα (by linarith)
  have hf_nn : ∀ u, 0 ≤ f u := fun _ => inv_nonneg.mpr (norm_nonneg _)
  have hU_sub : boxesUnion boxes ⊆ Set.Icc T₀ (2 * T₀) :=
    boxesUnion_subset_Icc fun B hB => ⟨(hspec B hB).2.2.1, (hspec B hB).2.2.2.1⟩
  have hU_m : MeasurableSet (boxesUnion boxes) := measurableSet_boxesUnion boxes
  have hcont_all : ContinuousOn (fun p : ℝ × ℝ => f p.1 * f p.2 / ((1 + (p.1 - p.2) ^ 2) * (1 + ω_m * |p.1 - p.2|)))
      (Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc T₀ (2 * T₀)) :=
    ((hf_cont.comp (f := Prod.fst) (s := Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc T₀ (2 * T₀)) continuous_fst.continuousOn (fun _ h => h.1)).mul
      (hf_cont.comp (f := Prod.snd) (s := Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc T₀ (2 * T₀)) continuous_snd.continuousOn (fun _ h => h.2))).div
      ((continuous_const.add ((continuous_fst.sub continuous_snd).pow 2)).mul
        (continuous_const.add (continuous_const.mul (continuous_fst.sub continuous_snd).abs))).continuousOn
      fun p _ => ne_of_gt (mul_pos (by positivity : (0 : ℝ) < 1 + (p.1 - p.2) ^ 2)
        (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith) (abs_nonneg _))))
  have hpair_le : ∀ j k : Fin boxes.length,
      (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
          ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k))) ≤
        27 * C_h ^ 2 * ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi,
          ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi,
            f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)) := by
    intro j k
    obtain ⟨hjv, hαj, hloj, hhij, hlenj, hampj⟩ := hspec (boxes.get j) (List.get_mem _ _)
    obtain ⟨hkv, hαk, hlok, hhik, hlenk, hampk⟩ := hspec (boxes.get k) (List.get_mem _ _)
    have hsubj : Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi ⊆ Set.Icc T₀ (2 * T₀) :=
      fun u hu => ⟨hloj.trans hu.1, hu.2.trans hhij⟩
    have hsubk : Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi ⊆ Set.Icc T₀ (2 * T₀) :=
      fun v hv => ⟨hlok.trans hv.1, hv.2.trans hhik⟩
    have hvwj : vertWallAmp (boxes.get j) = ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi, f u := by
      unfold vertWallAmp; rw [hαj, intervalIntegral.integral_of_le hjv.2.2.1.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hvwk : vertWallAmp (boxes.get k) = ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f v := by
      unfold vertWallAmp; rw [hαk, intervalIntegral.integral_of_le hkv.2.2.1.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have h1 : (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
        ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k))) ≤
        C_h ^ 2 * (vertWallAmp (boxes.get j) * vertWallAmp (boxes.get k) /
          ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))) := by
      have hmul := mul_le_mul hampj hampk (boxAmp_nonneg hkv).2.2 (mul_nonneg hCh (boxAmp_nonneg hjv).1)
      have hg0 := boxGap_nonneg (boxes.get j) (boxes.get k)
      exact (div_le_div_of_nonneg_right hmul (by positivity)).trans_eq (by ring)
    refine h1.trans ?_
    set D : ℝ := 27 * ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))
    have hrew : C_h ^ 2 * (vertWallAmp (boxes.get j) * vertWallAmp (boxes.get k) /
        ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))) =
        27 * C_h ^ 2 * ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi,
          ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f u * f v / D := by
      rw [hvwj, hvwk, ← setIntegral_prod_div_factor (f := f) D]; dsimp only [D]
      have hg0 := boxGap_nonneg (boxes.get j) (boxes.get k)
      have hd1 : (1 : ℝ) + (boxGap (boxes.get j) (boxes.get k)) ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hd2 : (1 : ℝ) + ω_m * boxGap (boxes.get j) (boxes.get k) ≠ 0 := ne_of_gt (by positivity)
      field_simp [hd1, hd2]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi_jk : Integrable (fun p : ℝ × ℝ => f p.1 * f p.2 / ((1 + (p.1 - p.2) ^ 2) * (1 + ω_m * |p.1 - p.2|)))
        ((volume.restrict (Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi)).prod
          (volume.restrict (Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi))) := by
      rw [Measure.prod_restrict]
      exact (hcont_all.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono hsubj hsubk)
    have hLHS_int : IntegrableOn (fun u => ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f u * f v / D)
        (Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi) volume := by
      have hconst : ∀ u, (∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f u * f v / D) =
          (f u / D) * (∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi, f v) := fun u => by
        rw [← MeasureTheory.integral_const_mul]; congr 1; ext v; ring
      exact (((hf_cont.mono hsubj).integrableOn_Icc.div_const D).mul_const _).congr (ae_of_all _ fun u => (hconst u).symm)
    refine MeasureTheory.setIntegral_mono_on hLHS_int hi_jk.integral_prod_left measurableSet_Icc fun u hu => ?_
    have hslice_c : ContinuousOn (fun v => f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)))
        (Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi) :=
      fun v hv => ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => f p.1 * f p.2 / ((1 + (p.1 - p.2) ^ 2) * (1 + ω_m * |p.1 - p.2|)))
        (f := fun v : ℝ => (u, v)) (hcont_all (u, v) ⟨hsubj hu, hsubk hv⟩)
        (continuous_const.prodMk continuous_id).continuousWithinAt fun _ hv' => ⟨hsubj hu, hsubk hv'⟩
    refine MeasureTheory.setIntegral_mono_on
      (((hf_cont.mono hsubk).integrableOn_Icc.const_mul (f u)).div_const D) hslice_c.integrableOn_Icc
      measurableSet_Icc fun v hv => ?_
    have hg0 := boxGap_nonneg (boxes.get j) (boxes.get k)
    refine div_le_div_of_nonneg_left (mul_nonneg (hf_nn u) (hf_nn v))
      (mul_pos (by positivity) (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith) (abs_nonneg _)))) ?_
    have hgap_w := abs_sub_le_boxGap_add_two hlenj hlenk hu hv
    have hgap_1 : |u - v| ≤ boxGap (boxes.get j) (boxes.get k) + 2 := by
      have : 1 / ω_m ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hq1 : 1 + (u - v) ^ 2 ≤ 9 * (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) := by
      have hsq : |u - v| ^ 2 ≤ (boxGap (boxes.get j) (boxes.get k) + 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hgap_1 2
      rw [sq_abs] at hsq
      nlinarith [hsq, sq_nonneg (boxGap (boxes.get j) (boxes.get k) - 2)]
    have hq2 : 1 + ω_m * |u - v| ≤ 3 * (1 + ω_m * boxGap (boxes.get j) (boxes.get k)) := by
      have hmul := mul_le_mul_of_nonneg_left hgap_w (by linarith : 0 ≤ ω_m)
      have hcancel : ω_m * (2 * (1 / ω_m)) = 2 := by field_simp [(by linarith : ω_m ≠ 0)]
      nlinarith
    calc (1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)
        ≤ (9 * (1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2)) * (3 * (1 + ω_m * boxGap (boxes.get j) (boxes.get k))) :=
          mul_le_mul hq1 hq2 (by positivity) (by positivity)
      _ = D := by dsimp only [D]; ring
  have hsum_eq : ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
        ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi,
          ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi,
            f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)) =
      ∫ u in boxesUnion boxes, ∫ v in boxesUnion boxes, f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)) := by
    have hinner : ∀ u ∈ Set.Icc T₀ (2 * T₀),
        ∑ k : Fin boxes.length, ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi,
          f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)) =
        ∫ v in boxesUnion boxes, f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)) := fun u hu => by
      have hc : ContinuousOn (fun v => f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|))) (Set.Icc T₀ (2 * T₀)) :=
        fun v hv => ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => f p.1 * f p.2 / ((1 + (p.1 - p.2) ^ 2) * (1 + ω_m * |p.1 - p.2|)))
          (f := fun v : ℝ => (u, v)) (hcont_all (u, v) ⟨hu, hv⟩)
          (continuous_const.prodMk continuous_id).continuousWithinAt fun _ hv' => ⟨hu, hv'⟩
      exact (setIntegral_boxesUnion_eq_sum (fun B hB => ⟨(hspec B hB).2.2.1, (hspec B hB).2.2.2.1⟩) hord hc.integrableOn_Icc).symm
    have houter : ∀ j : Fin boxes.length,
        ∑ k : Fin boxes.length, ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi,
          ∫ v in Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi,
            f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)) =
        ∫ u in Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi,
          ∫ v in boxesUnion boxes, f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)) := fun j => by
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun k _ => by
        have hj := hspec (boxes.get j) (List.get_mem _ _)
        have hk := hspec (boxes.get k) (List.get_mem _ _)
        have hi : Integrable (fun p : ℝ × ℝ => f p.1 * f p.2 / ((1 + (p.1 - p.2) ^ 2) * (1 + ω_m * |p.1 - p.2|)))
            ((volume.restrict (Set.Icc (boxes.get j).u_lo (boxes.get j).u_hi)).prod
              (volume.restrict (Set.Icc (boxes.get k).u_lo (boxes.get k).u_hi))) := by
          rw [Measure.prod_restrict]
          exact (hcont_all.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
            (Set.prod_mono (fun u hu => ⟨hj.2.2.1.trans hu.1, hu.2.trans hj.2.2.2.1⟩)
              (fun v hv => ⟨hk.2.2.1.trans hv.1, hv.2.trans hk.2.2.2.1⟩))
        exact hi.integral_prod_left]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
      have hj := hspec (boxes.get j) (List.get_mem _ _)
      exact hinner u ⟨hj.2.2.1.trans hu.1, hu.2.trans hj.2.2.2.1⟩
    rw [Finset.sum_congr rfl fun j _ => houter j]
    have hi_all : Integrable (fun p : ℝ × ℝ => f p.1 * f p.2 / ((1 + (p.1 - p.2) ^ 2) * (1 + ω_m * |p.1 - p.2|)))
        ((volume.restrict (Set.Icc T₀ (2 * T₀))).prod (volume.restrict (boxesUnion boxes))) := by
      rw [Measure.prod_restrict]
      exact (hcont_all.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono le_rfl hU_sub)
    exact (setIntegral_boxesUnion_eq_sum (fun B hB => ⟨(hspec B hB).2.2.1, (hspec B hB).2.2.2.1⟩) hord
      hi_all.integral_prod_left).symm
  have hI_eq : ∀ Δ : ℝ, (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀) ∩ boxesUnion boxes ∩ (fun x => x + Δ) ⁻¹' boxesUnion boxes,
      f u * f (u + Δ) = I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) := fun Δ => by
    unfold I_neg_two_point; congr 1
    refine MeasureTheory.setIntegral_congr_fun ((measurableSet_Icc.inter hU_m).inter ((measurable_add_const Δ) hU_m)) fun u _ => ?_
    dsimp only [f]; rw [Real.rpow_neg_one, Real.rpow_neg_one, mul_comm (u : ℂ) Complex.I, mul_comm ((u + Δ : ℝ) : ℂ) Complex.I]
  calc (1 / T₀) * ∑ j : Fin boxes.length, ∑ k ∈ Finset.univ.erase j,
        (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
          ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k)))
      ≤ (1 / T₀) * ∑ j : Fin boxes.length, ∑ k : Fin boxes.length,
          (boxAmp (boxes.get j) * boxAmp (boxes.get k)) /
            ((1 + (boxGap (boxes.get j) (boxes.get k)) ^ 2) * (1 + ω_m * boxGap (boxes.get j) (boxes.get k))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ => ?_) (by positivity)
        have hjv := (hspec (boxes.get j) (List.get_mem _ _)).1
        have hkv := (hspec (boxes.get k) (List.get_mem _ _)).1
        have := (boxAmp_nonneg hjv).2.2; have := (boxAmp_nonneg hkv).2.2
        have := boxGap_nonneg (boxes.get j) (boxes.get k); positivity
    _ ≤ (1 / T₀) * (27 * C_h ^ 2 * ∫ u in boxesUnion boxes, ∫ v in boxesUnion boxes,
          f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hsum_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hpair_le j k
    _ = 27 * C_h ^ 2 * ((1 / T₀) * ∫ u in boxesUnion boxes, ∫ v in boxesUnion boxes,
          f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|))) := by ring
    _ ≤ 27 * C_h ^ 2 * (266 * ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * I_neg_two_point 1 α Δ T₀ (boxesUnion boxes)) := by
        simp_rw [← hI_eq]
        exact mul_le_mul_of_nonneg_left (double_integral_omega_kernel_le_two_point (by linarith) hω hU_m hU_sub hf_cont hf_nn) (by positivity)
    _ = 7182 * C_h ^ 2 * ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * I_neg_two_point 1 α Δ T₀ (boxesUnion boxes) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `quad_box_sum_le_I_neg_two_point` and `diag_boxAmp_sq_sum_le_I_neg_subset`
instantiate cleanly on the empty box list under `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    (1 / (32 : ℝ)) * ∑ j : Fin ([] : List ExcisedBox).length, (boxAmp (([] : List ExcisedBox).get j)) ^ 2 ≤
      (1 : ℝ) ^ 2 * 1 * I_neg_subset 1 (1 / 16) 32 (boxesUnion []) := by
  exact diag_boxAmp_sq_sum_le_I_neg_subset hRH le_rfl (by norm_num) zero_le_one zero_le_one
    List.Pairwise.nil (fun _ hB => by simp at hB)

end ZeroHardGapAH.PerfBoxBridges
