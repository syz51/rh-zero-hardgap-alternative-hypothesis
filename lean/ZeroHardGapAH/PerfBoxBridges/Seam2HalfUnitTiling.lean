/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.PerfBoxBridges.PerfBoxFourierOmega

/-!
# Paper B2-2A (`this-series`) — Half-Unit Tiling & Two-Point Kernel Reduction

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom
axioms, zero external-input `structure`s, zero proxy abstractions):
Eliminates ALL `|u - v| > 1` tails in double integrals over measurable subsets `U ⊆ [T₀, 2 T₀]`
via half-unit tiling `[T₀ + n/2, T₀ + (n+1)/2)`, telescoping `∑_{d ≥ 2} 1/d² ≤ 1`, and Fubini +
translation invariance:
1. `near_double_integral_eq_two_point`: exact reduction of `|u - v| ≤ 1` to `2 * ∫_0^1 K(Δ) * J(Δ) dΔ`;
2. `double_integral_quad_kernel_le_two_point`: `1 / (1 + (u - v)²) ↦ 66 * ∫_0^1 J(Δ) dΔ`;
3. `double_integral_omega_kernel_le_two_point`: `1 / ((1 + (u - v)²)(1 + ω_m |u - v|)) ↦ 266 * ∫_0^1 (1 / (1 + ω_m Δ)) * J(Δ) dΔ`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology
open Complex Real Finset MeasureTheory Set Filter

namespace ZeroHardGapAH.PerfBoxBridges

noncomputable section

private lemma continuousOn_fst_comp {f : ℝ → ℝ} {s t : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun p : ℝ × ℝ => f p.1) (s ×ˢ t) :=
  fun p hp => ContinuousWithinAt.comp (g := f) (f := Prod.fst) (hf p.1 hp.1) continuous_fst.continuousWithinAt fun _ h => h.1

private lemma continuousOn_snd_comp {f : ℝ → ℝ} {s t : Set ℝ} (hf : ContinuousOn f t) :
    ContinuousOn (fun p : ℝ × ℝ => f p.2) (s ×ˢ t) :=
  fun p hp => ContinuousWithinAt.comp (g := f) (f := Prod.snd) (hf p.2 hp.2) continuous_snd.continuousWithinAt fun _ h => h.2

private lemma measurable_indicator_of_continuousOn {s : Set ℝ} (hs : MeasurableSet s)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) : Measurable (s.indicator f) :=
  measurable_of_isOpen fun U hU => by
    obtain ⟨V, hV, hpre⟩ := continuousOn_iff'.mp hf U hU
    have heq : s.indicator f ⁻¹' U = (s ∩ V) ∪ (sᶜ ∩ {x : ℝ | (0 : ℝ) ∈ U}) := by
      ext x; by_cases hx : x ∈ s
      · have hmem := Set.ext_iff.mp hpre x
        simp only [Set.mem_inter_iff, Set.mem_preimage, hx, and_true] at hmem
        simp [hx, hmem]
      · simp [hx]
    rw [heq]
    exact (hs.inter hV.measurableSet).union (hs.compl.inter (by by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0]))

private lemma setIntegral_finset_sum_loc {ι : Type*} (s : Finset ι) {A : Set ℝ}
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, IntegrableOn (g i) A volume) :
    (∫ u in A, ∑ i ∈ s, g i u = ∑ i ∈ s, ∫ u in A, g i u) ∧
    IntegrableOn (fun u => ∑ i ∈ s, g i u) A volume := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, integrableOn_zero⟩
  | insert a s ha ih =>
    obtain ⟨hsum, hint⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have ha_int := hg a (Finset.mem_insert_self a s)
    refine ⟨?_, (ha_int.add hint).congr (ae_of_all _ fun u => (Finset.sum_insert ha).symm)⟩
    simp_rw [Finset.sum_insert ha]; rw [MeasureTheory.integral_add ha_int hint, hsum]

private lemma shift_prod_integrable {T₀ : ℝ} (hT₀ : 0 < T₀) {U : Set ℝ}
    (hUm : MeasurableSet U) (hUsub : U ⊆ Set.Icc T₀ (2 * T₀))
    {f K : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc T₀ (2 * T₀))) (hK : Continuous K) :
    Integrable (fun p : ℝ × ℝ => if p.1 + p.2 ∈ U then K p.2 * (f p.1 * f (p.1 + p.2)) else 0)
      ((volume.restrict U).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  rw [Measure.prod_restrict]
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨MK, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn (s := Set.Icc (0 : ℝ) 1)
  have hMf0 : 0 ≤ Mf := le_trans (norm_nonneg _) (hMf T₀ ⟨le_rfl, by linarith⟩)
  have hMK0 : 0 ≤ MK := le_trans (norm_nonneg _) (hMK 0 ⟨le_rfl, zero_le_one⟩)
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ U} := (measurable_fst.add measurable_snd) hUm
  have hf1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1) (volume.restrict (U ×ˢ Set.Ioc 0 1)) :=
    ((continuousOn_fst_comp (t := Set.Ioc 0 1) hf).mono (Set.prod_mono hUsub le_rfl)).aestronglyMeasurable
      (hUm.prod measurableSet_Ioc)
  have hK2 : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.2) (volume.restrict (U ×ˢ Set.Ioc 0 1)) :=
    (hK.comp continuous_snd).aestronglyMeasurable
  have hf2 : AEStronglyMeasurable (fun p : ℝ × ℝ => if p.1 + p.2 ∈ U then f (p.1 + p.2) else 0)
      (volume.restrict (U ×ˢ Set.Ioc 0 1)) := by
    have hcomp : AEStronglyMeasurable (fun p : ℝ × ℝ => (Set.Icc T₀ (2 * T₀)).indicator f (p.1 + p.2))
        (volume.restrict (U ×ˢ Set.Ioc 0 1)) :=
      ((measurable_indicator_of_continuousOn measurableSet_Icc hf).comp
        (measurable_fst.add measurable_snd)).aestronglyMeasurable
    refine (hcomp.indicator hS).congr (ae_of_all _ fun p => ?_)
    by_cases h : p.1 + p.2 ∈ U
    · rw [Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 + p.2 ∈ U} from h), Set.indicator_of_mem (hUsub h)]
      simp only [h, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 + p.2 ∈ U} from h)]
      simp only [h, ↓reduceIte]
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => if p.1 + p.2 ∈ U then K p.2 * (f p.1 * f (p.1 + p.2)) else 0)
      (volume.restrict (U ×ˢ Set.Ioc 0 1)) :=
    (hK2.mul (hf1.mul hf2)).congr (ae_of_all _ fun p => by by_cases h : p.1 + p.2 ∈ U <;> simp [h])
  have hvol : (volume.prod volume) (U ×ˢ Set.Ioc (0 : ℝ) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.prod_mono hUsub le_rfl))
      (by rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  refine (integrableOn_const_iff (C := MK * Mf ^ 2).mpr (Or.inr hvol)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (hUm.prod measurableSet_Ioc)] with p hp
  split_ifs with hmem
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |K p.2| * (|f p.1| * |f (p.1 + p.2)|) ≤ MK * (Mf * Mf) :=
          mul_le_mul (by simpa [Real.norm_eq_abs] using hMK p.2 (Set.Ioc_subset_Icc_self hp.2))
            (mul_le_mul (by simpa [Real.norm_eq_abs] using hMf p.1 (hUsub hp.1))
              (by simpa [Real.norm_eq_abs] using hMf (p.1 + p.2) (hUsub hmem)) (abs_nonneg _) hMf0)
            (by positivity) hMK0
      _ = MK * Mf ^ 2 := by ring
  · rw [norm_zero]; positivity

private lemma sum_inv_sq_ge_two_le_one (N : ℕ) :
    ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 := by
  induction N with
  | zero => simp
  | succ n _ =>
    by_cases hn : n + 1 < 2
    · rw [Finset.Icc_eq_empty (by omega)]; simp
    · push Not at hn
      have htele : ∀ m : ℕ, 1 ≤ m →
          ∑ d ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ihk =>
          by_cases hk : k = 0
          · subst hk; norm_num
          · have hsplit : Finset.Icc 2 (k + 1 + 1) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have hterm : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
              have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
              have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
              rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
              push_cast; nlinarith
            linarith [ihk (by omega)]
      have h1 := htele n (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma near_section_integrable {T₀ : ℝ} {A B : Set ℝ}
    (hAm : MeasurableSet A) (_hBm : MeasurableSet B)
    (hAsub : A ⊆ Set.Icc T₀ (2 * T₀)) (hBsub : B ⊆ Set.Icc T₀ (2 * T₀))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc T₀ (2 * T₀))) :
    IntegrableOn (fun u => ∫ v in B ∩ Set.Icc (u - 1) (u + 1), f u * f v) A volume := by
  have hi : Integrable (fun q : ℝ × ℝ => if |q.2 - q.1| ≤ 1 then f q.1 * f q.2 else 0)
      ((volume.restrict A).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    have hcont : ContinuousOn (fun q : ℝ × ℝ => f q.1 * f q.2) (Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc T₀ (2 * T₀)) :=
      (continuousOn_fst_comp hf).mul (continuousOn_snd_comp hf)
    have h0 := (hcont.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono hAsub hBsub)
    exact (h0.indicator (measurableSet_le ((measurable_snd.sub measurable_fst).abs) (measurable_const (a := (1 : ℝ))))).congr
      (ae_of_all _ fun q => by by_cases h : |q.2 - q.1| ≤ 1 <;> simp [Set.indicator, h])
  refine IntegrableOn.congr_fun hi.integral_prod_left (fun u _ => ?_) hAm
  have hrew : (fun v => if |v - u| ≤ 1 then f u * f v else 0) =
      (Set.Icc (u - 1) (u + 1)).indicator (fun v => f u * f v) := by
    ext v; by_cases h : v ∈ Set.Icc (u - 1) (u + 1)
    · have ha : |v - u| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [Set.indicator_of_mem h, ha]
    · have ha : ¬(|v - u| ≤ 1) := fun h1 => h ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
      simp [Set.indicator_of_notMem h, ha]
  rw [hrew, MeasureTheory.setIntegral_indicator measurableSet_Icc]

/-- Exact Fubini + translation-invariance identity reducing `|v - u| ≤ 1` double integrals over
`U ⊆ [T₀, 2 T₀]` to `2 * ∫_0^1 K(Δ) * ∫_{Icc ∩ U ∩ (U - Δ)} f(u) f(u + Δ) du dΔ`. -/
theorem near_double_integral_eq_two_point {T₀ : ℝ} (hT₀ : 0 < T₀) {U : Set ℝ}
    (hUm : MeasurableSet U) (hUsub : U ⊆ Set.Icc T₀ (2 * T₀))
    {f K : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc T₀ (2 * T₀)))
    (hK : Continuous K) (hKeven : ∀ x, K (-x) = K x) :
    ∫ u in U, ∫ v in U ∩ Set.Icc (u - 1) (u + 1), K (v - u) * (f u * f v) =
      2 * ∫ Δ in (0 : ℝ)..1, K Δ *
        ∫ u in Set.Icc T₀ (2 * T₀) ∩ U ∩ (fun x => x + Δ) ⁻¹' U, f u * f (u + Δ) := by
  let P : ℝ × ℝ → ℝ := fun p => if |p.2 - p.1| ≤ 1 then K (p.2 - p.1) * (f p.1 * f p.2) else 0
  have hP_int : Integrable P ((volume.restrict U).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    have hcont : ContinuousOn (fun p : ℝ × ℝ => K (p.2 - p.1) * (f p.1 * f p.2))
        (Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc T₀ (2 * T₀)) :=
      (hK.comp (continuous_snd.sub continuous_fst)).continuousOn.mul
        ((continuousOn_fst_comp hf).mul (continuousOn_snd_comp hf))
    have h0 := (hcont.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono hUsub hUsub)
    exact (h0.indicator (measurableSet_le ((measurable_snd.sub measurable_fst).abs) (measurable_const (a := (1 : ℝ))))).congr
      (ae_of_all _ fun q => by by_cases h : |q.2 - q.1| ≤ 1 <;> simp [P, Set.indicator, h])
  let Pup : ℝ × ℝ → ℝ := fun p => if p.1 < p.2 ∧ p.2 - p.1 ≤ 1 then K (p.2 - p.1) * (f p.1 * f p.2) else 0
  let Plo : ℝ × ℝ → ℝ := fun p => if p.2 < p.1 ∧ p.1 - p.2 ≤ 1 then K (p.2 - p.1) * (f p.1 * f p.2) else 0
  have hPup_int : Integrable Pup ((volume.restrict U).prod (volume.restrict U)) := by
    have hrew : Pup = ({p : ℝ × ℝ | p.1 < p.2 ∧ p.2 - p.1 ≤ 1}).indicator P := by
      ext p; dsimp only [Pup, P]; by_cases h : p.1 < p.2 ∧ p.2 - p.1 ≤ 1
      · have hle : |p.2 - p.1| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr h.1)]; exact h.2
        rw [Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 - p.1 ≤ 1} from h)]; simp only [h, hle, and_self, ↓reduceIte]
      · rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 - p.1 ≤ 1} from h)]; simp only [h, ↓reduceIte]
    rw [hrew]; exact hP_int.indicator ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le (measurable_snd.sub measurable_fst) measurable_const))
  have hPlo_int : Integrable Plo ((volume.restrict U).prod (volume.restrict U)) := by
    have hrew : Plo = ({p : ℝ × ℝ | p.2 < p.1 ∧ p.1 - p.2 ≤ 1}).indicator P := by
      ext p; dsimp only [Plo, P]; by_cases h : p.2 < p.1 ∧ p.1 - p.2 ≤ 1
      · have hle : |p.2 - p.1| ≤ 1 := by rw [abs_of_neg (sub_neg.mpr h.1)]; linarith [h.2]
        rw [Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 < p.1 ∧ p.1 - p.2 ≤ 1} from h)]; simp only [h, hle, and_self, ↓reduceIte]
      · rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 < p.1 ∧ p.1 - p.2 ≤ 1} from h)]; simp only [h, ↓reduceIte]
    rw [hrew]; exact hP_int.indicator ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const))
  have hdiag_zero : ((volume.restrict U).prod (volume.restrict U)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hsec : ∀ x : ℝ, (volume.restrict U) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x => by
      have h1 : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      rw [h1, Measure.restrict_apply (measurableSet_singleton x)]
      exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq Real.volume_singleton) zero_le
    simp_rw [hsec]; simp
  have hP_ae : P =ᵐ[(volume.restrict U).prod (volume.restrict U)] fun p => Pup p + Plo p := by
    have hne : ∀ᵐ p ∂((volume.restrict U).prod (volume.restrict U)), p.1 ≠ p.2 := by rw [ae_iff]; simpa using hdiag_zero
    filter_upwards [hne] with p hp; dsimp only [P, Pup, Plo]
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have hnot : ¬(p.2 < p.1 ∧ p.1 - p.2 ≤ 1) := fun h => by linarith [h.1]
      by_cases h1 : p.2 - p.1 ≤ 1
      · simp only [show |p.2 - p.1| ≤ 1 by rw [abs_of_pos (sub_pos.mpr hlt)]; exact h1, hlt, h1, hnot, and_self, ↓reduceIte, add_zero]
      · simp only [show ¬(|p.2 - p.1| ≤ 1) by rw [abs_of_pos (sub_pos.mpr hlt)]; exact h1, h1, hnot, and_false, ↓reduceIte, add_zero]
    · have hnot : ¬(p.1 < p.2 ∧ p.2 - p.1 ≤ 1) := fun h => by linarith [h.1]
      by_cases h1 : p.1 - p.2 ≤ 1
      · simp only [show |p.2 - p.1| ≤ 1 by rw [abs_of_neg (sub_neg.mpr hgt)]; linarith, hgt, h1, hnot, and_self, ↓reduceIte, zero_add]
      · simp only [show ¬(|p.2 - p.1| ≤ 1) by rw [abs_of_neg (sub_neg.mpr hgt)]; linarith, h1, hnot, and_false, ↓reduceIte, zero_add]
  have hLHS_eq : ∫ u in U, ∫ v in U ∩ Set.Icc (u - 1) (u + 1), K (v - u) * (f u * f v) =
      ∫ p, P p ∂((volume.restrict U).prod (volume.restrict U)) := by
    rw [MeasureTheory.integral_prod P hP_int]
    refine MeasureTheory.setIntegral_congr_fun hUm fun u _ => ?_
    have hrew : (fun v => P (u, v)) = (Set.Icc (u - 1) (u + 1)).indicator (fun v => K (v - u) * (f u * f v)) := by
      ext v; by_cases h : v ∈ Set.Icc (u - 1) (u + 1)
      · have ha : |v - u| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [P, Set.indicator_of_mem h, ha]
      · have ha : ¬(|v - u| ≤ 1) := fun h1 => h ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
        simp [P, Set.indicator_of_notMem h, ha]
    rw [hrew, MeasureTheory.setIntegral_indicator measurableSet_Icc]
  have hsymm : ∫ p, Plo p ∂((volume.restrict U).prod (volume.restrict U)) =
      ∫ p, Pup p ∂((volume.restrict U).prod (volume.restrict U)) := by
    rw [MeasureTheory.integral_prod Plo hPlo_int, MeasureTheory.integral_integral_swap hPlo_int,
      MeasureTheory.integral_prod Pup hPup_int]
    refine MeasureTheory.setIntegral_congr_fun hUm fun u _ =>
      MeasureTheory.setIntegral_congr_fun hUm fun v _ => ?_
    dsimp only [Plo, Pup]; split_ifs with h
    · rw [show u - v = -(v - u) by ring, hKeven]; ring
    · rfl
  have hup_eq : ∫ p, Pup p ∂((volume.restrict U).prod (volume.restrict U)) =
      ∫ Δ in (0 : ℝ)..1, K Δ * ∫ u in Set.Icc T₀ (2 * T₀) ∩ U ∩ (fun x => x + Δ) ⁻¹' U, f u * f (u + Δ) := by
    rw [MeasureTheory.integral_prod Pup hPup_int]
    have hshift : ∀ u : ℝ, ∫ v in U, Pup (u, v) =
        ∫ Δ in Set.Ioc (0 : ℝ) 1, (if u + Δ ∈ U then K Δ * (f u * f (u + Δ)) else 0) := fun u => by
      have h1 : ∫ v in U, Pup (u, v) = ∫ v in Set.Ioc u (u + 1), if v ∈ U then K (v - u) * (f u * f v) else 0 := by
        rw [← MeasureTheory.integral_indicator hUm, ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1; ext v; dsimp only [Pup]; by_cases hvU : v ∈ U <;> by_cases hvI : v ∈ Set.Ioc u (u + 1)
        · have hle : v - u ≤ 1 := by linarith [hvI.2]
          rw [Set.indicator_of_mem hvU, Set.indicator_of_mem hvI]
          simp only [hvU, hvI.1, hle, and_self, ↓reduceIte]
        · have hnot : ¬(u < v ∧ v - u ≤ 1) := fun h => hvI ⟨h.1, by linarith [h.2]⟩
          rw [Set.indicator_of_mem hvU, Set.indicator_of_notMem hvI]
          simp only [hnot, ↓reduceIte]
        · rw [Set.indicator_of_notMem hvU, Set.indicator_of_mem hvI]; simp only [hvU, ↓reduceIte]
        · rw [Set.indicator_of_notMem hvU, Set.indicator_of_notMem hvI]
      rw [h1, ← intervalIntegral.integral_of_le (by linarith : u ≤ u + 1)]
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun v => if v ∈ U then K (v - u) * (f u * f v) else 0) u (a := 0) (b := 1)
      simp only [add_zero, add_sub_cancel_left] at hcomp
      rw [← hcomp, intervalIntegral.integral_of_le zero_le_one]
    simp_rw [hshift]
    have hQ_int := shift_prod_integrable hT₀ hUm hUsub hf hK
    rw [MeasureTheory.integral_integral_swap hQ_int, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun Δ _ => ?_
    rw [← MeasureTheory.integral_const_mul, Set.inter_eq_right.mpr hUsub,
      ← MeasureTheory.setIntegral_indicator ((measurable_add_const Δ) hUm)]
    exact MeasureTheory.setIntegral_congr_fun hUm fun u _ => by by_cases h : u + Δ ∈ U <;> simp [Set.indicator, h]
  rw [hLHS_eq, MeasureTheory.integral_congr_ae hP_ae, MeasureTheory.integral_add hPup_int hPlo_int,
    hsymm, hup_eq]; ring

/-- **Half-Unit Tiling Quadratic-Kernel Reduction (`double_integral_quad_kernel_le_two_point`):**
`(1 / T₀) * ∫_U ∫_U f u * f v / (1 + (u - v)²) ≤ 66 * ∫_0^1 (1/T₀) ∫_{Icc ∩ U ∩ (U - Δ)} f u * f (u + Δ)`. -/
theorem double_integral_quad_kernel_le_two_point {T₀ : ℝ} (hT₀ : 0 < T₀) {U : Set ℝ}
    (hUm : MeasurableSet U) (hUsub : U ⊆ Set.Icc T₀ (2 * T₀))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc T₀ (2 * T₀))) (hf_nn : ∀ u, 0 ≤ f u) :
    (1 / T₀) * ∫ u in U, ∫ v in U, f u * f v / (1 + (u - v) ^ 2) ≤
      66 * ∫ Δ in (0 : ℝ)..1,
        (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀) ∩ U ∩ (fun x => x + Δ) ⁻¹' U, f u * f (u + Δ) := by
  let N : ℕ := Nat.ceil (2 * T₀) + 1
  let tile : ℕ → Set ℝ := fun n => Set.Ico (T₀ + (n : ℝ) / 2) (T₀ + ((n + 1 : ℕ) : ℝ) / 2)
  have htile_m : ∀ n, MeasurableSet (tile n) := fun _ => measurableSet_Ico
  have htile_disj : Pairwise (fun n m => Disjoint (tile n) (tile m)) := by
    intro n m hnm; rw [Set.disjoint_left]; intro x hxn hxm; simp only [tile, Set.mem_Ico] at hxn hxm
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · linarith [show ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) by exact_mod_cast hlt]
    · linarith [show ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast hgt]
  have hU_cov : U = ⋃ n ∈ Finset.range N, (U ∩ tile n) := by
    ext u; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
    refine ⟨fun hu => ?_, fun ⟨_, _, hu, _⟩ => hu⟩
    have hI := hUsub hu; let n : ℕ := Nat.floor (2 * (u - T₀))
    refine ⟨n, by exact_mod_cast (show (n : ℝ) < (N : ℝ) by
      dsimp only [N]; push_cast; linarith [Nat.floor_le (show 0 ≤ 2 * (u - T₀) by linarith [hI.1]), hI.2, Nat.le_ceil (2 * T₀)]),
      hu, by linarith [Nat.floor_le (show 0 ≤ 2 * (u - T₀) by linarith [hI.1])],
      by have := Nat.lt_floor_add_one (2 * (u - T₀)); push_cast; linarith⟩
  have hf_intU : IntegrableOn f U volume := hf.integrableOn_Icc.mono_set hUsub
  have hker_int : ∀ u : ℝ, IntegrableOn (fun v => f u * f v / (1 + (u - v) ^ 2)) U volume := fun u => by
    have hc : ContinuousOn (fun v => f u * f v / (1 + (u - v) ^ 2)) (Set.Icc T₀ (2 * T₀)) :=
      ContinuousOn.div (f := fun v => f u * f v) (g := fun v => 1 + (u - v) ^ 2)
        (hf.const_mul (f u)) (continuous_const.add ((continuous_const.sub continuous_id).pow 2)).continuousOn
        fun v _ => ne_of_gt (by positivity)
    exact hc.integrableOn_Icc.mono_set hUsub
  let a : ℕ → ℝ := fun n => ∫ u in U ∩ tile n, f u
  have hfull_int : Integrable (fun p : ℝ × ℝ => f p.1 * f p.2 / (1 + (p.1 - p.2) ^ 2))
      ((volume.restrict U).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    have hcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 * f p.2 / (1 + (p.1 - p.2) ^ 2))
        (Set.Icc T₀ (2 * T₀) ×ˢ Set.Icc T₀ (2 * T₀)) :=
      ((continuousOn_fst_comp hf).mul (continuousOn_snd_comp hf)).div
        (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2)).continuousOn
        fun p _ => ne_of_gt (by positivity : (0 : ℝ) < 1 + (p.1 - p.2) ^ 2)
    exact (hcont.integrableOn_compact (μ := volume.prod volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono hUsub hUsub)
  have hnear_eq := near_double_integral_eq_two_point hT₀ hUm hUsub hf (K := fun _ => (1 : ℝ)) continuous_const (fun _ => rfl)
  simp only [one_mul] at hnear_eq
  set J_near : ℝ := ∫ Δ in (0 : ℝ)..1, ∫ u in Set.Icc T₀ (2 * T₀) ∩ U ∩ (fun x => x + Δ) ⁻¹' U, f u * f (u + Δ)
  have hsum_an_sq : ∑ n ∈ Finset.range N, (a n) ^ 2 ≤ 2 * J_near := by
    rw [← hnear_eq]
    have hsq_eq : ∀ n ∈ Finset.range N, (a n) ^ 2 ≤
        ∫ u in U ∩ tile n, ∫ v in U ∩ Set.Icc (u - 1) (u + 1), f u * f v := fun n _ => by
      have h1 : (a n) ^ 2 = ∫ u in U ∩ tile n, ∫ v in U ∩ tile n, f u * f v := by
        dsimp only [a]; rw [sq]
        have : ∀ u, (∫ v in U ∩ tile n, f u * f v) = f u * (∫ v in U ∩ tile n, f v) := fun u =>
          MeasureTheory.integral_const_mul _ _
        simp_rw [this, MeasureTheory.integral_mul_const]
      rw [h1]
      have hLHS_int : IntegrableOn (fun u => ∫ v in U ∩ tile n, f u * f v) (U ∩ tile n) volume :=
        ((IntegrableOn.mono_set hf_intU Set.inter_subset_left).mul_const _).congr
          (ae_of_all _ fun u => (MeasureTheory.integral_const_mul (f u) _).symm)
      refine MeasureTheory.setIntegral_mono_on hLHS_int
        (near_section_integrable (hUm.inter (htile_m n)) hUm (Set.inter_subset_left.trans hUsub) hUsub hf)
        (hUm.inter (htile_m n)) fun u hu => ?_
      refine MeasureTheory.setIntegral_mono_set
        (IntegrableOn.mono_set (hf_intU.const_mul (f u)) Set.inter_subset_left)
        (ae_of_all _ fun v => mul_nonneg (hf_nn u) (hf_nn v))
        (Eventually.of_forall fun v hv => by
          have hu2 := hu.2; have hv2 := hv.2
          simp only [tile, Set.mem_Ico, Nat.cast_add, Nat.cast_one] at hu2 hv2
          exact ⟨hv.1, by linarith [hu2.1, hu2.2, hv2.1, hv2.2], by linarith [hu2.1, hu2.2, hv2.1, hv2.2]⟩)
    have hbi := MeasureTheory.integral_biUnion_finset (Finset.range N) (fun n _ => hUm.inter (htile_m n))
      (fun n _ m _ hnm => (htile_disj hnm).mono Set.inter_subset_right Set.inter_subset_right)
      (fun n _ => near_section_integrable (hUm.inter (htile_m n)) hUm (Set.inter_subset_left.trans hUsub) hUsub hf)
    rw [← hU_cov] at hbi
    exact (Finset.sum_le_sum hsq_eq).trans_eq hbi.symm
  have htile_decomp : ∫ u in U, ∫ v in U, f u * f v / (1 + (u - v) ^ 2) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ∫ u in U ∩ tile n, ∫ v in U ∩ tile m, f u * f v / (1 + (u - v) ^ 2) := by
    have hinner : ∀ u ∈ U, ∫ v in U, f u * f v / (1 + (u - v) ^ 2) =
        ∑ m ∈ Finset.range N, ∫ v in U ∩ tile m, f u * f v / (1 + (u - v) ^ 2) := fun u _ => by
      have hbi := MeasureTheory.integral_biUnion_finset (Finset.range N) (fun m _ => hUm.inter (htile_m m))
        (fun m₁ _ m₂ _ hne => (htile_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
        (fun m _ => IntegrableOn.mono_set (hker_int u) Set.inter_subset_left)
      rw [← hU_cov] at hbi; exact hbi
    rw [MeasureTheory.setIntegral_congr_fun hUm hinner]
    have hbi := MeasureTheory.integral_biUnion_finset (Finset.range N) (fun n _ => hUm.inter (htile_m n))
      (fun n₁ _ n₂ _ hne => (htile_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
      (fun n _ => IntegrableOn.congr_fun (IntegrableOn.mono_set hfull_int.integral_prod_left Set.inter_subset_left)
        (fun u hu => hinner u hu.1) (hUm.inter (htile_m n)))
    rw [← hU_cov] at hbi; rw [hbi]
    refine Finset.sum_congr rfl fun n _ => (setIntegral_finset_sum_loc _ fun m _ =>
      (hfull_int.mono_measure (Measure.prod_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
        (Measure.restrict_mono Set.inter_subset_left le_rfl))).integral_prod_left).1
  have hfull_le : ∫ u in U, ∫ v in U, f u * f v / (1 + (u - v) ^ 2) ≤ 66 * J_near := by
    rw [htile_decomp]
    let nearS : Finset (ℕ × ℕ) := (Finset.range N ×ˢ Finset.range N).filter fun p => Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ 1
    let farS : Finset (ℕ × ℕ) := (Finset.range N ×ˢ Finset.range N).filter fun p => 2 ≤ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))
    have hsum_split : ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ∫ u in U ∩ tile n, ∫ v in U ∩ tile m, f u * f v / (1 + (u - v) ^ 2) =
        (∑ p ∈ nearS, ∫ u in U ∩ tile p.1, ∫ v in U ∩ tile p.2, f u * f v / (1 + (u - v) ^ 2)) +
        (∑ p ∈ farS, ∫ u in U ∩ tile p.1, ∫ v in U ∩ tile p.2, f u * f v / (1 + (u - v) ^ 2)) := by
      rw [← Finset.sum_product']
      have hdisj : Disjoint nearS farS := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [nearS, farS, Finset.mem_filter] at h1 h2; omega
      have hun : nearS ∪ farS = Finset.range N ×ˢ Finset.range N := by
        ext p; simp only [Finset.mem_union, nearS, farS, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h1 : Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ 1
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, by omega⟩
      rw [← Finset.sum_union hdisj, hun]
    rw [hsum_split]
    have hnear_bd : ∑ p ∈ nearS, ∫ u in U ∩ tile p.1, ∫ v in U ∩ tile p.2, f u * f v / (1 + (u - v) ^ 2) ≤ 2 * J_near := by
      rw [← hnear_eq]
      have h1 : ∀ p ∈ nearS, ∫ u in U ∩ tile p.1, ∫ v in U ∩ tile p.2, f u * f v / (1 + (u - v) ^ 2) ≤
          ∫ u in U ∩ tile p.1, ∫ v in (U ∩ tile p.2) ∩ Set.Icc (u - 1) (u + 1), f u * f v := fun p hp => by
        have hgap1 : Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ 1 := (Finset.mem_filter.mp hp).2
        refine MeasureTheory.setIntegral_mono_on
          ((hfull_int.mono_measure (Measure.prod_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
            (Measure.restrict_mono Set.inter_subset_left le_rfl))).integral_prod_left)
          (near_section_integrable (hUm.inter (htile_m p.1)) (hUm.inter (htile_m p.2))
            (Set.inter_subset_left.trans hUsub) (Set.inter_subset_left.trans hUsub) hf)
          (hUm.inter (htile_m p.1)) fun u hu => ?_
        have hsub_v : U ∩ tile p.2 = (U ∩ tile p.2) ∩ Set.Icc (u - 1) (u + 1) := by
          ext v; simp only [Set.mem_inter_iff, Set.mem_Icc, iff_self_and]; intro hv
          have hdiff_z : |(p.1 : ℤ) - (p.2 : ℤ)| ≤ 1 := by rw [← Int.natCast_natAbs]; exact_mod_cast hgap1
          have hdiff : |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 1 := by exact_mod_cast hdiff_z
          have habs := abs_le.mp hdiff; have hu2 := hu.2; have hv2 := hv.2
          simp only [tile, Set.mem_Ico, Nat.cast_add, Nat.cast_one] at hu2 hv2
          constructor <;> linarith [hu2.1, hu2.2, hv2.1, hv2.2, habs.1, habs.2]
        rw [← hsub_v]
        exact MeasureTheory.setIntegral_mono_on
          (IntegrableOn.mono_set (hker_int u) Set.inter_subset_left)
          (IntegrableOn.mono_set (hf_intU.const_mul (f u)) Set.inter_subset_left)
          (hUm.inter (htile_m p.2)) fun v _ => div_le_self (mul_nonneg (hf_nn u) (hf_nn v)) (by nlinarith)
      calc ∑ p ∈ nearS, _
          ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N,
              ∫ u in U ∩ tile p.1, ∫ v in (U ∩ tile p.2) ∩ Set.Icc (u - 1) (u + 1), f u * f v :=
            (Finset.sum_le_sum h1).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              MeasureTheory.setIntegral_nonneg (hUm.inter (htile_m _)) fun _ _ =>
                MeasureTheory.setIntegral_nonneg ((hUm.inter (htile_m _)).inter measurableSet_Icc) fun _ _ =>
                  mul_nonneg (hf_nn _) (hf_nn _))
        _ = ∫ u in U, ∫ v in U ∩ Set.Icc (u - 1) (u + 1), f u * f v := by
            rw [Finset.sum_product]
            have hinner2 : ∀ u, ∑ m ∈ Finset.range N, ∫ v in (U ∩ tile m) ∩ Set.Icc (u - 1) (u + 1), f u * f v =
                ∫ v in U ∩ Set.Icc (u - 1) (u + 1), f u * f v := fun u => by
              have hbi := MeasureTheory.integral_biUnion_finset (Finset.range N)
                (s := fun m => (U ∩ tile m) ∩ Set.Icc (u - 1) (u + 1))
                (fun m _ => (hUm.inter (htile_m m)).inter measurableSet_Icc)
                (fun m₁ _ m₂ _ hne => (htile_disj hne).mono (Set.inter_subset_left.trans Set.inter_subset_right)
                  (Set.inter_subset_left.trans Set.inter_subset_right))
                (fun m _ => IntegrableOn.mono_set (hf_intU.const_mul (f u)) (Set.inter_subset_left.trans Set.inter_subset_left))
              have hset : (⋃ m ∈ Finset.range N, (U ∩ tile m) ∩ Set.Icc (u - 1) (u + 1)) = U ∩ Set.Icc (u - 1) (u + 1) := by
                conv_rhs => rw [hU_cov]
                ext v; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range]
                exact ⟨fun ⟨i, hi, ⟨hvU, hvi⟩, hI⟩ => ⟨⟨i, hi, hvU, hvi⟩, hI⟩,
                  fun ⟨⟨i, hi, hvU, hvi⟩, hI⟩ => ⟨i, hi, ⟨hvU, hvi⟩, hI⟩⟩
              rw [hset] at hbi; exact hbi.symm
            have hsum_in : ∀ n ∈ Finset.range N,
                ∑ m ∈ Finset.range N, ∫ u in U ∩ tile n, ∫ v in (U ∩ tile m) ∩ Set.Icc (u - 1) (u + 1), f u * f v =
                ∫ u in U ∩ tile n, ∫ v in U ∩ Set.Icc (u - 1) (u + 1), f u * f v := fun n _ => by
              rw [← (setIntegral_finset_sum_loc (Finset.range N) fun m _ =>
                near_section_integrable (hUm.inter (htile_m n)) (hUm.inter (htile_m m))
                  (Set.inter_subset_left.trans hUsub) (Set.inter_subset_left.trans hUsub) hf).1]
              exact MeasureTheory.setIntegral_congr_fun (hUm.inter (htile_m n)) fun u _ => hinner2 u
            rw [Finset.sum_congr rfl hsum_in]
            have hbi := MeasureTheory.integral_biUnion_finset (Finset.range N) (fun n _ => hUm.inter (htile_m n))
              (fun n₁ _ n₂ _ hne => (htile_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
              (fun n _ => near_section_integrable (hUm.inter (htile_m n)) hUm (Set.inter_subset_left.trans hUsub) hUsub hf)
            rw [← hU_cov] at hbi; exact hbi.symm
    have hfar_bd : ∑ p ∈ farS, ∫ u in U ∩ tile p.1, ∫ v in U ∩ tile p.2, f u * f v / (1 + (u - v) ^ 2) ≤ 64 * J_near := by
      have hpair : ∀ p ∈ farS,
          ∫ u in U ∩ tile p.1, ∫ v in U ∩ tile p.2, f u * f v / (1 + (u - v) ^ 2) ≤
            (16 / ((Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) ^ 2)) * (a p.1 * a p.2) := fun p hp => by
        set d : ℕ := Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))
        have hd2_nat : 2 ≤ d := (Finset.mem_filter.mp hp).2
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2_nat
        have hker_le : ∀ u ∈ U ∩ tile p.1, ∀ v ∈ U ∩ tile p.2, 1 / (1 + (u - v) ^ 2) ≤ 16 / (d : ℝ) ^ 2 := fun u hu v hv => by
          have hdist : (d : ℝ) / 4 ≤ |u - v| := by
            have hu2 := hu.2; have hv2 := hv.2
            simp only [tile, Set.mem_Ico, Nat.cast_add, Nat.cast_one] at hu2 hv2
            rcases le_or_gt p.1 p.2 with hle | hgt
            · have hd_nat : d = p.2 - p.1 := by dsimp only [d]; omega
              have hsub : (p.2 : ℝ) - (p.1 : ℝ) = (d : ℝ) := by rw [hd_nat, Nat.cast_sub hle]
              exact (by linarith [hu2.2, hv2.1, hsub, hd2] : (d : ℝ) / 4 ≤ v - u).trans (by rw [abs_sub_comm]; exact le_abs_self _)
            · have hd_nat : d = p.1 - p.2 := by dsimp only [d]; omega
              have hsub : (p.1 : ℝ) - (p.2 : ℝ) = (d : ℝ) := by rw [hd_nat, Nat.cast_sub hgt.le]
              exact (by linarith [hu2.1, hv2.2, hsub, hd2] : (d : ℝ) / 4 ≤ u - v).trans (le_abs_self _)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_abs (u - v), hdist]
        have h1 : ∀ u, (∫ v in U ∩ tile p.2, (16 / (d : ℝ) ^ 2) * (f u * f v)) =
            ((16 / (d : ℝ) ^ 2) * f u) * (∫ v in U ∩ tile p.2, f v) := fun u => by
          rw [← MeasureTheory.integral_const_mul]; congr 1; ext v; ring
        have hrhs_eq : (16 / (d : ℝ) ^ 2) * (a p.1 * a p.2) =
            ∫ u in U ∩ tile p.1, ∫ v in U ∩ tile p.2, (16 / (d : ℝ) ^ 2) * (f u * f v) := by
          dsimp only [a]; simp_rw [h1, MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]; ring
        rw [hrhs_eq]
        refine MeasureTheory.setIntegral_mono_on
          ((hfull_int.mono_measure (Measure.prod_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
            (Measure.restrict_mono Set.inter_subset_left le_rfl))).integral_prod_left)
          ((((IntegrableOn.mono_set hf_intU Set.inter_subset_left).const_mul (16 / (d : ℝ) ^ 2)).mul_const
            (∫ v in U ∩ tile p.2, f v)).congr (ae_of_all _ fun u => (h1 u).symm))
          (hUm.inter (htile_m p.1)) fun u hu => ?_
        exact MeasureTheory.setIntegral_mono_on
          (IntegrableOn.mono_set (hker_int u) Set.inter_subset_left)
          (IntegrableOn.mono_set ((hf_intU.const_mul (f u)).const_mul (16 / (d : ℝ) ^ 2)) Set.inter_subset_left)
          (hUm.inter (htile_m p.2)) fun v hv => by
            rw [div_eq_mul_one_div, mul_comm (f u * f v)]
            exact mul_le_mul_of_nonneg_right (hker_le u hu v hv) (mul_nonneg (hf_nn u) (hf_nn v))
      have hsym_amgm : ∑ p ∈ farS, (16 / ((Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) ^ 2)) * (a p.1 * a p.2) ≤
          32 * ∑ n ∈ Finset.range N, (a n) ^ 2 := by
        have habs_symm : ∀ a b : ℕ, Int.natAbs ((b : ℤ) - (a : ℤ)) = Int.natAbs ((a : ℤ) - (b : ℤ)) := fun a b => by
          rw [show (b : ℤ) - (a : ℤ) = -((a : ℤ) - (b : ℤ)) by ring, Int.natAbs_neg]
        have hswap_sum : ∑ p ∈ farS, (8 / ((Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) ^ 2)) * (a p.2) ^ 2 =
            ∑ p ∈ farS, (8 / ((Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) ^ 2)) * (a p.1) ^ 2 := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp; simp only [farS, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [habs_symm]; exact hp.2⟩
          · intro p₁ _ p₂ _ heq; ext <;> [exact congrArg Prod.snd heq; exact congrArg Prod.fst heq]
          · intro p hp; refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
            simp only [farS, Finset.mem_filter, Finset.mem_product] at hp ⊢
            exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [habs_symm]; exact hp.2⟩
          · intro p _; rw [habs_symm]
        have hrow : ∀ n ∈ Finset.range N,
            ∑ m ∈ (Finset.range N).filter (fun (m : ℕ) => 2 ≤ Int.natAbs ((n : ℤ) - (m : ℤ))),
              (1 : ℝ) / ((Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) ^ 2) ≤ 2 := fun n hn => by
          let S_hi := (Finset.range N).filter fun (m : ℕ) => n + 2 ≤ m
          let S_lo := (Finset.range N).filter fun (m : ℕ) => m + 2 ≤ n
          have hsub : (Finset.range N).filter (fun (m : ℕ) => 2 ≤ Int.natAbs ((n : ℤ) - (m : ℤ))) ⊆ S_hi ∪ S_lo := by
            intro m hm; simp only [Finset.mem_filter, Finset.mem_union, S_hi, S_lo] at hm ⊢
            rcases le_or_gt n m with hle | hgt
            · exact Or.inl ⟨hm.1, by omega⟩
            · exact Or.inr ⟨hm.1, by omega⟩
          have hdisj : Disjoint S_hi S_lo := by
            rw [Finset.disjoint_left]; intro m h1 h2; simp only [S_hi, S_lo, Finset.mem_filter] at h1 h2; omega
          have h1 : ∑ m ∈ S_hi, (1 : ℝ) / ((Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) ^ 2) ≤ 1 := by
            have hinj : Set.InjOn (fun m : ℕ => m - n) (S_hi : Set ℕ) := by
              intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_coe, S_hi, Finset.mem_filter] at hm₁ hm₂; dsimp only at heq; omega
            rw [Finset.sum_congr rfl fun m hm => by have := (Finset.mem_filter.mp hm).2; rw [show Int.natAbs ((n : ℤ) - (m : ℤ)) = m - n by omega],
              ← Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 2) hinj]
            exact (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
              simp only [Finset.mem_image, S_hi, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hd ⊢
              obtain ⟨m, ⟨hmN, hnm⟩, rfl⟩ := hd; omega) fun _ _ _ => by positivity).trans (sum_inv_sq_ge_two_le_one N)
          have h2 : ∑ m ∈ S_lo, (1 : ℝ) / ((Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) ^ 2) ≤ 1 := by
            have hinj : Set.InjOn (fun m : ℕ => n - m) (S_lo : Set ℕ) := by
              intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_coe, S_lo, Finset.mem_filter] at hm₁ hm₂; dsimp only at heq; omega
            rw [Finset.sum_congr rfl fun m hm => by have := (Finset.mem_filter.mp hm).2; rw [show Int.natAbs ((n : ℤ) - (m : ℤ)) = n - m by omega],
              ← Finset.sum_image (f := fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 2) hinj]
            exact (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
              simp only [Finset.mem_image, S_lo, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hd ⊢
              obtain ⟨m, ⟨_, hmn⟩, rfl⟩ := hd; have hnN : n < N := Finset.mem_range.mp hn; omega) fun _ _ _ => by positivity).trans
              (sum_inv_sq_ge_two_le_one N)
          calc _ ≤ ∑ m ∈ S_hi ∪ S_lo, (1 : ℝ) / ((Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = (∑ m ∈ S_hi, _) + (∑ m ∈ S_lo, _) := Finset.sum_union hdisj
            _ ≤ 2 := by linarith
        have hfact : ∑ p ∈ farS, (8 / ((Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) ^ 2)) * (a p.1) ^ 2 =
            ∑ n ∈ Finset.range N, (8 * (a n) ^ 2) *
              ∑ m ∈ (Finset.range N).filter (fun (m : ℕ) => 2 ≤ Int.natAbs ((n : ℤ) - (m : ℤ))),
                (1 : ℝ) / ((Int.natAbs ((n : ℤ) - (m : ℤ)) : ℝ) ^ 2) := by
          dsimp only [farS]; rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
        calc ∑ p ∈ farS, (16 / ((Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) ^ 2)) * (a p.1 * a p.2)
            ≤ ∑ p ∈ farS, ((8 / ((Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) ^ 2)) * (a p.1) ^ 2 +
                (8 / ((Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) ^ 2)) * (a p.2) ^ 2) :=
              Finset.sum_le_sum fun p _ => by
                set c : ℝ := 8 / ((Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) ^ 2)
                have hc : 0 ≤ c := by positivity
                rw [show 16 / ((Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) ^ 2) = 2 * c by dsimp only [c]; ring]
                nlinarith [sq_nonneg (a p.1 - a p.2)]
          _ = 2 * ∑ p ∈ farS, (8 / ((Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) : ℝ) ^ 2)) * (a p.1) ^ 2 := by
              rw [Finset.sum_add_distrib, hswap_sum]; ring
          _ ≤ 32 * ∑ n ∈ Finset.range N, (a n) ^ 2 := by
              rw [hfact, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_le_sum fun n hn => by nlinarith [hrow n hn, sq_nonneg (a n)]
      exact ((Finset.sum_le_sum hpair).trans hsym_amgm).trans
        ((mul_le_mul_of_nonneg_left hsum_an_sq (by norm_num)).trans_eq (by ring))
    linarith
  calc (1 / T₀) * ∫ u in U, ∫ v in U, f u * f v / (1 + (u - v) ^ 2)
      ≤ (1 / T₀) * (66 * J_near) := mul_le_mul_of_nonneg_left hfull_le (by positivity)
    _ = 66 * ((1 / T₀) * J_near) := by ring
    _ = 66 * ∫ Δ in (0 : ℝ)..1, (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀) ∩ U ∩ (fun x => x + Δ) ⁻¹' U, f u * f (u + Δ) := by
        rw [intervalIntegral.integral_const_mul]

/-- **Half-Unit Tiling `ω`-Averaged Cubic-Kernel Reduction (`double_integral_omega_kernel_le_two_point`):**
For `ω_m ≥ 2`, eliminates ALL `|u - v| > 1` tails cleanly into `Δ ∈ [0, 1]` with `1 / (1 + ω_m Δ)`. -/
theorem double_integral_omega_kernel_le_two_point {T₀ ω_m : ℝ} (hT₀ : 0 < T₀) (hω : 2 ≤ ω_m)
    {U : Set ℝ} (hUm : MeasurableSet U) (hUsub : U ⊆ Set.Icc T₀ (2 * T₀))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc T₀ (2 * T₀))) (hf_nn : ∀ u, 0 ≤ f u) :
    (1 / T₀) * ∫ u in U, ∫ v in U, f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)) ≤
      266 * ∫ Δ in (0 : ℝ)..1,
        (1 / (1 + ω_m * Δ)) * ((1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀) ∩ U ∩ (fun x => x + Δ) ⁻¹' U, f u * f (u + Δ)) := by
  have hK_c : Continuous (fun x : ℝ => (1 : ℝ) / (1 + ω_m * |x|)) :=
    continuous_const.div (continuous_const.add (continuous_const.mul continuous_abs))
      fun x => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith) (abs_nonneg _)))
  have hnear := near_double_integral_eq_two_point hT₀ hUm hUsub hf hK_c (fun x => by simp)
  have hquad := double_integral_quad_kernel_le_two_point hT₀ hUm hUsub hf hf_nn
  have hpt : ∀ u ∈ U, ∀ v ∈ U,
      f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)) ≤
        (if |v - u| ≤ 1 then (1 / (1 + ω_m * |v - u|)) * (f u * f v) else 0) +
        (1 / ω_m) * (f u * f v / (1 + (u - v) ^ 2)) := fun u _ v _ => by
    have hfuv : 0 ≤ f u * f v := mul_nonneg (hf_nn u) (hf_nn v)
    by_cases h1 : |v - u| ≤ 1
    · simp only [h1, ↓reduceIte]; rw [abs_sub_comm u v]
      have hle : f u * f v / ((1 + (v - u) ^ 2) * (1 + ω_m * |v - u|)) ≤
          (1 / (1 + ω_m * |v - u|)) * (f u * f v) := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left hfuv (by positivity) (le_mul_of_one_le_left (by positivity) (by nlinarith))
      have hnn : 0 ≤ (1 / ω_m) * (f u * f v / (1 + (u - v) ^ 2)) := by positivity
      rw [show (u - v) ^ 2 = (v - u) ^ 2 by ring] at hnn ⊢; linarith [hle, hnn]
    · simp only [h1, ↓reduceIte, zero_add]; push Not at h1
      have hω_le : ω_m ≤ 1 + ω_m * |u - v| := by rw [abs_sub_comm]; nlinarith
      rw [one_div_mul_eq_div, div_div, mul_comm (1 + (u - v) ^ 2) ω_m]
      exact div_le_div_of_nonneg_left hfuv (by positivity)
        ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hω_le (by positivity : (0 : ℝ) ≤ 1 + (u - v) ^ 2)))
  have hfull_int : Integrable (fun p : ℝ × ℝ => f p.1 * f p.2 / ((1 + (p.1 - p.2) ^ 2) * (1 + ω_m * |p.1 - p.2|)))
      ((volume.restrict U).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    exact ((((continuousOn_fst_comp hf).mul (continuousOn_snd_comp hf)).div
      ((continuous_const.add ((continuous_fst.sub continuous_snd).pow 2)).mul
        (continuous_const.add (continuous_const.mul (continuous_fst.sub continuous_snd).abs))).continuousOn
      fun p _ => ne_of_gt (mul_pos (by positivity : (0 : ℝ) < 1 + (p.1 - p.2) ^ 2)
        (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith) (abs_nonneg _))))).integrableOn_compact
      (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono hUsub hUsub)
  have hquad_int : Integrable (fun p : ℝ × ℝ => (1 / ω_m) * (f p.1 * f p.2 / (1 + (p.1 - p.2) ^ 2)))
      ((volume.restrict U).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    exact ((continuousOn_const.mul (((continuousOn_fst_comp hf).mul (continuousOn_snd_comp hf)).div
      (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2)).continuousOn
      fun p _ => ne_of_gt (by positivity : (0 : ℝ) < 1 + (p.1 - p.2) ^ 2))).integrableOn_compact
      (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono hUsub hUsub)
  have hnear_int : Integrable (fun p : ℝ × ℝ => if |p.2 - p.1| ≤ 1 then (1 / (1 + ω_m * |p.2 - p.1|)) * (f p.1 * f p.2) else 0)
      ((volume.restrict U).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    have h0 := (((hK_c.comp (continuous_snd.sub continuous_fst)).continuousOn.mul
      ((continuousOn_fst_comp hf).mul (continuousOn_snd_comp hf))).integrableOn_compact
      (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono hUsub hUsub)
    exact (h0.indicator (measurableSet_le ((measurable_snd.sub measurable_fst).abs) (measurable_const (a := (1 : ℝ))))).congr
      (ae_of_all _ fun p => by by_cases h : |p.2 - p.1| ≤ 1 <;> simp [Set.indicator, h])
  have hsplit : ∫ u in U, ∫ v in U, f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|)) ≤
      (∫ u in U, ∫ v in U ∩ Set.Icc (u - 1) (u + 1), (1 / (1 + ω_m * |v - u|)) * (f u * f v)) +
      (1 / ω_m) * (∫ u in U, ∫ v in U, f u * f v / (1 + (u - v) ^ 2)) := by
    rw [← MeasureTheory.integral_prod _ hfull_int]
    have h1 := MeasureTheory.integral_mono_ae hfull_int (hnear_int.add hquad_int)
      (by rw [Measure.prod_restrict]; exact (ae_restrict_mem (hUm.prod hUm)).mono fun p hp => hpt p.1 hp.1 p.2 hp.2)
    dsimp only [Pi.add_apply] at h1
    rw [MeasureTheory.integral_add hnear_int hquad_int,
      MeasureTheory.integral_prod _ hnear_int, MeasureTheory.integral_prod _ hquad_int] at h1
    refine h1.trans_eq ?_
    congr 1
    · refine MeasureTheory.setIntegral_congr_fun hUm fun u _ => ?_
      have hrew : (fun v => if |v - u| ≤ 1 then (1 / (1 + ω_m * |v - u|)) * (f u * f v) else 0) =
          (Set.Icc (u - 1) (u + 1)).indicator (fun v => (1 / (1 + ω_m * |v - u|)) * (f u * f v)) := by
        ext v; by_cases h : v ∈ Set.Icc (u - 1) (u + 1)
        · have ha : |v - u| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
          simp [Set.indicator_of_mem h, ha]
        · have ha : ¬(|v - u| ≤ 1) := fun h1 => h ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
          simp [Set.indicator_of_notMem h, ha]
      rw [hrew, MeasureTheory.setIntegral_indicator measurableSet_Icc]
    · simp_rw [MeasureTheory.integral_const_mul]
  let J : ℝ → ℝ := fun Δ => (1 / T₀) * ∫ u in Set.Icc T₀ (2 * T₀) ∩ U ∩ (fun x => x + Δ) ⁻¹' U, f u * f (u + Δ)
  have hnear' : (1 / T₀) * ∫ u in U, ∫ v in U ∩ Set.Icc (u - 1) (u + 1), (1 / (1 + ω_m * |v - u|)) * (f u * f v) =
      2 * ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * J Δ := by
    rw [hnear, ← mul_assoc, mul_comm (1 / T₀) 2, mul_assoc]
    congr 1; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun Δ hΔ => ?_
    rw [Set.uIcc_of_le zero_le_one] at hΔ; dsimp only [J]; rw [abs_of_nonneg hΔ.1]; ring
  have hJ_int : IntervalIntegrable J volume 0 1 := by
    have hQ_m := shift_prod_integrable hT₀ hUm hUsub hf (K := fun _ => (1 : ℝ)) continuous_const
    simp only [one_mul] at hQ_m
    have hi0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ((hQ_m.integral_prod_right).const_mul (1 / T₀))
    refine hi0.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono fun Δ _ => ?_)
    dsimp only [J]; congr 1
    rw [Set.inter_eq_right.mpr hUsub, ← MeasureTheory.setIntegral_indicator ((measurable_add_const Δ) hUm)]
    exact MeasureTheory.setIntegral_congr_fun hUm fun u _ => by by_cases h : u + Δ ∈ U <;> simp [Set.indicator, h]
  have hU_m1 : ∀ Δ, MeasurableSet (Set.Icc T₀ (2 * T₀) ∩ U ∩ (fun x => x + Δ) ⁻¹' U) := fun Δ =>
    (measurableSet_Icc.inter hUm).inter ((measurable_add_const Δ) hUm)
  have hJnn_all : ∀ Δ, 0 ≤ J Δ := fun Δ => mul_nonneg (by positivity)
    (MeasureTheory.setIntegral_nonneg (hU_m1 Δ) fun u _ => mul_nonneg (hf_nn u) (hf_nn (u + Δ)))
  have hKJ_int : IntervalIntegrable (fun Δ => (1 / (1 + ω_m * Δ)) * J Δ) volume 0 1 := by
    have hi_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hJ_int
    have hK_on : ContinuousOn (fun Δ : ℝ => (1 : ℝ) / (1 + ω_m * Δ)) (Set.Icc 0 1) :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun Δ hΔ => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith) hΔ.1))
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hi_on.mono' (((hK_on.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
        hi_on.aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with Δ hΔ
    have hden : 0 < 1 + ω_m * Δ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith) hΔ.1.le)
    have hle1 : (1 : ℝ) / (1 + ω_m * Δ) ≤ 1 := (div_le_one hden).mpr (by linarith [mul_nonneg (by linarith : 0 ≤ ω_m) hΔ.1.le])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos one_pos hden), abs_of_nonneg (hJnn_all Δ)]
    exact mul_le_of_le_one_left (hJnn_all Δ) hle1
  have hJ_le : (66 / ω_m) * ∫ Δ in (0 : ℝ)..1, J Δ ≤ 264 * ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * J Δ := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one (hJ_int.const_mul _) (hKJ_int.const_mul _) fun Δ hΔ => ?_
    have hden : 0 < 1 + ω_m * Δ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by linarith) hΔ.1)
    have hcoef : 66 / ω_m ≤ 264 * (1 / (1 + ω_m * Δ)) := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) hden]; nlinarith [hΔ.1, hΔ.2, hω]
    exact (mul_le_mul_of_nonneg_right hcoef (hJnn_all Δ)).trans_eq (by ring)
  set I_KJ : ℝ := ∫ Δ in (0 : ℝ)..1, (1 / (1 + ω_m * Δ)) * J Δ
  calc (1 / T₀) * ∫ u in U, ∫ v in U, f u * f v / ((1 + (u - v) ^ 2) * (1 + ω_m * |u - v|))
      ≤ (1 / T₀) * ((∫ u in U, ∫ v in U ∩ Set.Icc (u - 1) (u + 1), (1 / (1 + ω_m * |v - u|)) * (f u * f v)) +
          (1 / ω_m) * (∫ u in U, ∫ v in U, f u * f v / (1 + (u - v) ^ 2))) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ = 2 * I_KJ + (1 / ω_m) * ((1 / T₀) * ∫ u in U, ∫ v in U, f u * f v / (1 + (u - v) ^ 2)) := by
        rw [mul_add, hnear', mul_left_comm (1 / T₀) (1 / ω_m)]
    _ ≤ 2 * I_KJ + (1 / ω_m) * (66 * ∫ Δ in (0 : ℝ)..1, J Δ) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hquad (by positivity))
    _ ≤ 2 * I_KJ + 264 * I_KJ := by
        rw [show (1 / ω_m) * (66 * ∫ Δ in (0 : ℝ)..1, J Δ) = (66 / ω_m) * ∫ Δ in (0 : ℝ)..1, J Δ by ring]
        exact add_le_add le_rfl hJ_le
    _ = 266 * I_KJ := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `double_integral_quad_kernel_le_two_point` instantiates cleanly on `U = ∅`. -/
example :
    (1 / (32 : ℝ)) * ∫ u in (∅ : Set ℝ), ∫ v in (∅ : Set ℝ), (1 : ℝ) * 1 / (1 + (u - v) ^ 2) ≤
      66 * ∫ Δ in (0 : ℝ)..1,
        (1 / (32 : ℝ)) * ∫ _u in Set.Icc (32 : ℝ) (2 * 32) ∩ ∅ ∩ (fun x => x + Δ) ⁻¹' ∅, (1 : ℝ) * 1 :=
  double_integral_quad_kernel_le_two_point (by norm_num) MeasurableSet.empty (Set.empty_subset _)
    continuousOn_const (fun _ => zero_le_one)

end ZeroHardGapAH.PerfBoxBridges
