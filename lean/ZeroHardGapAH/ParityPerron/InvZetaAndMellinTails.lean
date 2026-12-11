/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.ExactMellinPerron
import ZeroHardGapAH.PureAHBase.P1_DefsAndTheta
import HardGapBarrier1.HadamardBFH.T2A_BFHLemma21
import HardGapBarrier1.HadamardBFH.T2A_GoldenCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Holomorphic `invZeta` & Mellin Ray/Vertical `L²` Tails

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. **Holomorphic `invZeta` on `{Re(s) > 1/2}` & Zero-Hard-Gap RH-Only Bound**
   (`invZeta`, `invZeta_eq_inv`, `hasDerivAt_invZeta_one`, `differentiableOn_invZeta_half_gt`,
   `norm_invZeta_ge_half_add_le`):
   Proves `HasDerivAt invZeta 1 1` from `riemannZeta_residue_one` and derives the zero-Hard-Gap
   RH-only bound `‖invZeta (σ + i u)‖ ≤ C(β₀) * (|u| + 2)^(1/32)` for ALL `σ ≥ 1/2 + β₀` via
   `HardGapBarrier1.HadamardBFH.bfh_lemma21` at fixed constant `x₀ = exp (max 64 (4 / β₀))`.
2. **Mellin Tail Decay on `Re(s) = 5/4`** (`mellin_tail_ray_bound`):
   Pointwise `O(e^{(5/4) b} Δ / (r² d²))` bound on any ray `S ⊆ {u | d ≤ |u - t|}`.
3. **Vertical Mellin `L²` Plancherel Bound** (`vertical_mellin_l2_le`):
   Exact double-Plancherel `L²(t ∈ [0, T_U^*])` bound for any vertical line integral
   `(1 / (2π)) ∫_{u₁}^{u₂} f(u) K(t; σ + i u) du`.
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open ZeroHardGapAH.PureAHBase
open HardGapBarrier1
open HardGapBarrier1.HadamardBFH

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Holomorphic `invZeta` on `{Re(s) > 1/2}` & Zero-Hard-Gap RH-Only Bound -/

/-- Holomorphic continuation of `ζ(s)⁻¹` across the pole `s = 1` (`0` at `s = 1`, `(ζ s)⁻¹` elsewhere). -/
def invZeta (s : ℂ) : ℂ :=
  if s = 1 then 0 else (riemannZeta s)⁻¹

lemma invZeta_eq_inv {s : ℂ} (hs : s ≠ 1) : invZeta s = (riemannZeta s)⁻¹ :=
  ite_eq_right hs

/-- `invZeta` is complex-differentiable at `s = 1` with derivative `1`. -/
lemma hasDerivAt_invZeta_one : HasDerivAt invZeta 1 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hres := riemannZeta_residue_one
  have hinv := hres.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs
  rw [slope_def_field]
  simp only [invZeta, hs1, ↓reduceIte, sub_zero]
  rw [div_eq_mul_inv, ← mul_inv, mul_comm]

/-- Under `RiemannHypothesis`, `invZeta` is holomorphic on `{s : ℂ | 1/2 < s.re}`. -/
theorem differentiableOn_invZeta_half_gt (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ invZeta {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  intro s hs
  by_cases hs1 : s = 1
  · subst hs1; exact hasDerivAt_invZeta_one.differentiableAt.differentiableWithinAt
  · have hne : riemannZeta s ≠ 0 := by
      by_cases h1 : 1 ≤ s.re
      · exact riemannZeta_ne_zero_of_one_le_re h1
      · push Not at h1
        have hnot_half : s.re ≠ 1 / 2 := ne_of_gt hs
        have hnot_triv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
          rintro ⟨n, rfl⟩
          have hre : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
          change (1 / 2 : ℝ) < ((-2 : ℂ) * ((n : ℂ) + 1)).re at hs
          rw [hre] at hs
          linarith [Nat.cast_nonneg (α := ℝ) n]
        intro h0
        exact hnot_half (hRH s h0 hnot_triv hs1)
    have hdiff_inv : DifferentiableAt ℂ (fun z => (riemannZeta z)⁻¹) s :=
      (differentiableAt_riemannZeta hs1).inv hne
    have hloc : invZeta =ᶠ[𝓝 s] fun z => (riemannZeta z)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
      exact invZeta_eq_inv hz
    exact (hdiff_inv.congr_of_eventuallyEq hloc).differentiableWithinAt

/-- **Zero-Hard-Gap RH-Only Pointwise Bound on `‖invZeta (σ + i u)‖` (`σ ≥ 1/2 + β₀`):**
For ANY fixed `0 < β₀ ≤ 1/2`, under `RiemannHypothesis` alone (ZERO Hard-Gap!), there exists
`C_rh > 0` such that `‖invZeta (σ + i u)‖ ≤ C_rh * (|u| + 2)^(1/32)` for ALL `σ ≥ 1/2 + β₀` and ALL `u : ℝ`. -/
theorem norm_invZeta_ge_half_add_le (hRH : RiemannHypothesis) {β₀ : ℝ} (hβ₀ : 0 < β₀) (_hβ₁ : β₀ ≤ 1 / 2) :
    ∃ C_rh : ℝ, 0 < C_rh ∧
      ∀ {σ u : ℝ}, 1 / 2 + β₀ ≤ σ →
        ‖invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤ C_rh * (|u| + 2) ^ (1 / 32 : ℝ) := by
  obtain ⟨C_BFH, hC_BFH, hbfh⟩ := bfh_lemma21 (lam_min := 1) one_pos
  set L₀ : ℝ := max 64 (4 / β₀)
  set x₀ : ℝ := Real.exp L₀
  have hL₀_ge64 : 64 ≤ L₀ := le_max_left _ _
  have hL₀_ge4β : 4 / β₀ ≤ L₀ := le_max_right _ _
  have hx₀_ge2 : 2 ≤ x₀ := by
    have h1 : (65 : ℝ) ≤ Real.exp 64 := by linarith [Real.add_one_le_exp (64 : ℝ)]
    have h2 : Real.exp 64 ≤ x₀ := Real.exp_le_exp.mpr hL₀_ge64
    linarith
  have hlog_x₀ : Real.log x₀ = L₀ := Real.log_exp L₀
  set C_prime : ℝ := ∑ n ∈ Finset.Icc 2 ⌊x₀⌋₊,
    (|ArithmeticFunction.vonMangoldt n / Real.log n| / Real.sqrt n)
  have hprime_bd : ∀ {β t : ℝ}, β₀ ≤ β → β ≤ 3 / 2 → -ccPrimeSum x₀ (β * L₀) t ≤ C_prime := by
    intro β t hβlo _
    have hlam4 : 4 ≤ β * L₀ := by have := (div_le_iff₀ hβ₀).mp hL₀_ge4β; nlinarith
    have hlam_u : lambda_unit ≤ β * L₀ := by
      have h1 : lambda_unit ≤ Real.log 3 := by
        unfold lambda_unit
        rw [show (2 : ℝ) * Real.log Real.goldenRatio = Real.log (Real.goldenRatio ^ 2) by
          rw [Real.log_pow]; norm_num]
        have hgsq : Real.goldenRatio ^ 2 ≤ 3 := by
          rw [Real.goldenRatio_sq]; unfold Real.goldenRatio
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
        exact Real.log_le_log (by positivity) hgsq
      have h2 : Real.log 3 < 4 := by
        have hlt : (3 : ℝ) < Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
        have := Real.log_lt_log (by norm_num) hlt; rwa [Real.log_exp] at this
      linarith
    refine (neg_le_abs _).trans ?_
    unfold ccPrimeSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x₀ :=
      (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (⌊x₀⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hu0 : 0 < Real.log (n : ℝ) / Real.log x₀ := by
      rw [hlog_x₀]; exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) (by linarith)
    have hu1 : Real.log (n : ℝ) / Real.log x₀ ≤ 1 := by
      rw [div_le_one (by rw [hlog_x₀]; linarith)]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hnx
    have hw_nn := w_lambda_nonneg (by linarith : 0 < β * L₀) hu0 hu1
    have hw_le1 := w_lambda_le_one_of_ge_lambda_unit hlam_u hu0 hu1
    rw [abs_mul, abs_mul, abs_div (Real.cos _), abs_of_nonneg hw_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hcos : |Real.cos (t * Real.log (n : ℝ))| ≤ 1 := Real.abs_cos_le_one _
    calc |ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)| *
          w_lambda (β * L₀) (Real.log (n : ℝ) / Real.log x₀) * (|Real.cos (t * Real.log (n : ℝ))| / Real.sqrt (n : ℝ))
        ≤ |ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)| * 1 * (1 / Real.sqrt (n : ℝ)) := by gcongr
      _ = |ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)| / Real.sqrt (n : ℝ) := by ring
  set T_c : ℝ := max 12 x₀
  let K_box : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
    (Set.Icc (1 / 2 + β₀) 2 ×ˢ Set.Icc (-T_c) T_c)
  have hK_comp : IsCompact K_box :=
    (isCompact_Icc.prod isCompact_Icc).image
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hK_sub : K_box ⊆ {s : ℂ | (1 / 2 : ℝ) < s.re} := by
    rintro s ⟨⟨σ, u⟩, ⟨hσ, _⟩, rfl⟩; simp; linarith [hσ.1]
  obtain ⟨M_c, hMc⟩ := hK_comp.exists_bound_of_continuousOn
    ((differentiableOn_invZeta_half_gt hRH).continuousOn.mono hK_sub)
  set C_rh : ℝ := max (max M_c 5) (Real.exp (C_prime + C_BFH))
  have hCrh_pos : 0 < C_rh := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨C_rh, hCrh_pos, ?_⟩
  intro σ u hσ
  have hge1 : (1 : ℝ) ≤ (|u| + 2) ^ (1 / 32 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg u]) (by norm_num)
  by_cases hσ2 : 2 ≤ σ
  · have hs1 : ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [invZeta_eq_inv hs1]
    have hbd := norm_inv_riemannZeta_le_five (s := (σ : ℂ) + (u : ℂ) * Complex.I) (by simp; linarith)
    exact (hbd.trans ((le_max_right M_c 5).trans (le_max_left _ _))).trans (le_mul_of_one_le_right hCrh_pos.le hge1)
  · push Not at hσ2
    by_cases hu_small : |u| ≤ T_c
    · have hmem : ((σ : ℂ) + (u : ℂ) * Complex.I) ∈ K_box :=
        ⟨(σ, u), ⟨⟨hσ, hσ2.le⟩, abs_le.mp hu_small⟩, rfl⟩
      exact ((hMc _ hmem).trans ((le_max_left M_c 5).trans (le_max_left _ _))).trans
        (le_mul_of_one_le_right hCrh_pos.le hge1)
    · push Not at hu_small
      set t : ℝ := |u|
      have ht12 : 12 ≤ t := le_trans (le_max_left _ _) hu_small.le
      have htx₀ : x₀ ≤ t := le_trans (le_max_right _ _) hu_small.le
      have hsymm : ‖invZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖ =
          ‖(riemannZeta (((1 / 2 + (σ - 1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ := by
        have hne1 : ((σ : ℂ) + (u : ℂ) * Complex.I) ≠ 1 := by
          intro h; have := congrArg Complex.im h; simp at this
          have ht0 : t = 0 := by dsimp [t]; rw [this, abs_zero]
          linarith [ht12]
        rw [invZeta_eq_inv hne1, norm_inv, norm_inv]
        congr 1
        by_cases hu0 : 0 ≤ u
        · have ht_eq : t = u := abs_of_nonneg hu0
          rw [ht_eq]; congr 1; apply Complex.ext <;> simp
        · push Not at hu0
          have ht_eq : t = -u := abs_of_neg hu0
          have hconj : ((σ : ℂ) + (u : ℂ) * Complex.I) =
              conj (((1 / 2 + (σ - 1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
            rw [ht_eq]; apply Complex.ext <;> simp
          rw [hconj, riemannZeta_conj, Complex.norm_conj]
      rw [hsymm, norm_inv]
      set β : ℝ := σ - 1 / 2
      have hβ_lo : β₀ ≤ β := by dsimp [β]; linarith
      have hβ_hi : β ≤ 3 / 2 := by dsimp [β]; linarith
      have hlam : 1 ≤ β * Real.log x₀ := by
        rw [hlog_x₀]; have := (div_le_iff₀ hβ₀).mp hL₀_ge4β; nlinarith
      have hlog_bd := hbfh hRH ht12 hx₀_ge2 htx₀ (lt_of_lt_of_le hβ₀ hβ_lo) hβ_hi hlam
      rw [hlog_x₀] at hlog_bd
      have hζ_ne : riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        have hne1 : (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 := by
          intro h; have := congrArg Complex.im h; simp at this; linarith
        by_cases h1 : 1 ≤ (1 / 2 + β : ℝ)
        · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
        · intro h0
          have hnot_triv : ¬ ∃ n : ℕ, (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I) = -2 * (n + 1) := by
            rintro ⟨n, h⟩
            have := congrArg Complex.im h; simp at this; linarith
          have hre := hRH _ h0 hnot_triv hne1
          simp at hre; linarith
      have hnorm_pos : 0 < ‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ :=
        inv_pos.mpr (norm_pos_iff.mpr hζ_ne)
      have hlog_1m : Real.log (1 / (1 - Real.exp (-(β * L₀)))) ≤ 1 := by
        have h4 : 4 ≤ β * L₀ := by have := (div_le_iff₀ hβ₀).mp hL₀_ge4β; nlinarith
        have hexp_le : Real.exp (-(β * L₀)) ≤ 1 / 2 := by
          have h1 : Real.exp (-(β * L₀)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
          have h2 : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
          exact h1.trans (by rw [Real.exp_neg, one_div]; exact inv_anti₀ two_pos h2)
        have hfrac : 1 / (1 - Real.exp (-(β * L₀))) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_log two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
          rwa [Real.log_exp] at this
        exact (Real.log_le_log (div_pos one_pos (by linarith)) hfrac).trans hlog2
      have hmain_log : (Real.log (t / (2 * Real.pi)) / L₀) * Real.log (1 / (1 - Real.exp (-(β * L₀)))) ≤
          (1 / 32 : ℝ) * Real.log (t + 2) := by
        have hlt_log : Real.log (t / (2 * Real.pi)) ≤ Real.log (t + 2) :=
          Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three])
        have hlog_nn : 0 ≤ Real.log (t / (2 * Real.pi)) :=
          Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith [Real.pi_lt_four]))
        have h1 := mul_le_of_le_one_right (div_nonneg hlog_nn (by linarith : (0 : ℝ) ≤ L₀)) hlog_1m
        have h2 : Real.log (t / (2 * Real.pi)) / L₀ ≤ Real.log (t + 2) / 64 :=
          (div_le_div_of_nonneg_right hlt_log (by linarith)).trans
            (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by norm_num) hL₀_ge64)
        have hlog_t2_nn : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
        linarith
      have htot_log : Real.log (‖riemannZeta (((1 / 2 + β : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖⁻¹) ≤
          (C_prime + C_BFH) + (1 / 32 : ℝ) * Real.log (t + 2) := by
        linarith [hprime_bd (t := t) hβ_lo hβ_hi]
      have hexp := Real.exp_le_exp.mpr htot_log
      rw [Real.exp_log hnorm_pos, Real.exp_add, mul_comm (1 / 32 : ℝ), ← Real.rpow_def_of_pos (by linarith)] at hexp
      exact hexp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ## 2. Mellin Tail Ray Bound on `Re(s) = 5/4` -/

private lemma integral_abs_ge_inv_pow3 {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun v : ℝ => |v| ^ (-3 : ℤ)) {v : ℝ | d ≤ |v|} volume ∧
    ∫ v in {v : ℝ | d ≤ |v|}, |v| ^ (-3 : ℤ) = 1 / d ^ 2 := by
  have hpos_int : IntegrableOn (fun v : ℝ => v ^ (-3 : ℝ)) (Set.Ioi d) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hd
  have hpos_eq : ∫ v in Set.Ioi d, v ^ (-3 : ℝ) = 1 / (2 * d ^ 2) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hd]
    have hpow : d ^ ((-3 : ℝ) + 1) = (d ^ 2)⁻¹ := by
      rw [show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hd.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow]; field_simp [hd.ne']; ring
  have hIci_int : IntegrableOn (fun v : ℝ => |v| ^ (-3 : ℤ)) (Set.Ici d) volume := by
    refine (hpos_int.congr_set_ae Ioi_ae_eq_Ici.symm).congr_fun (fun v hv => ?_) measurableSet_Ici
    dsimp only; rw [abs_of_pos (lt_of_lt_of_le hd hv), show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  have hIci_val : ∫ v in Set.Ici d, |v| ^ (-3 : ℤ) = 1 / (2 * d ^ 2) := by
    rw [MeasureTheory.setIntegral_congr_set Ioi_ae_eq_Ici.symm, ← hpos_eq]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    rw [abs_of_pos (lt_trans hd hv), show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  have hneg_map : Set.Iic (-d) = Neg.neg ⁻¹' Set.Ici d := by ext v; simp
  have hIic_int : IntegrableOn (fun v : ℝ => |v| ^ (-3 : ℤ)) (Set.Iic (-d)) volume := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ici d) (f := fun v : ℝ => |v| ^ (-3 : ℤ))
    have h2 := h1.mpr hIci_int; rw [← hneg_map] at h2
    exact h2.congr_fun (fun v _ => by simp) measurableSet_Iic
  have hIic_val : ∫ v in Set.Iic (-d), |v| ^ (-3 : ℤ) = 1 / (2 * d ^ 2) := by
    rw [hneg_map]
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun v : ℝ => |v| ^ (-3 : ℤ)) (Set.Ici d)
    simpa only [abs_neg, hIci_val] using h1
  have hset : {v : ℝ | d ≤ |v|} = Set.Ici d ∪ Set.Iic (-d) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs]
    constructor <;> rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hdisj : Disjoint (Set.Ici d) (Set.Iic (-d)) := by
    rw [Set.disjoint_left]; intro v h1 h2; simp only [Set.mem_Ici, Set.mem_Iic] at h1 h2; linarith
  rw [hset]
  refine ⟨hIci_int.union hIic_int, ?_⟩
  rw [MeasureTheory.setIntegral_union hdisj measurableSet_Iic hIci_int hIic_int, hIci_val, hIic_val]; ring

/-- Pointwise Mellin tail bound on `Re(s) = 5/4` for any measurable set `S ⊆ {u | d ≤ |u - t|}`. -/
theorem mellin_tail_ray_bound {Δ a b r t d : ℝ} (hΔ : 0 ≤ Δ) (hr : 0 < r) (h2r : 2 * r ≤ b - a)
    (hd : 0 < d) {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sep : ∀ u ∈ S, d ≤ |u - t|) :
    ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ u in S, (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      (5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * b)) *
        (1 / d ^ 2) := by
  have hab : a ≤ b := by linarith
  set C_tail : ℝ := 5 * (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * b))
  have hC_nn : 0 ≤ C_tail := by dsimp [C_tail]; positivity
  obtain ⟨h3_int, h3_val⟩ := integral_abs_ge_inv_pow3 hd
  have hsub : S ⊆ (fun u => u - t) ⁻¹' {v : ℝ | d ≤ |v|} := fun u hu => hS_sep u hu
  have h3_shift_int : IntegrableOn (fun u : ℝ => |u - t| ^ (-3 : ℤ))
      ((fun u => u - t) ⁻¹' {v : ℝ | d ≤ |v|}) volume :=
    ((measurePreserving_sub_right (volume : Measure ℝ) t).integrableOn_comp_preimage
      (MeasurableEquiv.subRight t).measurableEmbedding).mpr h3_int
  have h3_shift_val : ∫ u in (fun u => u - t) ⁻¹' {v : ℝ | d ≤ |v|}, |u - t| ^ (-3 : ℤ) = 1 / d ^ 2 := by
    rw [← h3_val]
    exact (measurePreserving_sub_right (volume : Measure ℝ) t).setIntegral_preimage_emb
      (MeasurableEquiv.subRight t).measurableEmbedding (fun v : ℝ => |v| ^ (-3 : ℤ)) _
  have hpt : ∀ u ∈ S,
      ‖(riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        C_tail * |u - t| ^ (-3 : ℤ) := by
    intro u hu
    have hsep : d ≤ |u - t| := hS_sep u hu
    have hne : (((5 / 4 : ℂ) + (u : ℂ) * Complex.I)).im ≠ t := by
      simp only [Complex.add_im, Complex.div_ofNat_im, Complex.im_ofNat, zero_div,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, zero_add]
      intro h; rw [h, sub_self, abs_zero] at hsep; linarith
    have hz := norm_inv_riemannZeta_le_five (s := (5 / 4 : ℂ) + (u : ℂ) * Complex.I) (by simp)
    have hE := norm_shortIntervalDiffFactor_le_length hΔ ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)
    have hre : ((5 / 4 : ℂ) + (u : ℂ) * Complex.I).re = 5 / 4 := by simp
    rw [hre, max_eq_right (Real.one_le_exp (by positivity))] at hE
    have hΦ := norm_bumpMellinTransform_macroBump_ibp3_le (a := a) (b := b) (r := r) (t := t) hr h2r hne
    have him : ((5 / 4 : ℂ) + (u : ℂ) * Complex.I).im = u := by simp
    rw [hre, him, max_eq_right (Real.exp_le_exp.mpr (by linarith))] at hΦ
    rw [norm_mul, shortIntervalMellinKernel, norm_mul]
    calc ‖(riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹‖ *
          (‖shortIntervalDiffFactor Δ ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ *
            ‖bumpMellinTransform a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖)
        ≤ 5 * ((Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * b) / |u - t| ^ 3)) := by
          gcongr
      _ = C_tail * |u - t| ^ (-3 : ℤ) := by
          dsimp only [C_tail]
          rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast]; ring
  have hint_S : IntegrableOn (fun u : ℝ => (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
      shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) S volume := by
    have h54 : ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) := by push_cast; rfl
    have hK_int : Integrable (fun u : ℝ =>
        shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)) volume := by
      simpa only [h54] using integrable_shortIntervalMellinKernel_macroBump (Δ := Δ) (a := a) (b := b) (r := r) (t := t)
        (σ := 5 / 4) hΔ hr h2r
    have hζ_cont : Continuous (fun u : ℝ => (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹) := by
      refine Continuous.inv₀ ?_ fun u => riemannZeta_ne_zero_of_one_le_re (by simp; norm_num)
      refine continuous_iff_continuousAt.mpr fun u => ?_
      have hs1 : ((5 / 4 : ℂ) + (u : ℂ) * Complex.I) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hs1).continuousAt
        ((by fun_prop : Continuous (fun u : ℝ => (5 / 4 : ℂ) + (u : ℂ) * Complex.I)).continuousAt)
    exact (hK_int.norm.const_mul 5).mono' (hζ_cont.aestronglyMeasurable.mul hK_int.aestronglyMeasurable)
      (Eventually.of_forall fun u => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_inv_riemannZeta_le_five (by simp)) (norm_nonneg _))
      |>.integrableOn
  rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc (1 / (2 * Real.pi)) * ‖∫ u in S, _‖
      ≤ (1 / (2 * Real.pi)) * ∫ u in S, ‖(riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          shortIntervalMellinKernel Δ a b (macroBump a b r) t ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ :=
        mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ∫ u in S, C_tail * |u - t| ^ (-3 : ℤ) :=
        mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_on hint_S.norm
          ((h3_shift_int.mono_set hsub).const_mul C_tail) hS_meas hpt) (by positivity)
    _ = (1 / (2 * Real.pi)) * (C_tail * ∫ u in S, |u - t| ^ (-3 : ℤ)) := by
        rw [MeasureTheory.integral_const_mul]
    _ ≤ (1 / (2 * Real.pi)) * (C_tail * (1 / d ^ 2)) := by
        rw [← h3_shift_val]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (MeasureTheory.setIntegral_mono_set h3_shift_int (Eventually.of_forall fun _ => by positivity)
            (Eventually.of_forall hsub)) hC_nn) (by positivity)
    _ = (5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * Δ) * Δ) * ((120 / r ^ 2) * Real.exp ((5 / 4) * b)) * (1 / d ^ 2) := by
        dsimp only [C_tail]; ring

/-! ## 3. Double-Plancherel Vertical Line L² Bound & Central Shift `[-T₀, T₀]` -/

set_option maxHeartbeats 400000 in
/-- **Double-Plancherel Vertical Line L² Bound (`vertical_mellin_l2_le`):**
For ANY vertical line `σ : ℝ`, interval `[u₁, u₂]`, bounded continuous `f : ℝ → ℂ` on `[u₁, u₂]`,
and any `[0, T_U_star]`:
`∫ t in 0..T_U_star, ‖(1 / (2π)) ∫ u in u₁..u₂, f u * shortIntervalMellinKernel Δ a b (macroBump a b r) t (σ + i u)‖²`
`≤ max (e^{2 σ a}) (e^{2 σ b}) * ∫ u in u₁..u₂, ‖f u‖² * ‖shortIntervalDiffFactor Δ (σ + i u)‖²`! -/
theorem vertical_mellin_l2_le {Δ a b r σ u₁ u₂ T_U_star : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ b - a)
    (hu : u₁ ≤ u₂) (hTU : 0 ≤ T_U_star) {f : ℝ → ℂ} (hf_cont : ContinuousOn f (Set.Icc u₁ u₂)) :
    ∫ t in (0 : ℝ)..T_U_star,
        ‖(1 / (2 * Real.pi) : ℂ) *
          ∫ u in u₁..u₂, f u *
            shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 ≤
      max (Real.exp (2 * σ * a)) (Real.exp (2 * σ * b)) *
        ∫ u in u₁..u₂, ‖f u‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by
  have hab : a ≤ b := by linarith
  let g : ℝ → ℂ := fun u => f u * shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)
  have hg_cont : ContinuousOn g (Set.Icc u₁ u₂) := by
    refine hf_cont.mul ?_
    have hE := (differentiable_shortIntervalDiffFactor Δ).continuous
    exact (hE.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn
  -- Define `G(y) = (1/(2π)) * φ(y) * e^{σ y} * ∫_{u₁}^{u₂} g(u) e^{i u y} du` and swap by Fubini!
  let G : ℝ → ℂ := fun y => (1 / (2 * Real.pi) : ℂ) * (macroBump a b r y : ℂ) *
    Complex.exp ((σ : ℂ) * (y : ℂ)) * ∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))
  have hfub : ∀ t : ℝ,
      (1 / (2 * Real.pi) : ℂ) *
          ∫ u in u₁..u₂, f u * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I) =
        ∫ y in a..b, G y * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) := by
    intro t
    dsimp only [G]
    have hpull : ∫ y in a..b,
          ((1 / (2 * Real.pi) : ℂ) * (macroBump a b r y : ℂ) * Complex.exp ((σ : ℂ) * (y : ℂ)) *
            ∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) *
          Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) =
        (1 / (2 * Real.pi) : ℂ) * ∫ y in a..b,
          (macroBump a b r y : ℂ) * Complex.exp ((σ : ℂ) * (y : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) *
          ∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [hpull]; congr 1
    let H : ℝ × ℝ → ℂ := fun p =>
      g p.1 * (macroBump a b r p.2 : ℂ) *
        Complex.exp ((((σ : ℂ) + (p.1 : ℂ) * Complex.I) - (t : ℂ) * Complex.I) * (p.2 : ℂ))
    have hH_cont : ContinuousOn H (Set.Icc u₁ u₂ ×ˢ Set.Icc a b) := by
      refine ((hg_cont.comp continuousOn_fst (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc u₁ u₂ ×ˢ Set.Icc a b) => hp.1)).mul
        ((Complex.continuous_ofReal.comp ((continuous_macroBump hr h2r).comp continuous_snd)).continuousOn)).mul ?_
      have hc : Continuous (fun p : ℝ × ℝ => Complex.exp ((((σ : ℂ) + (p.1 : ℂ) * Complex.I) - (t : ℂ) * Complex.I) * (p.2 : ℂ))) := by fun_prop
      exact hc.continuousOn
    obtain ⟨M_H, hMH⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH_cont
    have hH_int : Integrable H ((volume.restrict (Set.Ioc u₁ u₂)).prod (volume.restrict (Set.Ioc a b))) := by
      have hconst : Integrable (fun _ : ℝ × ℝ => M_H * (1 : ℝ))
          ((volume.restrict (Set.Ioc u₁ u₂)).prod (volume.restrict (Set.Ioc a b))) :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_H)).mul_prod
          (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
      refine hconst.mono' ?_ ?_
      · rw [Measure.prod_restrict]
        exact (hH_cont.mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).aestronglyMeasurable
          (measurableSet_Ioc.prod measurableSet_Ioc)
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        simpa only [mul_one] using hMH p ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
    rw [intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le hab]
    have hlhs : ∫ u in Set.Ioc u₁ u₂, f u * shortIntervalMellinKernel Δ a b (macroBump a b r) t ((σ : ℂ) + (u : ℂ) * Complex.I) =
        ∫ u in Set.Ioc u₁ u₂, ∫ y in Set.Ioc a b, H (u, y) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      unfold shortIntervalMellinKernel bumpMellinTransform
      rw [← mul_assoc, intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => by dsimp only [H, g]; ring
    have hrhs : ∫ y in Set.Ioc a b,
          (macroBump a b r y : ℂ) * Complex.exp ((σ : ℂ) * (y : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) *
          ∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) =
        ∫ y in Set.Ioc a b, ∫ u in Set.Ioc u₁ u₂, H (u, y) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
      rw [intervalIntegral.integral_of_le hu, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
      dsimp only [H]
      have hexp : Complex.exp ((σ : ℂ) * (y : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) *
            Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) =
          Complex.exp ((((σ : ℂ) + (u : ℂ) * Complex.I) - (t : ℂ) * Complex.I) * (y : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      calc (macroBump a b r y : ℂ) * Complex.exp ((σ : ℂ) * (y : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) *
            (g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)))
          = g u * (macroBump a b r y : ℂ) * (Complex.exp ((σ : ℂ) * (y : ℂ)) *
              Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ))) * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) := by ring
        _ = g u * (macroBump a b r y : ℂ) *
              Complex.exp ((((σ : ℂ) + (u : ℂ) * Complex.I) - (t : ℂ) * Complex.I) * (y : ℂ)) := by rw [hexp]
    rw [hlhs, hrhs, MeasureTheory.integral_integral_swap hH_int]
  simp_rw [hfub]
  -- 1st Plancherel (in `t` on `[0, T_U_star]`)!
  obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hG_cont : Continuous G := by
    have hint_c : Continuous (fun y : ℝ => ∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) := by
      refine continuous_iff_continuousAt.mpr fun y₀ => ?_
      have hrew : ∀ y : ℝ, ∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) =
          ∫ u in Set.Icc u₁ u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) := fun y => by
        rw [intervalIntegral.integral_of_le hu, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      simp_rw [hrew]
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => max M_g 0)
        (Eventually.of_forall fun y =>
          (hg_cont.aestronglyMeasurable measurableSet_Icc).mul (by fun_prop))
        (Eventually.of_forall fun y => by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu'
          rw [norm_mul, show Complex.I * (u : ℂ) * (y : ℂ) = ((u * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          exact (hMg u hu').trans (le_max_left _ _))
        (integrableOn_const (hs := by simp [Real.volume_Icc]))
        (Eventually.of_forall fun u => (continuous_const.mul (by fun_prop)).continuousAt)
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_macroBump hr h2r))).mul (by fun_prop)).mul hint_c
  obtain ⟨M_G, hMG⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG_cont.continuousOn (s := Set.Icc a b))
  have hpl1 := exact_plancherel_interval_le (a := a) (b := b) (c := 0) (d := T_U_star) hab hTU
    (le_trans (norm_nonneg _) (hMG a ⟨le_rfl, hab⟩))
    hG_cont.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono fun y hy => hMG y hy)
  -- Pull out `φ(y)² ≤ 1` and `e^{2 σ y} ≤ max (e^{2 σ a}) (e^{2 σ b})`, then apply 2nd Plancherel (in `y` on `[a, b]`)!
  have hG_bd : ∫ y in a..b, ‖G y‖ ^ 2 ≤
      (1 / (2 * Real.pi)) ^ 2 * max (Real.exp (2 * σ * a)) (Real.exp (2 * σ * b)) *
        ∫ y in a..b, ‖∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))‖ ^ 2 := by
    have hcont_in : Continuous (fun y : ℝ => ∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))) := by
      refine continuous_iff_continuousAt.mpr fun y₀ => ?_
      have hrew : ∀ y : ℝ, ∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) =
          ∫ u in Set.Icc u₁ u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ)) := fun y => by
        rw [intervalIntegral.integral_of_le hu, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      simp_rw [hrew]
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => max M_g 0)
        (Eventually.of_forall fun y => (hg_cont.aestronglyMeasurable measurableSet_Icc).mul (by fun_prop))
        (Eventually.of_forall fun y => by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu'
          rw [norm_mul, show Complex.I * (u : ℂ) * (y : ℂ) = ((u * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          exact (hMg u hu').trans (le_max_left _ _))
        (integrableOn_const (hs := by simp [Real.volume_Icc]))
        (Eventually.of_forall fun u => (continuous_const.mul (by fun_prop)).continuousAt)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ((hG_cont.norm.pow 2).intervalIntegrable a b)
      (((hcont_in.norm.pow 2).intervalIntegrable a b).const_mul _) fun y hy => ?_
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow,
        norm_div, norm_one, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_exp, show ((σ : ℂ) * (y : ℂ)).re = σ * y by simp,
        sq_abs, ← Real.exp_nat_mul]
    have hmb := macroBump_bounds (a := a) (b := b) (r := r) (y := y) hr h2r
    have hφ2 : (macroBump a b r y) ^ 2 ≤ 1 := by nlinarith [hmb.1, hmb.2]
    have hexp : Real.exp (2 * (σ * y)) ≤ max (Real.exp (2 * σ * a)) (Real.exp (2 * σ * b)) := by
      have hrw : 2 * (σ * y) = 2 * σ * y := by ring
      rw [hrw]
      by_cases hσ : 0 ≤ σ
      · exact (Real.exp_le_exp.mpr (by nlinarith [hy.2])).trans (le_max_right _ _)
      · exact (Real.exp_le_exp.mpr (by nlinarith [hy.1])).trans (le_max_left _ _)
    calc (1 / (2 * Real.pi)) ^ 2 * (macroBump a b r y) ^ 2 * Real.exp (2 * (σ * y)) *
          ‖∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))‖ ^ 2
        ≤ (1 / (2 * Real.pi)) ^ 2 * 1 * max (Real.exp (2 * σ * a)) (Real.exp (2 * σ * b)) *
          ‖∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))‖ ^ 2 := by gcongr
      _ = (1 / (2 * Real.pi)) ^ 2 * max (Real.exp (2 * σ * a)) (Real.exp (2 * σ * b)) *
          ‖∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))‖ ^ 2 := by ring
  -- 2nd Plancherel (in `y` on `[a, b]` for `u ↦ g u`, flipping sign `y → -y`)!
  have hpl2 : ∫ y in a..b, ‖∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))‖ ^ 2 ≤
      2 * Real.pi * ∫ u in u₁..u₂, ‖g u‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ => ‖∫ u in u₁..u₂, g u * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))‖ ^ 2)
      (a := a) (b := b)
    have hrew : ∫ y in a..b, ‖∫ u in u₁..u₂, g u * Complex.exp (Complex.I * (u : ℂ) * (y : ℂ))‖ ^ 2 =
        ∫ y in (-b)..(-a), ‖∫ u in u₁..u₂, g u * Complex.exp (-(Complex.I * (y : ℂ) * (u : ℂ)))‖ ^ 2 := by
      have harg : ∀ y u : ℝ, Complex.I * (u : ℂ) * (y : ℂ) = -(Complex.I * ((-y : ℝ) : ℂ) * (u : ℂ)) :=
        fun y u => by push_cast; ring
      refine (intervalIntegral.integral_congr fun y _ => congrArg (fun w : ℂ => ‖w‖ ^ 2)
        (intervalIntegral.integral_congr fun u _ => by rw [harg])).trans hcomp
    rw [hrew]
    exact exact_plancherel_interval_le (a := u₁) (b := u₂) (c := -b) (d := -a) hu (by linarith)
      (le_max_right M_g 0) (hg_cont.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu' => (hMg u hu').trans (le_max_left _ _))
  have hnorm_g : ∫ u in u₁..u₂, ‖g u‖ ^ 2 =
      ∫ u in u₁..u₂, ‖f u‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 :=
    intervalIntegral.integral_congr fun u _ => by dsimp only [g]; rw [norm_mul, mul_pow]
  rw [hnorm_g] at hpl2
  calc ∫ t in (0 : ℝ)..T_U_star, ‖∫ y in a..b, G y * Complex.exp (-(Complex.I * (t : ℂ) * (y : ℂ)))‖ ^ 2
      ≤ 2 * Real.pi * ∫ y in a..b, ‖G y‖ ^ 2 := hpl1
    _ ≤ 2 * Real.pi * ((1 / (2 * Real.pi)) ^ 2 * max (Real.exp (2 * σ * a)) (Real.exp (2 * σ * b)) *
          (2 * Real.pi * ∫ u in u₁..u₂, ‖f u‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hG_bd.trans (mul_le_mul_of_nonneg_left hpl2 (by positivity))) (by positivity)
    _ = max (Real.exp (2 * σ * a)) (Real.exp (2 * σ * b)) *
          ∫ u in u₁..u₂, ‖f u‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 := by
        have hpi : 2 * Real.pi * ((1 / (2 * Real.pi)) ^ 2 * (2 * Real.pi)) = 1 := by
          field_simp [Real.pi_ne_zero]
        set Iu := ∫ u in u₁..u₂, ‖f u‖ ^ 2 * ‖shortIntervalDiffFactor Δ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2
        set M := max (Real.exp (2 * σ * a)) (Real.exp (2 * σ * b))
        calc 2 * Real.pi * ((1 / (2 * Real.pi)) ^ 2 * M * (2 * Real.pi * Iu))
            = (2 * Real.pi * ((1 / (2 * Real.pi)) ^ 2 * (2 * Real.pi))) * (M * Iu) := by ring
          _ = M * Iu := by rw [hpi, one_mul]


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `hasDerivAt_invZeta_one` and `mellin_tail_ray_bound` on `{u | 10 ≤ |u - 20|}`. -/
example :
    HasDerivAt invZeta 1 1 ∧
    ‖(1 / (2 * Real.pi) : ℂ) *
        ∫ u in {u : ℝ | (10 : ℝ) ≤ |u - 20|}, (riemannZeta ((5 / 4 : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          shortIntervalMellinKernel (1 / 10) 0 1 (macroBump 0 1 (1 / 4)) 20 ((5 / 4 : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      (5 / (2 * Real.pi)) * (Real.exp ((5 / 4) * (1 / 10)) * (1 / 10)) *
        ((120 / (1 / 4 : ℝ) ^ 2) * Real.exp ((5 / 4) * 1)) * (1 / (10 : ℝ) ^ 2) :=
  ⟨hasDerivAt_invZeta_one,
   mellin_tail_ray_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable) (fun _ hu => hu)⟩

end ZeroHardGapAH.ParityPerron
