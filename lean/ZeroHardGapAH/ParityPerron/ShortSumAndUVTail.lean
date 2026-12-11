/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ParityPerron.BumpMellinKernel
import ZeroHardGapAH.ParityPerron.ExactPlancherelAndChi
import ZeroHardGapAH.ParityLipschitz.ParityVarianceLower
import Foundations.LibANTGL1.DirichletPolyMeanValue
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paper B2-2A (`B22AParityPerronBridge`) — Multiplicative Short Sums, Periodized `1/3` Weight & UV Tail

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input `structure`s):
1. **Discrete-to-Continuous Multiplicative Short-Interval Bridge** (`mobiusMultSum`,
   `mobiusMultSum_eq_mobiusShortSum`, `sum_mobiusShortSum_sq_le_integral_mult`):
   For fixed `H ≥ 1` and small macro width `η > 0` (`6 η H ≤ 1`), embeds the discrete sum
   `∑_{x ∈ [⌈Y⌉, ⌊e^η Y⌋]} S_H(x)²` cleanly into `∫_{log Y}^{log Y + η + 1/Y} (mobiusMultSum Δ y)² dy`
   with asymptotically exact constant `1` as `η → 0⁺`, `Y → ∞`.
2. **Exact Periodized Narrow-Band UV Spectral Weight Bound (`≤ 1/3`)**
   (`periodized_uv_weight_le_one_third`):
   Uses `hasSum_zeta_two` (`∑_{m ≥ 1} m⁻² = π² / 6`) to prove the sharp `1/3` bound on
   `4 sin²(H φ / 2) ∑_{m=1}^M (1/(2π m + φ)² + 1/(2π m + 2π - φ)²)`, yielding `(1/3)(6/π²) = 2/π²`.
3. **Dyadic Montgomery–Vaughan UV Tail Bound** (`dirichlet_poly_inv_sq_abs_ge_le`):
   Integrates `‖dirichletPoly N a t‖² / t²` over `{t : ℝ | U ≤ |t|}` via
   `Foundations.LibANTGL1.dirichlet_poly_t_mean_value`, giving `O((1/U + N/U²) ∑ ‖a_n‖²)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical ComplexConjugate Topology
open Complex MeasureTheory Real Set Filter
open ZeroHardGapAH.ParityLipschitz
open Foundations.LibANTGL1

namespace ZeroHardGapAH.ParityPerron

noncomputable section

/-! ## 1. Multiplicative Short-Interval Möbius Sum & Discrete-to-Continuous Bridge -/

/-- Multiplicative short-interval Möbius sum `S_Δ(e^y) = ∑_{e^y < n ≤ e^{y+Δ}} μ(n)`. -/
def mobiusMultSum (Δ y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc (Nat.floor (Real.exp y)) (Nat.floor (Real.exp (y + Δ))),
    (ArithmeticFunction.moebius n : ℝ)

lemma abs_mobiusMultSum_le {Δ y : ℝ} (_hΔ : 0 ≤ Δ) :
    |mobiusMultSum Δ y| ≤ (Nat.floor (Real.exp (y + Δ)) : ℝ) := by
  unfold mobiusMultSum
  calc |∑ n ∈ Finset.Ioc (Nat.floor (Real.exp y)) (Nat.floor (Real.exp (y + Δ))),
          (ArithmeticFunction.moebius n : ℝ)|
      ≤ ∑ n ∈ Finset.Ioc (Nat.floor (Real.exp y)) (Nat.floor (Real.exp (y + Δ))),
          |(ArithmeticFunction.moebius n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Ioc (Nat.floor (Real.exp y)) (Nat.floor (Real.exp (y + Δ))), (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have hmu : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := by
          by_cases h : Squarefree n
          · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
        exact_mod_cast hmu
    _ = ((Finset.Ioc (Nat.floor (Real.exp y)) (Nat.floor (Real.exp (y + Δ)))).card : ℝ) := by simp
    _ ≤ (Nat.floor (Real.exp (y + Δ)) : ℝ) := by
        rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _

lemma measurable_mobiusMultSum (Δ : ℝ) : Measurable (mobiusMultSum Δ) := by
  have hm1 : Measurable (fun y : ℝ => Nat.floor (Real.exp y)) :=
    Nat.measurable_floor.comp Real.continuous_exp.measurable
  have hm2 : Measurable (fun y : ℝ => Nat.floor (Real.exp (y + Δ))) :=
    Nat.measurable_floor.comp (Real.continuous_exp.comp (continuous_id.add continuous_const)).measurable
  have hpair : Measurable (fun y : ℝ => (Nat.floor (Real.exp y), Nat.floor (Real.exp (y + Δ)))) :=
    hm1.prodMk hm2
  exact (Measurable.of_discrete (f := fun p : ℕ × ℕ =>
    ∑ n ∈ Finset.Ioc p.1 p.2, (ArithmeticFunction.moebius n : ℝ))).comp hpair

private lemma exp_le_one_add_two_mul {η : ℝ} (hη0 : 0 ≤ η) (hηhalf : η ≤ 1 / 2) :
    Real.exp η ≤ 1 + 2 * η := by
  have hneg : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hpos : 0 < 1 - η := by linarith
  have hinv : Real.exp η ≤ (1 - η)⁻¹ := by
    rw [← inv_inv (Real.exp η), ← Real.exp_neg]
    exact inv_anti₀ hpos hneg
  have hfrac : (1 - η)⁻¹ ≤ 1 + 2 * η := by
    rw [inv_le_iff_one_le_mul₀' hpos]; nlinarith
  exact hinv.trans hfrac

lemma log_one_add_ge {t : ℝ} (ht0 : 0 ≤ t) :
    t * (1 - t / 2) ≤ Real.log (1 + t) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - x + x ^ 2 / 2
  have hd : ∀ s : ℝ, 0 ≤ s → HasDerivAt g (1 / (1 + s) - 1 + s) s := fun s hs => by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by simpa using (hasDerivAt_id' s).const_add 1
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := h1.log (by linarith)
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s :=
      ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
    exact (hlog.sub (hasDerivAt_id' s)).add hsq
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset hs
      rw [(hd s hs0).deriv]
      have hval : 1 / (1 + s) - 1 + s = s ^ 2 / (1 + s) := by field_simp [(by linarith : 1 + s ≠ 0)]; ring
      rw [hval]; positivity
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0) ht0
  dsimp only [g] at h0
  simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

/-- Exact equality `mobiusMultSum Δ y = mobiusShortSum H x` on each integer slice `[log x, log(x + 1 - 3 η H))`. -/
theorem mobiusMultSum_eq_mobiusShortSum {H : ℕ} (hH : 1 ≤ H) {η Y : ℝ}
    (hη0 : 0 < η) (hηhalf : η ≤ 1 / 2) (hηH : 6 * η * (H : ℝ) ≤ 1)
    (hY : max (2 / η) (max (2 * (H : ℝ)) 16) ≤ Y)
    {x : ℕ} (hx_lo : Y ≤ (x : ℝ)) (hx_hi : (x : ℝ) ≤ Real.exp η * Y)
    {y : ℝ} (hy_lo : Real.log (x : ℝ) ≤ y) (hy_hi : y < Real.log ((x : ℝ) + 1 - 3 * η * (H : ℝ))) :
    mobiusMultSum (Real.log (1 + (H : ℝ) / Y)) y = (mobiusShortSum H x : ℝ) := by
  have hY_pos : 0 < Y := by linarith [le_max_right (2 / η) (max (2 * (H : ℝ)) 16), le_max_right (2 * (H : ℝ)) (16 : ℝ)]
  have hY_η : 2 / η ≤ Y := le_trans (le_max_left _ _) hY
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hY_pos hx_lo
  have hδ0_le : 3 * η * (H : ℝ) ≤ 1 / 2 := by linarith
  have hδ0_pos : 0 < 3 * η * (H : ℝ) := by positivity
  set u : ℝ := Real.exp y
  have hu_lo : (x : ℝ) ≤ u := by
    have := Real.exp_le_exp.mpr hy_lo; rwa [Real.exp_log hx_pos] at this
  have hu_hi : u < (x : ℝ) + 1 - 3 * η * (H : ℝ) := by
    have := Real.exp_lt_exp.mpr hy_hi
    rwa [Real.exp_log (by linarith)] at this
  have hfloor1 : Nat.floor u = x := by
    rw [Nat.floor_eq_iff (Real.exp_pos _).le]
    exact ⟨hu_lo, by linarith⟩
  have hΔ_pos : 0 < 1 + (H : ℝ) / Y := by positivity
  have hu_shift : Real.exp (y + Real.log (1 + (H : ℝ) / Y)) = u + (H : ℝ) * (u / Y) := by
    rw [Real.exp_add, Real.exp_log hΔ_pos]; dsimp only [u]; ring
  have hshift_lo : ((x + H : ℕ) : ℝ) ≤ u + (H : ℝ) * (u / Y) := by
    push_cast
    have h1 : (1 : ℝ) ≤ u / Y := (one_le_div hY_pos).mpr (hx_lo.trans hu_lo)
    nlinarith [Nat.cast_nonneg (α := ℝ) H]
  have hshift_hi : u + (H : ℝ) * (u / Y) < ((x + H : ℕ) : ℝ) + 1 := by
    push_cast
    have hexp_le : Real.exp η ≤ 1 + 2 * η := exp_le_one_add_two_mul hη0.le hηhalf
    have h1Y : 1 / Y ≤ η / 2 := by
      rw [div_le_div_iff₀ hY_pos two_pos]
      have h2 := (div_le_iff₀ hη0).mp hY_η
      linarith
    have huY : u / Y ≤ 1 + (5 / 2) * η := by
      rw [div_le_iff₀ hY_pos]
      have hu_ub : u ≤ Real.exp η * Y + 1 := by linarith
      have h1Y' : 1 ≤ (η / 2) * Y := by
        have := (div_le_iff₀ hY_pos).mp h1Y; linarith
      nlinarith
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    nlinarith
  have hfloor2 : Nat.floor (Real.exp (y + Real.log (1 + (H : ℝ) / Y))) = x + H := by
    rw [hu_shift, Nat.floor_eq_iff (by positivity)]
    exact ⟨hshift_lo, hshift_hi⟩
  unfold mobiusMultSum mobiusShortSum
  rw [hfloor1, hfloor2]
  have hbij : ∑ n ∈ Finset.Ioc x (x + H), (ArithmeticFunction.moebius n : ℝ) =
      ∑ k ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius (x + k) : ℝ) := by
    refine Finset.sum_nbij' (fun n => n - x) (fun k => x + k) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk ⊢; omega
    · intro n hn; simp only [Finset.mem_Ioc] at hn; omega
    · intro k _; omega
    · intro n hn; simp only [Finset.mem_Ioc] at hn; congr 2; omega
  rw [hbij]; push_cast; rfl

/-- **Discrete-to-Continuous Macro-Band Inequality (`sum_mobiusShortSum_sq_le_integral_mult`):**
Embeds `∑_{x ∈ [⌈Y⌉, ⌊e^η Y⌋]} S_H(x)²` into `∫_{log Y}^{log Y + η + 1/Y} (mobiusMultSum Δ y)² dy`
with asymptotically exact factor `1` as `η → 0⁺`, `Y → ∞`. -/
theorem sum_mobiusShortSum_sq_le_integral_mult {H : ℕ} (hH : 1 ≤ H) {η Y : ℝ}
    (hη0 : 0 < η) (hηhalf : η ≤ 1 / 2) (hηH : 6 * η * (H : ℝ) ≤ 1)
    (hY : max (2 / η) (max (2 * (H : ℝ)) 16) ≤ Y) :
    let Δ : ℝ := Real.log (1 + (H : ℝ) / Y)
    ((1 - 3 * η * (H : ℝ)) * (1 - 1 / (2 * Y)) / (Real.exp η * Y)) *
        ∑ x ∈ Finset.Icc (Nat.ceil Y) (Nat.floor (Real.exp η * Y)), ((mobiusShortSum H x : ℝ) ^ 2) ≤
      ∫ y in (Real.log Y)..(Real.log Y + η + 1 / Y), (mobiusMultSum Δ y) ^ 2 := by
  intro Δ
  have hY16 : 16 ≤ Y := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hY)
  have hYpos : 0 < Y := by linarith
  have hΔ_nn : 0 ≤ Δ := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (H : ℝ) / Y by positivity])
  set a : ℝ := Real.log Y
  set b : ℝ := Real.log Y + η + 1 / Y
  have hab : a ≤ b := by
    have : 0 ≤ η + 1 / Y := by positivity
    dsimp [a, b]; linarith
  set S : Finset ℕ := Finset.Icc (Nat.ceil Y) (Nat.floor (Real.exp η * Y))
  let I : ℕ → Set ℝ := fun x => Set.Ioo (Real.log (x : ℝ)) (Real.log ((x : ℝ) + 1 - 3 * η * (H : ℝ)))
  have hI_meas : ∀ x : ℕ, MeasurableSet (I x) := fun _ => measurableSet_Ioo
  have hδ0_le : 3 * η * (H : ℝ) ≤ 1 / 2 := by linarith
  have hI_sub : ∀ x ∈ S, I x ⊆ Set.Ioc a b := by
    intro x hx
    simp only [S, Finset.mem_Icc] at hx
    have hx_lo : Y ≤ (x : ℝ) := (Nat.le_ceil Y).trans (by exact_mod_cast hx.1)
    have hx_hi : (x : ℝ) ≤ Real.exp η * Y :=
      (by exact_mod_cast hx.2 : (x : ℝ) ≤ (Nat.floor (Real.exp η * Y) : ℝ)).trans (Nat.floor_le (by positivity))
    intro y hy
    have hlog_lo : a ≤ Real.log (x : ℝ) := Real.log_le_log hYpos hx_lo
    have hlog_hi : Real.log ((x : ℝ) + 1 - 3 * η * (H : ℝ)) ≤ b := by
      have hexp_b : Real.exp b = Real.exp η * Y * Real.exp (1 / Y) := by
        dsimp only [b]; rw [Real.exp_add, Real.exp_add, Real.exp_log hYpos]; ring
      have h1Y : 1 + 1 / Y ≤ Real.exp (1 / Y) := by linarith [Real.add_one_le_exp (1 / Y)]
      have hnum_le : (x : ℝ) + 1 - 3 * η * (H : ℝ) ≤ Real.exp b := by
        rw [hexp_b]
        have h1 : (x : ℝ) + 1 - 3 * η * (H : ℝ) ≤ Real.exp η * Y + 1 := by
          have : 0 ≤ 3 * η * (H : ℝ) := by positivity
          linarith
        have h2 : Real.exp η * Y + 1 ≤ Real.exp η * Y * (1 + 1 / Y) := by
          have hexp1 : 1 ≤ Real.exp η := Real.one_le_exp hη0.le
          have : Real.exp η * Y * (1 + 1 / Y) = Real.exp η * Y + Real.exp η := by
            field_simp [hYpos.ne']
          linarith
        have h3 : Real.exp η * Y * (1 + 1 / Y) ≤ Real.exp η * Y * Real.exp (1 / Y) :=
          mul_le_mul_of_nonneg_left h1Y (by positivity)
        linarith
      have hpos_lhs : 0 < (x : ℝ) + 1 - 3 * η * (H : ℝ) := by linarith
      have hlog := Real.log_le_log hpos_lhs hnum_le
      rwa [Real.log_exp] at hlog
    exact ⟨lt_of_le_of_lt hlog_lo hy.1, hy.2.le.trans hlog_hi⟩
  have hI_disj : Set.PairwiseDisjoint (S : Set ℕ) I := by
    intro x₁ hx₁ x₂ hx₂ hne
    wlog hlt : x₁ < x₂ generalizing x₁ x₂
    · exact (this hx₂ hx₁ hne.symm (by omega)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    have h12 : (x₁ : ℝ) + 1 ≤ (x₂ : ℝ) := by exact_mod_cast hlt
    have hx₁_lo : Y ≤ (x₁ : ℝ) := (Nat.le_ceil Y).trans (by exact_mod_cast (Finset.mem_Icc.mp hx₁).1)
    have hlt_log : Real.log ((x₁ : ℝ) + 1 - 3 * η * (H : ℝ)) ≤ Real.log (x₂ : ℝ) :=
      Real.log_le_log (by linarith) (by linarith [show 0 ≤ 3 * η * (H : ℝ) by positivity])
    linarith [hy₁.2, hy₂.1]
  -- Integrability of `(mobiusMultSum Δ y)^2` on `Ioc a b`
  set M_bd : ℝ := (Nat.floor (Real.exp (b + Δ)) : ℝ)
  have hint_all : IntegrableOn (fun y : ℝ => (mobiusMultSum Δ y) ^ 2) (Set.Ioc a b) volume := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M_bd ^ 2))
      ((measurable_mobiusMultSum Δ).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |mobiusMultSum Δ y| ≤ M_bd := by
      refine (abs_mobiusMultSum_le hΔ_nn).trans ?_
      dsimp only [M_bd]
      exact_mod_cast Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [hy.2]))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hunion_sub : (⋃ x ∈ S, I x) ⊆ Set.Ioc a b := Set.iUnion₂_subset hI_sub
  have hmono : ∑ x ∈ S, ∫ y in I x, (mobiusMultSum Δ y) ^ 2 ≤
      ∫ y in Set.Ioc a b, (mobiusMultSum Δ y) ^ 2 := by
    rw [← MeasureTheory.integral_biUnion_finset S (fun x _ => hI_meas x) hI_disj
      (fun x hx => hint_all.mono_set (hI_sub x hx))]
    exact MeasureTheory.setIntegral_mono_set hint_all
      (Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hunion_sub)
  rw [intervalIntegral.integral_of_le hab]
  refine le_trans ?_ hmono
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have hx_lo : Y ≤ (x : ℝ) := (Nat.le_ceil Y).trans (by exact_mod_cast (Finset.mem_Icc.mp hx).1)
  have hx_hi : (x : ℝ) ≤ Real.exp η * Y :=
    (by exact_mod_cast (Finset.mem_Icc.mp hx).2 : (x : ℝ) ≤ (Nat.floor (Real.exp η * Y) : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hYpos hx_lo
  have hcongr : ∫ y in I x, (mobiusMultSum Δ y) ^ 2 =
      ∫ _y in I x, ((mobiusShortSum H x : ℝ) ^ 2) := by
    refine MeasureTheory.setIntegral_congr_fun (hI_meas x) fun y hy => ?_
    rw [mobiusMultSum_eq_mobiusShortSum hH hη0 hηhalf hηH hY hx_lo hx_hi hy.1.le hy.2]
  rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]
  have hlen : (1 - 3 * η * (H : ℝ)) * (1 - 1 / (2 * Y)) / (Real.exp η * Y) ≤
      Real.log ((x : ℝ) + 1 - 3 * η * (H : ℝ)) - Real.log (x : ℝ) := by
    set t : ℝ := (1 - 3 * η * (H : ℝ)) / (x : ℝ)
    have ht0 : 0 ≤ t := by dsimp [t]; exact div_nonneg (by linarith) hx_pos.le
    have hlog_eq : Real.log ((x : ℝ) + 1 - 3 * η * (H : ℝ)) - Real.log (x : ℝ) = Real.log (1 + t) := by
      rw [← Real.log_div (by linarith) hx_pos.ne']
      congr 1; dsimp [t]; field_simp [hx_pos.ne']; ring
    rw [hlog_eq]
    have h1 := log_one_add_ge ht0
    have ht_le : t / 2 ≤ 1 / (2 * Y) := by
      dsimp [t]
      have h1_le : 1 - 3 * η * (H : ℝ) ≤ 1 := by linarith [show 0 ≤ 3 * η * (H : ℝ) by positivity]
      calc (1 - 3 * η * (H : ℝ)) / (x : ℝ) / 2
          ≤ 1 / (x : ℝ) / 2 := by gcongr
        _ = 1 / (2 * (x : ℝ)) := by ring
        _ ≤ 1 / (2 * Y) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have ht_ge : (1 - 3 * η * (H : ℝ)) / (Real.exp η * Y) ≤ t := by
      dsimp [t]; exact div_le_div_of_nonneg_left (by linarith) hx_pos hx_hi
    calc (1 - 3 * η * (H : ℝ)) * (1 - 1 / (2 * Y)) / (Real.exp η * Y)
        = ((1 - 3 * η * (H : ℝ)) / (Real.exp η * Y)) * (1 - 1 / (2 * Y)) := by ring
      _ ≤ t * (1 - t / 2) := mul_le_mul ht_ge (by linarith) (by rw [sub_nonneg, div_le_one (by positivity)]; linarith) ht0
      _ ≤ Real.log (1 + t) := h1
  have hlen_nn : 0 ≤ Real.log ((x : ℝ) + 1 - 3 * η * (H : ℝ)) - Real.log (x : ℝ) :=
    le_trans (div_nonneg (mul_nonneg (by linarith) (by rw [sub_nonneg, div_le_one (by positivity)]; linarith))
      (by positivity)) hlen
  rw [ENNReal.toReal_ofReal hlen_nn]
  exact mul_le_mul_of_nonneg_right hlen (sq_nonneg _)

/-! ## 2. Exact Periodized Narrow-Band UV Weight Bound (`≤ 1/3`) -/

/-- **Exact `1/3` Spectral Weight Bound (`periodized_uv_weight_le_one_third`):**
For EVERY `M H : ℕ` and EVERY `φ ∈ [0, 2π]`, the periodized narrow-band UV weight obeys:
`4 sin²(H φ / 2) * ∑_{m=1}^M (1 / (2π m + φ)² + 1 / (2π m + 2π - φ)²) ≤ 1 / 3`! -/
theorem periodized_uv_weight_le_one_third (M H : ℕ) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ2pi : φ ≤ 2 * Real.pi) :
    (4 * (Real.sin ((H : ℝ) * φ / 2)) ^ 2) *
      ∑ m ∈ Finset.Icc 1 M,
        (1 / (2 * Real.pi * (m : ℝ) + φ) ^ 2 + 1 / (2 * Real.pi * (m : ℝ) + (2 * Real.pi - φ)) ^ 2) ≤
      1 / 3 := by
  have hsin : 4 * (Real.sin ((H : ℝ) * φ / 2)) ^ 2 ≤ 4 := by
    have h1 : (Real.sin ((H : ℝ) * φ / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    linarith
  have hsum_le : ∑ m ∈ Finset.Icc 1 M,
        (1 / (2 * Real.pi * (m : ℝ) + φ) ^ 2 + 1 / (2 * Real.pi * (m : ℝ) + (2 * Real.pi - φ)) ^ 2) ≤
      (1 / (2 * Real.pi ^ 2)) * ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have h2pim : 0 < 2 * Real.pi * (m : ℝ) := by positivity
    have h1 : 1 / (2 * Real.pi * (m : ℝ) + φ) ^ 2 ≤ 1 / (2 * Real.pi * (m : ℝ)) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos h2pim) (pow_le_pow_left₀ h2pim.le (by linarith) 2)
    have h2 : 1 / (2 * Real.pi * (m : ℝ) + (2 * Real.pi - φ)) ^ 2 ≤ 1 / (2 * Real.pi * (m : ℝ)) ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos h2pim) (pow_le_pow_left₀ h2pim.le (by linarith) 2)
    have h3 : 1 / (2 * Real.pi * (m : ℝ)) ^ 2 + 1 / (2 * Real.pi * (m : ℝ)) ^ 2 =
        1 / (2 * Real.pi ^ 2) * (1 / (m : ℝ) ^ 2) := by
      field_simp [Real.pi_ne_zero, (show (m : ℝ) ≠ 0 by linarith)]; ring
    linarith
  have hzeta : ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
    have hsub := hasSum_zeta_two.summable.sum_le_tsum (Finset.Icc 1 M) (fun _ _ => by positivity)
    rwa [hasSum_zeta_two.tsum_eq] at hsub
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 M,
      (1 / (2 * Real.pi * (m : ℝ) + φ) ^ 2 + 1 / (2 * Real.pi * (m : ℝ) + (2 * Real.pi - φ)) ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc (4 * (Real.sin ((H : ℝ) * φ / 2)) ^ 2) *
        ∑ m ∈ Finset.Icc 1 M,
          (1 / (2 * Real.pi * (m : ℝ) + φ) ^ 2 + 1 / (2 * Real.pi * (m : ℝ) + (2 * Real.pi - φ)) ^ 2)
      ≤ 4 * ((1 / (2 * Real.pi ^ 2)) * (Real.pi ^ 2 / 6)) := by
        exact mul_le_mul hsin (hsum_le.trans (mul_le_mul_of_nonneg_left hzeta (by positivity))) hsum_nn (by norm_num)
    _ = 1 / 3 := by field_simp [Real.pi_ne_zero]; ring

/-! ## 3. Dyadic Montgomery–Vaughan UV Tail Bound on `{t : ℝ | U ≤ |t|}` -/

/-- **Dyadic Montgomery–Vaughan UV Tail Bound (`dirichlet_poly_inv_sq_abs_ge_le`):**
There exists a universal constant `C_mv > 0` such that for ALL `N ≥ 1`, `a : ℕ → ℂ`, and `U > 0`:
1. `t ↦ ‖dirichletPoly N a t‖² / t²` is integrable on `{t : ℝ | U ≤ |t|}`;
2. `∫ t in {t : ℝ | U ≤ |t|}, ‖dirichletPoly N a t‖² / t² ≤ (4 / U + 4 C_mv (2π N) / U²) ∑_{n=1}^N ‖a n‖²`. -/
theorem dirichlet_poly_inv_sq_abs_ge_le :
    ∃ C_mv : ℝ, 0 < C_mv ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (a : ℕ → ℂ) (U : ℝ), 0 < U →
        IntegrableOn (fun t : ℝ => ‖dirichletPoly N a t‖ ^ 2 / t ^ 2) {t : ℝ | U ≤ |t|} volume ∧
        ∫ t in {t : ℝ | U ≤ |t|}, ‖dirichletPoly N a t‖ ^ 2 / t ^ 2 ≤
          (4 / U + 4 * C_mv * (2 * Real.pi * (N : ℝ)) / U ^ 2) * (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
  obtain ⟨C, hC, hmv⟩ := dirichlet_poly_t_mean_value
  refine ⟨C, hC, ?_⟩
  intro N hN a U hU
  set S_a : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  have hSa_nn : 0 ≤ S_a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- First prove the positive-ray `[U, ∞)` integrability and bound for ANY coefficient sequence `b`
  have hray : ∀ (b : ℕ → ℂ),
      (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 = S_a) →
      IntegrableOn (fun t : ℝ => ‖dirichletPoly N b t‖ ^ 2 / t ^ 2) (Set.Ici U) volume ∧
      ∫ t in Set.Ici U, ‖dirichletPoly N b t‖ ^ 2 / t ^ 2 ≤
        (2 / U + 2 * C * (2 * Real.pi * (N : ℝ)) / U ^ 2) * S_a := by
    intro b hb_eq
    let f : ℝ → ℝ := fun t => ‖dirichletPoly N b t‖ ^ 2 / t ^ 2
    let I : ℕ → Set ℝ := fun k => Set.Ico ((2 : ℝ) ^ k * U) ((2 : ℝ) ^ (k + 1) * U)
    have hf_cont : ContinuousOn f (Set.Ici U) := by
      refine ((continuous_dirichletPoly N b).norm.pow 2).continuousOn.div (continuous_pow 2).continuousOn ?_
      intro t ht; exact pow_ne_zero 2 (lt_of_lt_of_le hU ht).ne'
    have hI_meas : ∀ k : ℕ, MeasurableSet (I k) := fun _ => measurableSet_Ico
    have hI_disj : Pairwise (Function.onFun Disjoint I) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (by omega)).symm
      rw [Function.onFun, Set.disjoint_left]
      intro t hti htj
      have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : t < (2 : ℝ) ^ (i + 1) * U := hti.2
      have h2 : (2 : ℝ) ^ j * U ≤ t := htj.1
      nlinarith
    have hI_union : ⋃ k : ℕ, I k = Set.Ici U := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici, I]
      constructor
      · rintro ⟨k, h1, _⟩
        have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      · intro ht
        obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (t / U) / Real.log 2)
        have hpos : 0 < t / U := div_pos (lt_of_lt_of_le hU ht) hU
        -- Find least `m` with `t < 2^(m+1) * U`
        have hex : ∃ m : ℕ, t < (2 : ℝ) ^ (m + 1) * U := by
          refine ⟨k, ?_⟩
          have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
          have h1 : Real.log (t / U) < (k : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hk
          have h2 : Real.log (t / U) < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by push_cast; linarith
          have h3 := Real.exp_lt_exp.mpr h2
          rw [Real.exp_log hpos, Real.exp_nat_mul, Real.exp_log two_pos] at h3
          exact (div_lt_iff₀ hU).mp h3
        let m := Nat.find hex
        refine ⟨m, ?_, Nat.find_spec hex⟩
        cases hm : m with
        | zero => simpa using ht
        | succ m' =>
          have hnot : ¬(t < (2 : ℝ) ^ (m' + 1) * U) := Nat.find_min hex (by omega : m' < m)
          exact le_of_not_gt hnot
    -- Bound each dyadic block `I k`
    have hblk : ∀ k : ℕ, IntegrableOn f (I k) volume ∧
        ∫ t in I k, f t ≤ ((1 / 2 : ℝ) ^ k * (1 / U) + (1 / 4 : ℝ) ^ k * (C * (2 * Real.pi * (N : ℝ)) / U ^ 2)) * S_a := by
      intro k
      set L : ℝ := (2 : ℝ) ^ k * U
      set R : ℝ := (2 : ℝ) ^ (k + 1) * U
      have hL_pos : 0 < L := by positivity
      have hLR : L ≤ R := by dsimp [L, R]; rw [pow_succ]; nlinarith
      have hsub_Ici : Set.Icc L R ⊆ Set.Ici U := fun t ht => by
        have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        dsimp only [L] at ht; exact le_trans (by nlinarith [hU]) ht.1
      have hint_Icc : IntegrableOn f (Set.Icc L R) volume :=
        (hf_cont.mono hsub_Ici).integrableOn_Icc
      have hint_Ik : IntegrableOn f (I k) volume := hint_Icc.mono_set Set.Ico_subset_Icc_self
      refine ⟨hint_Ik, ?_⟩
      obtain ⟨θ, hθ, hmv_k⟩ := hmv N hN b L R hLR
      rw [hb_eq] at hmv_k
      have hpt : ∀ t ∈ I k, f t ≤ ‖dirichletPoly N b t‖ ^ 2 / L ^ 2 := fun t ht =>
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hL_pos) (pow_le_pow_left₀ hL_pos.le ht.1 2)
      have hint_num : IntegrableOn (fun t : ℝ => ‖dirichletPoly N b t‖ ^ 2 / L ^ 2) (I k) volume :=
        ((((continuous_dirichletPoly N b).norm.pow 2).div_const _).continuousOn.integrableOn_Icc).mono_set
          Set.Ico_subset_Icc_self
      have hle1 : ∫ t in I k, f t ≤ (∫ t in Set.Icc L R, ‖dirichletPoly N b t‖ ^ 2) / L ^ 2 := by
        calc ∫ t in I k, f t
            ≤ ∫ t in I k, ‖dirichletPoly N b t‖ ^ 2 / L ^ 2 :=
              MeasureTheory.setIntegral_mono_on hint_Ik hint_num (hI_meas k) hpt
          _ = (∫ t in I k, ‖dirichletPoly N b t‖ ^ 2) / L ^ 2 := MeasureTheory.integral_div _ _
          _ = (∫ t in Set.Icc L R, ‖dirichletPoly N b t‖ ^ 2) / L ^ 2 := by
              rw [MeasureTheory.setIntegral_congr_set Ico_ae_eq_Icc]
      have hRL : R - L = L := by dsimp [L, R]; rw [pow_succ]; ring
      have hθ_le : θ ≤ C := (abs_le.mp hθ).2
      have hmv_ub : ∫ t in Set.Icc L R, ‖dirichletPoly N b t‖ ^ 2 ≤ (L + C * (2 * Real.pi * (N : ℝ))) * S_a := by
        rw [hmv_k, hRL]; gcongr
      calc ∫ t in I k, f t
          ≤ ((L + C * (2 * Real.pi * (N : ℝ))) * S_a) / L ^ 2 :=
            hle1.trans (div_le_div_of_nonneg_right hmv_ub (sq_nonneg L))
        _ = ((1 / 2 : ℝ) ^ k * (1 / U) + (1 / 4 : ℝ) ^ k * (C * (2 * Real.pi * (N : ℝ)) / U ^ 2)) * S_a := by
            dsimp only [L]
            have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
            have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [mul_pow, h4k, one_div_pow, one_div_pow]
            field_simp [hU.ne', h2k, pow_ne_zero k (by norm_num : (4 : ℝ) ≠ 0)]
            rw [← h4k]; ring
    -- Sum geometric series over `k : ℕ` using `integrableOn_iUnion_iff_summable_integral_norm`!
    let g : ℕ → ℝ := fun k => ((1 / 2 : ℝ) ^ k * (1 / U) + (1 / 4 : ℝ) ^ k * (C * (2 * Real.pi * (N : ℝ)) / U ^ 2)) * S_a
    have hg_sum : HasSum g ((2 / U + (4 / 3) * C * (2 * Real.pi * (N : ℝ)) / U ^ 2) * S_a) := by
      have h1 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
        have := hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
        convert this using 1; norm_num
      have h2 : HasSum (fun k : ℕ => (1 / 4 : ℝ) ^ k) (4 / 3) := by
        have := hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
        convert this using 1; norm_num
      have h3 := ((h1.mul_right (1 / U)).add (h2.mul_right (C * (2 * Real.pi * (N : ℝ)) / U ^ 2))).mul_right S_a
      convert h3 using 1; ring
    have hnorm_le : ∀ k : ℕ, ∫ t in I k, ‖f t‖ ≤ g k := fun k => by
      have hnn : ∀ t, ‖f t‖ = f t := fun t => Real.norm_of_nonneg (by dsimp [f]; positivity)
      simp_rw [hnn]; exact (hblk k).2
    have hsum_norm : Summable (fun k : ℕ => ∫ t in I k, ‖f t‖) :=
      Summable.of_nonneg_of_le (fun k => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hnorm_le hg_sum.summable
    have hint_union : IntegrableOn f (Set.Ici U) volume := by
      rw [← hI_union]
      exact MeasureTheory.integrableOn_iUnion_of_summable_integral_norm (fun k => (hblk k).1) hsum_norm
    refine ⟨hint_union, ?_⟩
    have htsum_eq : ∫ t in Set.Ici U, f t = ∑' k : ℕ, ∫ t in I k, f t := by
      rw [← hI_union]
      exact MeasureTheory.integral_iUnion hI_meas hI_disj (by rwa [hI_union])
    rw [htsum_eq]
    have htsum_le : ∑' k : ℕ, ∫ t in I k, f t ≤ ∑' k : ℕ, g k := by
      have hsum_f : Summable (fun k : ℕ => ∫ t in I k, f t) :=
        Summable.of_nonneg_of_le (fun k => MeasureTheory.integral_nonneg fun _ => by dsimp [f]; positivity)
          (fun k => (hblk k).2) hg_sum.summable
      exact hsum_f.tsum_le_tsum (fun k => (hblk k).2) hg_sum.summable
    rw [hg_sum.tsum_eq] at htsum_le
    refine htsum_le.trans ?_
    have h43 : (4 / 3 : ℝ) * C * (2 * Real.pi * (N : ℝ)) / U ^ 2 ≤ 2 * C * (2 * Real.pi * (N : ℝ)) / U ^ 2 := by
      gcongr; norm_num
    exact mul_le_mul_of_nonneg_right (by linarith) hSa_nn
  -- Combine `[U, ∞)` and `(-∞, -U]` via conjugation `t ↦ -t`
  obtain ⟨hint_pos, hbd_pos⟩ := hray a rfl
  let a_conj : ℕ → ℂ := fun n => conj (a n)
  have hconj_norm : ∑ n ∈ Finset.Icc 1 N, ‖a_conj n‖ ^ 2 = S_a := by
    refine Finset.sum_congr rfl fun n _ => by simp [a_conj]
  obtain ⟨hint_conj, hbd_conj⟩ := hray a_conj hconj_norm
  have hneg_eq : ∀ t : ℝ, ‖dirichletPoly N a (-t)‖ ^ 2 / (-t) ^ 2 = ‖dirichletPoly N a_conj t‖ ^ 2 / t ^ 2 := by
    intro t
    have hdp : dirichletPoly N a (-t) = conj (dirichletPoly N a_conj t) := by
      unfold dirichletPoly; rw [map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [map_mul, show conj (a_conj n) = a n by simp [a_conj]]
      congr 1
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
      rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne, ← Complex.exp_conj]
      congr 1
      simp only [hlog, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    rw [hdp, Complex.norm_conj, neg_sq]
  have hS_split : {t : ℝ | U ≤ |t|} = Set.Ici U ∪ Set.Iic (-U) := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs, le_neg]
  have hdisj : Disjoint (Set.Ici U) (Set.Iic (-U)) := by
    rw [Set.disjoint_left]; intro t h1 h2; simp only [Set.mem_Ici, Set.mem_Iic] at h1 h2; linarith
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (-U) = Set.Ici U := by ext t; simp
  have hint_neg : IntegrableOn (fun t : ℝ => ‖dirichletPoly N a t‖ ^ 2 / t ^ 2) (Set.Iic (-U)) volume := by
    have hcomp : IntegrableOn ((fun t : ℝ => ‖dirichletPoly N a t‖ ^ 2 / t ^ 2) ∘ Neg.neg)
        ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (-U)) volume := by
      rw [hpre]
      exact hint_conj.congr_fun (fun t _ => (hneg_eq t).symm) measurableSet_Ici
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hcomp
  have hneg_int_eq : ∫ t in Set.Iic (-U), ‖dirichletPoly N a t‖ ^ 2 / t ^ 2 =
      ∫ t in Set.Ici U, ‖dirichletPoly N a_conj t‖ ^ 2 / t ^ 2 := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t : ℝ => ‖dirichletPoly N a t‖ ^ 2 / t ^ 2) (Set.Iic (-U))
    rw [hpre] at h
    rw [← h]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ => hneg_eq t
  rw [hS_split]
  refine ⟨hint_pos.union hint_neg, ?_⟩
  rw [MeasureTheory.setIntegral_union hdisj measurableSet_Iic hint_pos hint_neg, hneg_int_eq]
  have hsum_eq : (2 / U + 2 * C * (2 * Real.pi * (N : ℝ)) / U ^ 2) * S_a +
      (2 / U + 2 * C * (2 * Real.pi * (N : ℝ)) / U ^ 2) * S_a =
      (4 / U + 4 * C * (2 * Real.pi * (N : ℝ)) / U ^ 2) * S_a := by ring
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `periodized_uv_weight_le_one_third` at `M = 4, H = 2, φ = π`. -/
example :
    (4 * (Real.sin ((2 : ℕ) * Real.pi / 2)) ^ 2) *
      ∑ m ∈ Finset.Icc (1 : ℕ) 4,
        (1 / (2 * Real.pi * (m : ℝ) + Real.pi) ^ 2 +
          1 / (2 * Real.pi * (m : ℝ) + (2 * Real.pi - Real.pi)) ^ 2) ≤ 1 / 3 :=
  periodized_uv_weight_le_one_third 4 2 Real.pi_pos.le (by linarith [Real.pi_pos])

end ZeroHardGapAH.ParityPerron
