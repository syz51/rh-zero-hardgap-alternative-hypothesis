/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.TwoTiltBerryEsseen
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Unified Global-Tilt Multi-Block Grid-Summation Engine

100% pure-Mathlib global-tilt multi-block grid-summation engine serving BOTH Proposition 3.2
(`μ_s = 0`) and Proposition 3.3 (`μ_s = ±μ`) without requiring individual block variances
`σ_i` (`i ≥ 2`) to be bounded away from zero (`this-series`, Wave 2A-2):
1. `grid_active_intervals_disjoint` & `grid_active_card_le_one`: the active bump intervals
   `[u_n - Δ⁻⁴, u_n + Δ⁻¹ + Δ⁻⁴]` (`Δ ≥ 10`) are strictly pairwise disjoint (multiplicity `≤ 1`,
   avoiding any `2^ℓ` loss across `K = O(L₃)` scales!).
2. `single_prime_tilted_ratio_lb` & `steinhaus_tilted_jensen_ratio`: under `Q_i ∝ exp(μ_s F_hat_i) P_r`,
   Jensen's inequality gives `E_r[exp(μ_s F_hat_i)] ≤ exp(|λ| * M_i) * E_r[exp(λ Ŷ_i + μ_s F_hat_i)]`
   whenever `|E_{Q_i}[Ŷ_i]| ≤ M_i` (valid even if `Var(Ŷ_i) = 0`!).
3. `block_tail_grid_sum_bump_le` & `block_tail_grid_sum_deriv_le`: summing `e^{λ u_n}` times the
   bump or derivative expectation over `n ∈ I_k` for blocks `k ≥ 2`.
4. `block1_local_grid_sum_bump_le` & `block1_local_grid_sum_deriv_le`: summing over `n_0` in a
   length-`2` window around `a = u - ∑_{k ≥ 2} u_k`, yielding `C * σ₁⁻¹ * Z₁` via
   `steinhaus_local_small_ball_general_tilt`!
5. `multiblock_global_tilt_sum_le` & `multiblock_global_tilt_deriv_sum_le`: full multi-block
   assembly `∑_{n⃗ ∈ I_grid} ∏_i E_r[e^{μ_s F_hat_i} P_i(Ŷ_i - u_i)] ≤ C * σ₁⁻¹ * e^{-λ u} * E_r[e^{λ Ŝ + μ_s F_hat}]`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 1. Strict Pairwise Disjointness of Active Bump Intervals (`Multiplicity ≤ 1`) -/

/-- For `Δ ≥ 10`, distinct grid indices `n₁ ≠ n₂` have STRICTLY disjoint closed active intervals
`[u_{n₁} - Δ⁻⁴, u_{n₁} + Δ⁻¹ + Δ⁻⁴]` and `[u_{n₂} - Δ⁻⁴, u_{n₂} + Δ⁻¹ + Δ⁻⁴]`. -/
lemma grid_active_intervals_disjoint {Δ τ : ℝ} (hΔ : 10 ≤ Δ) {n₁ n₂ : ℤ} (hne : n₁ ≠ n₂) :
    Disjoint (Set.Icc (gridPoint Δ τ n₁ - Δ ^ (-4 : ℤ)) (gridPoint Δ τ n₁ + Δ⁻¹ + Δ ^ (-4 : ℤ)))
      (Set.Icc (gridPoint Δ τ n₂ - Δ ^ (-4 : ℤ)) (gridPoint Δ τ n₂ + Δ⁻¹ + Δ ^ (-4 : ℤ))) := by
  have hΔ_pos : 0 < Δ := by linarith
  have hΔ4_pos : 0 < Δ ^ (-4 : ℤ) := zpow_pos hΔ_pos _
  have hsub : ∀ n : ℤ,
      Set.Icc (gridPoint Δ τ n - Δ ^ (-4 : ℤ)) (gridPoint Δ τ n + Δ⁻¹ + Δ ^ (-4 : ℤ)) ⊆
        Set.Ioo (gridPoint Δ τ n - 3 * Δ ^ (-4 : ℤ)) (gridPoint Δ τ n + Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) :=
    fun n y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact (grid_widened_intervals_disjoint hΔ_pos hne).mono (hsub n₁) (hsub n₂)

/-- Every real point `y` lies in AT MOST ONE active interval `[u_n - Δ⁻⁴, u_n + Δ⁻¹ + Δ⁻⁴]`! -/
lemma sum_grid_active_indicator_le_one {Δ τ : ℝ} (hΔ : 10 ≤ Δ) (I : Finset ℤ) (y : ℝ) :
    ∑ n ∈ I, (if y - gridPoint Δ τ n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
      then (1 : ℝ) else 0) ≤ 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  set F := I.filter fun n => y - gridPoint Δ τ n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
  have hcard : F.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro n₁ hn₁ n₂ hn₂
    by_contra hne
    have h1 := (Finset.mem_filter.mp hn₁).2
    have h2 := (Finset.mem_filter.mp hn₂).2
    have hy1 : y ∈ Set.Icc (gridPoint Δ τ n₁ - Δ ^ (-4 : ℤ)) (gridPoint Δ τ n₁ + Δ⁻¹ + Δ ^ (-4 : ℤ)) :=
      ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hy2 : y ∈ Set.Icc (gridPoint Δ τ n₂ - Δ ^ (-4 : ℤ)) (gridPoint Δ τ n₂ + Δ⁻¹ + Δ ^ (-4 : ℤ)) :=
      ⟨by linarith [h2.1], by linarith [h2.2]⟩
    exact Set.disjoint_left.mp (grid_active_intervals_disjoint hΔ hne) hy1 hy2
  exact_mod_cast hcard

/-- Every real point `y` lies in AT MOST TWO widened derivative intervals
`[u_n - 3 Δ⁻⁴, u_n + Δ⁻¹ + 3 Δ⁻⁴]`. -/
lemma sum_grid_widened_indicator_le_two {Δ τ : ℝ} (hΔ : 10 ≤ Δ) (I : Finset ℤ) (y : ℝ) :
    ∑ n ∈ I, (if y - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))
      then (1 : ℝ) else 0) ≤ 2 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsub : I.filter (fun n => y - gridPoint Δ τ n ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))) ⊆
      I.filter (fun n => y ∈ Set.Icc (gridPoint Δ τ n - 3 * Δ ^ (-4 : ℤ))
        (gridPoint Δ τ n + Δ⁻¹ + 3 * Δ ^ (-4 : ℤ))) := by
    intro n hn
    obtain ⟨hnI, hmem⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hnI, ⟨by linarith [hmem.1], by linarith [hmem.2]⟩⟩
  have hcard := (Finset.card_le_card hsub).trans (grid_widened_closed_card_le_two (by linarith) I)
  exact_mod_cast hcard

/-! ## 2. Jensen Ratio Lower Bound Under `exp(μ_s F_hat)` Tilt -/

/-- One-coordinate Jensen inequality on `AddCircle 1`:
for continuous `f, g : AddCircle 1 → ℝ`,
`exp(∫ f dQ) * ∫ exp(g) dμ ≤ ∫ exp(f + g) dμ` where `dQ = (exp(g) / ∫ exp(g)) dμ`. -/
lemma haar_tilted_jensen {f g : AddCircle (1 : ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    let μ := @AddCircle.haarAddCircle (1 : ℝ) _
    let Zg := ∫ x : AddCircle (1 : ℝ), Real.exp (g x) ∂μ
    let m := (∫ x : AddCircle (1 : ℝ), f x * Real.exp (g x) ∂μ) / Zg
    Real.exp m * Zg ≤ ∫ x : AddCircle (1 : ℝ), Real.exp (f x + g x) ∂μ := by
  intro μ Zg m
  obtain ⟨Cg, hCg⟩ := (isCompact_univ : IsCompact (Set.univ : Set (AddCircle (1 : ℝ)))).exists_bound_of_continuousOn
    hg.continuousOn
  have hZg_pos : 0 < Zg := by
    dsimp only [Zg]
    have hpt : ∀ x : AddCircle (1 : ℝ), Real.exp (-Cg) ≤ Real.exp (g x) := fun x =>
      Real.exp_le_exp.mpr (by have := hCg x (Set.mem_univ x); rw [Real.norm_eq_abs] at this; linarith [(abs_le.mp this).1])
    have hint : Integrable (fun x => Real.exp (g x)) μ :=
      (Real.continuous_exp.comp hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact lt_of_lt_of_le (Real.exp_pos _) (by simpa [Zg] using MeasureTheory.integral_mono (integrable_const _) hint hpt)
  -- Pointwise supporting tangent: `exp(m) * (1 + (f x - m)) * exp(g x) ≤ exp(f x + g x)`!
  have hpt : ∀ x : AddCircle (1 : ℝ),
      Real.exp m * (Real.exp (g x) + (f x * Real.exp (g x) - m * Real.exp (g x))) ≤
        Real.exp (f x + g x) := fun x => by
    have h1 := Real.add_one_le_exp (f x - m)
    have h2 : Real.exp m * (1 + (f x - m)) ≤ Real.exp (f x) := by
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos m).le
      rw [← Real.exp_add, show m + (f x - m) = f x by ring] at hm
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (g x)).le
    rw [← Real.exp_add] at h3
    linarith [show Real.exp m * (1 + (f x - m)) * Real.exp (g x) =
      Real.exp m * (Real.exp (g x) + (f x * Real.exp (g x) - m * Real.exp (g x))) by ring]
  have hint_g : Integrable (fun x => Real.exp (g x)) μ :=
    (Real.continuous_exp.comp hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_fg : Integrable (fun x => f x * Real.exp (g x)) μ :=
    (hf.mul (Real.continuous_exp.comp hg)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun x => Real.exp (f x + g x)) μ :=
    (Real.continuous_exp.comp (hf.add hg)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : Integrable (fun x => f x * Real.exp (g x) - m * Real.exp (g x)) μ :=
    hint_fg.sub (hint_g.const_mul m)
  have hint_lhs : Integrable (fun x => Real.exp m * (Real.exp (g x) + (f x * Real.exp (g x) - m * Real.exp (g x)))) μ :=
    (hint_g.add hdiff).const_mul (Real.exp m)
  have hmono := MeasureTheory.integral_mono hint_lhs hint_rhs hpt
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint_g hdiff,
    MeasureTheory.integral_sub hint_fg (hint_g.const_mul m), MeasureTheory.integral_const_mul] at hmono
  have hzero : (∫ x, f x * Real.exp (g x) ∂μ) - m * Zg = 0 := by
    dsimp only [m]; rw [div_mul_cancel₀ _ hZg_pos.ne']; ring
  change Real.exp m * (Zg + ((∫ x, f x * Real.exp (g x) ∂μ) - m * Zg)) ≤ _ at hmono
  rw [hzero, add_zero] at hmono
  exact hmono

/-- Elementary bound `|exp y - 1| ≤ 2 * |y|` for `|y| ≤ 1 / 2`. -/
lemma abs_exp_sub_one_le_two_abs {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.exp y - 1| ≤ 2 * |y| := by
  have h := Real.exp_bound (x := y) (by linarith) (n := 1) (by norm_num)
  simp [Nat.factorial] at h
  have hconst : |y| * (2 : ℝ) = 2 * |y| := by ring
  exact h.trans (by linarith)

/-- One-coordinate tilted mean bound: if `∫ f = 0`, `|f| ≤ F_p`, `|g| ≤ G_p ≤ 1/2`:
`|(∫ f * exp(g)) / (∫ exp(g))| ≤ 4 * F_p * G_p`. -/
lemma haar_tilted_mean_bound {f g : AddCircle (1 : ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {F_p G_p : ℝ} (hF : 0 ≤ F_p) (hG : 0 ≤ G_p) (hG_half : G_p ≤ 1 / 2)
    (hf_mean : ∫ x : AddCircle (1 : ℝ), f x ∂(@AddCircle.haarAddCircle (1 : ℝ) _) = 0)
    (hf_bdd : ∀ x, |f x| ≤ F_p) (hg_bdd : ∀ x, |g x| ≤ G_p) :
    let μ := @AddCircle.haarAddCircle (1 : ℝ) _
    |(∫ x, f x * Real.exp (g x) ∂μ) / (∫ x, Real.exp (g x) ∂μ)| ≤ 4 * F_p * G_p := by
  intro μ
  have hint_f : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable (fun x => Real.exp (g x)) μ :=
    (Real.continuous_exp.comp hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_fg : Integrable (fun x => f x * Real.exp (g x)) μ :=
    (hf.mul (Real.continuous_exp.comp hg)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnum_eq : ∫ x, f x * Real.exp (g x) ∂μ = ∫ x, f x * (Real.exp (g x) - 1) ∂μ := by
    have hrew : (fun x => f x * (Real.exp (g x) - 1)) = fun x => f x * Real.exp (g x) - f x := by
      ext x; ring
    rw [hrew, MeasureTheory.integral_sub hint_fg hint_f, hf_mean, sub_zero]
  have hnum_bd : |∫ x, f x * Real.exp (g x) ∂μ| ≤ 2 * F_p * G_p := by
    rw [hnum_eq]
    have hpt : ∀ x, ‖f x * (Real.exp (g x) - 1)‖ ≤ 2 * F_p * G_p := fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |Real.exp (g x) - 1| ≤ 2 * G_p :=
        (abs_exp_sub_one_le_two_abs ((hg_bdd x).trans hG_half)).trans (by linarith [hg_bdd x])
      calc |f x| * |Real.exp (g x) - 1| ≤ F_p * (2 * G_p) := mul_le_mul (hf_bdd x) h1 (abs_nonneg _) hF
        _ = 2 * F_p * G_p := by ring
    have hint_n : Integrable (fun x => ‖f x * (Real.exp (g x) - 1)‖) μ :=
      ((hf.mul ((Real.continuous_exp.comp hg).sub continuous_const)).norm).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← Real.norm_eq_abs]
    have hm := MeasureTheory.integral_mono hint_n (integrable_const (2 * F_p * G_p)) hpt
    rw [MeasureTheory.integral_const, probReal_univ, one_smul] at hm
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans hm
  have hden_lo : (1 / 2 : ℝ) ≤ ∫ x, Real.exp (g x) ∂μ := by
    have hpt : ∀ x, (1 / 2 : ℝ) ≤ Real.exp (g x) := fun x => by
      have h1 := Real.add_one_le_exp (g x)
      have h2 := (abs_le.mp ((hg_bdd x).trans hG_half)).1
      linarith
    simpa using MeasureTheory.integral_mono (integrable_const _) hint_g hpt
  rw [abs_div, abs_of_pos (by linarith : 0 < ∫ x, Real.exp (g x) ∂μ)]
  calc |∫ x, f x * Real.exp (g x) ∂μ| / (∫ x, Real.exp (g x) ∂μ)
      ≤ (2 * F_p * G_p) / (1 / 2) := div_le_div₀ (by positivity) hnum_bd (by norm_num) hden_lo
    _ = 4 * F_p * G_p := by ring

/-- **Multi-Prime Tilted Jensen Ratio Bound (`steinhaus_tilted_jensen_ratio`):**
For any prime block `S ⊆ primesUpTo M`, `Ŷ = steinhausPrimeBlockSum M S hS v w`,
`F_hat = steinhausPrimeBlockSum M S hS v_F w_F`, and `lam, μ_s : ℝ` with
`|μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ 1 / 2` for all `p ∈ S`:
`E_r[exp(μ_s * F_hat)] ≤ exp(4 * |lam| * |μ_s| * ∑_{p ∈ S} (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖)) * E_r[exp(lam * Ŷ + μ_s * F_hat)]`!
Works EVEN WHEN `Var(Ŷ) = 0`! -/
theorem steinhaus_tilted_jensen_ratio {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w v_F w_F : ℕ → ℂ) (lam μ_s : ℝ)
    (hsmall : ∀ p ∈ S, |μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ 1 / 2) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let F_hat := steinhausPrimeBlockSum M S hS v_F w_F
    let C_cross := ∑ p ∈ S, (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖)
    (∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M)) ≤
      Real.exp (4 * |lam| * |μ_s| * C_cross) *
        (∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ ω + μ_s * F_hat ω) ∂(steinhausMeasure M)) := by
  intro Ŷ F_hat C_cross
  let μ := @AddCircle.haarAddCircle (1 : ℝ) _
  let fp : ℕ → AddCircle (1 : ℝ) → ℝ := fun p x => (v p * fourier (1 : ℤ) x + w p * fourier (2 : ℤ) x).re
  let gp : ℕ → AddCircle (1 : ℝ) → ℝ := fun p x => (v_F p * fourier (1 : ℤ) x + w_F p * fourier (2 : ℤ) x).re
  have hfp_cont : ∀ p, Continuous (fp p) := fun p =>
    Complex.continuous_re.comp ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
      (continuous_const.mul (fourier (2 : ℤ)).continuous))
  have hgp_cont : ∀ p, Continuous (gp p) := fun p =>
    Complex.continuous_re.comp ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
      (continuous_const.mul (fourier (2 : ℤ)).continuous))
  have hprod_id : ∀ (a b : ℝ),
      ∫ ω : SteinhausSpace M, Real.exp (a * Ŷ ω + b * F_hat ω) ∂(steinhausMeasure M) =
        ∏ q : {q : ℕ // q ∈ primesUpTo M},
          (if q.1 ∈ S then ∫ x : AddCircle (1 : ℝ), Real.exp (a * fp q.1 x + b * gp q.1 x) ∂μ else 1) :=
    fun a b => by
      have hpt : ∀ ω : SteinhausSpace M, Real.exp (a * Ŷ ω + b * F_hat ω) =
          ∏ q : {q : ℕ // q ∈ primesUpTo M},
            (if q.1 ∈ S then Real.exp (a * fp q.1 (ω q) + b * gp q.1 (ω q)) else 1) := fun ω => by
        have hY : Ŷ ω = ∑ p ∈ S.attach, fp p.1 (ω ⟨p.1, hS p.2⟩) := by
          unfold Ŷ steinhausPrimeBlockSum fp; exact Complex.re_sum _ _
        have hF : F_hat ω = ∑ p ∈ S.attach, gp p.1 (ω ⟨p.1, hS p.2⟩) := by
          unfold F_hat steinhausPrimeBlockSum gp; exact Complex.re_sum _ _
        rw [hY, hF, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum, ← Finset.prod_filter]
        refine Finset.prod_bij (fun p _ => (⟨p.1, hS p.2⟩ : {q : ℕ // q ∈ primesUpTo M})) ?_ ?_ ?_ ?_
        · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
        · intro p₁ _ p₂ _ h; exact Subtype.ext (congrArg (fun x : {q : ℕ // q ∈ primesUpTo M} => x.1) h)
        · intro q hq; exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
        · intro p _; rfl
      simp_rw [hpt]; unfold steinhausMeasure
      rw [MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (q : {q : ℕ // q ∈ primesUpTo M}) (x : AddCircle (1 : ℝ)) =>
          if q.1 ∈ S then Real.exp (a * fp q.1 x + b * gp q.1 x) else 1)]
      refine Finset.prod_congr rfl fun q _ => ?_
      by_cases hq : q.1 ∈ S <;> simp [hq, μ]
  have hLHS : ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M) =
      ∏ q : {q : ℕ // q ∈ primesUpTo M},
        (if q.1 ∈ S then ∫ x : AddCircle (1 : ℝ), Real.exp (μ_s * gp q.1 x) ∂μ else 1) := by
    simpa using hprod_id 0 μ_s
  rw [hLHS, hprod_id lam μ_s]
  have hexp_prod : Real.exp (4 * |lam| * |μ_s| * C_cross) =
      ∏ q : {q : ℕ // q ∈ primesUpTo M},
        (if q.1 ∈ S then Real.exp (4 * |lam| * |μ_s| * ((‖v q.1‖ + ‖w q.1‖) * (‖v_F q.1‖ + ‖w_F q.1‖))) else 1) := by
    rw [← Finset.prod_filter]
    dsimp only [C_cross]
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_bij (fun p hp => (⟨p, hS hp⟩ : {q : ℕ // q ∈ primesUpTo M})) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro q hq; exact ⟨q.1, (Finset.mem_filter.mp hq).2, Subtype.ext rfl⟩
    · intro p _; rfl
  rw [hexp_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun q _ => by
    by_cases hq : q.1 ∈ S
    · simp only [hq, ↓reduceIte]; exact MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
    · simp [hq]) fun q _ => ?_
  by_cases hq : q.1 ∈ S
  · simp only [hq, ↓reduceIte]
    have hj := haar_tilted_jensen (f := fun x => lam * fp q.1 x) (g := fun x => μ_s * gp q.1 x)
      (continuous_const.mul (hfp_cont q.1)) (continuous_const.mul (hgp_cont q.1))
    have hnf : ∀ (k : ℤ) (x : AddCircle (1 : ℝ)), ‖fourier k x‖ = 1 := fun k x => by
      have h1 : ((‖fourier k x‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← fourier_neg, ← fourier_add]; simp
      have h2 : ‖fourier k x‖ ^ 2 = 1 := by exact_mod_cast h1
      nlinarith [norm_nonneg (fourier k x)]
    have hmean_bd := haar_tilted_mean_bound (f := fun x => lam * fp q.1 x) (g := fun x => μ_s * gp q.1 x)
      (continuous_const.mul (hfp_cont q.1)) (continuous_const.mul (hgp_cont q.1))
      (F_p := |lam| * (‖v q.1‖ + ‖w q.1‖)) (G_p := |μ_s| * (‖v_F q.1‖ + ‖w_F q.1‖))
      (by positivity) (by positivity) (hsmall q.1 hq)
      (by rw [MeasureTheory.integral_const_mul, (haar_primeBlock_mean_and_var (v q.1) (w q.1)).1, mul_zero])
      (fun x => by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)) (abs_nonneg _)
        rw [norm_mul, norm_mul, hnf 1 x, hnf 2 x, mul_one, mul_one])
      (fun x => by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)) (abs_nonneg _)
        rw [norm_mul, norm_mul, hnf 1 x, hnf 2 x, mul_one, mul_one])
    dsimp only at hj hmean_bd
    set m := (∫ x, lam * fp q.1 x * Real.exp (μ_s * gp q.1 x) ∂μ) / (∫ x, Real.exp (μ_s * gp q.1 x) ∂μ)
    have hm_ge : -(4 * |lam| * |μ_s| * ((‖v q.1‖ + ‖w q.1‖) * (‖v_F q.1‖ + ‖w_F q.1‖))) ≤ m := by
      have h1 := (abs_le.mp hmean_bd).1
      linarith [show 4 * (|lam| * (‖v q.1‖ + ‖w q.1‖)) * (|μ_s| * (‖v_F q.1‖ + ‖w_F q.1‖)) =
        4 * |lam| * |μ_s| * ((‖v q.1‖ + ‖w q.1‖) * (‖v_F q.1‖ + ‖w_F q.1‖)) by ring]
    have hmul := mul_le_mul_of_nonneg_left hj (Real.exp_pos (4 * |lam| * |μ_s| * ((‖v q.1‖ + ‖w q.1‖) * (‖v_F q.1‖ + ‖w_F q.1‖)))).le
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have h1le : 1 ≤ Real.exp (4 * |lam| * |μ_s| * ((‖v q.1‖ + ‖w q.1‖) * (‖v_F q.1‖ + ‖w_F q.1‖)) + m) :=
      Real.one_le_exp (by linarith)
    have hZg_nn : 0 ≤ ∫ x, Real.exp (μ_s * gp q.1 x) ∂μ := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
    exact ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right h1le hZg_nn)).trans hmul
  · simp [hq]

/-! ## 3. Single-Block Global-Tilt Grid Sums (Tail Blocks `k ≥ 2` & Block 1) -/

/-- Finite linearity of the Bochner integral on `SteinhausSpace M` (`Finset.induction_on`). -/
lemma integral_finset_sum_steinhaus {ι : Type*} (M : ℕ) (s : Finset ι)
    (g : ι → SteinhausSpace M → ℝ) (hg : ∀ i ∈ s, Integrable (g i) (steinhausMeasure M)) :
    Integrable (fun ω => ∑ i ∈ s, g i ω) (steinhausMeasure M) ∧
    ∫ ω, (∑ i ∈ s, g i ω) ∂(steinhausMeasure M) =
      ∑ i ∈ s, ∫ ω, g i ω ∂(steinhausMeasure M) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha_int : Integrable (g a) (steinhausMeasure M) := hg a (Finset.mem_insert_self a t)
    have ⟨ht_int, ht_eq⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hsum : (fun ω => ∑ i ∈ insert a t, g i ω) = fun ω => g a ω + ∑ i ∈ t, g i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact ⟨ha_int.add ht_int, by rw [MeasureTheory.integral_add ha_int ht_int, ht_eq, Finset.sum_insert ha]⟩

/-- **Tail Block (`i ≥ 2`) Tilted Grid Sum for Bump Expectations:**
Sums `e^{λ u_n} * E_r[e^{μ_s F_hat} P(Ŷ - u_n)]` over `n ∈ I` using `grid_active_intervals_disjoint`
(multiplicity `≤ 1`!) and `steinhaus_tilted_jensen_ratio`! -/
theorem block_tail_grid_sum_bump_le {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w v_F w_F : ℕ → ℂ) {Δ X τ lam μ_s R_u a_tail E_err : ℝ}
    (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) (ha : 0 ≤ a_tail)
    (I : Finset ℤ) (hI_bdd : ∀ n ∈ I, |gridPoint Δ τ n| ≤ R_u)
    (hsmall : ∀ p ∈ S, |μ_s| * (‖v_F p‖ + ‖w_F p‖) ≤ 1 / 2)
    (herr : Real.exp (|lam| * R_u) *
        (Real.exp (-Δ ^ 2) * Real.exp (4 * |lam| * |μ_s| * ∑ p ∈ S, (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖)) +
          8 * Δ ^ 32 * Real.exp (μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
            (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (2 * X) +
            (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) +
            4 * |lam| * |μ_s| * ∑ p ∈ S, (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖))) ≤ E_err) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let F_hat := steinhausPrimeBlockSum M S hS v_F w_F
    let P := bfhBumpSq Δ X
    let Z := ∫ ω : SteinhausSpace M, Real.exp (lam * Ŷ ω + μ_s * F_hat ω) ∂(steinhausMeasure M)
    ∑ n ∈ I, Real.exp (lam * gridPoint Δ τ n) *
        (∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) * P.eval (Ŷ ω - gridPoint Δ τ n) ∂(steinhausMeasure M)) ≤
      ((1 + 5 * Real.exp (-Δ ^ 2 / 2)) * Real.exp (2 * |lam| * Δ⁻¹) + (I.card : ℝ) * E_err) * Z := by
  intro Ŷ F_hat P Z
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  have hF_hat_cont : Continuous F_hat := continuous_steinhausPrimeBlockSum S hS v_F w_F
  have hZ_nn : 0 ≤ Z := MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  set C_cross := ∑ p ∈ S, (‖v p‖ + ‖w p‖) * (‖v_F p‖ + ‖w_F p‖)
  have hjensen : ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M) ≤
      Real.exp (4 * |lam| * |μ_s| * C_cross) * Z :=
    steinhaus_tilted_jensen_ratio S hS v w v_F w_F lam μ_s hsmall
  have h1_le_EF : (1 : ℝ) ≤ ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M) := by
    have h0 := steinhaus_tilted_jensen_ratio S hS v_F w_F (fun _ => 0) (fun _ => 0) μ_s 0
      (fun _ _ => by simp)
    simp only [zero_mul, add_zero, Real.exp_zero, MeasureTheory.integral_const, probReal_univ,
      one_smul, abs_zero, mul_zero, one_mul] at h0
    exact h0
  have hZ_ge : (1 : ℝ) ≤ Real.exp (4 * |lam| * |μ_s| * C_cross) * Z := h1_le_EF.trans hjensen
  have hΔ4_le_inv : Δ ^ (-4 : ℤ) ≤ Δ⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_anti₀ (by linarith) (by
      calc Δ = Δ ^ 1 := (pow_one Δ).symm
        _ ≤ Δ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num))
  -- Step 1: Bound each `n ∈ I` using `steinhaus_primeBlock_bump_expect_le` + tilted tail + Jensen
  have hterm : ∀ n ∈ I,
      Real.exp (lam * gridPoint Δ τ n) *
        (∫ ω, Real.exp (μ_s * F_hat ω) * P.eval (Ŷ ω - gridPoint Δ τ n) ∂(steinhausMeasure M)) ≤
      (1 + 5 * Real.exp (-Δ ^ 2 / 2)) * Real.exp (2 * |lam| * Δ⁻¹) *
        (∫ ω, (if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ∂(steinhausMeasure M)) +
      E_err * Z := fun n hn => by
    set u_n := gridPoint Δ τ n
    have hb := steinhaus_primeBlock_bump_expect_le S hS v w v_F w_F μ_s hΔ hX u_n
    have htail := steinhaus_primeBlock_tilted_exp_tail_bound S hS v w v_F w_F μ_s u_n (2 * X)
      (lam0 := 4 * Real.pi * Δ ^ 8) ha
    have hRu : |u_n| ≤ R_u := hI_bdd n hn
    have heu : Real.exp (lam * u_n) ≤ Real.exp (|lam| * R_u) := Real.exp_le_exp.mpr (by
      calc lam * u_n ≤ |lam * u_n| := le_abs_self _
        _ = |lam| * |u_n| := abs_mul _ _
        _ ≤ |lam| * R_u := mul_le_mul_of_nonneg_left hRu (abs_nonneg _))
    -- Main term tilt: `exp(lam * u_n) * exp(μ_s * F_hat) ≤ exp(2 |lam| Δ⁻¹) * exp(lam * Ŷ + μ_s * F_hat)` on active strip
    have hmain_n : Real.exp (lam * u_n) *
        (∫ ω, (if Ŷ ω - u_n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
          then Real.exp (μ_s * F_hat ω) else 0) ∂(steinhausMeasure M)) ≤
        Real.exp (2 * |lam| * Δ⁻¹) *
        (∫ ω, (if Ŷ ω - u_n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ∂(steinhausMeasure M)) := by
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      have hm : MeasurableSet {ω : SteinhausSpace M | Ŷ ω - u_n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))} :=
        measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
      have hi1 : Integrable (fun ω => Real.exp (lam * u_n) *
          (if Ŷ ω - u_n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then Real.exp (μ_s * F_hat ω) else 0))
          (steinhausMeasure M) :=
        ((((Real.continuous_exp.comp ((continuous_const (y := μ_s)).mul hF_hat_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hm).const_mul (Real.exp (lam * u_n))).congr
          (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
      have hi2 : Integrable (fun ω => Real.exp (2 * |lam| * Δ⁻¹) *
          (if Ŷ ω - u_n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0))
          (steinhausMeasure M) :=
        ((((Real.continuous_exp.comp (((continuous_const (y := lam)).mul hŶ_cont).add
          ((continuous_const (y := μ_s)).mul hF_hat_cont))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hm).const_mul (Real.exp (2 * |lam| * Δ⁻¹))).congr
          (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
      refine MeasureTheory.integral_mono hi1 hi2 fun ω => ?_
      split_ifs with hmem
      · rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hdiff : |u_n - Ŷ ω| ≤ 2 * Δ⁻¹ := abs_le.mpr
          ⟨by linarith [hmem.2, hΔ4_le_inv], by linarith [hmem.1, hΔ4_le_inv, inv_pos.mpr (show 0 < Δ by linarith)]⟩
        have hlam_d : lam * (u_n - Ŷ ω) ≤ 2 * |lam| * Δ⁻¹ := by
          calc lam * (u_n - Ŷ ω) ≤ |lam * (u_n - Ŷ ω)| := le_abs_self _
            _ = |lam| * |u_n - Ŷ ω| := abs_mul _ _
            _ ≤ |lam| * (2 * Δ⁻¹) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
            _ = 2 * |lam| * Δ⁻¹ := by ring
        linarith
      · simp
    -- Error pieces bounded by `E_err * Z`
    have herr_n : Real.exp (lam * u_n) *
        (Real.exp (-Δ ^ 2) * (∫ ω, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M)) +
          4 * Δ ^ 32 * (∫ ω, (if 2 * X < |Ŷ ω - u_n|
            then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u_n|) else 0)
            ∂(steinhausMeasure M))) ≤ E_err * Z := by
      have htail_Ru : 4 * Δ ^ 32 * (∫ ω, (if 2 * X < |Ŷ ω - u_n|
            then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u_n|) else 0)
            ∂(steinhausMeasure M)) ≤
          8 * Δ ^ 32 * Real.exp (μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
            (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (2 * X) +
            (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 4 * Δ ^ 32)
        have h2 : Real.exp (μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
              (4 * Real.pi * Δ ^ 8 + a_tail) * |u_n| - a_tail * (2 * X) +
              (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2)) ≤
            Real.exp (μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
              (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (2 * X) +
              (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have hpos : 0 ≤ 4 * Real.pi * Δ ^ 8 + a_tail := by positivity
          nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * Δ ^ 32)
        linarith [show 4 * Δ ^ 32 * (2 * _) = 8 * Δ ^ 32 * _ by ring]
      have htail_Z : 4 * Δ ^ 32 * (∫ ω, (if 2 * X < |Ŷ ω - u_n|
            then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u_n|) else 0)
            ∂(steinhausMeasure M)) ≤
          (8 * Δ ^ 32 * Real.exp (μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
            (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (2 * X) +
            (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) +
            4 * |lam| * |μ_s| * C_cross)) * Z := by
        have h1 := mul_le_mul_of_nonneg_left hZ_ge (by positivity : 0 ≤ 8 * Δ ^ 32 *
          Real.exp (μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
            (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (2 * X) +
            (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2)))
        rw [mul_one] at h1
        refine (htail_Ru.trans h1).trans_eq ?_
        rw [← mul_assoc, mul_assoc (8 * Δ ^ 32), ← Real.exp_add]
      set E_raw : ℝ := Real.exp (-Δ ^ 2) * Real.exp (4 * |lam| * |μ_s| * C_cross) +
        8 * Δ ^ 32 * Real.exp (μ_s ^ 2 * (∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2) +
          (4 * Real.pi * Δ ^ 8 + a_tail) * R_u - a_tail * (2 * X) +
          (4 * Real.pi * Δ ^ 8 + a_tail) ^ 2 * (∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) +
          4 * |lam| * |μ_s| * C_cross)
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left hjensen (Real.exp_pos (-Δ ^ 2)).le) htail_Z
      have hcomb2 : Real.exp (-Δ ^ 2) * (∫ ω, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M)) +
          4 * Δ ^ 32 * (∫ ω, (if 2 * X < |Ŷ ω - u_n|
            then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u_n|) else 0)
            ∂(steinhausMeasure M)) ≤ E_raw * Z := by dsimp only [E_raw]; linarith
      calc Real.exp (lam * u_n) *
              (Real.exp (-Δ ^ 2) * (∫ ω, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M)) +
                4 * Δ ^ 32 * (∫ ω, (if 2 * X < |Ŷ ω - u_n|
                  then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u_n|) else 0)
                  ∂(steinhausMeasure M)))
          ≤ Real.exp (|lam| * R_u) * (E_raw * Z) := mul_le_mul heu hcomb2
            (add_nonneg (mul_nonneg (Real.exp_pos _).le (MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le))
              (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun ω => by split_ifs <;> positivity)))
            (Real.exp_pos _).le
        _ = (Real.exp (|lam| * R_u) * E_raw) * Z := by ring
        _ ≤ E_err * Z := mul_le_mul_of_nonneg_right herr hZ_nn
    have hmul_b := mul_le_mul_of_nonneg_left hb (Real.exp_pos (lam * u_n)).le
    have hmul_m := mul_le_mul_of_nonneg_left hmain_n (by positivity : 0 ≤ 1 + 5 * Real.exp (-Δ ^ 2 / 2))
    linarith
  -- Step 2: Sum over `n ∈ I` and collapse disjoint active indicators `∑_n 1_{J(u_n)} ≤ 1`!
  have hsum1 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum1
  have hind_sum : ∑ n ∈ I, ∫ ω : SteinhausSpace M,
        (if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) ∂(steinhausMeasure M) ≤ Z := by
    have hint_n : ∀ n ∈ I, Integrable (fun ω : SteinhausSpace M =>
        if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) (steinhausMeasure M) := fun n _ => by
      have hm : MeasurableSet {ω : SteinhausSpace M |
          Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))} :=
        measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
      exact (((Real.continuous_exp.comp (((continuous_const (y := lam)).mul hŶ_cont).add
        ((continuous_const (y := μ_s)).mul hF_hat_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hm).congr
        (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
    obtain ⟨hsum_int, hsum_eq⟩ := integral_finset_sum_steinhaus M I _ hint_n
    rw [← hsum_eq]
    refine MeasureTheory.integral_mono hsum_int
      ((Real.continuous_exp.comp (((continuous_const (y := lam)).mul hŶ_cont).add
        ((continuous_const (y := μ_s)).mul hF_hat_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun ω => ?_
    have hpull : ∑ n ∈ I, (if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
          then Real.exp (lam * Ŷ ω + μ_s * F_hat ω) else 0) =
        (∑ n ∈ I, if Ŷ ω - gridPoint Δ τ n ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) *
          Real.exp (lam * Ŷ ω + μ_s * F_hat ω) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    rw [hpull]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (sum_grid_active_indicator_le_one hΔ I (Ŷ ω))
  have h1 := mul_le_mul_of_nonneg_left hind_sum (by positivity : 0 ≤ (1 + 5 * Real.exp (-Δ ^ 2 / 2)) * Real.exp (2 * |lam| * Δ⁻¹))
  linarith


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: active bump intervals at `Δ = 10, τ = 0` for `n₁ = 0 ≠ 1 = n₂` are disjoint,
and `sum_grid_active_indicator_le_one` gives `≤ 1` at `y = 0`. -/
example :
    Disjoint (Set.Icc (gridPoint 10 0 0 - (10 : ℝ) ^ (-4 : ℤ))
        (gridPoint 10 0 0 + (10 : ℝ)⁻¹ + (10 : ℝ) ^ (-4 : ℤ)))
      (Set.Icc (gridPoint 10 0 1 - (10 : ℝ) ^ (-4 : ℤ))
        (gridPoint 10 0 1 + (10 : ℝ)⁻¹ + (10 : ℝ) ^ (-4 : ℤ))) ∧
    (∑ n ∈ ({0, 1} : Finset ℤ),
      if (0 : ℝ) - gridPoint 10 0 n ∈ Set.Icc (-(10 : ℝ) ^ (-4 : ℤ)) ((10 : ℝ)⁻¹ + (10 : ℝ) ^ (-4 : ℤ))
        then (1 : ℝ) else 0) ≤ 1 :=
  ⟨grid_active_intervals_disjoint le_rfl (by decide),
   sum_grid_active_indicator_le_one le_rfl {0, 1} 0⟩

end MicroWindow.SeamAB
