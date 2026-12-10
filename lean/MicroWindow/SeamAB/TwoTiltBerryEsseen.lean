/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.TwoTiltSmallBall
import MicroWindow.Localization.BFHBump
import MicroWindow.Localization.BernsteinDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Prime-Block Hoeffding Tails, Tilted Bump Split & Prime-Shift MVT

100% pure-Mathlib tail and derivative bounds for `primeBlockSum` (`v_p p^{-it} + w_p p^{-2it}`)
under two-variable tilts `exp(λ Ŷ + μ_s F_hat)` (`this-series`, Wave 2A-2):
1. `steinhaus_primeBlock_mgf_bound`, `steinhaus_primeBlock_exp_tail_bound`,
   `steinhaus_primeBlock_tilted_exp_tail_bound`.
2. `steinhaus_primeBlock_bump_expect_le`: unified `exp(μ_s F_hat)`-weighted bump expectation split.
3. `primeBlock_flip_diff_bound`: exact `θ_p ↦ θ_p + π` MVT + Lemma 3.1 derivative bound
   (using `fourier_two_add_half` so the `w_p` term cancels identically!).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open MicroWindow.RationalMVT
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 2. Hoeffding Tails, Tilted Tails & Bump Expectation for `primeBlockSum` -/

private lemma norm_fourier_int' (k : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier k x‖ = 1 := by
  have h1 : ((‖fourier k x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← fourier_neg, ← fourier_add]; simp
  have h2 : ‖fourier k x‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (fourier k x)]

/-- Hoeffding MGF bound for `steinhausPrimeBlockSum M S hS v w`:
`E_r[exp(t * Ŷ)] ≤ exp((t² / 2) * ∑_{p ∈ S} (‖v p‖ + ‖w p‖)²)`. -/
lemma steinhaus_primeBlock_mgf_bound {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) (t : ℝ) :
    ∫ ω : SteinhausSpace M,
        Real.exp (t * steinhausPrimeBlockSum M S hS v w ω) ∂(steinhausMeasure M) ≤
      Real.exp ((t ^ 2 / 2) * ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2) := by
  have hrew : steinhausPrimeBlockSum M S hS v w = fun ω =>
      ∑ p ∈ S.attach, (v p.1 * fourier (1 : ℤ) (ω ⟨p.1, hS p.2⟩) +
        w p.1 * fourier (2 : ℤ) (ω ⟨p.1, hS p.2⟩)).re := by
    ext ω; unfold steinhausPrimeBlockSum; exact Complex.re_sum _ _
  rw [hrew]
  exact steinhaus_hoeffding_mgf_bound S hS
    (fun p x => (v p * fourier (1 : ℤ) x + w p * fourier (2 : ℤ) x).re)
    (fun p => ‖v p‖ + ‖w p‖)
    (fun p _ => Complex.continuous_re.comp ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
      (continuous_const.mul (fourier (2 : ℤ)).continuous)))
    (fun _ _ => by positivity)
    (fun p _ => (haar_primeBlock_mean_and_var (v p) (w p)).1)
    (fun p _ x => (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul, norm_fourier_int', norm_fourier_int', mul_one, mul_one]))) t

/-- Untilted Hoeffding exponential tail bound for `steinhausPrimeBlockSum`:
`E_r[1_{|Ŷ - u| > R} * exp(lam0 * |Ŷ - u|)] ≤ 2 * exp((lam0 + a) * |u| - a * R + (lam0 + a)² / 2 * V_blk)`. -/
theorem steinhaus_primeBlock_exp_tail_bound {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) (u R : ℝ) {lam0 a : ℝ} (ha : 0 ≤ a) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let V_blk := ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2
    ∫ ω : SteinhausSpace M,
        (if R < |Ŷ ω - u| then Real.exp (lam0 * |Ŷ ω - u|) else 0) ∂(steinhausMeasure M) ≤
      2 * Real.exp ((lam0 + a) * |u| - a * R + (lam0 + a) ^ 2 / 2 * V_blk) := by
  intro Ŷ V_blk
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  set t := lam0 + a
  have hpt : ∀ ω : SteinhausSpace M,
      (if R < |Ŷ ω - u| then Real.exp (lam0 * |Ŷ ω - u|) else 0) ≤
        Real.exp (-a * R) * (Real.exp (t * |u|) * (Real.exp (t * Ŷ ω) + Real.exp (-t * Ŷ ω))) := fun ω => by
    by_cases hR : R < |Ŷ ω - u|
    · simp only [hR, ↓reduceIte]
      have h2 : Real.exp (lam0 * |Ŷ ω - u|) ≤ Real.exp (-a * R) * Real.exp (t * |Ŷ ω - u|) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [t]; nlinarith)
      have h3 : Real.exp (t * |Ŷ ω - u|) ≤ Real.exp (t * |u|) * (Real.exp (t * Ŷ ω) + Real.exp (-t * Ŷ ω)) := by
        have habs_tri : |Ŷ ω - u| ≤ |Ŷ ω| + |u| := by have := abs_sub (Ŷ ω) u; linarith
        rcases le_total 0 t with ht0 | ht0
        · have hle : Real.exp (t * |Ŷ ω - u|) ≤ Real.exp (t * |u|) * Real.exp (t * |Ŷ ω|) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          have hpm : Real.exp (t * |Ŷ ω|) ≤ Real.exp (t * Ŷ ω) + Real.exp (-t * Ŷ ω) := by
            rcases le_total 0 (Ŷ ω) with h0 | h0
            · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-t * Ŷ ω)]
            · rw [abs_of_nonpos h0, show t * -(Ŷ ω) = -t * Ŷ ω by ring]; linarith [Real.exp_pos (t * Ŷ ω)]
          exact hle.trans (mul_le_mul_of_nonneg_left hpm (Real.exp_pos _).le)
        · have hle : t * |Ŷ ω - u| ≤ t * |u| + max (t * Ŷ ω) (-t * Ŷ ω) := by
            have h3' : |u| ≤ |Ŷ ω - u| + |Ŷ ω| := by
              have h := abs_sub_abs_le_abs_sub u (Ŷ ω); rw [abs_sub_comm] at h; linarith
            have h4 : -t * |Ŷ ω| ≤ max (t * Ŷ ω) (-t * Ŷ ω) := by
              rcases le_total 0 (Ŷ ω) with h0 | h0
              · rw [abs_of_nonneg h0]; exact le_max_right _ _
              · rw [abs_of_nonpos h0, show -t * -(Ŷ ω) = t * Ŷ ω by ring]; exact le_max_left _ _
            nlinarith
          have hpm : Real.exp (max (t * Ŷ ω) (-t * Ŷ ω)) ≤ Real.exp (t * Ŷ ω) + Real.exp (-t * Ŷ ω) := by
            rcases le_total (t * Ŷ ω) (-t * Ŷ ω) with h | h
            · rw [max_eq_right h]; linarith [Real.exp_pos (t * Ŷ ω)]
            · rw [max_eq_left h]; linarith [Real.exp_pos (-t * Ŷ ω)]
          exact (Real.exp_le_exp.mpr hle).trans ((Real.exp_add _ _).le.trans
            (mul_le_mul_of_nonneg_left hpm (Real.exp_pos _).le))
      exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
    · simp only [hR, ↓reduceIte]; positivity
  have hL_int : Integrable (fun ω => if R < |Ŷ ω - u| then Real.exp (lam0 * |Ŷ ω - u|) else 0)
      (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M | R < |Ŷ ω - u|} :=
      measurableSet_Ioi.preimage (hŶ_cont.sub continuous_const).abs.measurable
    have hc : Integrable (fun ω => Real.exp (lam0 * |Ŷ ω - u|)) (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul (hŶ_cont.sub continuous_const).abs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hc.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hp_int : Integrable (fun ω => Real.exp (t * Ŷ ω)) (steinhausMeasure M) :=
    (Real.continuous_exp.comp (continuous_const.mul hŶ_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm_int : Integrable (fun ω => Real.exp (-t * Ŷ ω)) (steinhausMeasure M) :=
    (Real.continuous_exp.comp (continuous_const.mul hŶ_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := MeasureTheory.integral_mono hL_int (((hp_int.add hm_int).const_mul _).const_mul _) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add hp_int hm_int] at hmono
  have h1 := steinhaus_primeBlock_mgf_bound S hS v w t
  have h2 : ∫ ω : SteinhausSpace M, Real.exp (-t * Ŷ ω) ∂(steinhausMeasure M) ≤
      Real.exp ((t ^ 2 / 2) * V_blk) := by simpa [neg_sq] using steinhaus_primeBlock_mgf_bound S hS v w (-t)
  refine hmono.trans ?_
  calc Real.exp (-a * R) * (Real.exp (t * |u|) *
          ((∫ ω, Real.exp (t * Ŷ ω) ∂(steinhausMeasure M)) +
            ∫ ω, Real.exp (-t * Ŷ ω) ∂(steinhausMeasure M)))
      ≤ Real.exp (-a * R) * (Real.exp (t * |u|) *
          (Real.exp ((t ^ 2 / 2) * V_blk) + Real.exp ((t ^ 2 / 2) * V_blk))) := by gcongr
    _ = 2 * (Real.exp (-a * R) * Real.exp (t * |u|) * Real.exp ((t ^ 2 / 2) * V_blk)) := by ring
    _ = 2 * Real.exp (t * |u| - a * R + t ^ 2 / 2 * V_blk) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- Elementary weighted AM–GM Cauchy–Schwarz helper for Bochner integrals on a compact space:
for nonnegative integrable `A, B` with `A²`, `B²`, `A*B` integrable and `∫ A² ≤ U_A`, `∫ B² ≤ U_B`:
`∫ A * B ≤ √U_A * √U_B`. -/
lemma integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ} (_hA : ∀ x, 0 ≤ A x) (_hB : ∀ x, 0 ≤ B x)
    (hAB_int : Integrable (fun x => A x * B x) μ)
    (hA2_int : Integrable (fun x => (A x) ^ 2) μ)
    (hB2_int : Integrable (fun x => (B x) ^ 2) μ)
    {U_A U_B : ℝ} (hUA : 0 < U_A) (hUB : 0 < U_B)
    (hIA : ∫ x, (A x) ^ 2 ∂μ ≤ U_A) (hIB : ∫ x, (B x) ^ 2 ∂μ ≤ U_B) :
    ∫ x, A x * B x ∂μ ≤ Real.sqrt U_A * Real.sqrt U_B := by
  set α_w : ℝ := Real.sqrt U_B / Real.sqrt U_A
  have hα_pos : 0 < α_w := div_pos (Real.sqrt_pos.mpr hUB) (Real.sqrt_pos.mpr hUA)
  have hpt : ∀ x, A x * B x ≤ (α_w / 2) * (A x) ^ 2 + (1 / (2 * α_w)) * (B x) ^ 2 := fun x => by
    have hsq : 0 ≤ (α_w * A x - B x) ^ 2 := sq_nonneg _
    have hmul : 2 * α_w * (A x * B x) ≤ α_w ^ 2 * (A x) ^ 2 + (B x) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * α_w)
    have hL : 2 * α_w * (A x * B x) / (2 * α_w) = A x * B x := by field_simp [hα_pos.ne']
    have hR : (α_w ^ 2 * (A x) ^ 2 + (B x) ^ 2) / (2 * α_w) =
        (α_w / 2) * (A x) ^ 2 + (1 / (2 * α_w)) * (B x) ^ 2 := by field_simp [hα_pos.ne']
    linarith
  have hmono := MeasureTheory.integral_mono hAB_int
    ((hA2_int.const_mul _).add (hB2_int.const_mul _)) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [MeasureTheory.integral_add (hA2_int.const_mul _) (hB2_int.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  have h1 : (α_w / 2) * ∫ x, (A x) ^ 2 ∂μ ≤ (α_w / 2) * U_A := mul_le_mul_of_nonneg_left hIA (by positivity)
  have h2 : (1 / (2 * α_w)) * ∫ x, (B x) ^ 2 ∂μ ≤ (1 / (2 * α_w)) * U_B :=
    mul_le_mul_of_nonneg_left hIB (by positivity)
  have heq : (α_w / 2) * U_A + (1 / (2 * α_w)) * U_B = Real.sqrt U_A * Real.sqrt U_B := by
    dsimp only [α_w]
    have hsqA : (Real.sqrt U_A) ^ 2 = U_A := Real.sq_sqrt hUA.le
    have hsqB : (Real.sqrt U_B) ^ 2 = U_B := Real.sq_sqrt hUB.le
    field_simp [(Real.sqrt_pos.mpr hUA).ne', (Real.sqrt_pos.mpr hUB).ne']
    nlinarith [hsqA, hsqB]
  linarith

/-- **Tilted Hoeffding Exponential Tail Bound (`exp(μ_s F_hat)`-weighted, via Cauchy–Schwarz):**
`E_r[exp(μ_s F_hat) * 1_{|Ŷ - u| > R} * exp(lam0 * |Ŷ - u|)] ≤ 2 * exp(μ_s² V_F + (lam0 + a) |u| - a R + (lam0 + a)² V_Y)`. -/
theorem steinhaus_primeBlock_tilted_exp_tail_bound {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w v_F w_F : ℕ → ℂ) (μ_s u R : ℝ) {lam0 a : ℝ} (ha : 0 ≤ a) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let F_hat := steinhausPrimeBlockSum M S hS v_F w_F
    let V_Y := ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 2
    let V_F := ∑ p ∈ S, (‖v_F p‖ + ‖w_F p‖) ^ 2
    ∫ ω : SteinhausSpace M,
        (if R < |Ŷ ω - u| then Real.exp (μ_s * F_hat ω) * Real.exp (lam0 * |Ŷ ω - u|) else 0)
        ∂(steinhausMeasure M) ≤
      2 * Real.exp (μ_s ^ 2 * V_F + (lam0 + a) * |u| - a * R + (lam0 + a) ^ 2 * V_Y) := by
  intro Ŷ F_hat V_Y V_F
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  have hF_hat_cont : Continuous F_hat := continuous_steinhausPrimeBlockSum S hS v_F w_F
  let A : SteinhausSpace M → ℝ := fun ω => Real.exp (μ_s * F_hat ω)
  let B : SteinhausSpace M → ℝ := fun ω => if R < |Ŷ ω - u| then Real.exp (lam0 * |Ŷ ω - u|) else 0
  have hAB_eq : ∀ ω, (if R < |Ŷ ω - u| then Real.exp (μ_s * F_hat ω) * Real.exp (lam0 * |Ŷ ω - u|) else 0) =
      A ω * B ω := fun ω => by dsimp only [A, B]; split_ifs <;> ring
  simp_rw [hAB_eq]
  have hm : MeasurableSet {ω : SteinhausSpace M | R < |Ŷ ω - u|} :=
    measurableSet_Ioi.preimage (hŶ_cont.sub continuous_const).abs.measurable
  have hA_cont : Continuous A := Real.continuous_exp.comp (continuous_const.mul hF_hat_cont)
  have hB_int : Integrable B (steinhausMeasure M) := by
    have hc : Integrable (fun ω => Real.exp (lam0 * |Ŷ ω - u|)) (steinhausMeasure M) :=
      (Real.continuous_exp.comp (continuous_const.mul (hŶ_cont.sub continuous_const).abs)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hc.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [B, Set.indicator])
  have hAB_int : Integrable (fun ω => A ω * B ω) (steinhausMeasure M) := by
    have hc : Integrable (fun ω => A ω * Real.exp (lam0 * |Ŷ ω - u|)) (steinhausMeasure M) :=
      (hA_cont.mul (Real.continuous_exp.comp (continuous_const.mul (hŶ_cont.sub continuous_const).abs))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hc.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [B, Set.indicator])
  have hA2_int : Integrable (fun ω => (A ω) ^ 2) (steinhausMeasure M) :=
    (hA_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB2_int : Integrable (fun ω => (B ω) ^ 2) (steinhausMeasure M) := by
    have hc : Integrable (fun ω => (Real.exp (lam0 * |Ŷ ω - u|)) ^ 2) (steinhausMeasure M) :=
      ((Real.continuous_exp.comp (continuous_const.mul (hŶ_cont.sub continuous_const).abs)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hc.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [B, Set.indicator])
  have hIA : ∫ ω, (A ω) ^ 2 ∂(steinhausMeasure M) ≤ Real.exp (2 * μ_s ^ 2 * V_F) := by
    have hsq : ∀ ω, (A ω) ^ 2 = Real.exp ((2 * μ_s) * F_hat ω) := fun ω => by
      dsimp only [A]; rw [sq, ← Real.exp_add]; congr 1; ring
    simp_rw [hsq]
    exact (steinhaus_primeBlock_mgf_bound S hS v_F w_F (2 * μ_s)).trans_eq (congrArg Real.exp (by ring))
  have hIB : ∫ ω, (B ω) ^ 2 ∂(steinhausMeasure M) ≤
      2 * Real.exp ((2 * lam0 + 2 * a) * |u| - (2 * a) * R + (2 * lam0 + 2 * a) ^ 2 / 2 * V_Y) := by
    have hsq : ∀ ω, (B ω) ^ 2 = if R < |Ŷ ω - u| then Real.exp ((2 * lam0) * |Ŷ ω - u|) else 0 := fun ω => by
      dsimp only [B]; split_ifs
      · rw [sq, ← Real.exp_add]; congr 1; ring
      · simp
    simp_rw [hsq]
    exact steinhaus_primeBlock_exp_tail_bound S hS v w u R (lam0 := 2 * lam0) (a := 2 * a) (by linarith)
  have hcs := integral_mul_le_sqrt_mul_sqrt (fun _ => (Real.exp_pos _).le)
    (fun ω => by dsimp only [B]; split_ifs <;> positivity)
    hAB_int hA2_int hB2_int (Real.exp_pos _) (by positivity) hIA hIB
  refine hcs.trans ?_
  have hsq1 : Real.sqrt (Real.exp (2 * μ_s ^ 2 * V_F)) = Real.exp (μ_s ^ 2 * V_F) := by
    rw [show 2 * μ_s ^ 2 * V_F = (μ_s ^ 2 * V_F) + (μ_s ^ 2 * V_F) by ring, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_pos _).le]
  have hsq2 : Real.sqrt (2 * Real.exp ((2 * lam0 + 2 * a) * |u| - (2 * a) * R + (2 * lam0 + 2 * a) ^ 2 / 2 * V_Y)) ≤
      2 * Real.exp ((lam0 + a) * |u| - a * R + (lam0 + a) ^ 2 * V_Y) := by
    rw [Real.sqrt_mul (by norm_num)]
    have he : Real.sqrt (Real.exp ((2 * lam0 + 2 * a) * |u| - (2 * a) * R + (2 * lam0 + 2 * a) ^ 2 / 2 * V_Y)) =
        Real.exp ((lam0 + a) * |u| - a * R + (lam0 + a) ^ 2 * V_Y) := by
      rw [show (2 * lam0 + 2 * a) * |u| - (2 * a) * R + (2 * lam0 + 2 * a) ^ 2 / 2 * V_Y =
          ((lam0 + a) * |u| - a * R + (lam0 + a) ^ 2 * V_Y) +
            ((lam0 + a) * |u| - a * R + (lam0 + a) ^ 2 * V_Y) by ring,
        Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
    rw [he]
    have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right hrt2 (Real.exp_pos _).le
  calc Real.sqrt (Real.exp (2 * μ_s ^ 2 * V_F)) *
          Real.sqrt (2 * Real.exp ((2 * lam0 + 2 * a) * |u| - (2 * a) * R + (2 * lam0 + 2 * a) ^ 2 / 2 * V_Y))
      ≤ Real.exp (μ_s ^ 2 * V_F) * (2 * Real.exp ((lam0 + a) * |u| - a * R + (lam0 + a) ^ 2 * V_Y)) := by
        rw [hsq1]; exact mul_le_mul_of_nonneg_left hsq2 (Real.exp_pos _).le
    _ = 2 * Real.exp (μ_s ^ 2 * V_F + (lam0 + a) * |u| - a * R + (lam0 + a) ^ 2 * V_Y) := by
        rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Unified `exp(μ_s F_hat)`-Weighted Bump Expectation Split for `primeBlockSum`:**
Works for BOTH `μ_s = 0` (Prop. 3.2) AND `μ_s ≠ 0` (Prop. 3.3)! -/
theorem steinhaus_primeBlock_bump_expect_le {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w v_F w_F : ℕ → ℂ) (μ_s : ℝ) {Δ X : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X) (u : ℝ) :
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let F_hat := steinhausPrimeBlockSum M S hS v_F w_F
    let P := bfhBumpSq Δ X
    ∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) * P.eval (Ŷ ω - u) ∂(steinhausMeasure M) ≤
      (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
        (∫ ω : SteinhausSpace M,
          (if Ŷ ω - u ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
            then Real.exp (μ_s * F_hat ω) else 0) ∂(steinhausMeasure M)) +
      Real.exp (-Δ ^ 2) * (∫ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) ∂(steinhausMeasure M)) +
      4 * Δ ^ 32 *
        (∫ ω : SteinhausSpace M,
          (if 2 * X < |Ŷ ω - u|
            then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0)
          ∂(steinhausMeasure M)) := by
  intro Ŷ F_hat P
  have hŶ_cont : Continuous Ŷ := continuous_steinhausPrimeBlockSum S hS v w
  have hF_hat_cont : Continuous F_hat := continuous_steinhausPrimeBlockSum S hS v_F w_F
  have hE_cont : Continuous (fun ω => Real.exp (μ_s * F_hat ω)) :=
    Real.continuous_exp.comp (continuous_const.mul hF_hat_cont)
  have hpt : ∀ ω : SteinhausSpace M, Real.exp (μ_s * F_hat ω) * P.eval (Ŷ ω - u) ≤
      (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
        (if Ŷ ω - u ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then Real.exp (μ_s * F_hat ω) else 0) +
      Real.exp (-Δ ^ 2) * Real.exp (μ_s * F_hat ω) +
      4 * Δ ^ 32 *
        (if 2 * X < |Ŷ ω - u| then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0) :=
    fun ω => by
      set z := Ŷ ω - u
      have he_nn : 0 ≤ Real.exp (μ_s * F_hat ω) := (Real.exp_pos _).le
      have hP_le : P.eval z ≤
          (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
            (if z ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) +
          Real.exp (-Δ ^ 2) +
          4 * Δ ^ 32 * (if 2 * X < |z| then Real.exp (4 * Real.pi * Δ ^ 8 * |z|) else 0) := by
        have hnn1 : 0 ≤ (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
            (if z ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then (1 : ℝ) else 0) := by split_ifs <;> positivity
        have hnn2 : 0 ≤ Real.exp (-Δ ^ 2) := (Real.exp_pos _).le
        have hnn3 : 0 ≤ 4 * Δ ^ 32 * (if 2 * X < |z| then Real.exp (4 * Real.pi * Δ ^ 8 * |z|) else 0) := by
          split_ifs <;> positivity
        by_cases hz2X : |z| ≤ 2 * X
        · by_cases hmem : z ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))
          · have hle := bfhBumpSq_le_one_add_exp hΔ hX hz2X
            simp only [hmem, ↓reduceIte, mul_one]; linarith
          · have hle := (bfhBumpSq_off_support_le hΔ hX hz2X hmem).2; linarith
        · have hgt : 2 * X < |z| := lt_of_not_ge hz2X
          have hD := bfhBumpPoly_global_bound (X := X) hΔ z
          have hP : P.eval z = ((bfhBumpPoly Δ X).eval z) ^ 2 := by dsimp only [P, bfhBumpSq]; rw [Polynomial.eval_pow]
          have hsq : P.eval z ≤ 4 * Δ ^ 32 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) := by
            rw [hP, ← sq_abs]
            calc |(bfhBumpPoly Δ X).eval z| ^ 2
                ≤ (2 * Δ ^ 16 * Real.exp (2 * Real.pi * Δ ^ 8 * |z|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hD 2
              _ = 4 * Δ ^ 32 * (Real.exp (2 * Real.pi * Δ ^ 8 * |z|) * Real.exp (2 * Real.pi * Δ ^ 8 * |z|)) := by ring
              _ = 4 * Δ ^ 32 * Real.exp (4 * Real.pi * Δ ^ 8 * |z|) := by rw [← Real.exp_add]; congr 2; ring
          simp only [hgt, ↓reduceIte]; linarith
      have hmul := mul_le_mul_of_nonneg_left hP_le he_nn
      refine hmul.trans_eq ?_
      split_ifs <;> ring
  have hI1 : Integrable (fun ω =>
      if Ŷ ω - u ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then Real.exp (μ_s * F_hat ω) else 0)
      (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M |
        Ŷ ω - u ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ))} :=
      measurableSet_Icc.preimage (hŶ_cont.sub continuous_const).measurable
    exact ((hE_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator hm).congr
      (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hI2 : Integrable (fun ω => Real.exp (μ_s * F_hat ω)) (steinhausMeasure M) :=
    hE_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI3 : Integrable (fun ω =>
      if 2 * X < |Ŷ ω - u| then Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|) else 0)
      (steinhausMeasure M) := by
    have hm : MeasurableSet {ω : SteinhausSpace M | 2 * X < |Ŷ ω - u|} :=
      measurableSet_Ioi.preimage (hŶ_cont.sub continuous_const).abs.measurable
    have hc : Integrable (fun ω => Real.exp (μ_s * F_hat ω) * Real.exp (4 * Real.pi * Δ ^ 8 * |Ŷ ω - u|))
        (steinhausMeasure M) :=
      (hE_cont.mul (Real.continuous_exp.comp (continuous_const.mul (hŶ_cont.sub continuous_const).abs))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hc.indicator hm).congr (Filter.Eventually.of_forall fun ω => by simp [Set.indicator])
  have hL : Integrable (fun ω => Real.exp (μ_s * F_hat ω) * P.eval (Ŷ ω - u)) (steinhausMeasure M) :=
    (hE_cont.mul (P.continuous.comp (hŶ_cont.sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h12 : Integrable (fun ω =>
      (1 + 5 * Real.exp (-Δ ^ 2 / 2)) *
        (if Ŷ ω - u ∈ Set.Icc (-Δ ^ (-4 : ℤ)) (Δ⁻¹ + Δ ^ (-4 : ℤ)) then Real.exp (μ_s * F_hat ω) else 0) +
      Real.exp (-Δ ^ 2) * Real.exp (μ_s * F_hat ω)) (steinhausMeasure M) :=
    (hI1.const_mul _).add (hI2.const_mul _)
  have hmono := MeasureTheory.integral_mono hL (h12.add (hI3.const_mul _)) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [MeasureTheory.integral_add h12 (hI3.const_mul _),
    MeasureTheory.integral_add (hI1.const_mul _) (hI2.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  exact hmono

/-! ## 3. Exact Prime-Shift MVT + Lemma 3.1 Derivative Bound for `primeBlockSum` -/

/-- **Pointwise `θ_p ↦ θ_p + π` MVT + Lemma 3.1 Bound for `primeBlockSum`:**
Because `fourier 2 (x + 1/2) = fourier 2 x` (`fourier_two_add_half`), the prime-square term
`w_p cos(2 θ_p)` cancels identically under `ω_p ↦ ω_p + 1/2`! -/
theorem primeBlock_flip_diff_bound {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) {p : ℕ} (hp : p ∈ S) {Δ X : ℝ} (hΔ : 10 ≤ Δ) (hX : 1 ≤ X)
    (hstep : 2 * ‖v p‖ ≤ Δ ^ (-4 : ℤ)) (u : ℝ) (ω : SteinhausSpace M) :
    let q₀ : {q : ℕ // q ∈ primesUpTo M} := ⟨p, hS hp⟩
    let flip : SteinhausSpace M → SteinhausSpace M :=
      fun ω' q => if q = q₀ then ω' q + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else ω' q
    let Ŷ := steinhausPrimeBlockSum M S hS v w
    let P := bfhBumpSq Δ X
    let d := (bfhBumpPoly Δ X).natDegree
    |P.eval (Ŷ ω - u) - P.eval (Ŷ (flip ω) - u)| ≤
      2 * ‖v p‖ *
        ((if Ŷ ω - u ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) +
          2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) +
          (if X - 1 < |Ŷ ω - u| then
            16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * (|Ŷ ω - u| + 1)) else 0)) := by
  intro q₀ flip Ŷ P d
  have hŶ_flip : Ŷ (flip ω) = Ŷ ω - 2 * (v p * fourier (1 : ℤ) (ω q₀)).re := by
    have hexp : ∀ ω' : SteinhausSpace M, Ŷ ω' = ∑ r ∈ S.attach,
        (v r.1 * fourier (1 : ℤ) (ω' ⟨r.1, hS r.2⟩) + w r.1 * fourier (2 : ℤ) (ω' ⟨r.1, hS r.2⟩)).re :=
      fun ω' => by unfold Ŷ steinhausPrimeBlockSum; exact Complex.re_sum _ _
    rw [hexp (flip ω), hexp ω]
    have hmem : (⟨p, hp⟩ : {r : ℕ // r ∈ S}) ∈ S.attach := Finset.mem_attach _ _
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ r ∈ S.attach.erase ⟨p, hp⟩,
          (v r.1 * fourier (1 : ℤ) (flip ω ⟨r.1, hS r.2⟩) + w r.1 * fourier (2 : ℤ) (flip ω ⟨r.1, hS r.2⟩)).re =
        ∑ r ∈ S.attach.erase ⟨p, hp⟩,
          (v r.1 * fourier (1 : ℤ) (ω ⟨r.1, hS r.2⟩) + w r.1 * fourier (2 : ℤ) (ω ⟨r.1, hS r.2⟩)).re := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : (⟨r.1, hS r.2⟩ : {q : ℕ // q ∈ primesUpTo M}) ≠ q₀ := fun h =>
        (Finset.mem_erase.mp hr).1 (Subtype.ext (congrArg (fun x : {q : ℕ // q ∈ primesUpTo M} => x.1) h))
      simp only [flip, hne, ↓reduceIte]
    have hp_term : (v p * fourier (1 : ℤ) (flip ω q₀) + w p * fourier (2 : ℤ) (flip ω q₀)).re =
        (v p * fourier (1 : ℤ) (ω q₀) + w p * fourier (2 : ℤ) (ω q₀)).re -
          2 * (v p * fourier (1 : ℤ) (ω q₀)).re := by
      simp only [flip, ↓reduceIte, fourier_one_add_half', fourier_two_add_half, mul_neg,
        Complex.add_re, Complex.neg_re]; ring
    rw [hrest]; change (v p * fourier (1 : ℤ) (flip ω q₀) + w p * fourier (2 : ℤ) (flip ω q₀)).re + _ = _
    rw [hp_term]; ring
  set z := Ŷ ω - u
  set z' := Ŷ (flip ω) - u
  have hdiff_le : |z - z'| ≤ 2 * ‖v p‖ := by
    have hsub : z - z' = 2 * (v p * fourier (1 : ℤ) (ω q₀)).re := by dsimp only [z, z']; rw [hŶ_flip]; ring
    rw [hsub, abs_mul, abs_of_pos two_pos]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by norm_num)
    rw [norm_mul, norm_fourier_int', mul_one]
  have hderiv_bd : ∃ ξ : ℝ, |ξ - z| ≤ 2 * ‖v p‖ ∧
      |P.eval z - P.eval z'| ≤ 2 * ‖v p‖ * |P.derivative.eval ξ| := by
    rcases lt_trichotomy z z' with hlt | heq | hgt
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x)
        (fun x => P.derivative.eval x) hlt P.continuous.continuousOn (fun x _ => P.hasDerivAt x)
      refine ⟨ξ, abs_le.mpr ⟨by linarith [hξ_mem.1, (abs_le.mp hdiff_le).1, (abs_le.mp hdiff_le).2],
        by linarith [hξ_mem.2, (abs_le.mp hdiff_le).1, (abs_le.mp hdiff_le).2]⟩, ?_⟩
      have hval : P.eval z' - P.eval z = P.derivative.eval ξ * (z' - z) := by
        rw [hξ_eq]; field_simp [(by linarith : z' - z ≠ 0)]
      rw [abs_sub_comm, hval, abs_mul, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)).trans_eq (mul_comm _ _)
    · refine ⟨z, by simp [norm_nonneg], by rw [heq, sub_self, abs_zero]; positivity⟩
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x)
        (fun x => P.derivative.eval x) hgt P.continuous.continuousOn (fun x _ => P.hasDerivAt x)
      refine ⟨ξ, abs_le.mpr ⟨by linarith [hξ_mem.1, (abs_le.mp hdiff_le).1, (abs_le.mp hdiff_le).2],
        by linarith [hξ_mem.2, (abs_le.mp hdiff_le).1, (abs_le.mp hdiff_le).2]⟩, ?_⟩
      have hval : P.eval z - P.eval z' = P.derivative.eval ξ * (z - z') := by
        rw [hξ_eq]; field_simp [(by linarith : z - z' ≠ 0)]
      rw [hval, abs_mul]
      exact (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)).trans_eq (mul_comm _ _)
  obtain ⟨ξ, hξ_dist, hP_mvt⟩ := hderiv_bd
  have hΔ4_le1 : Δ ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg, zpow_ofNat]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hlem := f141_lemma31_bernstein_deriv hΔ hX ξ
  have h1 : (if ξ ∈ Set.Icc (-2 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 2 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) ≤
      (if z ∈ Set.Icc (-3 * Δ ^ (-4 : ℤ)) (Δ⁻¹ + 3 * Δ ^ (-4 : ℤ)) then 800 * Δ ^ 12 else 0) := by
    split_ifs with hξm hzm
    · exact le_rfl
    · exfalso; apply hzm
      have hd := abs_le.mp (hξ_dist.trans hstep)
      exact ⟨by linarith [hξm.1, hd.1, hd.2], by linarith [hξm.2, hd.1, hd.2]⟩
    · positivity
    · exact le_rfl
  have h2 : (if |ξ| ≤ X then 2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) else 0) ≤
      2 * (d : ℝ) * Δ ^ 4 * Real.exp (-Δ ^ 2) := by split_ifs <;> [exact le_rfl; positivity]
  have h3 : (if X < |ξ| then 16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * |ξ|) else 0) ≤
      (if X - 1 < |z| then
        16 * Real.pi * Δ ^ 40 * Real.exp (4 * Real.pi * Δ ^ 8 * (|z| + 1)) else 0) := by
    split_ifs with hξX hzX
    · have hξ_abs : |ξ| ≤ |z| + 1 := by
        linarith [abs_sub_abs_le_abs_sub ξ z, hξ_dist.trans (hstep.trans hΔ4_le1)]
      gcongr
    · exfalso; apply hzX
      linarith [abs_sub_abs_le_abs_sub ξ z, hξ_dist.trans (hstep.trans hΔ4_le1)]
    · positivity
    · exact le_rfl
  exact hP_mvt.trans (mul_le_mul_of_nonneg_left (by linarith [hlem, h1, h2, h3]) (by positivity))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `steinhaus_primeBlock_mgf_bound` on `S = {2}` at `v = 1, w = 1, t = 1`. -/
example :
    ∫ ω : SteinhausSpace 2,
        Real.exp (1 * steinhausPrimeBlockSum 2 {2}
          (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
          (fun _ => 1) (fun _ => 1) ω) ∂(steinhausMeasure 2) ≤
      Real.exp ((1 ^ 2 / 2) * ∑ _p ∈ ({2} : Finset ℕ), (‖(1 : ℂ)‖ + ‖(1 : ℂ)‖) ^ 2) :=
  steinhaus_primeBlock_mgf_bound {2}
    (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
    (fun _ => 1) (fun _ => 1) 1

end MicroWindow.SeamAB
