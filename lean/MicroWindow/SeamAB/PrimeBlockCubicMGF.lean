/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.GlobalTiltDerivBlock1
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Zero-`z_ℓ`-Loss Cubic MGF for `primeBlockSum`

100% pure-Mathlib cubic MGF bound for `S_ell_j` with ZERO `z_ℓ` loss (`this-series`):
1. `steinhaus_cubic_mgf_primeBlock`: universal cubic MGF bound for `steinhausPrimeBlockSum`,
   `E_r[exp(lam * Ŷ)] ≤ exp((lam² / 2) * blockVar S v w + |lam|³ * ∑_{p ∈ S} (‖v p‖ + ‖w p‖)³)`
   valid for ALL `lam : ℝ`.
2. `sum_inv_p_sqrt_p_tail_le`: telescoping bound `∑_{p ∈ Icc (A + 1) (B + 1)} 1 / (p √p) ≤ 2 / √A`.
3. `sum_primeBlock_cube_le`: uniform `O(1)` cube sum
   `∑_{p ∈ primeSet (T_j ℓ T)} (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖)³ ≤ 300`
   (splitting at `y₁ = T₁^{1/K}` so there is ZERO `z_ℓ` loss!).
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open MicroWindow.RationalMVT
open MicroWindow.SeamC
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

private lemma norm_fourier_cube (k : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier k x‖ = 1 := by
  have h1 : ((‖fourier k x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← fourier_neg, ← fourier_add]; simp
  have h2 : ‖fourier k x‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (fourier k x)]

/-- **Universal Cubic MGF Bound for `steinhausPrimeBlockSum` (ALL `lam : ℝ`):**
`E_r[exp(lam * Ŷ)] ≤ exp((lam² / 2) * blockVar S v w + |lam|³ * ∑_{p ∈ S} (‖v p‖ + ‖w p‖)³)`. -/
theorem steinhaus_cubic_mgf_primeBlock {M : ℕ} (S : Finset ℕ) (hS : S ⊆ primesUpTo M)
    (v w : ℕ → ℂ) (lam : ℝ) :
    ∫ ω : SteinhausSpace M, Real.exp (lam * steinhausPrimeBlockSum M S hS v w ω) ∂(steinhausMeasure M) ≤
      Real.exp ((lam ^ 2 / 2) * blockVar S v w + |lam| ^ 3 * ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 3) := by
  let μ := @AddCircle.haarAddCircle (1 : ℝ) _
  let fp : ℕ → AddCircle (1 : ℝ) → ℝ := fun p x => (v p * fourier (1 : ℤ) x + w p * fourier (2 : ℤ) x).re
  have hfp_cont : ∀ p, Continuous (fp p) := fun p =>
    Complex.continuous_re.comp ((continuous_const.mul (fourier (1 : ℤ)).continuous).add
      (continuous_const.mul (fourier (2 : ℤ)).continuous))
  have hpt : ∀ ω : SteinhausSpace M,
      Real.exp (lam * steinhausPrimeBlockSum M S hS v w ω) =
        ∏ q : {q : ℕ // q ∈ primesUpTo M}, (if q.1 ∈ S then Real.exp (lam * fp q.1 (ω q)) else 1) := fun ω => by
    unfold steinhausPrimeBlockSum
    rw [Complex.re_sum, Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter]
    refine Finset.prod_bij (fun p _ => (⟨p.1, hS p.2⟩ : {q : ℕ // q ∈ primesUpTo M})) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
    · intro p₁ _ p₂ _ heq; exact Subtype.ext (congrArg (fun x : {q : ℕ // q ∈ primesUpTo M} => x.1) heq)
    · intro q hq; exact ⟨⟨q.1, (Finset.mem_filter.mp hq).2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · intro _ _; rfl
  simp_rw [hpt]
  unfold RationalMVT.steinhausMeasure
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (q : {q : ℕ // q ∈ primesUpTo M}) (x : AddCircle (1 : ℝ)) =>
      if q.1 ∈ S then Real.exp (lam * fp q.1 x) else 1)]
  have hexp_eq : Real.exp ((lam ^ 2 / 2) * blockVar S v w + |lam| ^ 3 * ∑ p ∈ S, (‖v p‖ + ‖w p‖) ^ 3) =
      ∏ q : {q : ℕ // q ∈ primesUpTo M},
        (if q.1 ∈ S then Real.exp ((lam ^ 2 / 2) * ((‖v q.1‖ ^ 2 + ‖w q.1‖ ^ 2) / 2) +
          |lam| ^ 3 * (‖v q.1‖ + ‖w q.1‖) ^ 3) else 1) := by
    rw [← Finset.prod_filter, ← Real.exp_sum]
    congr 1; unfold blockVar; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_bij (fun p hp => (⟨p, hS hp⟩ : {q : ℕ // q ∈ primesUpTo M})) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · intro _ _ _ _ heq; exact congrArg Subtype.val heq
    · intro q hq; exact ⟨q.1, (Finset.mem_filter.mp hq).2, Subtype.ext rfl⟩
    · intro _ _; ring
  rw [hexp_eq]
  refine Finset.prod_le_prod₀ (fun q _ => MeasureTheory.integral_nonneg fun x => by split_ifs <;> positivity) fun q _ => ?_
  by_cases hq : q.1 ∈ S
  · simp only [hq, ↓reduceIte]
    set B := ‖v q.1‖ + ‖w q.1‖
    have hfp_le : ∀ x : AddCircle (1 : ℝ), |fp q.1 x| ≤ B := fun x =>
      (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul, norm_fourier_cube 1 x, norm_fourier_cube 2 x, mul_one, mul_one]))
    by_cases hsmall : |lam| * B ≤ 1
    · have hpt1 : ∀ x : AddCircle (1 : ℝ),
          Real.exp (lam * fp q.1 x) ≤
            1 + lam * fp q.1 x + (lam ^ 2 / 2) * (fp q.1 x) ^ 2 + |lam| ^ 3 * B ^ 3 := fun x => by
        have habs : |lam * fp q.1 x| ≤ 1 := by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hfp_le x) (abs_nonneg _)).trans hsmall
        have h1 := exp_le_quadratic_add_cubic habs
        have hcub : |lam * fp q.1 x| ^ 3 ≤ |lam| ^ 3 * B ^ 3 := by
          rw [abs_mul, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hfp_le x) 3) (by positivity)
        have hsq : (lam * fp q.1 x) ^ 2 / 2 = (lam ^ 2 / 2) * (fp q.1 x) ^ 2 := by ring
        have hnn : 0 ≤ |lam * fp q.1 x| ^ 3 := by positivity
        linarith
      have hc0 : Integrable (fun x : AddCircle (1 : ℝ) => Real.exp (lam * fp q.1 x)) μ :=
        (Real.continuous_exp.comp (continuous_const.mul (hfp_cont q.1))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hc1 : Integrable (fun x : AddCircle (1 : ℝ) => lam * fp q.1 x) μ :=
        (continuous_const.mul (hfp_cont q.1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hc2 : Integrable (fun x : AddCircle (1 : ℝ) => (lam ^ 2 / 2) * (fp q.1 x) ^ 2) μ :=
        (continuous_const.mul ((hfp_cont q.1).pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h12 : Integrable (fun x : AddCircle (1 : ℝ) => 1 + lam * fp q.1 x) μ := (integrable_const _).add hc1
      have h123 : Integrable (fun x : AddCircle (1 : ℝ) => 1 + lam * fp q.1 x + (lam ^ 2 / 2) * (fp q.1 x) ^ 2) μ := h12.add hc2
      have hmono := MeasureTheory.integral_mono hc0 (h123.add (integrable_const (|lam| ^ 3 * B ^ 3))) hpt1
      dsimp only [Pi.add_apply] at hmono
      rw [MeasureTheory.integral_add h123 (integrable_const _), MeasureTheory.integral_add h12 hc2,
        MeasureTheory.integral_add (integrable_const _) hc1,
        MeasureTheory.integral_const, MeasureTheory.integral_const, probReal_univ, one_smul, one_smul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        (haar_primeBlock_mean_and_var (v q.1) (w q.1)).1, (haar_primeBlock_mean_and_var (v q.1) (w q.1)).2,
        mul_zero, add_zero] at hmono
      have h1e := Real.add_one_le_exp ((lam ^ 2 / 2) * ((‖v q.1‖ ^ 2 + ‖w q.1‖ ^ 2) / 2) + |lam| ^ 3 * B ^ 3)
      linarith
    · push Not at hsmall
      have hpt2 : ∀ x : AddCircle (1 : ℝ),
          Real.exp (lam * fp q.1 x) ≤
            Real.exp ((lam ^ 2 / 2) * ((‖v q.1‖ ^ 2 + ‖w q.1‖ ^ 2) / 2) + |lam| ^ 3 * B ^ 3) := fun x => by
        refine Real.exp_le_exp.mpr ?_
        have h1 : lam * fp q.1 x ≤ |lam| * B :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfp_le x) (abs_nonneg _))
        have h2 : |lam| * B ≤ |lam| ^ 3 * B ^ 3 := by
          rw [← mul_pow]; nlinarith [hsmall, sq_nonneg (|lam| * B - 1)]
        have h3 : 0 ≤ (lam ^ 2 / 2) * ((‖v q.1‖ ^ 2 + ‖w q.1‖ ^ 2) / 2) := by positivity
        linarith
      have hc0 : Integrable (fun x : AddCircle (1 : ℝ) => Real.exp (lam * fp q.1 x)) μ :=
        (Real.continuous_exp.comp (continuous_const.mul (hfp_cont q.1))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hmono := MeasureTheory.integral_mono hc0 (integrable_const _) hpt2
      rw [MeasureTheory.integral_const, probReal_univ, one_smul] at hmono
      exact hmono
  · simp [hq]

/-- Telescoping bound `∑_{p ∈ Icc (A + 1) (B + 1)} 1 / (p * √p) ≤ 2 / √A` for `1 ≤ A`. -/
lemma sum_inv_p_sqrt_p_tail_le {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    ∑ p ∈ Finset.Icc (A + 1) (B + 1), (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 2 / Real.sqrt (A : ℝ) := by
  by_cases hAB : B < A
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  have ht : ∀ p ∈ Finset.Icc (A + 1) (B + 1),
      (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 2 * (1 / Real.sqrt ((p : ℝ) - 1) - 1 / Real.sqrt (p : ℝ)) := fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by have := (Finset.mem_Icc.mp hp).1; exact_mod_cast (by omega : 2 ≤ p)
    have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsm : 0 < Real.sqrt ((p : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hdiff : Real.sqrt (p : ℝ) - Real.sqrt ((p : ℝ) - 1) =
        1 / (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)) := by
      rw [eq_div_iff (by positivity)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (p : ℝ) by linarith), Real.sq_sqrt (show (0 : ℝ) ≤ (p : ℝ) - 1 by linarith)]
    have hsub : 1 / Real.sqrt ((p : ℝ) - 1) - 1 / Real.sqrt (p : ℝ) =
        (Real.sqrt (p : ℝ) - Real.sqrt ((p : ℝ) - 1)) / (Real.sqrt ((p : ℝ) - 1) * Real.sqrt (p : ℝ)) := by
      field_simp [hsm.ne', hsp.ne']
    rw [hsub, hdiff, div_div]
    have hle : Real.sqrt ((p : ℝ) - 1) ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have hden : (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)) * (Real.sqrt ((p : ℝ) - 1) * Real.sqrt (p : ℝ)) ≤
        2 * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have h1 : Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1) ≤ 2 * Real.sqrt (p : ℝ) := by linarith
      have h2 : Real.sqrt ((p : ℝ) - 1) * Real.sqrt (p : ℝ) ≤ (p : ℝ) :=
        (mul_le_mul_of_nonneg_right hle hsp.le).trans_eq (Real.mul_self_sqrt (by linarith))
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith [show 2 * Real.sqrt (p : ℝ) * (p : ℝ) = 2 * ((p : ℝ) * Real.sqrt (p : ℝ)) by ring]
    rw [show 2 * (1 / ((Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)) * (Real.sqrt ((p : ℝ) - 1) * Real.sqrt (p : ℝ)))) =
      2 / ((Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)) * (Real.sqrt ((p : ℝ) - 1) * Real.sqrt (p : ℝ))) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine (Finset.sum_le_sum ht).trans ?_
  rw [← Finset.mul_sum]
  have htel : ∀ M : ℕ, A ≤ M →
      ∑ p ∈ Finset.Icc (A + 1) (M + 1), (1 / Real.sqrt ((p : ℝ) - 1) - 1 / Real.sqrt (p : ℝ)) =
        1 / Real.sqrt (A : ℝ) - 1 / Real.sqrt ((M : ℝ) + 1) := by
    intro M hM; induction M with
    | zero => omega
    | succ k ih =>
      by_cases hk : k < A
      · have hkA : k + 1 = A := by omega
        rw [hkA, Finset.Icc_self, Finset.sum_singleton]
        have hsub : ((A + 1 : ℕ) : ℝ) - 1 = (A : ℝ) := by push_cast; ring
        rw [hsub]; push_cast; ring
      · rw [Finset.sum_Icc_succ_top (by omega : A + 1 ≤ k + 2), ih (by omega)]
        have hsub : ((k + 2 : ℕ) : ℝ) - 1 = (k : ℝ) + 1 := by push_cast; ring
        have htop : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hsub, htop]; ring
  rw [htel B (by omega)]
  have hnn : (0 : ℝ) ≤ 1 / Real.sqrt ((B : ℝ) + 1) := by positivity
  linarith [show 2 * (1 / Real.sqrt (A : ℝ)) = 2 / Real.sqrt (A : ℝ) by ring]

private lemma prime_cube_small_le {p : ℕ} (hpr : Nat.Prime p) {z δ K : ℝ} (hδ : 0 < δ)
    (hKz : 4 * (10 + 2 * Z_lam (δ * Real.log z)) ≤ K) (_hK : 1 ≤ K)
    (hpz : (p : ℝ) ≤ z) (hlog_le : Real.log (p : ℝ) / Real.log z ≤ 1 / K) (hLz : 0 < Real.log z) :
    (‖v_x z δ p‖ + ‖w_x z δ p‖) ^ 3 ≤ 64 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log z) := Z_lam_nonneg (mul_pos hδ hLz)
  have hv_bd : ‖v_x z δ p‖ ≤ 2 / Real.sqrt (p : ℝ) := by
    have hb1 := (abs_b_delta_prime_add_one_le hpr hpz hδ).1
    have hprod : (Real.log (p : ℝ) / Real.log z) * (10 + 2 * Z_lam (δ * Real.log z)) ≤ 1 / 4 := by
      calc _ ≤ (1 / K) * (10 + 2 * Z_lam (δ * Real.log z)) := mul_le_mul_of_nonneg_right hlog_le (by linarith)
        _ ≤ 1 / 4 := by rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
    have hb_le : |b_delta p z δ| ≤ 2 := by
      have := abs_le.mp (hb1.trans hprod); exact abs_le.mpr ⟨by linarith, by linarith⟩
    unfold v_x c_prime
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp_pos)]
    have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) hrp).trans hb_le)
      (inv_nonneg.mpr (Real.sqrt_pos.mpr hp_pos).le)
  have hw_bd : ‖w_x z δ p‖ ≤ 2 / Real.sqrt (p : ℝ) := by
    unfold w_x; split_ifs with hpsq
    · have hp2z : (p : ℝ) ^ 2 ≤ z := by
        calc (p : ℝ) ^ 2 ≤ (Real.sqrt z) ^ 2 := pow_le_pow_left₀ hp_pos.le hpsq 2
          _ = z := Real.sq_sqrt (by linarith [hp_pos, hpz])
      have hb2 := abs_b_delta_prime_sq_le hpr hp2z hδ
      have hu_nn : 0 ≤ 2 * Real.log (p : ℝ) / Real.log z :=
        div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hpr.one_le))) hLz.le
      have hu_le1 : 2 * Real.log (p : ℝ) / Real.log z ≤ 1 := by
        rw [div_le_one hLz, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
        exact Real.log_le_log (pow_pos hp_pos 2) hp2z
      have hu_K : 2 * Real.log (p : ℝ) / Real.log z ≤ 2 / K := by
        rw [show 2 * Real.log (p : ℝ) / Real.log z = 2 * (Real.log (p : ℝ) / Real.log z) by ring,
          show 2 / K = 2 * (1 / K) by ring]; linarith
      have hb_le : |b_delta (p ^ 2) z δ| ≤ 2 := by
        have hprod : (2 * Real.log (p : ℝ) / Real.log z) * (1 - 2 * Real.log (p : ℝ) / Real.log z) ≤ 2 / K := by
          nlinarith
        have h1 : 5 * (2 * Real.log (p : ℝ) / Real.log z) +
            (2 * Real.log (p : ℝ) / Real.log z) * (1 - 2 * Real.log (p : ℝ) / Real.log z) *
              Z_lam (δ * Real.log z) ≤ 1 := by
          calc _ ≤ 5 * (2 / K) + (2 / K) * Z_lam (δ * Real.log z) :=
                add_le_add (by linarith) (mul_le_mul_of_nonneg_right hprod hZ_nn)
            _ = (10 + 2 * Z_lam (δ * Real.log z)) / K := by ring
            _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith [hb2]
      unfold c_primeSq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _), Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp_pos]
      have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith)
      have hinv : (p : ℝ)⁻¹ ≤ (Real.sqrt (p : ℝ))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hp_pos) (by
          rw [Real.sqrt_le_left hp_pos.le]; nlinarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.two_le])
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) hrp).trans hb_le)
        (inv_nonneg.mpr hp_pos.le)).trans (mul_le_mul_of_nonneg_left hinv (by norm_num))
    · simp only [norm_zero]; positivity
  have hsum4 : ‖v_x z δ p‖ + ‖w_x z δ p‖ ≤ 4 / Real.sqrt (p : ℝ) := by
    have : 2 / Real.sqrt (p : ℝ) + 2 / Real.sqrt (p : ℝ) = 4 / Real.sqrt (p : ℝ) := by ring
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hsum4 3
  refine hpow.trans_eq ?_
  have hsq : (Real.sqrt (p : ℝ)) ^ 3 = (p : ℝ) * Real.sqrt (p : ℝ) := by
    rw [show (Real.sqrt (p : ℝ)) ^ 3 = (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * Real.sqrt (p : ℝ) by ring,
      Real.mul_self_sqrt hp_pos.le]
  rw [div_pow, hsq]; ring

private lemma prime_cube_large_le {p : ℕ} (hpr : Nat.Prime p) {z δ : ℝ} (hδ : 0 < δ)
    (hpz : (p : ℝ) ≤ z) (hLz : 0 < Real.log z) :
    (‖v_x z δ p‖ + ‖w_x z δ p‖) ^ 3 ≤
      (22 + 3 * Z_lam (δ * Real.log z)) ^ 3 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log z) := Z_lam_nonneg (mul_pos hδ hLz)
  have hv_bd : ‖v_x z δ p‖ ≤ (11 + 2 * Z_lam (δ * Real.log z)) / Real.sqrt (p : ℝ) := by
    have hb1 := (abs_b_delta_prime_add_one_le hpr hpz hδ).1
    have hu1 : Real.log (p : ℝ) / Real.log z ≤ 1 := (div_le_one hLz).mpr (Real.log_le_log hp_pos hpz)
    have hb_le : |b_delta p z δ| ≤ 11 + 2 * Z_lam (δ * Real.log z) := by
      have h1 : (Real.log (p : ℝ) / Real.log z) * (10 + 2 * Z_lam (δ * Real.log z)) ≤
          10 + 2 * Z_lam (δ * Real.log z) := mul_le_of_le_one_left (by linarith) hu1
      have := abs_le.mp (hb1.trans h1); exact abs_le.mpr ⟨by linarith, by linarith⟩
    unfold v_x c_prime
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), abs_inv, abs_of_pos (Real.sqrt_pos.mpr hp_pos)]
    have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) hrp).trans hb_le)
      (inv_nonneg.mpr (Real.sqrt_pos.mpr hp_pos).le)
  have hw_bd : ‖w_x z δ p‖ ≤ (11 + Z_lam (δ * Real.log z)) / Real.sqrt (p : ℝ) := by
    unfold w_x; split_ifs with hpsq
    · have hp2z : (p : ℝ) ^ 2 ≤ z := by
        calc (p : ℝ) ^ 2 ≤ (Real.sqrt z) ^ 2 := pow_le_pow_left₀ hp_pos.le hpsq 2
          _ = z := Real.sq_sqrt (by linarith [hp_pos, hpz])
      have hb2 := abs_b_delta_prime_sq_le hpr hp2z hδ
      have hu_le1 : 2 * Real.log (p : ℝ) / Real.log z ≤ 1 := by
        rw [div_le_one hLz, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
        exact Real.log_le_log (pow_pos hp_pos 2) hp2z
      have hu_nn : 0 ≤ 2 * Real.log (p : ℝ) / Real.log z :=
        div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hpr.one_le))) hLz.le
      have hb_le : |b_delta (p ^ 2) z δ| ≤ 11 + Z_lam (δ * Real.log z) := by
        have : (2 * Real.log (p : ℝ) / Real.log z) * (1 - 2 * Real.log (p : ℝ) / Real.log z) ≤ 1 := by
          nlinarith [sq_nonneg (2 * Real.log (p : ℝ) / Real.log z - 1 / 2)]
        nlinarith
      unfold c_primeSq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _), Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_pos hp_pos]
      have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith)
      have hinv : (p : ℝ)⁻¹ ≤ (Real.sqrt (p : ℝ))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr hp_pos) (by
          rw [Real.sqrt_le_left hp_pos.le]; nlinarith [show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.two_le])
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) hrp).trans hb_le)
        (inv_nonneg.mpr hp_pos.le)).trans (mul_le_mul_of_nonneg_left hinv (by linarith))
    · simp only [norm_zero]; positivity
  have hsum_bd : ‖v_x z δ p‖ + ‖w_x z δ p‖ ≤ (22 + 3 * Z_lam (δ * Real.log z)) / Real.sqrt (p : ℝ) := by
    have : (11 + 2 * Z_lam (δ * Real.log z)) / Real.sqrt (p : ℝ) +
        (11 + Z_lam (δ * Real.log z)) / Real.sqrt (p : ℝ) =
        (22 + 3 * Z_lam (δ * Real.log z)) / Real.sqrt (p : ℝ) := by ring
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) hsum_bd 3
  have hden_eq : (Real.sqrt (p : ℝ)) ^ 3 = (p : ℝ) * Real.sqrt (p : ℝ) := by
    rw [show (Real.sqrt (p : ℝ)) ^ 3 = (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * Real.sqrt (p : ℝ) by ring,
      Real.mul_self_sqrt hp_pos.le]
  rw [div_pow, hden_eq] at hpow
  refine hpow.trans_eq ?_; ring

/-- **Uniform `O(1)` Cube Sum (`ZERO z_ℓ Loss`):**
Splits at `y₁ = T₁^{1/K}` (`K = 1000 (1 + |log(1/c)|) L₃`) so `|b_delta| ≤ 2` on `p ≤ y₁`
and `∑_{p > y₁} p^{-3/2} ≤ 4 / √y₁` kills `(22 + 3 Z_j)³`, giving `∑ (‖v_p‖ + ‖w_p‖)³ ≤ 300`! -/
theorem sum_primeBlock_cube_le {c T δ : ℝ} {ℓ j : ℕ} (hc : 0 < c) (hℓ : 1 ≤ ℓ) (hℓj : ℓ ≤ j)
    (hT : 1 < T) (hL2 : 1000 ≤ L_2 T) (hLT_big : (L_2 T) ^ (31 : ℕ) ≤ L_T T)
    (hL3_small : 100 + 30 * L_3 T + Real.log (1000 * (1 + |Real.log (1 / c)|) * L_3 T) ≤ (1 / 2 : ℝ) * L_2 T)
    (hδ_lb : c / L_T T ≤ δ) :
    ∑ p ∈ primeSet (T_j ℓ T), (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 ≤ 300 := by
  have hT_pos : 0 < T := by linarith
  have hL2_pos : 0 < L_2 T := by linarith
  have hLT_pos : 0 < L_T T := Real.log_pos hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hLT_pos) hδ_lb
  have hL3_pos : 1 ≤ L_3 T := by
    have hL2_eq : L_2 T = Real.log (Real.log T) := rfl
    unfold L_3; rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, hL2_eq])
  have hβ1_le1 : β_j 1 T ≤ 1 := by
    rw [β_j_one]; unfold beta0
    rw [Real.rpow_neg hL2_pos.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hZ1 := Z_lam_T_j_le hc le_rfl (by omega : 1 ≤ j) hT hL2_pos hβ1_le1 hδ_lb
  rw [z_bfh_one hL2_pos] at hZ1
  set K : ℝ := 1000 * (1 + |Real.log (1 / c)|) * L_3 T
  have hK_ge1 : 1 ≤ K := by dsimp only [K]; nlinarith [abs_nonneg (Real.log (1 / c))]
  have hK_ge4 : 4 * (10 + 2 * Z_lam (δ * Real.log (T_j j T))) ≤ K := by
    dsimp only [K]; nlinarith [abs_nonneg (Real.log (1 / c))]
  have hlogT1 : Real.log (T_j 1 T) = L_T T / (L_2 T) ^ (30 : ℕ) := by
    rw [log_T_j le_rfl hT_pos, β_j_one]; unfold beta0
    rw [Real.rpow_neg hL2_pos.le, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hlogT1_ge : L_2 T ≤ Real.log (T_j 1 T) := by
    rw [hlogT1, le_div_iff₀ (pow_pos hL2_pos 30)]
    linarith [hLT_big, show L_2 T * (L_2 T) ^ 30 = (L_2 T) ^ 31 by ring]
  have hT1_le_Tj : T_j 1 T ≤ T_j j T := T_j_mono (by omega) hT.le hL2_pos
  have hTℓ_le_Tj : T_j ℓ T ≤ T_j j T := T_j_mono hℓj hT.le hL2_pos
  have hlogTj_pos : 0 < Real.log (T_j j T) :=
    lt_of_lt_of_le (by linarith) (Real.log_le_log (T_j_pos 1 hT_pos) hT1_le_Tj)
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) := Z_lam_nonneg (mul_pos hδ_pos hlogTj_pos)
  set y1 : ℝ := (T_j 1 T) ^ (1 / K)
  have hlogy1 : Real.log y1 = Real.log (T_j 1 T) / K := by
    dsimp only [y1]; rw [Real.log_rpow (T_j_pos 1 hT_pos)]; ring
  have hlogy1_pos : 0 < Real.log y1 := by rw [hlogy1]; exact div_pos (by linarith) (by linarith)
  have hy1_pos : 0 < y1 := Real.rpow_pos_of_pos (T_j_pos 1 hT_pos) _
  have hloglogy1 : (1 / 2 : ℝ) * L_2 T + 100 ≤ Real.log (Real.log y1) := by
    have hloglogT1 : Real.log (Real.log (T_j 1 T)) = L_2 T - 30 * L_3 T := by
      rw [hlogT1, Real.log_div hLT_pos.ne' (pow_pos hL2_pos 30).ne', Real.log_pow]
      unfold L_2 L_3 L_T; push_cast; ring
    rw [hlogy1, Real.log_div (by linarith) (by linarith), hloglogT1]; linarith
  have hK3_le_sqrty1 : (22 + 3 * Z_lam (δ * Real.log (T_j j T))) ^ 3 ≤ Real.sqrt y1 := by
    have h1 : 22 + 3 * Z_lam (δ * Real.log (T_j j T)) ≤ K := by linarith
    have hlogK : Real.log K ≤ (1 / 2 : ℝ) * L_2 T := by linarith
    have h6 : 3 * L_2 T ≤ Real.exp ((1 / 2 : ℝ) * L_2 T + 100) := by
      have h4 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
      have h5 : (1 / 2 : ℝ) * L_2 T ≤ Real.exp ((1 / 2 : ℝ) * L_2 T) := by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * L_2 T)]
      have h3 : 3 * L_2 T ≤ Real.exp ((1 / 2 : ℝ) * L_2 T) * Real.exp 100 := by nlinarith
      rw [← Real.exp_add] at h3; exact h3
    have h3logK_le : 3 * Real.log K ≤ (1 / 2 : ℝ) * Real.log y1 := by
      have hexp : 6 * Real.log K ≤ Real.log y1 := by
        calc 6 * Real.log K ≤ 3 * L_2 T := by linarith
          _ ≤ Real.exp ((1 / 2 : ℝ) * L_2 T + 100) := h6
          _ ≤ Real.exp (Real.log (Real.log y1)) := Real.exp_le_exp.mpr hloglogy1
          _ = Real.log y1 := Real.exp_log hlogy1_pos
      linarith
    calc (22 + 3 * Z_lam (δ * Real.log (T_j j T))) ^ 3
        ≤ K ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith) h1 3
      _ = Real.exp (3 * Real.log K) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]; push_cast; ring_nf
      _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log y1) := Real.exp_le_exp.mpr h3logK_le
      _ = Real.sqrt y1 := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy1_pos]; ring_nf
  rw [← Finset.sum_filter_add_sum_filter_not (primeSet (T_j ℓ T)) (fun p : ℕ => (p : ℝ) ≤ y1)]
  have hpart1 : ∑ p ∈ (primeSet (T_j ℓ T)).filter (fun p : ℕ => (p : ℝ) ≤ y1),
      (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 ≤ 128 := by
    have hterm : ∀ p ∈ (primeSet (T_j ℓ T)).filter (fun p : ℕ => (p : ℝ) ≤ y1),
        (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 ≤ 64 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := fun p hp => by
      have hpS := (Finset.mem_filter.mp hp).1
      have hpy1 := (Finset.mem_filter.mp hp).2
      have hpr := primeSet_prime _ p hpS
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
      have hpTj : (p : ℝ) ≤ T_j j T :=
        (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2)
          (Nat.floor_le (T_j_pos ℓ hT_pos).le)).trans hTℓ_le_Tj
      have hlogp_le : Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 / K := by
        have h1 : Real.log (p : ℝ) ≤ Real.log (T_j 1 T) / K := by rw [← hlogy1]; exact Real.log_le_log hp_pos hpy1
        have h2 : Real.log (T_j 1 T) ≤ Real.log (T_j j T) := Real.log_le_log (T_j_pos 1 hT_pos) hT1_le_Tj
        rw [div_le_div_iff₀ hlogTj_pos (by linarith)]
        have h3 := (le_div_iff₀ (by linarith : 0 < K)).mp h1; linarith
      exact prime_cube_small_le hpr hδ_pos hK_ge4 hK_ge1 hpTj hlogp_le hlogTj_pos
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsub : (primeSet (T_j ℓ T)).filter (fun p : ℕ => (p : ℝ) ≤ y1) ⊆ Finset.Icc 2 (⌊T_j ℓ T⌋₊ + 1) := fun p hp =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.trans (Nat.le_succ _)⟩
    have h2 : ∑ p ∈ (primeSet (T_j ℓ T)).filter (fun p : ℕ => (p : ℝ) ≤ y1),
        (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        ((sum_inv_p_sqrt_p_tail_le (A := 1) le_rfl ⌊T_j ℓ T⌋₊).trans_eq (by norm_num))
    linarith
  have hpart2 : ∑ p ∈ (primeSet (T_j ℓ T)).filter (fun p : ℕ => ¬((p : ℝ) ≤ y1)),
      (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 ≤ 4 := by
    have hterm : ∀ p ∈ (primeSet (T_j ℓ T)).filter (fun p : ℕ => ¬((p : ℝ) ≤ y1)),
        (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3 ≤
          (22 + 3 * Z_lam (δ * Real.log (T_j j T))) ^ 3 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := fun p hp => by
      have hpS := (Finset.mem_filter.mp hp).1
      have hpr := primeSet_prime _ p hpS
      have hpTj : (p : ℝ) ≤ T_j j T :=
        (le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2)
          (Nat.floor_le (T_j_pos ℓ hT_pos).le)).trans hTℓ_le_Tj
      exact prime_cube_large_le hpr hδ_pos hpTj hlogTj_pos
    have hy1_ge4 : (4 : ℝ) ≤ y1 := by
      have h4 : 4 ≤ Real.log y1 := by
        have h1 : Real.exp 4 ≤ Real.log y1 := by
          rw [← Real.exp_log hlogy1_pos]; exact Real.exp_le_exp.mpr (by linarith)
        linarith [Real.add_one_le_exp (4 : ℝ)]
      have h2 : Real.exp 4 ≤ y1 := by rw [← Real.exp_log hy1_pos]; exact Real.exp_le_exp.mpr h4
      linarith [Real.add_one_le_exp (4 : ℝ)]
    have hfl_ge2 : 2 ≤ ⌊y1⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hsub : (primeSet (T_j ℓ T)).filter (fun p : ℕ => ¬((p : ℝ) ≤ y1)) ⊆
        Finset.Icc (⌊y1⌋₊ + 1) (⌊T_j ℓ T⌋₊ + 1) := fun p hp => by
      have hpS := (Finset.mem_filter.mp hp).1
      have hpgt : y1 < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hfl_lt : ⌊y1⌋₊ < p := by
        by_contra hle; push Not at hle
        have : (p : ℝ) ≤ y1 := (Nat.cast_le.mpr hle).trans (Nat.floor_le hy1_pos.le)
        linarith
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).2.trans (Nat.le_succ _)⟩
    have htail_sum : ∑ p ∈ (primeSet (T_j ℓ T)).filter (fun p : ℕ => ¬((p : ℝ) ≤ y1)),
        (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 4 / Real.sqrt y1 := by
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_inv_p_sqrt_p_tail_le (A := ⌊y1⌋₊) (by omega) ⌊T_j ℓ T⌋₊)
      have hfl_ge_half : y1 / 4 ≤ (⌊y1⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one y1]
      have hsq_ge : Real.sqrt y1 / 2 ≤ Real.sqrt (⌊y1⌋₊ : ℝ) := by
        have h := Real.sqrt_le_sqrt hfl_ge_half
        rw [Real.sqrt_div hy1_pos.le, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
        exact h
      have h2 : 2 / Real.sqrt (⌊y1⌋₊ : ℝ) ≤ 4 / Real.sqrt y1 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) (Real.sqrt_pos.mpr hy1_pos)]
        linarith
      exact h1.trans h2
    calc ∑ p ∈ (primeSet (T_j ℓ T)).filter (fun p : ℕ => ¬((p : ℝ) ≤ y1)),
            (‖v_x (T_j j T) δ p‖ + ‖w_x (T_j j T) δ p‖) ^ 3
        ≤ ∑ p ∈ (primeSet (T_j ℓ T)).filter (fun p : ℕ => ¬((p : ℝ) ≤ y1)),
            (22 + 3 * Z_lam (δ * Real.log (T_j j T))) ^ 3 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (22 + 3 * Z_lam (δ * Real.log (T_j j T))) ^ 3 *
            ∑ p ∈ (primeSet (T_j ℓ T)).filter (fun p : ℕ => ¬((p : ℝ) ≤ y1)),
              (1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt y1 * (4 / Real.sqrt y1) :=
          mul_le_mul hK3_le_sqrty1 htail_sum (Finset.sum_nonneg fun _ _ => by positivity) (Real.sqrt_nonneg _)
      _ = 4 := by field_simp [(Real.sqrt_pos.mpr hy1_pos).ne']
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `steinhaus_cubic_mgf_primeBlock` on `S = {2}` at `v = 1, w = 1, lam = 0`. -/
example :
    ∫ ω : SteinhausSpace 2,
        Real.exp (0 * steinhausPrimeBlockSum 2 {2}
          (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
          (fun _ => 1) (fun _ => 1) ω) ∂(steinhausMeasure 2) ≤
      Real.exp ((0 ^ 2 / 2) * blockVar {2} (fun _ => 1) (fun _ => 1) +
        |(0 : ℝ)| ^ 3 * ∑ _p ∈ ({2} : Finset ℕ), (‖(1 : ℂ)‖ + ‖(1 : ℂ)‖) ^ 3) :=
  steinhaus_cubic_mgf_primeBlock {2}
    (fun p hp => mem_primesUpTo.mpr ⟨by simp at hp; omega, by simp at hp; subst hp; exact Nat.prime_two⟩)
    (fun _ => 1) (fun _ => 1) 0

end MicroWindow.SeamAB
