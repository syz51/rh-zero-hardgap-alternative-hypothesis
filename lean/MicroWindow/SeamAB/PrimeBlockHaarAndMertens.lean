/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.BFHMultiScaleDefs
import MicroWindow.Localization.TiltingBerryEsseenAux
import Mathlib.Tactic

/-!
# companion Seam (a)+(b) — Prime-Block Haar Variance & Mertens Lower Bound

100% pure-Mathlib foundational variance and prime-reciprocal estimates (`this-series`):
1. `haar_primeBlock_mean_and_var`: exact mean `0` and variance `(‖v‖² + ‖w‖²) / 2` for
   `x ↦ (v * fourier 1 x + w * fourier 2 x).re` on `AddCircle 1`.
2. `blockVar`, `sigma_sq_ell_j`, `sigma_sq_ell_j_eq_sum`: exact Steinhaus block variance
   and additivity across `S_block 1 T, …, S_block ℓ T`.
3. `sum_inv_prime_ge`: Mertens lower bound `log (log y) - 30 ≤ ∑_{p ≤ y} 1 / p` (`e⁴ ≤ y`)
   via Abel summation on `Zeta23.Cheb.mertensFirst`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open MicroWindow.RationalMVT
open MicroWindow.SeamC
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-! ## 1. Exact Haar Mean & Variance for `Re(v e(x) + w e(2x))` -/

/-- Exact mean `0` and variance `(‖v‖² + ‖w‖²) / 2` of `x ↦ (v * fourier 1 x + w * fourier 2 x).re`
on `AddCircle 1` (orthogonality of harmonics `k = ±1, ±2`). -/
lemma haar_primeBlock_mean_and_var (v w : ℂ) :
    let μ := @AddCircle.haarAddCircle (1 : ℝ) _
    (∫ x : AddCircle (1 : ℝ), (v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re ∂μ = 0) ∧
    (∫ x : AddCircle (1 : ℝ), ((v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re) ^ 2 ∂μ =
      (‖v‖ ^ 2 + ‖w‖ ^ 2) / 2) := by
  intro μ
  have hc1 : Continuous (fun x : AddCircle (1 : ℝ) => v * fourier (1 : ℤ) x) :=
    continuous_const.mul (fourier (1 : ℤ)).continuous
  have hc2 : Continuous (fun x : AddCircle (1 : ℝ) => w * fourier (2 : ℤ) x) :=
    continuous_const.mul (fourier (2 : ℤ)).continuous
  have hi1 : Integrable (fun x : AddCircle (1 : ℝ) => v * fourier (1 : ℤ) x) μ :=
    hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x : AddCircle (1 : ℝ) => w * fourier (2 : ℤ) x) μ :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ x : AddCircle (1 : ℝ), (v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re ∂μ = 0 := by
    have hre := Complex.reCLM.integral_comp_comm (hi1.add hi2)
    change (∫ x, (v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re ∂μ) = 0
    rw [show (∫ x, (v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re ∂μ) =
        (∫ x, (v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x) ∂μ).re from hre,
      MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, integral_fourier_haarAddCircle,
      integral_fourier_haarAddCircle]
    simp
  refine ⟨hmean, ?_⟩
  have hpt : ∀ x : AddCircle (1 : ℝ),
      ((((v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re) ^ 2 : ℝ) : ℂ) =
        ((((v * fourier (1 : ℤ) x).re) ^ 2 : ℝ) : ℂ) +
        ((((w * fourier (2 : ℤ) x).re) ^ 2 : ℝ) : ℂ) +
        ((1 / 2 : ℂ) * (v * w * fourier (3 : ℤ) x) +
         (1 / 2 : ℂ) * (v * starRingEnd ℂ w * fourier (-1 : ℤ) x) +
         (1 / 2 : ℂ) * (starRingEnd ℂ v * w * fourier (1 : ℤ) x) +
         (1 / 2 : ℂ) * (starRingEnd ℂ v * starRingEnd ℂ w * fourier (-3 : ℤ) x)) := fun x => by
    have hre1 : ((v * fourier (1 : ℤ) x).re : ℂ) =
        (1 / 2 : ℂ) * (v * fourier (1 : ℤ) x + starRingEnd ℂ v * fourier (-1 : ℤ) x) := by
      have h := Complex.add_conj (v * fourier (1 : ℤ) x)
      rw [map_mul, ← fourier_neg] at h; push_cast at h; linear_combination (1 / 2 : ℂ) * h.symm
    have hre2 : ((w * fourier (2 : ℤ) x).re : ℂ) =
        (1 / 2 : ℂ) * (w * fourier (2 : ℤ) x + starRingEnd ℂ w * fourier (-2 : ℤ) x) := by
      have h := Complex.add_conj (w * fourier (2 : ℤ) x)
      rw [map_mul, ← fourier_neg] at h; push_cast at h; linear_combination (1 / 2 : ℂ) * h.symm
    have h12 : fourier (1 : ℤ) x * fourier (2 : ℤ) x = fourier (3 : ℤ) x := by
      rw [← fourier_add]; norm_num
    have h1m2 : fourier (1 : ℤ) x * fourier (-2 : ℤ) x = fourier (-1 : ℤ) x := by
      rw [← fourier_add]; norm_num
    have hm12 : fourier (-1 : ℤ) x * fourier (2 : ℤ) x = fourier (1 : ℤ) x := by
      rw [← fourier_add]; norm_num
    have hm1m2 : fourier (-1 : ℤ) x * fourier (-2 : ℤ) x = fourier (-3 : ℤ) x := by
      rw [← fourier_add]; norm_num
    rw [Complex.add_re, add_sq]; push_cast; rw [hre1, hre2]
    linear_combination (1 / 2 : ℂ) * (v * w) * h12 + (1 / 2 : ℂ) * (v * starRingEnd ℂ w) * h1m2 +
      (1 / 2 : ℂ) * (starRingEnd ℂ v * w) * hm12 + (1 / 2 : ℂ) * (starRingEnd ℂ v * starRingEnd ℂ w) * hm1m2
  have hvar2 : ∫ x : AddCircle (1 : ℝ), ((w * fourier (2 : ℤ) x).re) ^ 2 ∂μ = ‖w‖ ^ 2 / 2 := by
    have hpt2 : ∀ x : AddCircle (1 : ℝ), ((((w * fourier (2 : ℤ) x).re) ^ 2 : ℝ) : ℂ) =
        ((1 / 4 : ℂ) * (w ^ 2 * fourier (4 : ℤ) x) +
         (1 / 4 : ℂ) * ((starRingEnd ℂ w) ^ 2 * fourier (-4 : ℤ) x)) +
        ((‖w‖ ^ 2 / 2 : ℝ) : ℂ) := fun x => by
      have hre2 : ((w * fourier (2 : ℤ) x).re : ℂ) =
          (1 / 2 : ℂ) * (w * fourier (2 : ℤ) x + starRingEnd ℂ w * fourier (-2 : ℤ) x) := by
        have h := Complex.add_conj (w * fourier (2 : ℤ) x)
        rw [map_mul, ← fourier_neg] at h; push_cast at h; linear_combination (1 / 2 : ℂ) * h.symm
      rw [Complex.ofReal_pow, hre2]
      have h22 : fourier (2 : ℤ) x * fourier (2 : ℤ) x = fourier (4 : ℤ) x := by rw [← fourier_add]; norm_num
      have hm22 : fourier (-2 : ℤ) x * fourier (-2 : ℤ) x = fourier (-4 : ℤ) x := by rw [← fourier_add]; norm_num
      have h2m2 : fourier (2 : ℤ) x * fourier (-2 : ℤ) x = 1 := by rw [← fourier_add]; simp
      have hww : w * starRingEnd ℂ w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast at hww ⊢
      linear_combination (1 / 4 : ℂ) * w ^ 2 * h22 + (1 / 4 : ℂ) * (starRingEnd ℂ w) ^ 2 * hm22 +
        (1 / 2 : ℂ) * (w * starRingEnd ℂ w) * h2m2 + (1 / 2 : ℂ) * hww
    have hint_r : Integrable (fun x => ((w * fourier (2 : ℤ) x).re) ^ 2) μ :=
      ((Complex.continuous_re.comp hc2).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hc : ((∫ x, ((w * fourier (2 : ℤ) x).re) ^ 2 ∂μ : ℝ) : ℂ) = ((‖w‖ ^ 2 / 2 : ℝ) : ℂ) := by
      change Complex.ofRealCLM (∫ x, ((w * fourier (2 : ℤ) x).re) ^ 2 ∂μ) = _
      rw [← Complex.ofRealCLM.integral_comp_comm hint_r]
      simp only [Complex.ofRealCLM_apply]
      simp_rw [hpt2]
      have ha : Integrable (fun x => (1 / 4 : ℂ) * (w ^ 2 * fourier (4 : ℤ) x)) μ :=
        (continuous_const.mul (continuous_const.mul (fourier (4 : ℤ)).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hb : Integrable (fun x => (1 / 4 : ℂ) * ((starRingEnd ℂ w) ^ 2 * fourier (-4 : ℤ) x)) μ :=
        (continuous_const.mul (continuous_const.mul (fourier (-4 : ℤ)).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hab : Integrable (fun x => (1 / 4 : ℂ) * (w ^ 2 * fourier (4 : ℤ) x) +
          (1 / 4 : ℂ) * ((starRingEnd ℂ w) ^ 2 * fourier (-4 : ℤ) x)) μ := ha.add hb
      rw [MeasureTheory.integral_add hab (integrable_const _),
        MeasureTheory.integral_add ha hb, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_fourier_haarAddCircle, integral_fourier_haarAddCircle,
        MeasureTheory.integral_const, probReal_univ, one_smul]
      simp
    exact Complex.ofReal_injective hc
  have hint_tot : Integrable (fun x => ((v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re) ^ 2) μ :=
    ((Complex.continuous_re.comp (hc1.add hc2)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc_tot : ((∫ x, ((v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re) ^ 2 ∂μ : ℝ) : ℂ) =
      (((‖v‖ ^ 2 + ‖w‖ ^ 2) / 2 : ℝ) : ℂ) := by
    change Complex.ofRealCLM (∫ x, ((v * fourier (1 : ℤ) x + w * fourier (2 : ℤ) x).re) ^ 2 ∂μ) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint_tot]
    simp only [Complex.ofRealCLM_apply]
    simp_rw [hpt]
    have h1 : Integrable (fun x : AddCircle (1 : ℝ) => ((((v * fourier (1 : ℤ) x).re) ^ 2 : ℝ) : ℂ)) μ :=
      (Complex.continuous_ofReal.comp ((Complex.continuous_re.comp hc1).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun x : AddCircle (1 : ℝ) => ((((w * fourier (2 : ℤ) x).re) ^ 2 : ℝ) : ℂ)) μ :=
      (Complex.continuous_ofReal.comp ((Complex.continuous_re.comp hc2).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h12 : Integrable (fun x : AddCircle (1 : ℝ) =>
        ((((v * fourier (1 : ℤ) x).re) ^ 2 : ℝ) : ℂ) + ((((w * fourier (2 : ℤ) x).re) ^ 2 : ℝ) : ℂ)) μ := h1.add h2
    have hf : ∀ (a : ℂ) (k : ℤ), Integrable (fun x : AddCircle (1 : ℝ) => a * fourier k x) μ := fun a k =>
      (continuous_const.mul (fourier k).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcr : Integrable (fun x : AddCircle (1 : ℝ) =>
        (1 / 2 : ℂ) * (v * w * fourier (3 : ℤ) x) +
        (1 / 2 : ℂ) * (v * starRingEnd ℂ w * fourier (-1 : ℤ) x) +
        (1 / 2 : ℂ) * (starRingEnd ℂ v * w * fourier (1 : ℤ) x) +
        (1 / 2 : ℂ) * (starRingEnd ℂ v * starRingEnd ℂ w * fourier (-3 : ℤ) x)) μ :=
      ((((hf _ 3).const_mul _).add ((hf _ (-1)).const_mul _)).add ((hf _ 1).const_mul _)).add ((hf _ (-3)).const_mul _)
    rw [MeasureTheory.integral_add h12 hcr, MeasureTheory.integral_add h1 h2]
    have hcr0 : ∫ x : AddCircle (1 : ℝ),
        ((1 / 2 : ℂ) * (v * w * fourier (3 : ℤ) x) +
         (1 / 2 : ℂ) * (v * starRingEnd ℂ w * fourier (-1 : ℤ) x) +
         (1 / 2 : ℂ) * (starRingEnd ℂ v * w * fourier (1 : ℤ) x) +
         (1 / 2 : ℂ) * (starRingEnd ℂ v * starRingEnd ℂ w * fourier (-3 : ℤ) x)) ∂μ = 0 := by
      have ha1 := (hf (v * w) 3).const_mul (1 / 2 : ℂ)
      have ha2 := (hf (v * starRingEnd ℂ w) (-1)).const_mul (1 / 2 : ℂ)
      have ha3 := (hf (starRingEnd ℂ v * w) 1).const_mul (1 / 2 : ℂ)
      have ha4 := (hf (starRingEnd ℂ v * starRingEnd ℂ w) (-3)).const_mul (1 / 2 : ℂ)
      have ha12 : Integrable (fun x => (1 / 2 : ℂ) * (v * w * fourier (3 : ℤ) x) +
          (1 / 2 : ℂ) * (v * starRingEnd ℂ w * fourier (-1 : ℤ) x)) μ := ha1.add ha2
      have ha123 : Integrable (fun x => (1 / 2 : ℂ) * (v * w * fourier (3 : ℤ) x) +
          (1 / 2 : ℂ) * (v * starRingEnd ℂ w * fourier (-1 : ℤ) x) +
          (1 / 2 : ℂ) * (starRingEnd ℂ v * w * fourier (1 : ℤ) x)) μ := ha12.add ha3
      rw [MeasureTheory.integral_add ha123 ha4, MeasureTheory.integral_add ha12 ha3,
        MeasureTheory.integral_add ha1 ha2]
      simp only [MeasureTheory.integral_const_mul]
      rw [integral_fourier_haarAddCircle, integral_fourier_haarAddCircle,
        integral_fourier_haarAddCircle, integral_fourier_haarAddCircle]
      simp
    have hv1 : ∫ x : AddCircle (1 : ℝ), ((((v * fourier (1 : ℤ) x).re) ^ 2 : ℝ) : ℂ) ∂μ = ((‖v‖ ^ 2 / 2 : ℝ) : ℂ) := by
      have hi : Integrable (fun x => ((v * fourier (1 : ℤ) x).re) ^ 2) μ :=
        ((Complex.continuous_re.comp hc1).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hc := Complex.ofRealCLM.integral_comp_comm hi
      simp only [Complex.ofRealCLM_apply] at hc
      rw [hc, (haar_fourier_re_mean_and_var v).2]
    have hv2 : ∫ x : AddCircle (1 : ℝ), ((((w * fourier (2 : ℤ) x).re) ^ 2 : ℝ) : ℂ) ∂μ = ((‖w‖ ^ 2 / 2 : ℝ) : ℂ) := by
      have hi : Integrable (fun x => ((w * fourier (2 : ℤ) x).re) ^ 2) μ :=
        ((Complex.continuous_re.comp hc2).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hc := Complex.ofRealCLM.integral_comp_comm hi
      simp only [Complex.ofRealCLM_apply] at hc
      rw [hc, hvar2]
    rw [hcr0, hv1, hv2, add_zero]; push_cast; ring
  exact Complex.ofReal_injective hc_tot

/-- Exact Steinhaus block variance `blockVar S v w = (1/2) ∑_{p ∈ S} (‖v p‖² + ‖w p‖²)`. -/
def blockVar (S : Finset ℕ) (v w : ℕ → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ S, (‖v p‖ ^ 2 + ‖w p‖ ^ 2)

/-- Exact Steinhaus variance `σ_{ℓ,j}² = Var_r(Ŝ_ℓ^{(j)})`. -/
def sigma_sq_ell_j (ℓ j : ℕ) (T δ : ℝ) : ℝ :=
  blockVar (primeSet (T_j ℓ T)) (v_x (T_j j T) δ) (w_x (T_j j T) δ)

lemma blockVar_nonneg (S : Finset ℕ) (v w : ℕ → ℂ) : 0 ≤ blockVar S v w := by
  unfold blockVar
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)

lemma sigma_sq_ell_j_eq_sum {ℓ j : ℕ} (hℓ : 1 ≤ ℓ) {T δ : ℝ}
    (hT : 1 ≤ T) (hL2 : 0 < L_2 T) (hT1 : 2 ≤ T_j 1 T) :
    sigma_sq_ell_j ℓ j T δ =
      ∑ i ∈ Finset.Icc 1 ℓ, blockVar (S_block i T) (v_x (T_j j T) δ) (w_x (T_j j T) δ) := by
  unfold sigma_sq_ell_j blockVar
  rw [primeSet_T_j_eq_biUnion hℓ hT hL2 hT1,
    Finset.sum_biUnion (fun i₁ hi₁ i₂ hi₂ hne =>
      S_block_pairwise_disjoint hT hL2 (Finset.mem_Icc.mp hi₁).1 (Finset.mem_Icc.mp hi₂).1 hne),
    Finset.mul_sum]

/-! ## 2. Mertens Lower Bound `log (log y) - 30 ≤ ∑_{p ≤ y} 1 / p` -/

/-- Elementary harmonic lower bound: `log (N : ℝ) - 1 ≤ ∑_{m ∈ Ico 1 N} 1 / (m + 1 : ℝ)` for `2 ≤ N`. -/
private lemma harmonic_shift_ge_log {N : ℕ} (hN : 2 ≤ N) :
    Real.log (N : ℝ) - 1 ≤ ∑ m ∈ Finset.Ico 1 N, (1 : ℝ) / ((m : ℝ) + 1) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := fun k hk => by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.log_div (by positivity) hk_pos.ne']
    have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by push_cast; field_simp [hk_pos.ne']
    rw [hdiv]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (k : ℝ) by positivity)]
  have htel : Real.log (N : ℝ) = ∑ k ∈ Finset.Ico 1 N, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
    have hgen : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.Ico 1 n, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) = Real.log (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; simp
        · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k), ih (by omega)]; ring
    exact (hgen N (by omega)).symm
  have hsum_ge : Real.log (N : ℝ) ≤ ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (k : ℝ) := by
    rw [htel]
    exact Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Ico.mp hk).1
  have hshift : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (k : ℝ) =
      1 + (∑ m ∈ Finset.Ico 1 (N - 1), (1 : ℝ) / ((m : ℝ) + 1)) := by
    have hIco : Finset.Ico 1 N = insert 1 (Finset.Ico 2 N) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), Nat.cast_one, div_one]
    congr 1
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Ico] at hk
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]
  have hsub : ∑ m ∈ Finset.Ico 1 (N - 1), (1 : ℝ) / ((m : ℝ) + 1) ≤
      ∑ m ∈ Finset.Ico 1 N, (1 : ℝ) / ((m : ℝ) + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.sub_le N 1))
      fun _ _ _ => by positivity
  linarith

/-- Telescoping bound `∑_{p ∈ Icc 2 (K + 1)} 1 / p² ≤ 1` for `K ≥ 1`. -/
lemma sum_inv_sq_Icc_le_one (K : ℕ) :
    ∑ p ∈ Finset.Icc 2 (K + 1), (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
  by_cases hK : K = 0
  · subst hK; simp
  have ht : ∀ p ∈ Finset.Icc 2 (K + 1),
      (1 : ℝ) / ((p : ℝ) ^ 2) ≤ (1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ) := fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp).1
    rw [show (1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) by
      field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (p : ℝ) ≠ 0)]; ring]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  refine (Finset.sum_le_sum ht).trans ?_
  have hgen : ∀ M : ℕ, 1 ≤ M →
      ∑ p ∈ Finset.Icc 2 (M + 1), ((1 : ℝ) / ((p : ℝ) - 1) - (1 : ℝ) / (p : ℝ)) =
        1 - (1 : ℝ) / ((M : ℝ) + 1) := by
    intro M hM; induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 2), ih (by omega)]; push_cast; ring
  rw [hgen K (by omega)]
  have : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
  linarith

/-- Self-contained bound on all proper prime powers `p^k` (`k ≥ 2`):
`∑_{n ∈ Icc 2 M, IsPrimePow n ∧ ¬Prime n} Λ n / (n log n) ≤ 2`. -/
private lemma sum_proper_primePow_le_two (M : ℕ) :
    ∑ n ∈ (Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n),
      Λ n / ((n : ℝ) * Real.log (n : ℝ)) ≤ 2 := by
  set S := (Finset.Icc 2 M).filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n)
  have hle_inv : ∑ n ∈ S, Λ n / ((n : ℝ) * Real.log (n : ℝ)) ≤ ∑ n ∈ S, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum fun n hn => by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) hlp) (Nat.cast_pos.mpr (by omega))]
      have hΛ := ArithmeticFunction.vonMangoldt_le_log (n := n)
      nlinarith [show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)]
  -- Embed `S ⊆ (Icc 2 (M+2) ×ˢ Icc 2 (M+2)).image (fun pk => pk.1 ^ pk.2)`
  have hsub : S ⊆ ((Finset.Icc 2 (M + 2)).filter Nat.Prime ×ˢ Finset.Icc 2 (M + 2)).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    obtain ⟨hIcc, hpp, hnp⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, k, hp, hk0, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by omega
      subst hk1; exact hnp (by simpa using hp)
    have hpk_le : p ^ k ≤ M := (Finset.mem_Icc.mp hIcc).2
    have hp_le : p ≤ M + 2 := by
      have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
      omega
    have hk_le : k ≤ M + 2 := by
      have h1 : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
      have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      omega
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩, hp⟩,
       Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, rfl⟩
  have hsum_img : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤
      ∑ p ∈ (Finset.Icc 2 (M + 2)).filter Nat.Prime, ∑ k ∈ Finset.Icc 2 (M + 2), (1 : ℝ) / ((p : ℝ) ^ k) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    refine (Finset.sum_image_le_of_nonneg fun _ _ => by positivity).trans_eq ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by push_cast; rfl
  have hgeom : ∀ p ∈ (Finset.Icc 2 (M + 2)).filter Nat.Prime,
      ∑ k ∈ Finset.Icc 2 (M + 2), (1 : ℝ) / ((p : ℝ) ^ k) ≤ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hshift : ∑ k ∈ Finset.Icc 2 (M + 2), (1 : ℝ) / ((p : ℝ) ^ k) =
        ((1 : ℝ) / ((p : ℝ) ^ 2)) * ∑ j ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range]; rw [Finset.mem_Icc] at hk; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        rw [inv_pow, one_div, one_div, ← mul_inv, ← pow_add, show 2 + (k - 2) = k by omega]
    rw [hshift]
    have hgp : ∑ j ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ j ≤ 2 := by
      have hle : ∑ j ∈ Finset.range (M + 1), ((p : ℝ)⁻¹) ^ j ≤ ∑ j ∈ Finset.range (M + 1), ((1 / 2 : ℝ)) ^ j :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) hinv_le j
      have hgeom2 : ∑ j ∈ Finset.range (M + 1), ((1 / 2 : ℝ)) ^ j = 2 - 2 * ((1 / 2 : ℝ)) ^ (M + 1) := by
        rw [geom_sum_eq (by norm_num)]; ring
      linarith [hle, hgeom2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (M + 1)]
    have hnn : 0 ≤ (1 : ℝ) / ((p : ℝ) ^ 2) := by positivity
    nlinarith
  have htot : ∑ p ∈ (Finset.Icc 2 (M + 2)).filter Nat.Prime, ∑ k ∈ Finset.Icc 2 (M + 2), (1 : ℝ) / ((p : ℝ) ^ k) ≤ 2 := by
    calc _ ≤ ∑ p ∈ (Finset.Icc 2 (M + 2)).filter Nat.Prime, 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) :=
          Finset.sum_le_sum hgeom
      _ = 2 * ∑ p ∈ (Finset.Icc 2 (M + 2)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ p ∈ Finset.Icc 2 (M + 2), (1 : ℝ) / ((p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_one (M + 1)) (by norm_num)
      _ = 2 := by ring
  exact hle_inv.trans (hsum_img.trans htot)

/-- Mertens lower bound on prime reciprocals: for `e⁴ ≤ y`, `log (log y) - 30 ≤ ∑_{p ≤ y} 1 / p`. -/
theorem sum_inv_prime_ge {y : ℝ} (hy : Real.exp 4 ≤ y) :
    Real.log (Real.log y) - 30 ≤ ∑ p ∈ primeSet y, (1 : ℝ) / (p : ℝ) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) hy
  have hly_ge4 : 4 ≤ Real.log y := by
    rw [← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hy
  set N : ℕ := ⌊Real.log y⌋₊
  have hN_ge4 : 4 ≤ N := Nat.le_floor hly_ge4
  have hN_le : (N : ℝ) ≤ Real.log y := Nat.floor_le (by linarith)
  have hly_lt : Real.log y < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have heN_le : Real.exp (N : ℝ) ≤ y := by
    rw [← Real.exp_log hy_pos]; exact Real.exp_le_exp.mpr hN_le
  let M : ℕ → ℝ := fun m => ∑ n ∈ Finset.Ioc 0 ⌊Real.exp (m : ℝ)⌋₊, Λ n / (n : ℝ)
  have hM_mert : ∀ m : ℕ, |M m - (m : ℝ)| ≤ 6 := fun m => by
    have h1 := Zeta23.Cheb.mertensFirst (x := Real.exp (m : ℝ)) (Real.one_le_exp (Nat.cast_nonneg m))
    rw [Real.log_exp] at h1
    have hlog4 : Real.log 4 + 4 ≤ 6 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith [Real.log_two_lt_d9]
    exact h1.trans hlog4
  have hprime_vs_lam :
      (∑ n ∈ Finset.Icc 2 ⌊Real.exp (N : ℝ)⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ))) - 2 ≤
        ∑ p ∈ primeSet y, (1 : ℝ) / (p : ℝ) := by
    have hfl_le : ⌊Real.exp (N : ℝ)⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono heN_le
    set S := Finset.Icc 2 ⌊Real.exp (N : ℝ)⌋₊
    have hpp_eq : ∑ n ∈ S, Λ n / ((n : ℝ) * Real.log (n : ℝ)) =
        (∑ n ∈ S.filter Nat.Prime, Λ n / ((n : ℝ) * Real.log (n : ℝ))) +
        (∑ n ∈ S.filter (fun n => IsPrimePow n ∧ ¬Nat.Prime n), Λ n / ((n : ℝ) * Real.log (n : ℝ))) := by
      rw [← Finset.sum_filter_add_sum_filter_not S Nat.Prime]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun n => ¬Nat.Prime n)) IsPrimePow]
      have h0 : ∑ n ∈ (S.filter (fun n => ¬Nat.Prime n)).filter (fun n => ¬IsPrimePow n),
          Λ n / ((n : ℝ) * Real.log (n : ℝ)) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2]
      rw [h0, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [Finset.mem_filter]; tauto
    have hprim_le : ∑ n ∈ S.filter Nat.Prime, Λ n / ((n : ℝ) * Real.log (n : ℝ)) ≤
        ∑ p ∈ primeSet y, (1 : ℝ) / (p : ℝ) := by
      have hsub : S.filter Nat.Prime ⊆ primeSet y := fun p hp => by
        obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1,
          (Finset.mem_Icc.mp hIcc).2.trans hfl_le⟩, hpr⟩
      have heq : ∑ n ∈ S.filter Nat.Prime, Λ n / ((n : ℝ) * Real.log (n : ℝ)) =
          ∑ p ∈ S.filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]; field_simp [hlp]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hprop := sum_proper_primePow_le_two ⌊Real.exp (N : ℝ)⌋₊
    linarith
  have hdyad_ge : ∑ m ∈ Finset.Ico 1 N, (M (m + 1) - M m) / ((m : ℝ) + 1) ≤
      ∑ n ∈ Finset.Icc 2 ⌊Real.exp (N : ℝ)⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ)) := by
    have hblock : ∀ m ∈ Finset.Ico 1 N,
        (M (m + 1) - M m) / ((m : ℝ) + 1) ≤
          ∑ n ∈ Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊,
            Λ n / ((n : ℝ) * Real.log (n : ℝ)) := fun m hm => by
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hfl_le : ⌊Real.exp (m : ℝ)⌋₊ ≤ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊ :=
        Nat.floor_mono (Real.exp_le_exp.mpr (by push_cast; linarith))
      have hM_diff : M (m + 1) - M m =
          ∑ n ∈ Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊, Λ n / (n : ℝ) := by
        dsimp only [M]
        have hpart : Finset.Ioc 0 ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊ =
            Finset.Ioc 0 ⌊Real.exp (m : ℝ)⌋₊ ∪
              Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊ := by
          ext n; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Ioc 0 ⌊Real.exp (m : ℝ)⌋₊)
            (Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊) := by
          rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]; ring
      rw [hM_diff, Finset.sum_div]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn_gt : ⌊Real.exp (m : ℝ)⌋₊ < n := (Finset.mem_Ioc.mp hn).1
      have hn_le : n ≤ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊ := (Finset.mem_Ioc.mp hn).2
      have hfl2 : 2 ≤ ⌊Real.exp (m : ℝ)⌋₊ := Nat.le_floor (by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact h1.trans (Real.exp_le_exp.mpr (by exact_mod_cast hm1)))
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlog_le : Real.log (n : ℝ) ≤ (m : ℝ) + 1 := by
        have hleR : (n : ℝ) ≤ Real.exp ((m + 1 : ℕ) : ℝ) :=
          (Nat.cast_le.mpr hn_le).trans (Nat.floor_le (Real.exp_pos _).le)
        calc Real.log (n : ℝ) ≤ Real.log (Real.exp ((m + 1 : ℕ) : ℝ)) := Real.log_le_log hn_pos hleR
          _ = ((m + 1 : ℕ) : ℝ) := Real.log_exp _
          _ = (m : ℝ) + 1 := by push_cast; ring
      rw [div_div]
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (mul_pos hn_pos hlog_pos)
        (mul_le_mul_of_nonneg_left hlog_le hn_pos.le)
    refine (Finset.sum_le_sum hblock).trans ?_
    have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 N : Set ℕ)
        (fun m => Finset.Ioc ⌊Real.exp (m : ℝ)⌋₊ ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊) := by
      intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Ioc] at h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hfl : ⌊Real.exp ((m₁ + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊Real.exp (m₂ : ℝ)⌋₊ :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hlt))
        omega
      · have hfl : ⌊Real.exp ((m₂ + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊Real.exp (m₁ : ℝ)⌋₊ :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hgt))
        omega
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n hn _ => by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
    intro n hn
    obtain ⟨m, hm, hnI⟩ := Finset.mem_biUnion.mp hn
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmN : m + 1 ≤ N := (Finset.mem_Ico.mp hm).2
    have hfl2 : 2 ≤ ⌊Real.exp (m : ℝ)⌋₊ := Nat.le_floor (by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact h1.trans (Real.exp_le_exp.mpr (by exact_mod_cast hm1)))
    have hflN : ⌊Real.exp ((m + 1 : ℕ) : ℝ)⌋₊ ≤ ⌊Real.exp (N : ℝ)⌋₊ :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast hmN))
    simp only [Finset.mem_Ioc] at hnI
    exact Finset.mem_Icc.mpr ⟨by omega, hnI.2.trans hflN⟩
  have habel : ∑ m ∈ Finset.Ico 1 N, (M (m + 1) - M m) / ((m : ℝ) + 1) =
      M N / (N : ℝ) - M 1 / 2 +
        ∑ m ∈ Finset.Ico 2 N, M m * ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) := by
    have hgen : ∀ K : ℕ, 2 ≤ K →
        ∑ m ∈ Finset.Ico 1 K, (M (m + 1) - M m) / ((m : ℝ) + 1) =
          M K / (K : ℝ) - M 1 / 2 +
            ∑ m ∈ Finset.Ico 2 K, M m * ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) := by
      intro K hK; induction K with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 1
        · subst hk; norm_num; ring
        · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k), Finset.sum_Ico_succ_top (by omega : 2 ≤ k),
            ih (by omega)]; push_cast; ring
    exact hgen N (by omega)
  have habel_ge : Real.log (N : ℝ) - 24 ≤
      M N / (N : ℝ) - M 1 / 2 +
        ∑ m ∈ Finset.Ico 2 N, M m * ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) := by
    have hMN : (1 : ℝ) - 6 / (N : ℝ) ≤ M N / (N : ℝ) := by
      have h1 := (abs_le.mp (hM_mert N)).1
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [show (1 : ℝ) - 6 / (N : ℝ) = ((N : ℝ) - 6) / (N : ℝ) by field_simp [hNpos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    have hM1 : M 1 / 2 ≤ 4 := by
      have h1 := (abs_le.mp (hM_mert 1)).2; push_cast at h1; linarith
    have hmid : ∑ m ∈ Finset.Ico 2 N, ((1 : ℝ) / ((m : ℝ) + 1) - 6 * ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1))) ≤
        ∑ m ∈ Finset.Ico 2 N, M m * ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
      have hdiff_nn : 0 ≤ (1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1) := by
        have := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (m : ℝ)) (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
        linarith
      have hMm : (m : ℝ) - 6 ≤ M m := by linarith [(abs_le.mp (hM_mert m)).1]
      have hid : (m : ℝ) * ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
        field_simp [(by linarith : (m : ℝ) ≠ 0), (by linarith : (m : ℝ) + 1 ≠ 0)]; ring
      have hmul := mul_le_mul_of_nonneg_right hMm hdiff_nn
      linarith [hid, show ((m : ℝ) - 6) * ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) =
        (m : ℝ) * ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) -
          6 * ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) by ring]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hmid
    have htel_err : ∑ m ∈ Finset.Ico 2 N, ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) ≤ 1 := by
      have hgen : ∀ K : ℕ, 2 ≤ K →
          ∑ m ∈ Finset.Ico 2 K, ((1 : ℝ) / (m : ℝ) - (1 : ℝ) / ((m : ℝ) + 1)) =
            1 / 2 - (1 : ℝ) / (K : ℝ) := by
        intro K hK; induction K with
        | zero => omega
        | succ k ih =>
          by_cases hk : k = 1
          · subst hk; norm_num
          · rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k), ih (by omega)]; push_cast; ring
      rw [hgen N (by omega)]
      have hnn : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    have hharm := harmonic_shift_ge_log (N := N) (by omega)
    have hsplit_h : ∑ m ∈ Finset.Ico 1 N, (1 : ℝ) / ((m : ℝ) + 1) =
        1 / 2 + ∑ m ∈ Finset.Ico 2 N, (1 : ℝ) / ((m : ℝ) + 1) := by
      have hIco : Finset.Ico 1 N = insert 1 (Finset.Ico 2 N) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]; norm_num
    have h6N : 6 / (N : ℝ) ≤ 2 := by
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hlogN : Real.log (Real.log y) - 1 ≤ Real.log (N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrat : Real.log y ≤ 2 * (N : ℝ) := by
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
      linarith
    have h1 : Real.log (Real.log y) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by linarith) hrat
    rw [Real.log_mul (by norm_num) hN_pos.ne'] at h1
    linarith [Real.log_two_lt_d9]
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: exact Haar variance for `v = 1, w = 2` is `5 / 2`, and `sum_inv_sq_Icc_le_one`. -/
example :
    (∫ x : AddCircle (1 : ℝ), (((1 : ℂ) * fourier (1 : ℤ) x + (2 : ℂ) * fourier (2 : ℤ) x).re) ^ 2
        ∂(@AddCircle.haarAddCircle (1 : ℝ) _) = 5 / 2) ∧
    (∑ p ∈ Finset.Icc (2 : ℕ) 5, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1) := by
  refine ⟨?_, sum_inv_sq_Icc_le_one 4⟩
  rw [(haar_primeBlock_mean_and_var 1 2).2]; norm_num

end MicroWindow.SeamAB
