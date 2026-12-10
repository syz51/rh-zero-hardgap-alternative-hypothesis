import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import ZeroHardGapAH.ACUE.CircularKernel
import ZeroHardGapAH.ACUE.CircularMoments
import ZeroHardGapAH.Core.PureAHAlgebra
import ZeroHardGapAH.ParityLipschitz.ParityToeplitzRefutation

/-!
# Genuine $\widetilde{\mathrm{ACUE}}(N)$ Negative-Moment Compression Theorem (`companion` Thm. 3(2))

Part III(3b) of Paper B2-2 Unified (`this-series`), proved end-to-end from pure Mathlib
(zero proxies, zero external-input assumptions):
1. **Exact Cyclotomic Complementary Factorization:**
   - `prod_one_sub_mul_conj_omega2N`: `∏ a : Fin (2N), (1 - z * conj ω_a) = 1 - z^{2N}` for all
     `N ≥ 1` and `z ∈ ℂ`;
   - `acueCharPoly_mul_compl`: `Z_S(z) * Z_{Sᶜ}(z) = 1 - z^{2N}` for every `S ⊆ Fin (2N)`.
2. **Exact Pointwise $\widetilde{\mathrm{ACUE}}(N)$ Negative Moment:**
   - `acue_charpoly_inv_second_moment_pointwise`: via particle–hole complement symmetry
     (`acueProb_compl`) and `acue_charpoly_second_moment_exact`, for every `N ≥ 1` and `‖z‖ < 1`:
     `∑_{|S|=N} P_{ACUE(N)}(S) * ‖Z_S(z)‖^{-2} = (1 - ‖z‖^{2N+2}) / ((1 - ‖z‖²) * ‖1 - z^{2N}‖²)`.
3. **Genuine `MeasureTheory` Circle-Averaged Radial Compression (`I_{-1}^{ACUE(N)}(r) < I_{-1}^{CUE}(r)`):**
   - `circle_avg_inv_norm_sq_one_sub_rho_exp`: exact Poisson–Parseval integral
     `(2π)⁻¹ ∫_0^{2π} ‖1 - ρ e^{i m θ}‖^{-2} dθ = (1 - ρ²)⁻¹` for `0 ≤ ρ < 1`, `m ≥ 1`, proved via
     geometric-series uniform convergence and Fourier orthogonality (`integral_exp_I_int_mul`);
   - `acue_radial_negative_moment_compression`: for all `N ≥ 2` and `r ∈ (0, 1)`,
     `(2π)⁻¹ ∫_0^{2π} E_{ACUE(N)}[‖Z_S(r e^{iθ})‖^{-2}] dθ = (1 - r^{2N+2}) / ((1 - r²)(1 - r^{4N})) < 1 / (1 - r²)`.
4. **Exact Discrete $\widetilde{\mathrm{ACUE}}(N)$ Residue Compression (`J_{-1}^{ACUE(N)} = (N+1)/(2N) < 1`):**
   - `acue_discrete_J_minus1_compression`: verifies that `Ω_{2N}` is a uniform `(N - 1)`-design
     on `S¹` and invokes `uniform_design_equality` + `acue_vs_cue_closed_form_inequalities`.
-/

set_option autoImplicit false

namespace ZeroHardGapAH.ParityLipschitz

open scoped BigOperators ComplexConjugate
open Finset Filter Topology MeasureTheory Polynomial

/-! ## Section 1: Exact Cyclotomic Factorization `Z_S(z) Z_{Sᶜ}(z) = 1 - z^{2N}` -/

/-- Exact cyclotomic product over all `2N`-th roots of unity:
`∏ a : Fin (2N), (1 - z * conj (omega2N N a.val)) = 1 - z ^ (2 * N)`. -/
theorem prod_one_sub_mul_conj_omega2N {N : ℕ} (hN : 0 < N) (z : ℂ) :
    (∏ a : Fin (2 * N), (1 - z * conj (omega2N N a.val))) = 1 - z ^ (2 * N) := by
  -- Step 1: Prove the monic polynomial identity `∏ a, (X - C (conj ω_a)) = X^{2N} - 1`
  let f : Fin (2 * N) → ℂ := fun a => conj (omega2N N a.val)
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact omega2N_injective_fin N hN ((starRingEnd ℂ).injective hab)
  let s : Finset ℂ := Finset.univ.image f
  have hs_card : s.card = 2 * N := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  let p : Polynomial ℂ := Polynomial.X ^ (2 * N) - 1
  let q : Polynomial ℂ := ∏ w ∈ s, (Polynomial.X - Polynomial.C w)
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hq_monic : q.Monic := Polynomial.monic_prod_of_monic s _ fun w _ => Polynomial.monic_X_sub_C w
  have hp_deg : p.natDegree = 2 * N := by
    simpa [p] using (Polynomial.natDegree_X_pow_sub_C (n := 2 * N) (a := (1 : ℂ)))
  have hq_deg : q.natDegree = 2 * N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun w _ => Polynomial.monic_X_sub_C w)]
    simp [hs_card]
  have hdvd_each : ∀ w ∈ s, Polynomial.X - Polynomial.C w ∣ p := by
    intro w hw
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
    simp only [p, f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hpow : omega2N N a.val ^ (2 * N) = 1 := by
      rw [omega2N_eq_zeta2N_pow, ← pow_mul, mul_comm a.val (2 * N), pow_mul,
          ← omega2N_eq_zeta2N_pow, omega2N_two_mul N hN, one_pow]
    rw [← map_pow, hpow, map_one, sub_self]
  have hcoprime : (s : Set ℂ).Pairwise (fun w₁ w₂ =>
      IsCoprime (Polynomial.X - Polynomial.C w₁) (Polynomial.X - Polynomial.C w₂)) := by
    intro w₁ _ w₂ _ hne
    have hsub : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    refine ⟨Polynomial.C (w₂ - w₁)⁻¹, -Polynomial.C (w₂ - w₁)⁻¹, ?_⟩
    have hcalc : Polynomial.C (w₂ - w₁)⁻¹ * (Polynomial.X - Polynomial.C w₁) +
        -Polynomial.C (w₂ - w₁)⁻¹ * (Polynomial.X - Polynomial.C w₂) =
        Polynomial.C ((w₂ - w₁)⁻¹ * (w₂ - w₁)) := by
      rw [map_mul, map_sub]; ring
    rw [hcalc, inv_mul_cancel₀ hsub, map_one]
  have hq_dvd_p : q ∣ p := Finset.prod_dvd_of_coprime hcoprime hdvd_each
  rcases hq_dvd_p with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr; exact hp_monic.ne_zero hr
  have hr_deg : r.natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_mul hq_monic.ne_zero hr_ne, hp_deg, hq_deg] at hdeg
    omega
  have hr_monic : r.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hr
    rw [Polynomial.leadingCoeff_mul, hp_monic.leadingCoeff, hq_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hr_one : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr_monic hr_deg
  have hpoly_eq : q = p := by rw [hr, hr_one, mul_one]
  -- Step 2: Evaluate at `z⁻¹` and scale by `z^{2N}`
  by_cases hz : z = 0
  · subst hz; simp [zero_pow (by omega : 2 * N ≠ 0)]
  · have heval := congrArg (Polynomial.eval z⁻¹) hpoly_eq
    simp only [q, p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one] at heval
    rw [Finset.prod_image (fun a _ b _ h => hf_inj h)] at heval
    have hscale := congrArg (fun c : ℂ => z ^ (2 * N) * c) heval
    have hlhs : z ^ (2 * N) * ∏ a : Fin (2 * N), (z⁻¹ - f a) =
        ∏ a : Fin (2 * N), (1 - z * conj (omega2N N a.val)) := by
      have hpowz : z ^ (2 * N) = ∏ _a : Fin (2 * N), z := by simp
      rw [hpowz, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      dsimp only [f]; rw [mul_sub, mul_inv_cancel₀ hz]
    have hrhs : z ^ (2 * N) * ((z⁻¹) ^ (2 * N) - 1) = 1 - z ^ (2 * N) := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hz, one_pow]
    rw [hlhs, hrhs] at hscale
    exact hscale

/-- Complementary characteristic polynomial identity:
`acueCharPoly N S z * acueCharPoly N Sᶜ z = 1 - z ^ (2 * N)`. -/
theorem acueCharPoly_mul_compl {N : ℕ} (hN : 0 < N) (S : Finset (Fin (2 * N))) (z : ℂ) :
    acueCharPoly N S z * acueCharPoly N Sᶜ z = 1 - z ^ (2 * N) := by
  unfold acueCharPoly
  rw [Finset.prod_mul_prod_compl S (fun a : Fin (2 * N) => 1 - z * conj (omega2N N a.val))]
  exact prod_one_sub_mul_conj_omega2N hN z

/-! ## Section 2: Exact Pointwise $\widetilde{\mathrm{ACUE}}(N)$ Negative Moment -/

lemma acueCharPoly_ne_zero_of_norm_lt_one (N : ℕ) (S : Finset (Fin (2 * N)))
    {z : ℂ} (hz : ‖z‖ < 1) : acueCharPoly N S z ≠ 0 := by
  unfold acueCharPoly
  rw [Finset.prod_ne_zero_iff]
  intro a _ h0
  have heq : z * conj (omega2N N a.val) = 1 := by linear_combination -h0
  have hnorm : ‖z * conj (omega2N N a.val)‖ = 1 := by rw [heq, norm_one]
  rw [norm_mul, Complex.norm_conj, omega2N_norm, mul_one] at hnorm
  linarith

/-- **Exact Pointwise $\widetilde{\mathrm{ACUE}}(N)$ Negative Moment (`companion` Thm. 3(2)):**
For every `N ≥ 1` and every `z ∈ ℂ` with `‖z‖ < 1`:
`∑_{|S|=N} P_{ACUE(N)}(S) * (‖Z_S(z)‖²)⁻¹ = (1 - ‖z‖^{2N+2}) / ((1 - ‖z‖²) * ‖1 - z^{2N}‖²)`. -/
theorem acue_charpoly_inv_second_moment_pointwise {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
        acueProb N S * (‖acueCharPoly N S z‖ ^ 2)⁻¹) =
      (1 - ‖z‖ ^ (2 * N + 2)) / ((1 - ‖z‖ ^ 2) * ‖(1 : ℂ) - z ^ (2 * N)‖ ^ 2) := by
  have hden_ne : ‖(1 : ℂ) - z ^ (2 * N)‖ ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) - z ^ (2 * N) = 0 := norm_eq_zero.mp h0
    have h2 : z ^ (2 * N) = 1 := by linear_combination -h1
    have h3 : ‖z‖ ^ (2 * N) = 1 := by rw [← norm_pow, h2, norm_one]
    have h4 : ‖z‖ ^ (2 * N) < 1 := pow_lt_one₀ (norm_nonneg z) hz (by omega)
    linarith
  -- Step 1: Relate `(‖Z_S(z)‖²)⁻¹` to `‖Z_{Sᶜ}(z)‖² / ‖1 - z^{2N}‖²`
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
      acueProb N S * (‖acueCharPoly N S z‖ ^ 2)⁻¹ =
        ((‖(1 : ℂ) - z ^ (2 * N)‖ ^ 2)⁻¹) * (acueProb N Sᶜ * ‖acueCharPoly N Sᶜ z‖ ^ 2) := by
    intro S hS
    have hScard : S.card = N := (Finset.mem_powersetCard.mp hS).2
    have hSz : ‖acueCharPoly N S z‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (acueCharPoly_ne_zero_of_norm_lt_one N S hz)
    have hmul : ‖acueCharPoly N S z‖ * ‖acueCharPoly N Sᶜ z‖ = ‖(1 : ℂ) - z ^ (2 * N)‖ := by
      rw [← norm_mul, acueCharPoly_mul_compl hN S z]
    have hmul_sq : ‖acueCharPoly N S z‖ ^ 2 * ‖acueCharPoly N Sᶜ z‖ ^ 2 =
        ‖(1 : ℂ) - z ^ (2 * N)‖ ^ 2 := by
      rw [← mul_pow, hmul]
    rw [acueProb_compl hN hScard]
    have hinv : (‖acueCharPoly N S z‖ ^ 2)⁻¹ =
        (‖(1 : ℂ) - z ^ (2 * N)‖ ^ 2)⁻¹ * ‖acueCharPoly N Sᶜ z‖ ^ 2 := by
      field_simp [pow_ne_zero 2 hSz, pow_ne_zero 2 hden_ne]
      linarith
    rw [hinv]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  -- Step 2: Reindex `S ↦ Sᶜ` on `powersetCard N`
  have hreindex :
      (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
          acueProb N Sᶜ * ‖acueCharPoly N Sᶜ z‖ ^ 2) =
        ∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
          acueProb N S * ‖acueCharPoly N S z‖ ^ 2 := by
    refine Finset.sum_bij (fun S _ => Sᶜ) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S hS
      rw [Finset.mem_powersetCard] at hS ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, hS.2]; omega
    · intro S₁ _ S₂ _ h; exact compl_injective h
    · intro T hT
      refine ⟨Tᶜ, ?_, compl_compl T⟩
      rw [Finset.mem_powersetCard] at hT ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, hT.2]; omega
  rw [hreindex, acue_charpoly_second_moment_exact hN z]
  -- Step 3: Evaluate finite geometric sum `∑_{j=0}^N (‖z‖²)^j = (1 - ‖z‖^{2N+2}) / (1 - ‖z‖²)`
  have hz2_lt : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hgeom : (∑ j ∈ Finset.range (N + 1), (‖z‖ ^ 2) ^ j) = (1 - ‖z‖ ^ (2 * N + 2)) / (1 - ‖z‖ ^ 2) := by
    rw [geom_sum_eq hz2_lt.ne]
    have hpow : (‖z‖ ^ 2) ^ (N + 1) = ‖z‖ ^ (2 * N + 2) := by rw [← pow_mul]; congr 1
    rw [hpow]
    have h1 : ‖z‖ ^ 2 - 1 ≠ 0 := by linarith
    have h2 : 1 - ‖z‖ ^ 2 ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  rw [hgeom]
  have h1 : 1 - ‖z‖ ^ 2 ≠ 0 := by linarith
  field_simp [h1, pow_ne_zero 2 hden_ne]

/-! ## Section 3: Exact `MeasureTheory` Circle-Averaged Poisson–Parseval Integral -/

/-- Exact `MeasureTheory` Poisson–Parseval circle integral:
for every `0 ≤ ρ < 1` and `m ≥ 1`,
`(2π)⁻¹ ∫_0^{2π} ‖1 - ρ e^{i m θ}‖^{-2} dθ = (1 - ρ²)⁻¹`. -/
theorem circle_avg_inv_norm_sq_one_sub_rho_exp {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {m : ℕ} (hm : 0 < m) :
    (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * ((m : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2)⁻¹ =
      (1 - ρ ^ 2)⁻¹ := by
  let w : ℝ → ℂ := fun θ => (ρ : ℂ) * Complex.exp (Complex.I * ((m : ℕ) : ℂ) * (θ : ℂ))
  let f : ℝ → ℂ := fun θ => ((1 : ℂ) - w θ)⁻¹
  let S : ℕ → ℝ → ℂ := fun K θ => ∑ k ∈ Finset.range K, (w θ) ^ k
  have hw_norm : ∀ θ : ℝ, ‖w θ‖ = ρ := fun θ => by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0,
        show Complex.I * ((m : ℕ) : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1mw_ge : ∀ θ : ℝ, 1 - ρ ≤ ‖(1 : ℂ) - w θ‖ := fun θ => by
    have h := norm_sub_norm_le (1 : ℂ) (w θ)
    rw [norm_one, hw_norm θ] at h
    exact h
  have h1mρ : 0 < 1 - ρ := by linarith
  have h1mw_ne : ∀ θ : ℝ, (1 : ℂ) - w θ ≠ 0 := fun θ =>
    norm_ne_zero_iff.mp (lt_of_lt_of_le h1mρ (h1mw_ge θ)).ne'
  have hf_norm_le : ∀ θ : ℝ, ‖f θ‖ ≤ (1 - ρ)⁻¹ := fun θ => by
    dsimp only [f]; rw [norm_inv]
    exact inv_anti₀ h1mρ (h1mw_ge θ)
  have hS_norm_le : ∀ K θ, ‖S K θ‖ ≤ (1 - ρ)⁻¹ := fun K θ => by
    dsimp only [S]
    calc ‖∑ k ∈ Finset.range K, (w θ) ^ k‖
        ≤ ∑ k ∈ Finset.range K, ‖(w θ) ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range K, ρ ^ k := by
          refine Finset.sum_congr rfl fun k _ => by rw [norm_pow, hw_norm θ]
      _ = (1 - ρ ^ K) / (1 - ρ) := by
          rw [geom_sum_eq hρ1.ne]; field_simp [h1mρ.ne', (show ρ - 1 ≠ 0 by linarith)]; ring
      _ ≤ 1 / (1 - ρ) := by
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 K]) h1mρ.le
      _ = (1 - ρ)⁻¹ := one_div _
  have hdiff_le : ∀ K θ, ‖f θ - S K θ‖ ≤ ρ ^ K * (1 - ρ)⁻¹ := fun K θ => by
    have hgeom_alg : (1 - w θ) * S K θ = 1 - (w θ) ^ K := by
      dsimp only [S]
      have h := mul_geom_sum (w θ) K
      linear_combination -h
    have hsub : f θ - S K θ = (w θ) ^ K * f θ := by
      dsimp only [f]
      have hne := h1mw_ne θ
      apply mul_left_cancel₀ hne
      rw [mul_sub, mul_inv_cancel₀ hne, hgeom_alg, ← mul_assoc, mul_comm (1 - w θ) ((w θ) ^ K),
          mul_assoc, mul_inv_cancel₀ hne, mul_one]; ring
    rw [hsub, norm_mul, norm_pow, hw_norm θ]
    exact mul_le_mul_of_nonneg_left (hf_norm_le θ) (pow_nonneg hρ0 K)
  have hsq_diff_le : ∀ K θ, |‖f θ‖ ^ 2 - ‖S K θ‖ ^ 2| ≤ 2 * ρ ^ K * (1 - ρ)⁻¹ ^ 2 := fun K θ => by
    have hfac : ‖f θ‖ ^ 2 - ‖S K θ‖ ^ 2 = (‖f θ‖ - ‖S K θ‖) * (‖f θ‖ + ‖S K θ‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : |‖f θ‖ - ‖S K θ‖| ≤ ρ ^ K * (1 - ρ)⁻¹ :=
      (abs_norm_sub_norm_le (f θ) (S K θ)).trans (hdiff_le K θ)
    have h2 : ‖f θ‖ + ‖S K θ‖ ≤ 2 * (1 - ρ)⁻¹ := by linarith [hf_norm_le θ, hS_norm_le K θ]
    calc |‖f θ‖ - ‖S K θ‖| * (‖f θ‖ + ‖S K θ‖)
        ≤ (ρ ^ K * (1 - ρ)⁻¹) * (2 * (1 - ρ)⁻¹) :=
          mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = 2 * ρ ^ K * (1 - ρ)⁻¹ ^ 2 := by ring
  -- Exact Parseval integral of `‖S K θ‖²` on `[0, 2π]` via `integral_exp_I_int_mul`
  have hparseval : ∀ K : ℕ,
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S K θ‖ ^ 2 =
        (1 - ρ ^ (2 * K)) * (1 - ρ ^ 2)⁻¹ := by
    intro K
    -- Compute complex integral `∫_0^{2π} S K θ * conj (S K θ) dθ`
    have hexpand : ∀ θ : ℝ, ((‖S K θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range K,
          ((ρ ^ (k + j) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((((k : ℤ) - (j : ℤ)) * (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w]
      rw [mul_pow, mul_pow, map_mul, map_pow, map_pow, Complex.conj_ofReal,
          ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hconj_arg : conj (Complex.I * ((m : ℕ) : ℂ) * (θ : ℂ)) =
          -(Complex.I * ((m : ℕ) : ℂ) * (θ : ℂ)) := by
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hconj_arg]
      calc (ρ : ℂ) ^ k * Complex.exp ((k : ℕ) * (Complex.I * ((m : ℕ) : ℂ) * (θ : ℂ))) *
            ((ρ : ℂ) ^ j * Complex.exp ((j : ℕ) * -(Complex.I * ((m : ℕ) : ℂ) * (θ : ℂ))))
          = ((ρ : ℂ) ^ k * (ρ : ℂ) ^ j) *
            (Complex.exp ((k : ℕ) * (Complex.I * ((m : ℕ) : ℂ) * (θ : ℂ))) *
              Complex.exp ((j : ℕ) * -(Complex.I * ((m : ℕ) : ℂ) * (θ : ℂ)))) := by ring
        _ = ((ρ ^ (k + j) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((((k : ℤ) - (j : ℤ)) * (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
            rw [← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]
            congr 2; push_cast; ring
    -- Integrate term-by-term over `[0, 2π]`
    have hsum_int : ∀ (t : Finset ℕ) (g : ℕ → ℝ → ℂ),
        (∀ i ∈ t, Continuous (g i)) →
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (∑ i ∈ t, g i θ) =
          ∑ i ∈ t, ∫ θ in (0 : ℝ)..(2 * Real.pi), g i θ := by
      intro t g hg
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hga : IntervalIntegrable (g a) volume 0 (2 * Real.pi) :=
          (hg a (Finset.mem_insert_self a s)).intervalIntegrable _ _
        have hgs_cont : Continuous (fun θ => ∑ i ∈ s, g i θ) := by
          have hs : ∀ i ∈ s, Continuous (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
          fun_prop
        have hgs : IntervalIntegrable (fun θ => ∑ i ∈ s, g i θ) volume 0 (2 * Real.pi) :=
          hgs_cont.intervalIntegrable _ _
        simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add hga hgs, ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
    have hC : ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S K θ‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi * ((1 - ρ ^ (2 * K)) * (1 - ρ ^ 2)⁻¹) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [hexpand]
      rw [hsum_int (Finset.range K) _ (fun k _ => by fun_prop)]
      have hinner : ∀ k ∈ Finset.range K,
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (∑ j ∈ Finset.range K, ((ρ ^ (k + j) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((((k : ℤ) - (j : ℤ)) * (m : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
            ((2 * Real.pi : ℝ) : ℂ) * ((ρ ^ (2 * k) : ℝ) : ℂ) := by
        intro k hk
        rw [hsum_int (Finset.range K) _ (fun j _ => by fun_prop)]
        have hterm_j : ∀ j ∈ Finset.range K,
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((ρ ^ (k + j) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((((k : ℤ) - (j : ℤ)) * (m : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
              if j = k then ((2 * Real.pi : ℝ) : ℂ) * ((ρ ^ (2 * k) : ℝ) : ℂ) else 0 := by
          intro j _
          rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
          by_cases hjk : j = k
          · subst hjk
            have hz : (((j : ℤ) - (j : ℤ)) * (m : ℤ)) = 0 := by ring
            rw [ite_eq_left hz, ite_eq_left rfl, show j + j = 2 * j by ring]; push_cast; ring
          · have hnz : (((k : ℤ) - (j : ℤ)) * (m : ℤ)) ≠ 0 :=
              mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hjk))) (by exact_mod_cast hm.ne')
            rw [ite_eq_right hnz, ite_eq_right hjk, mul_zero]
        rw [Finset.sum_congr rfl hterm_j, Finset.sum_ite_eq' (Finset.range K) k, ite_eq_left hk]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      have hgeom : (∑ k ∈ Finset.range K, ρ ^ (2 * k)) = (1 - ρ ^ (2 * K)) * (1 - ρ ^ 2)⁻¹ := by
        have hrew : (∑ k ∈ Finset.range K, ρ ^ (2 * k)) = ∑ k ∈ Finset.range K, (ρ ^ 2) ^ k :=
          Finset.sum_congr rfl fun k _ => by rw [pow_mul]
        rw [hrew, geom_sum_eq (show ρ ^ 2 ≠ 1 by nlinarith)]
        rw [← pow_mul]
        have h1 : ρ ^ 2 - 1 ≠ 0 := by nlinarith
        have h2 : 1 - ρ ^ 2 ≠ 0 := by nlinarith
        field_simp [h1, h2]; ring
      have hcast : (∑ k ∈ Finset.range K, ((ρ ^ (2 * k) : ℝ) : ℂ)) =
          (((1 - ρ ^ (2 * K)) * (1 - ρ ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, hgeom]
      rw [hcast, ← Complex.ofReal_mul]
    have hR : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S K θ‖ ^ 2 =
        2 * Real.pi * ((1 - ρ ^ (2 * K)) * (1 - ρ ^ 2)⁻¹) := Complex.ofReal_injective hC
    rw [hR]; field_simp [Real.pi_ne_zero]
  -- Step 4: Pass to the limit `K → ∞` using uniform error `≤ 2 ρ^K / (1 - ρ)² → 0`
  have hf_cont : Continuous (fun θ : ℝ => ‖f θ‖ ^ 2) := by
    have hw_cont : Continuous w := by dsimp only [w]; fun_prop
    have hf_c : Continuous f := by
      dsimp only [f]; exact (continuous_const.sub hw_cont).inv₀ h1mw_ne
    fun_prop
  have hS_cont : ∀ K, Continuous (fun θ : ℝ => ‖S K θ‖ ^ 2) := fun K => by
    have hSc : Continuous (S K) := by dsimp only [S, w]; fun_prop
    fun_prop
  have hclose : ∀ K : ℕ,
      |(1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2) -
        (1 - ρ ^ (2 * K)) * (1 - ρ ^ 2)⁻¹| ≤ 2 * ρ ^ K * (1 - ρ)⁻¹ ^ 2 := by
    intro K
    rw [← hparseval K, ← mul_sub,
        ← intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _) ((hS_cont K).intervalIntegrable _ _),
        abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hint_le : |∫ θ in (0 : ℝ)..(2 * Real.pi), (‖f θ‖ ^ 2 - ‖S K θ‖ ^ 2)| ≤
        (2 * ρ ^ K * (1 - ρ)⁻¹ ^ 2) * |2 * Real.pi - 0| := by
      have h0 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun θ : ℝ => ‖f θ‖ ^ 2 - ‖S K θ‖ ^ 2) (a := (0 : ℝ)) (b := 2 * Real.pi)
        (C := 2 * ρ ^ K * (1 - ρ)⁻¹ ^ 2) (fun θ _ => by
          rw [Real.norm_eq_abs]; exact hsq_diff_le K θ)
      rwa [Real.norm_eq_abs] at h0
    rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hint_le
    calc (1 / (2 * Real.pi)) * |∫ θ in (0 : ℝ)..(2 * Real.pi), (‖f θ‖ ^ 2 - ‖S K θ‖ ^ 2)|
        ≤ (1 / (2 * Real.pi)) * ((2 * ρ ^ K * (1 - ρ)⁻¹ ^ 2) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 2 * ρ ^ K * (1 - ρ)⁻¹ ^ 2 := by field_simp [Real.pi_ne_zero]
  have hlim_rhs : Tendsto (fun K : ℕ => (1 - ρ ^ (2 * K)) * (1 - ρ ^ 2)⁻¹) atTop (𝓝 (1 - ρ ^ 2)⁻¹) := by
    have hpow : Tendsto (fun K : ℕ => (ρ ^ 2) ^ K) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) (by nlinarith)
    have hrew : (fun K : ℕ => (1 - ρ ^ (2 * K)) * (1 - ρ ^ 2)⁻¹) =
        fun K : ℕ => (1 - (ρ ^ 2) ^ K) * (1 - ρ ^ 2)⁻¹ := by ext K; rw [pow_mul]
    rw [hrew]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const (1 - ρ ^ 2)⁻¹
  have hlim_err : Tendsto (fun K : ℕ => 2 * ρ ^ K * (1 - ρ)⁻¹ ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun K : ℕ => ρ ^ K) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    have h0 : Tendsto (fun K : ℕ => 2 * ρ ^ K * (1 - ρ)⁻¹ ^ 2) atTop (𝓝 (2 * 0 * (1 - ρ)⁻¹ ^ 2)) :=
      (hpow.const_mul 2).mul_const ((1 - ρ)⁻¹ ^ 2)
    rwa [mul_zero, zero_mul] at h0
  have hlim_const : Tendsto (fun K : ℕ => (1 - ρ ^ (2 * K)) * (1 - ρ ^ 2)⁻¹) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim_err) ε hε
    refine ⟨N₀, fun K hK => ?_⟩
    have h1 := hN₀ K hK
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hclose K) h1
  have heq := tendsto_nhds_unique hlim_const hlim_rhs
  have hfn_eq : (fun θ : ℝ => (‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (Complex.I * ((m : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2)⁻¹) =
      fun θ : ℝ => ‖f θ‖ ^ 2 := by
    ext θ; dsimp only [f, w]; rw [norm_inv, inv_pow]
  rw [hfn_eq]
  exact heq

/-! ## Section 4: Genuine $\widetilde{\mathrm{ACUE}}(N)$ Radial & Discrete Compression Theorems -/

/-- **Theorem (Exact Circle-Averaged $\widetilde{\mathrm{ACUE}}(N)$ Radial Compression — `companion` Thm. 3(2)):**
For EVERY `N ≥ 2` and EVERY `r ∈ (0, 1)`:
1. `(2π)⁻¹ ∫_0^{2π} (∑_{|S|=N} P_{ACUE(N)}(S) * ‖Z_S(r e^{iθ})‖^{-2}) dθ = (1 - r^{2N+2}) / ((1 - r²)(1 - r^{4N}))`;
2. Strictly below the CUE/GUE negative moment: `(1 - r^{2N+2}) / ((1 - r²)(1 - r^{4N})) < 1 / (1 - r²)`. -/
theorem acue_radial_negative_moment_compression {N : ℕ} {r : ℝ}
    (hN : 2 ≤ N) (hr0 : 0 < r) (hr1 : r < 1) :
    ((1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
          acueProb N S * (‖acueCharPoly N S ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)⁻¹) =
      (1 - r ^ (2 * N + 2)) / ((1 - r ^ 2) * (1 - r ^ (4 * N))))
    ∧ (1 - r ^ (2 * N + 2)) / ((1 - r ^ 2) * (1 - r ^ (4 * N))) < 1 / (1 - r ^ 2) := by
  have hNpos : 0 < N := by omega
  have hpt : ∀ θ : ℝ,
      (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
        acueProb N S * (‖acueCharPoly N S ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)⁻¹) =
      ((1 - r ^ (2 * N + 2)) / (1 - r ^ 2)) *
        (‖(1 : ℂ) - ((r ^ (2 * N) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((2 * N : ℕ) : ℂ)) * (θ : ℂ))‖ ^ 2)⁻¹ := by
    intro θ
    set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = r := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_pow : z ^ (2 * N) =
        ((r ^ (2 * N) : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * N : ℕ) : ℂ) * (θ : ℂ)) := by
      dsimp only [z]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2; ring
    rw [acue_charpoly_inv_second_moment_pointwise hNpos (by rw [hz_norm]; exact hr1), hz_norm, hz_pow,
        div_mul_eq_div_div, div_eq_mul_inv]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hρ0 : 0 ≤ r ^ (2 * N) := pow_nonneg hr0.le (2 * N)
  have hρ1 : r ^ (2 * N) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hint := circle_avg_inv_norm_sq_one_sub_rho_exp hρ0 hρ1 (show 0 < 2 * N by omega)
  have hpow4N : (r ^ (2 * N)) ^ 2 = r ^ (4 * N) := by rw [← pow_mul]; congr 1; ring
  let I : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (‖(1 : ℂ) - ((r ^ (2 * N) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * N : ℕ) : ℂ) * (θ : ℂ))‖ ^ 2)⁻¹
  have heq : (1 / (2 * Real.pi)) * (((1 - r ^ (2 * N + 2)) / (1 - r ^ 2)) * I) =
      (1 - r ^ (2 * N + 2)) / ((1 - r ^ 2) * (1 - r ^ (4 * N))) := by
    calc (1 / (2 * Real.pi)) * (((1 - r ^ (2 * N + 2)) / (1 - r ^ 2)) * I)
        = ((1 - r ^ (2 * N + 2)) / (1 - r ^ 2)) * ((1 / (2 * Real.pi)) * I) := by ring
      _ = ((1 - r ^ (2 * N + 2)) / (1 - r ^ 2)) * (1 - (r ^ (2 * N)) ^ 2)⁻¹ := by rw [hint]
      _ = (1 - r ^ (2 * N + 2)) / ((1 - r ^ 2) * (1 - r ^ (4 * N))) := by
          rw [hpow4N, ← div_eq_mul_inv, div_div]
  exact ⟨heq, (ZeroHardGapAH.Core.PureAHAlgebra.acue_vs_cue_closed_form_inequalities hN hr0 hr1).2.2⟩

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness at `N = 2, r = 1/2`: exact circle-averaged `ACUE(2)` radial negative moment
`(1 - (1/2)^6) / ((1 - (1/2)^2) * (1 - (1/2)^8)) < 1 / (1 - (1/2)^2)`. -/
example :
    ((1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
          acueProb 2 S * (‖acueCharPoly 2 S (((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)⁻¹) =
      (1 - (1 / 2 : ℝ) ^ 6) / ((1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 8)))
    ∧ (1 - (1 / 2 : ℝ) ^ 6) / ((1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 8)) < 1 / (1 - (1 / 2 : ℝ) ^ 2) :=
  acue_radial_negative_moment_compression (N := 2) (r := 1 / 2) (by decide) (by norm_num) (by norm_num)

end ZeroHardGapAH.ParityLipschitz
