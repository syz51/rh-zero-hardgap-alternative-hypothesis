/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHLemma62Aux
import Mathlib.Tactic

/-!
# companion Pillar B — BFH Lemma 6.1 Auxiliary Homogenous Polys, Coverage & Decay (`BFHLemma61Aux`)

100% pure-Mathlib (`Bucket B = 0`) auxiliary definitions and analytic lemmas for **BFH Lemma 6.1**:
1. `bfhBadIncEv`: the increment-failure event `G_{ℓ-1} ∩ (A_ℓ)ᶜ` (`2 ≤ ℓ ≤ K`) + product
   measurability for `P_cont` and `P_disc`.
2. `qPrimeHom` / `qSqHom`: Dirichlet-polynomial bridges turning `(P_sub)^q` and `(Q_sq_sub)^q`
   into inputs for `bfh_prop51_cont` and `bfh_prop51_disc_RH` (supported on primes `> ⌊T_{ℓ-1}⌋₊`,
   homogeneous of degrees `q` and `2 q`, diagonal bounded by `q! · V_inc^q`).
3. `bfh_increment_sq_variance_upper`: uniform prime-square increment variance bound matching
   `bfh_increment_variance_upper`.
4. `bfh_lemma61_cov`, `bfh_lemma61_G_prev_props`, `bfh_lemma61_bin_props`, and
   `bfh_lemma61_length_and_markov`: covering, bin-exponent shifts (`0 ≤ V ≤ 60 L_2 T`, ZERO `κ₀`
   dependence), length bound `X_Q ≤ T^{1/4}`, Markov kill, and geometric sum over `2 ≤ ℓ ≤ K`.
-/

set_option autoImplicit false
open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT MicroWindow.Localization
open MicroWindow.SeamC HardGapBarrier1.HadamardBFH
open HardGapBarrier1.LandauGonek HardGapBarrier1.HarperComb
namespace MicroWindow.LargeLambda
noncomputable section

/-! ## 1. Increment-Failure Events & Product Measurability -/

/-- Level-`ℓ` (`2 ≤ ℓ ≤ K`) increment-failure event `G_{ℓ-1} ∩ (A_ℓ)ᶜ`. -/
def bfhBadIncEv (V T δ θ : ℝ) (ℓ : ℕ) : Set ℝ :=
  G_ell V T δ θ (ℓ - 1) ∩ (A_ell V T δ θ ℓ)ᶜ

lemma measurableSet_bfhBadIncEv_prod (T δ θ : ℝ) (ℓ : ℕ) :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ bfhBadIncEv p.1 T δ θ ℓ} := by
  have hAc : MeasurableSet {p : ℝ × ℝ | p.2 ∈ (A_ell p.1 T δ θ ℓ)ᶜ} := by
    have heq : {p : ℝ × ℝ | p.2 ∈ (A_ell p.1 T δ θ ℓ)ᶜ} = Set.univ ×ˢ (A_ell 0 T δ θ ℓ)ᶜ := by
      ext ⟨V, t⟩; simp [A_ell]
    rw [heq]; exact MeasurableSet.univ.prod (measurableSet_A_ell 0 T δ θ ℓ).compl
  exact (measurableSet_G_ell_prod T δ θ (ℓ - 1)).inter hAc

lemma measurable_P_cont_bfhBadInc (T δ θ : ℝ) :
    Measurable (fun V : ℝ => ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (bfhBadIncEv V T δ θ ℓ)) := by
  refine Finset.measurable_sum _ fun ℓ _ => ?_
  have h := measurable_P_cont_of_prod T (measurableSet_bfhBadIncEv_prod T δ θ ℓ)
  have heq : (fun V : ℝ => P_cont T {t : ℝ | (V, t) ∈ {p : ℝ × ℝ | p.2 ∈ bfhBadIncEv p.1 T δ θ ℓ}}) =
      (fun V : ℝ => P_cont T (bfhBadIncEv V T δ θ ℓ)) := funext fun V => congrArg (P_cont T) rfl
  rwa [heq] at h

lemma measurable_P_disc_bfhBadInc (T δ θ : ℝ) :
    Measurable (fun V : ℝ => ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (bfhBadIncEv V T δ θ ℓ)) := by
  refine Finset.measurable_sum _ fun ℓ _ => ?_
  have h := measurable_P_disc_of_prod T (measurableSet_bfhBadIncEv_prod T δ θ ℓ)
  have heq : (fun V : ℝ => P_disc T {t : ℝ | (V, t) ∈ {p : ℝ × ℝ | p.2 ∈ bfhBadIncEv p.1 T δ θ ℓ}}) =
      (fun V : ℝ => P_disc T (bfhBadIncEv V T δ θ ℓ)) := funext fun V => congrArg (P_disc T) rfl
  rwa [heq] at h

/-! ## 2. Homogeneous Dirichlet-Polynomial Bridges for `bfh_prop51` -/

/-- Critical-line scaled coefficients of `(∑_{p ∈ P} c p · p^{-(1/2+it)})^q`. -/
def qPrimeHom (P : Finset ℕ) (q : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  blockHomCoeff P q c n * ((n : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)))

/-- Critical-line scaled coefficients of `(∑_{p ∈ P} c p · (p^2)^{-(1/2+it)})^q`. -/
def qSqHom (P : Finset ℕ) (q : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  sqHomCoeff P q c n * ((n : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)))

private lemma cpow_neg_half_mul_neg_it {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ((n : ℂ) ^ (-((1 / 2 : ℝ) : ℂ))) * ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      ((n : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.cpow_add _ _ hn0]; congr 1; ring

private lemma norm_cpow_neg_half_sq {n : ℕ} (hn : 1 ≤ n) :
    ‖((n : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)))‖ ^ 2 = (1 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ‖((n : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)))‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show ((n : ℂ) ^ (-((1 / 2 : ℝ) : ℂ))) = (((n : ℝ) : ℂ) ^ (((-(1 / 2 : ℝ)) : ℝ) : ℂ)) by
      rw [Complex.ofReal_natCast, Complex.ofReal_neg]]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
  norm_num; rw [Real.rpow_neg_one]

lemma qPrimeHom_props {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {B q : ℕ} (hB : 1 ≤ B) (hPB : ∀ p ∈ P, p ≤ B) (c : ℕ → ℂ) :
    let X := B ^ q
    1 ≤ X ∧
    (∀ t : ℝ, ∑ n ∈ Finset.Icc 1 X, qPrimeHom P q c n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      (∑ p ∈ P, c p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) ^ q) ∧
    (∑ n ∈ Finset.Icc 1 X, ‖qPrimeHom P q c n‖ ^ 2 ≤
      (Nat.factorial q : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / (p : ℝ)) ^ q) ∧
    (∀ n ∈ Finset.Icc 1 X, qPrimeHom P q c n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ P) ∧
    (∀ n ∈ Finset.Icc 1 X, qPrimeHom P q c n ≠ 0 → n.primeFactorsList.length = q) := by
  intro X
  have hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ q → n ≤ X := fun n hsm hlen =>
    smooth_len_le_pow hPB hB hsm hlen
  refine ⟨one_le_pow₀ hB, fun t => ?_, ?_, fun n _ hne p hp => ?_, fun n _ hne => ?_⟩
  · have heval := dirichletPolyAt_blockHom_eq hP q X c (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) hX
    rw [← heval]; unfold dirichletPolyAt qPrimeHom
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mul_assoc, cpow_neg_half_mul_neg_it (Finset.mem_Icc.mp hn).1 t]
  · have hdiag := dirichletPolyDiag_blockHom_le hP q X c hX
    have heq : ∑ n ∈ Finset.Icc 1 X, ‖qPrimeHom P q c n‖ ^ 2 = dirichletPolyDiag X (blockHomCoeff P q c) := by
      unfold dirichletPolyDiag qPrimeHom
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [norm_mul, mul_pow, norm_cpow_neg_half_sq (Finset.mem_Icc.mp hn).1, mul_one_div]
    rwa [heq]
  · have hbne : blockHomCoeff P q c n ≠ 0 := left_ne_zero_of_mul hne
    unfold blockHomCoeff at hbne
    split_ifs at hbne with hcond
    · exact hcond.1.2 p hp
    · exact absurd rfl hbne
  · have hbne : blockHomCoeff P q c n ≠ 0 := left_ne_zero_of_mul hne
    unfold blockHomCoeff at hbne
    split_ifs at hbne with hcond
    · exact hcond.2
    · exact absurd rfl hbne

lemma qSqHom_props {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {B q : ℕ} (hB : 1 ≤ B) (hPB : ∀ p ∈ P, p ≤ B) (c : ℕ → ℂ) :
    let X := B ^ (2 * q)
    1 ≤ X ∧
    (∀ t : ℝ, ∑ n ∈ Finset.Icc 1 X, qSqHom P q c n * ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      (∑ p ∈ P, c p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) ^ q) ∧
    (∑ n ∈ Finset.Icc 1 X, ‖qSqHom P q c n‖ ^ 2 ≤
      (Nat.factorial q : ℝ) * (∑ p ∈ P, ‖c p‖ ^ 2 / ((p : ℝ) ^ 2)) ^ q) ∧
    (∀ n ∈ Finset.Icc 1 X, qSqHom P q c n ≠ 0 → ∀ p ∈ n.primeFactors, p ∈ P) ∧
    (∀ n ∈ Finset.Icc 1 X, qSqHom P q c n ≠ 0 → n.primeFactorsList.length = 2 * q) := by
  intro X
  have hX : ∀ n : ℕ, isSmoothOn P n → n.primeFactorsList.length ≤ q → n ^ 2 ≤ X := fun n hsm hlen => by
    calc n ^ 2 ≤ (B ^ q) ^ 2 := Nat.pow_le_pow_left (smooth_len_le_pow hPB hB hsm hlen) 2
      _ = B ^ (2 * q) := by rw [← pow_mul, mul_comm]
  refine ⟨one_le_pow₀ hB, fun t => ?_, ?_, fun n _ hne p hp => ?_, fun n _ hne => ?_⟩
  · have heval := dirichletPolyAt_sqHom_eq hP q X c (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) hX
    rw [← heval]; unfold dirichletPolyAt qSqHom
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mul_assoc, cpow_neg_half_mul_neg_it (Finset.mem_Icc.mp hn).1 t]
  · have hdiag := dirichletPolyDiag_sqHom_le hP q X c hX
    have heq : ∑ n ∈ Finset.Icc 1 X, ‖qSqHom P q c n‖ ^ 2 = dirichletPolyDiag X (sqHomCoeff P q c) := by
      unfold dirichletPolyDiag qSqHom
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [norm_mul, mul_pow, norm_cpow_neg_half_sq (Finset.mem_Icc.mp hn).1, mul_one_div]
    rwa [heq]
  · have hbne : sqHomCoeff P q c n ≠ 0 := left_ne_zero_of_mul hne
    unfold sqHomCoeff at hbne
    split_ifs at hbne with hcond
    · obtain ⟨m, rfl, hsm, _⟩ := hcond
      have hpf : p ∈ m.primeFactors := by
        rwa [Nat.primeFactors_pow m (by norm_num : 2 ≠ 0)] at hp
      exact hsm.2 p hpf
    · exact absurd rfl hbne
  · by_contra hne'
    exact left_ne_zero_of_mul hne (sqHomCoeff_homogeneous n hne')

/-! ## 3. Prime-Square Increment Variance, Covering & Bin Estimates -/

/-- Prime-square increment support and variance bound on `(T_{ℓ-1}, T_ℓ]` (`2 ≤ ℓ ≤ j ≤ K`). -/
lemma bfh_increment_sq_variance_upper {c θ T δ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ_gt : beta0 T ≤ θ) (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (_hδ_ub : δ ≤ 1 / 2)
    {ℓ j : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T) :
    let P₂ := primeIoc (min (T_j (ℓ - 1) T) (Real.sqrt (T_j j T))) (min (T_j ℓ T) (Real.sqrt (T_j j T)))
    (∀ p ∈ P₂, ⌊T_j (ℓ - 1) T⌋₊ < p ∧ p ≤ ⌊T_j ℓ T⌋₊) ∧
    ∑ p ∈ P₂, ‖c_primeSq (T_j j T) δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤
      (100 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 400) * (1 + (z_bfh ℓ T) ^ 2) := by
  intro P₂
  obtain ⟨_, hLT_pos, _, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hℓ1 : 1 ≤ ℓ := by omega
  have hTℓm1_le : T_j (ℓ - 1) T ≤ T_j ℓ T := T_j_mono (by omega) hT
  have hTℓ_ge4 : 4 ≤ T_j ℓ T := by
    have h1 := (T_j_ge_exp6 hT hℓ1).1
    have h2 : (4 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
    linarith only [h1, h2]
  have hTj_ge4 : 4 ≤ T_j j T := hTℓ_ge4.trans (T_j_mono hℓj hT)
  have hP₂_range : ∀ p ∈ P₂, ⌊T_j (ℓ - 1) T⌋₊ < p ∧ p ≤ ⌊T_j ℓ T⌋₊ := fun p hp => by
    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    by_cases hlt : T_j (ℓ - 1) T ≤ Real.sqrt (T_j j T)
    · rw [min_eq_left hlt] at hI
      exact ⟨hI.1, hI.2.trans (Nat.floor_mono (min_le_left _ _))⟩
    · push Not at hlt
      rw [min_eq_right hlt.le, min_eq_right (hlt.le.trans hTℓm1_le)] at hI
      omega
  refine ⟨hP₂_range, ?_⟩
  have hZ := bfh_Z_lam_le hc hθ hθ1 hθ_gt hT hδ_lo (hℓ1.trans hℓj) hjK
  have hzj_le : z_bfh j T ≤ z_bfh ℓ T := by
    unfold z_bfh
    exact Real.log_le_log (by have := beta_j_pos (j := j) hT; positivity)
      (one_div_le_one_div_of_le (beta_j_pos (j := ℓ) hT) (beta_j_mono hℓj hT))
  have hlogj_pos : 0 < Real.log (T_j j T) := Real.log_pos (by linarith only [hTj_ge4])
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) := Z_lam_nonneg (mul_pos hδ_pos hlogj_pos)
  set K := 12 + 2 * Z_lam (δ * Real.log (T_j j T))
  have hterm : ∀ p ∈ P₂, ‖c_primeSq (T_j j T) δ p‖ ^ 2 / ((p : ℝ) ^ 2) ≤ K ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := fun p hp => by
    have hpr := primeIoc_prime _ _ p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hp_le_sq : (p : ℝ) ≤ Real.sqrt (T_j j T) :=
      (le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
        (Nat.floor_le (le_min (by linarith only [hTℓ_ge4]) (Real.sqrt_nonneg _)))).trans (min_le_right _ _)
    have hp2_le : (p : ℝ) ^ 2 ≤ T_j j T := by
      have h1 := pow_le_pow_left₀ hp_pos.le hp_le_sq 2
      rwa [Real.sq_sqrt (by linarith only [hTj_ge4])] at h1
    have hu_le : 2 * Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 := by
      rw [div_le_one hlogj_pos]
      have h1 := Real.log_le_log (sq_pos_of_pos hp_pos) hp2_le
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hu_prod : 2 * Real.log (p : ℝ) / Real.log (T_j j T) * (1 - 2 * Real.log (p : ℝ) / Real.log (T_j j T)) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log (T_j j T) - 1 / 2)]
    have hb := abs_b_delta_prime_sq_le hpr hp2_le hδ_pos
    have hc_le : ‖c_primeSq (T_j j T) δ p‖ ≤ K := by
      unfold c_primeSq
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sq_pos_of_pos hp_pos) _)]
      have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith only [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le]) (by linarith only [hδ_pos])
      exact (mul_le_of_le_one_right (abs_nonneg _) hrp).trans (by dsimp only [K]; nlinarith only [hb, hu_le, hu_prod, hZ_nn])
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc_le 2) (sq_nonneg _)
  have hsub : P₂ ⊆ Finset.Ioc 1 ⌊T_j ℓ T⌋₊ := fun p hp =>
    Finset.mem_Ioc.mpr ⟨(primeIoc_prime _ _ p hp).one_lt, (hP₂_range p hp).2⟩
  have hsum1 : ∑ p ∈ P₂, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
    calc _ ≤ ∑ n ∈ Finset.Ioc 1 ⌊T_j ℓ T⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 / ((1 : ℕ) : ℝ) := MicroWindow.SeamC.sum_inv_sq_Ioc_le 1 ⌊T_j ℓ T⌋₊ le_rfl
      _ = 1 := by norm_num
  have hK_sq : K ^ 2 ≤ 2 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 8 * (z_bfh ℓ T) ^ 2 := by
    have hK_le : K ≤ (16 + 2 * |Real.log (1 / c)|) + 2 * z_bfh ℓ T := by dsimp only [K]; linarith only [hZ, hzj_le]
    have h1 := pow_le_pow_left₀ (by dsimp only [K]; linarith only [hZ_nn]) hK_le 2
    nlinarith only [h1, sq_nonneg ((16 + 2 * |Real.log (1 / c)|) - 2 * z_bfh ℓ T)]
  calc _ ≤ ∑ p ∈ P₂, K ^ 2 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hterm
    _ = K ^ 2 * ∑ p ∈ P₂, (1 : ℝ) / ((p : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ K ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum1 (sq_nonneg _)
    _ ≤ (100 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 400) * (1 + (z_bfh ℓ T) ^ 2) := by
        have hA := sq_nonneg (16 + 2 * |Real.log (1 / c)|); have hz2 := sq_nonneg (z_bfh ℓ T)
        nlinarith only [hK_sq, hA, hz2]

/-- Covering of `bfhBadIncEv V T δ θ ℓ` (`2 ≤ ℓ ≤ K`) by binned prime and prime-square large-increment events. -/
lemma bfh_lemma61_cov {V T δ θ : ℝ} (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) :
    bfhBadIncEv V T δ θ ℓ ⊆
      ⋃ j ∈ Finset.Icc ℓ (K_bfh θ T),
        ⋃ k ∈ Finset.Icc (⌊V - 2 * c_bfh ℓ T⌋) (⌈V + 2 * c_bfh ℓ T⌉ + 1),
          ((G_ell V T δ θ (ℓ - 1) ∩ {t | S_ell_j (ℓ - 1) j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)} ∩
            {t | c_bfh ℓ T < ‖P_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖}) ∪
           (G_ell V T δ θ (ℓ - 1) ∩ {t | S_ell_j (ℓ - 1) j T δ t ∈ Set.Icc ((k : ℝ) - 1) (k : ℝ)} ∩
            {t | c_bfh ℓ T < ‖Q_sq_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖})) := by
  rintro t ⟨htG, htAc⟩
  unfold A_ell at htAc
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at htAc
  obtain ⟨j, hj, hgt⟩ := htAc
  obtain ⟨hℓj, hjK⟩ := Finset.mem_Icc.mp hj
  have hmem := htG (ℓ - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) j (Finset.mem_Icc.mpr ⟨by omega, hjK⟩)
  unfold L_ell U_ell at hmem
  have hc2 := c_bfh_prev_le_two_mul hℓ2 hT200
  set y := S_ell_j (ℓ - 1) j T δ t
  have hk_fl : ⌊V - 2 * c_bfh ℓ T⌋ ≤ ⌈y⌉ := (Int.floor_mono (by linarith only [hmem.1, hc2])).trans (Int.floor_le_ceil _)
  have hk_ce : ⌈y⌉ ≤ ⌈V + 2 * c_bfh ℓ T⌉ := Int.ceil_mono (by linarith only [hmem.2, hc2])
  have hbin : S_ell_j (ℓ - 1) j T δ t ∈ Set.Icc ((⌈y⌉ : ℝ) - 1) (⌈y⌉ : ℝ) := ⟨by linarith [Int.ceil_lt_add_one y], Int.le_ceil y⟩
  have hdiff_eq : S_ell_j ℓ j T δ t - S_ell_j (ℓ - 1) j T δ t =
      (P_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) +
       Q_sq_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re := by
    have h0 : 0 ≤ T_j (ℓ - 1) T := le_trans (Real.exp_pos 6).le (T_j_ge_exp6 hT200 (by omega)).1
    have hle : T_j (ℓ - 1) T ≤ T_j ℓ T := T_j_mono (by omega) hT200
    have hadd := S_sub_add (x := T_j j T) (δ := δ) (t := t) le_rfl h0 hle
    unfold S_ell_j S_ell_x; unfold S_sub at hadd ⊢; linarith only [hadd]
  have hnorm_gt : 2 * c_bfh ℓ T <
      ‖P_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ +
      ‖Q_sq_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
    rw [hdiff_eq] at hgt
    exact hgt.trans_le ((Complex.abs_re_le_norm _).trans (norm_add_le _ _))
  refine Set.mem_biUnion hj (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk_fl, by omega⟩) ?_)
  by_cases hP : c_bfh ℓ T < ‖P_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
  · exact Or.inl ⟨⟨htG, hbin⟩, hP⟩
  · push Not at hP
    have hQ : c_bfh ℓ T < ‖Q_sq_sub (T_j (ℓ - 1) T) (T_j ℓ T) (T_j j T) δ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      linarith only [hnorm_gt, hP]
    exact Or.inr ⟨⟨htG, hbin⟩, hQ⟩

/-- Hypotheses on `S_1^{(j)}` and increments `S_{i+1}^{(j)} - S_i^{(j)}` for `t ∈ G_{ℓ-1}` (`2 ≤ ℓ ≤ j ≤ K`). -/
lemma bfh_lemma61_G_prev_props {V T δ θ : ℝ} (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hV0 : 0 ≤ V) (hV60 : V ≤ 60 * L_2 T)
    {ℓ j : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    {t : ℝ} (htG : t ∈ G_ell V T δ θ (ℓ - 1)) :
    |S_ell_j 1 j T δ t| ≤ (80 + 10) * L_2 T ∧
    (∀ i : Fin (ℓ - 1), i.1 ≠ 0 → |S_ell_j (i.1 + 1) j T δ t - S_ell_j i.1 j T δ t| ≤ 10 * c_bfh (i.1 + 1) T) := by
  obtain ⟨_, _, _, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  constructor
  · have h1 := htG 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) j (Finset.mem_Icc.mpr ⟨by omega, hjK⟩)
    have hc1 : c_bfh 1 T ≤ L_2 T := by
      rw [c_bfh_one_eq hT200]
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    unfold L_ell U_ell at h1
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hV0, hV60, hc1]
  · intro i hi0
    have ha := htG (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩) j (Finset.mem_Icc.mpr ⟨by have := i.2; omega, hjK⟩)
    have hb := htG i.1 (Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩) j (Finset.mem_Icc.mpr ⟨by have := i.2; omega, hjK⟩)
    have hc2 : c_bfh i.1 T ≤ 2 * c_bfh (i.1 + 1) T := by
      have := c_bfh_prev_le_two_mul (ℓ := i.1 + 1) (by omega) hT200; simpa using this
    have hc_pos := (c_bfh_pos_and_anti (i := i.1 + 1) le_rfl hT200).1
    unfold L_ell U_ell at ha hb
    rw [abs_le]; constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2, hc2, hc_pos]

/-- Bin size, `|k| ≤ 95 L_2 T`, and exponent shift `-k^2/L_δ ≤ -V^2/L_δ + 2000 c_ℓ` for ALL `0 ≤ V ≤ 60 L_2 T`. -/
lemma bfh_lemma61_bin_props {c T δ V : ℝ} (hc : 0 < c)
    (hT200 : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13)
    (hV0 : 0 ≤ V) (hV60 : V ≤ 60 * L_2 T) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hc1 : 1 ≤ c_bfh ℓ T) :
    let K_bins := Finset.Icc (⌊V - 2 * c_bfh ℓ T⌋) (⌈V + 2 * c_bfh ℓ T⌉ + 1)
    (K_bins.card : ℝ) ≤ 4 * c_bfh ℓ T + 6 ∧
    (∀ k ∈ K_bins, |(k : ℝ)| ≤ (80 + 15) * L_2 T ∧
      -((k : ℝ) ^ 2) / L_delta δ ≤ -V ^ 2 / L_delta δ + 2000 * c_bfh ℓ T) := by
  intro K_bins
  obtain ⟨_, _, hL2_pos, hL3_ge200, hL2_huge, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  obtain ⟨hLδ_lo, _, _⟩ := bfh_L_delta_bounds hc hT200 hδ_lo hδ_hi
  have hLδ_ge : (1 / 2 : ℝ) * L_2 T ≤ L_delta δ := by
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le]
  have hLδ_pos : 0 < L_delta δ := by linarith only [hLδ_ge, hL2_pos]
  have hc_le_L2 : c_bfh ℓ T ≤ L_2 T := by
    have h1 := (c_bfh_pos_and_anti (i := 1) (j := ℓ) (by omega) hT200).2
    rw [c_bfh_one_eq hT200] at h1
    exact h1.trans (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : (1 / 3 : ℝ) ≤ 1))
  have hcard : (K_bins.card : ℝ) ≤ 4 * c_bfh ℓ T + 6 := by
    dsimp only [K_bins]; rw [Int.card_Icc]
    have hle : ⌊V - 2 * c_bfh ℓ T⌋ ≤ ⌈V + 2 * c_bfh ℓ T⌉ + 1 :=
      (Int.floor_mono (by linarith only [hc1])).trans ((Int.floor_le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
    have hnn : 0 ≤ ⌈V + 2 * c_bfh ℓ T⌉ + 1 + 1 - ⌊V - 2 * c_bfh ℓ T⌋ := by linarith only [hle]
    have h1 : ((⌈V + 2 * c_bfh ℓ T⌉ + 1 + 1 - ⌊V - 2 * c_bfh ℓ T⌋).toNat : ℤ) =
        ⌈V + 2 * c_bfh ℓ T⌉ + 1 + 1 - ⌊V - 2 * c_bfh ℓ T⌋ := Int.toNat_of_nonneg hnn
    have h2 : (((⌈V + 2 * c_bfh ℓ T⌉ + 1 + 1 - ⌊V - 2 * c_bfh ℓ T⌋).toNat : ℤ) : ℝ) =
        ((⌈V + 2 * c_bfh ℓ T⌉ + 1 + 1 - ⌊V - 2 * c_bfh ℓ T⌋ : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith only [h2, Int.ceil_lt_add_one (V + 2 * c_bfh ℓ T), Int.sub_one_lt_floor (V - 2 * c_bfh ℓ T)]
  refine ⟨hcard, fun k hk => ?_⟩
  have hmem := Finset.mem_Icc.mp hk
  have hlo : V - 2 * c_bfh ℓ T - 1 ≤ (k : ℝ) := by
    have h1 : (⌊V - 2 * c_bfh ℓ T⌋ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmem.1
    linarith only [h1, Int.sub_one_lt_floor (V - 2 * c_bfh ℓ T)]
  have hhi : (k : ℝ) ≤ V + 2 * c_bfh ℓ T + 2 := by
    have h1 : (k : ℝ) ≤ (⌈V + 2 * c_bfh ℓ T⌉ : ℝ) + 1 := by exact_mod_cast hmem.2
    linarith only [h1, Int.ceil_lt_add_one (V + 2 * c_bfh ℓ T)]
  have hd : |(k : ℝ) - V| ≤ 5 * c_bfh ℓ T := abs_le.mpr ⟨by linarith only [hlo, hc1], by linarith only [hhi, hc1]⟩
  have ha : |(k : ℝ)| ≤ (80 + 15) * L_2 T := by
    have htri := abs_add_le ((k : ℝ) - V) V; rw [sub_add_cancel, abs_of_nonneg hV0] at htri
    linarith only [htri, hd, hV60, hc_le_L2, hL2_pos]
  refine ⟨ha, ?_⟩
  have hsum_abs : |V + (k : ℝ)| ≤ 200 * L_2 T :=
    (abs_add_le V (k : ℝ)).trans (by rw [abs_of_nonneg hV0]; linarith only [hV60, ha, hL2_pos])
  have hsq : V ^ 2 - (k : ℝ) ^ 2 ≤ 1000 * L_2 T * c_bfh ℓ T := by
    calc V ^ 2 - (k : ℝ) ^ 2 ≤ |V ^ 2 - (k : ℝ) ^ 2| := le_abs_self _
      _ = |V + (k : ℝ)| * |V - (k : ℝ)| := by rw [show V ^ 2 - (k : ℝ) ^ 2 = (V + (k : ℝ)) * (V - (k : ℝ)) by ring, abs_mul]
      _ ≤ 200 * L_2 T * (5 * c_bfh ℓ T) := mul_le_mul hsum_abs (by rw [abs_sub_comm]; exact hd) (abs_nonneg _) (by positivity)
      _ = 1000 * L_2 T * c_bfh ℓ T := by ring
  have hdiv : (V ^ 2 - (k : ℝ) ^ 2) / L_delta δ ≤ 2000 * c_bfh ℓ T := by
    rw [div_le_iff₀ hLδ_pos]
    have h1 := mul_le_mul_of_nonneg_left hLδ_ge (by positivity : 0 ≤ 2000 * c_bfh ℓ T)
    linarith only [hsq, h1, show 2000 * c_bfh ℓ T * (1 / 2 * L_2 T) = 1000 * L_2 T * c_bfh ℓ T by ring]
  have hsub : V ^ 2 / L_delta δ - (k : ℝ) ^ 2 / L_delta δ = (V ^ 2 - (k : ℝ) ^ 2) / L_delta δ := (sub_div _ _ _).symm
  have hneg1 : -((k : ℝ) ^ 2) / L_delta δ = -((k : ℝ) ^ 2 / L_delta δ) := neg_div _ _
  have hneg2 : -V ^ 2 / L_delta δ = -(V ^ 2 / L_delta δ) := neg_div _ _
  linarith only [hdiv, hsub, hneg1, hneg2]

/-! ## 4. Length Bound, Markov Kill & Geometric Decay over `2 ≤ ℓ ≤ K` -/

/-- Master analytic engine for BFH Lemma 6.1: produces `θ_61(c)` and `M_61(C_z)` independent of `κ₀`
giving length `X_Q ≤ T^{1/4}`, Markov kill `q! V_inc^q / c_ℓ^{2q} ≤ exp(-5000 c_ℓ + 5)`,
and geometric sum `≤ M_61` plus tail `≤ exp(-3000 L_2 T)`. -/
lemma bfh_lemma61_length_and_markov (c C_z : ℝ) (_hc : 0 < c) (hCz : 0 < C_z) :
    let A_c := 100 * (16 + 2 * |Real.log (1 / c)|) ^ 2 + 400
    ∃ θ_61 M_61 : ℝ, 0 < θ_61 ∧ θ_61 ≤ 1 / 10 ∧ 0 < M_61 ∧
      ∀ {θ T : ℝ}, 0 < θ → θ ≤ θ_61 → beta0 T ≤ θ → Real.exp (Real.exp (Real.exp 200)) ≤ T →
        (∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
          let q := ⌊1000 * c_bfh ℓ T⌋₊
          1 ≤ c_bfh ℓ T ∧
          ((⌊T_j ℓ T⌋₊ ^ q : ℕ) : ℝ) ≤ T ^ (1 / 4 : ℝ) ∧
          ((⌊T_j ℓ T⌋₊ ^ (2 * q) : ℕ) : ℝ) ≤ T ^ (1 / 4 : ℝ) ∧
          (Nat.factorial q : ℝ) * (A_c * (1 + (z_bfh ℓ T) ^ 2)) ^ q / (c_bfh ℓ T) ^ (2 * q) ≤
            Real.exp (-5000 * c_bfh ℓ T + 5) ∧
          (Nat.factorial q : ℝ) * (A_c * (1 + (z_bfh ℓ T) ^ 2)) ^ q / (c_bfh ℓ T) ^ (2 * q) ≤ 1) ∧
        (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
          ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6) *
            Real.exp (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5) ≤ M_61) ∧
        ((∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6)) *
          Real.exp (-4000 * L_2 T) ≤ Real.exp (-3000 * L_2 T)) := by
  intro A_c
  have hAc_pos : 0 < A_c := by dsimp only [A_c]; positivity
  set Z_mk : ℝ := max 10 (12 * (90 : ℝ) ^ 3 * 1000 * A_c * Real.exp 5)
  set θ_61 : ℝ := min (1 / 10 ^ 5) (Real.exp (-Z_mk))
  have hθ61_pos : 0 < θ_61 := by dsimp only [θ_61]; positivity
  have hθ61_le : θ_61 ≤ 1 / 10 := (min_le_left _ _).trans (by norm_num)
  set A_z : ℝ := 2 * C_z + 10
  have hAz_pos : 0 < A_z := by dsimp only [A_z]; linarith only [hCz]
  set Z_sup : ℝ := 6 * (90 : ℝ) ^ 3 * A_z / 2999
  set E_sup : ℝ := Real.exp (A_z * (1 + Z_sup ^ 2) + 3 * C_z + 5)
  set M_61 : ℝ := 90900 * E_sup * (1 / (1 - Real.exp (-(1 : ℝ) / 10000)))
  have hq_lt1 : Real.exp (-(1 : ℝ) / 10000) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hM61_pos : 0 < M_61 := by
    have h1m : 0 < 1 - Real.exp (-(1 : ℝ) / 10000) := by linarith only [hq_lt1]
    dsimp only [M_61, E_sup]; positivity
  refine ⟨θ_61, M_61, hθ61_pos, hθ61_le, hM61_pos, fun {θ T} hθ hθ_le hθ_gt hT200 => ?_⟩
  obtain ⟨hT_pos, hLT_pos, hL2_pos, _, hL2_huge, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hθ1 : θ ≤ 1 / 10 := hθ_le.trans hθ61_le
  have hθ_5 : θ ≤ 1 / 10 ^ 5 := hθ_le.trans (min_le_left _ _)
  have hθ_mk : θ ≤ Real.exp (-Z_mk) := hθ_le.trans (min_le_right _ _)
  have hper : ∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
      let q := ⌊1000 * c_bfh ℓ T⌋₊
      1 ≤ c_bfh ℓ T ∧
      ((⌊T_j ℓ T⌋₊ ^ q : ℕ) : ℝ) ≤ T ^ (1 / 4 : ℝ) ∧
      ((⌊T_j ℓ T⌋₊ ^ (2 * q) : ℕ) : ℝ) ≤ T ^ (1 / 4 : ℝ) ∧
      (Nat.factorial q : ℝ) * (A_c * (1 + (z_bfh ℓ T) ^ 2)) ^ q / (c_bfh ℓ T) ^ (2 * q) ≤
        Real.exp (-5000 * c_bfh ℓ T + 5) ∧
      (Nat.factorial q : ℝ) * (A_c * (1 + (z_bfh ℓ T) ^ 2)) ^ q / (c_bfh ℓ T) ^ (2 * q) ≤ 1 := fun ℓ hℓ => by
    intro q
    obtain ⟨hℓ2, hℓK⟩ := Finset.mem_Icc.mp hℓ
    have hb_pos := beta_j_pos (j := ℓ) hT200
    have hb_le_θ : beta_j ℓ T ≤ θ := beta_j_le_theta hθ hθ_gt hT200 hℓK
    have hc_ge1 : 1 ≤ c_bfh ℓ T := by
      unfold c_bfh; rw [Real.rpow_neg hb_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hb_pos _)]
      exact Real.rpow_le_one hb_pos.le (hb_le_θ.trans (by linarith only [hθ1])) (by norm_num)
    have hq_le : (q : ℝ) ≤ 1000 * c_bfh ℓ T := Nat.floor_le (by positivity)
    have hq_gt : 1000 * c_bfh ℓ T - 1 < (q : ℝ) := by linarith [Nat.lt_floor_add_one (1000 * c_bfh ℓ T)]
    have h2qβ : 2 * (q : ℝ) * beta_j ℓ T ≤ 1 / 4 := by
      have h1 : 2 * (q : ℝ) * beta_j ℓ T ≤ 2000 * (beta_j ℓ T) ^ (89 / 90 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right (show 2 * (q : ℝ) ≤ 2000 * c_bfh ℓ T by linarith only [hq_le]) hb_pos.le
        have heq : c_bfh ℓ T * beta_j ℓ T = (beta_j ℓ T) ^ (89 / 90 : ℝ) := by
          unfold c_bfh; conv_rhs => rw [show (89 / 90 : ℝ) = -(1 / 90 : ℝ) + 1 by norm_num]
          rw [Real.rpow_add hb_pos, Real.rpow_one]
        linarith only [hmul, heq]
      have h2 : (beta_j ℓ T) ^ (89 / 90 : ℝ) ≤ (1 / 10 ^ 5 : ℝ) ^ (89 / 90 : ℝ) :=
        Real.rpow_le_rpow hb_pos.le (hb_le_θ.trans hθ_5) (by norm_num)
      have h3 : (1 / 10 ^ 5 : ℝ) ^ (89 / 90 : ℝ) ≤ (1 / 10 ^ 5 : ℝ) ^ (4 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      have h4 : (1 / 10 ^ 5 : ℝ) ^ (4 / 5 : ℝ) = 1 / 10 ^ 4 := by
        rw [show (1 / 10 ^ 5 : ℝ) = ((1 / 10 : ℝ) ^ (5 : ℕ)) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [h1, h2, h3, h4]
    have hT_ge1 : (1 : ℝ) ≤ T := by
      change 0 < Real.log T at hLT_pos
      have := Real.exp_le_exp.mpr hLT_pos.le; rwa [Real.exp_zero, Real.exp_log hT_pos] at this
    have hlen2 : ((⌊T_j ℓ T⌋₊ ^ (2 * q) : ℕ) : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
      have hfl : (⌊T_j ℓ T⌋₊ : ℝ) ≤ T_j ℓ T := Nat.floor_le (le_trans (Real.exp_pos 6).le (T_j_ge_exp6 hT200 (by omega)).1)
      calc ((⌊T_j ℓ T⌋₊ ^ (2 * q) : ℕ) : ℝ) = (⌊T_j ℓ T⌋₊ : ℝ) ^ (2 * q) := by push_cast; rfl
        _ ≤ (T_j ℓ T) ^ (2 * q) := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl _
        _ = T ^ (2 * (q : ℝ) * beta_j ℓ T) := by
            unfold T_j; rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; push_cast; congr 1; ring
        _ ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 h2qβ
    have hlen1 : ((⌊T_j ℓ T⌋₊ ^ q : ℕ) : ℝ) ≤ T ^ (1 / 4 : ℝ) := by
      have hfl1 : 1 ≤ ⌊T_j ℓ T⌋₊ := Nat.le_floor (le_trans (by push_cast; linarith [Real.add_one_le_exp (6 : ℝ)]) (T_j_ge_exp6 hT200 (by omega)).1)
      have hpow : (⌊T_j ℓ T⌋₊ ^ q : ℕ) ≤ ⌊T_j ℓ T⌋₊ ^ (2 * q) := Nat.pow_le_pow_right hfl1 (by omega)
      exact (Nat.cast_le.mpr hpow).trans hlen2
    -- Markov ratio kill
    have hz_ge : Z_mk ≤ z_bfh ℓ T := by
      unfold z_bfh
      have h1 : Real.exp Z_mk ≤ 1 / beta_j ℓ T := by
        rw [le_div_iff₀ hb_pos]
        calc Real.exp Z_mk * beta_j ℓ T ≤ Real.exp Z_mk * Real.exp (-Z_mk) :=
              mul_le_mul_of_nonneg_left (hb_le_θ.trans hθ_mk) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [← Real.log_exp Z_mk]; exact Real.log_le_log (Real.exp_pos _) h1
    have hz_ge10 : 10 ≤ z_bfh ℓ T := (le_max_left _ _).trans hz_ge
    have hz_ge_big : 12 * (90 : ℝ) ^ 3 * 1000 * A_c * Real.exp 5 ≤ z_bfh ℓ T := (le_max_right _ _).trans hz_ge
    have hc_eq : c_bfh ℓ T = Real.exp (z_bfh ℓ T / 90) := by
      unfold c_bfh z_bfh
      rw [Real.rpow_def_of_pos hb_pos, Real.log_div one_ne_zero hb_pos.ne', Real.log_one, zero_sub]; congr 1; ring
    have hcube : (z_bfh ℓ T / 90) ^ 3 / 6 ≤ c_bfh ℓ T := by
      rw [hc_eq]
      have hsum := Real.sum_le_exp_of_nonneg (by linarith only [hz_ge10] : 0 ≤ z_bfh ℓ T / 90) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, Nat.factorial,
        Nat.cast_one, div_one, zero_add, pow_one] at hsum
      have hsq : 0 ≤ (z_bfh ℓ T / 90) ^ 2 / 2 := by positivity
      norm_num at hsum; linarith only [hsum, hz_ge10, hsq]
    have hbase : 1000 * A_c * (1 + (z_bfh ℓ T) ^ 2) / c_bfh ℓ T ≤ Real.exp (-5) := by
      rw [div_le_iff₀ (by linarith only [hc_ge1]),
        show Real.exp (-5) * c_bfh ℓ T = c_bfh ℓ T / Real.exp 5 by rw [Real.exp_neg]; ring,
        le_div_iff₀ (Real.exp_pos 5)]
      have h1z : 1 + (z_bfh ℓ T) ^ 2 ≤ 2 * (z_bfh ℓ T) ^ 2 := by nlinarith only [hz_ge10]
      have h2 : 1000 * A_c * (1 + (z_bfh ℓ T) ^ 2) * Real.exp 5 ≤ 2 * 1000 * A_c * Real.exp 5 * (z_bfh ℓ T) ^ 2 := by
        have : 0 ≤ 1000 * A_c * Real.exp 5 := by positivity
        nlinarith only [h1z, this]
      have h3 : 2 * 1000 * A_c * Real.exp 5 * (z_bfh ℓ T) ^ 2 ≤ (z_bfh ℓ T / 90) ^ 3 / 6 := by
        have hmul := mul_le_mul_of_nonneg_right hz_ge_big (sq_nonneg (z_bfh ℓ T))
        have h690 : (0 : ℝ) < 6 * (90 : ℝ) ^ 3 := by norm_num
        nlinarith only [hmul, h690, show z_bfh ℓ T * (z_bfh ℓ T) ^ 2 = 6 * (90 : ℝ) ^ 3 * ((z_bfh ℓ T / 90) ^ 3 / 6) by ring]
      linarith only [h2, h3, hcube]
    have hmarkov : (Nat.factorial q : ℝ) * (A_c * (1 + (z_bfh ℓ T) ^ 2)) ^ q / (c_bfh ℓ T) ^ (2 * q) ≤
        Real.exp (-5000 * c_bfh ℓ T + 5) := by
      have hfac : (Nat.factorial q : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
      have hq_pow : (q : ℝ) ^ q ≤ (1000 * c_bfh ℓ T) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le q
      have hnum : (Nat.factorial q : ℝ) * (A_c * (1 + (z_bfh ℓ T) ^ 2)) ^ q / (c_bfh ℓ T) ^ (2 * q) ≤
          (1000 * A_c * (1 + (z_bfh ℓ T) ^ 2) / c_bfh ℓ T) ^ q := by
        have hc_pos : 0 < c_bfh ℓ T := by linarith only [hc_ge1]
        have heq : (1000 * c_bfh ℓ T) ^ q * (A_c * (1 + (z_bfh ℓ T) ^ 2)) ^ q / (c_bfh ℓ T) ^ (2 * q) =
            (1000 * A_c * (1 + (z_bfh ℓ T) ^ 2) / c_bfh ℓ T) ^ q := by
          rw [← mul_pow, show (c_bfh ℓ T) ^ (2 * q) = ((c_bfh ℓ T) ^ 2) ^ q by rw [← pow_mul, mul_comm],
            ← div_pow]
          congr 1; field_simp [hc_pos.ne']
        rw [← heq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hfac.trans hq_pow) (by positivity)) (by positivity)
      calc _ ≤ (1000 * A_c * (1 + (z_bfh ℓ T) ^ 2) / c_bfh ℓ T) ^ q := hnum
        _ ≤ (Real.exp (-5)) ^ q := pow_le_pow_left₀ (by positivity) hbase q
        _ = Real.exp (-(5 : ℝ) * (q : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-5000 * c_bfh ℓ T + 5) := Real.exp_le_exp.mpr (by linarith only [hq_gt])
    have hle1 : Real.exp (-5000 * c_bfh ℓ T + 5) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hc_ge1])
    exact ⟨hc_ge1, hlen1, hlen2, hmarkov, hmarkov.trans hle1⟩
  refine ⟨hper, ?_, ?_⟩
  · -- Geometric sum over `2 ≤ ℓ ≤ K`
    have hsup : ∀ z : ℝ, 0 ≤ z → A_z * (1 + z ^ 2) - 2999 * Real.exp (z / 90) ≤ A_z * (1 + Z_sup ^ 2) := fun z hz => by
      by_cases hle : z ≤ Z_sup
      · have hz2 : z ^ 2 ≤ Z_sup ^ 2 := pow_le_pow_left₀ hz hle 2
        have h1 := mul_le_mul_of_nonneg_left (show 1 + z ^ 2 ≤ 1 + Z_sup ^ 2 by linarith only [hz2]) hAz_pos.le
        have h2 : 0 ≤ 2999 * Real.exp (z / 90) := by positivity
        linarith only [h1, h2]
      · push Not at hle
        have hcube : (z / 90) ^ 3 / 6 ≤ Real.exp (z / 90) := by
          have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ z / 90) 4
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, Nat.factorial,
            Nat.cast_one, div_one, zero_add, pow_one] at hsum
          have hsq : 0 ≤ (z / 90) ^ 2 / 2 := by positivity
          norm_num at hsum; linarith only [hsum, hz, hsq]
        have hAz2 : A_z * z ^ 2 ≤ 2999 * ((z / 90) ^ 3 / 6) := by
          have h1 : 6 * (90 : ℝ) ^ 3 * A_z ≤ 2999 * z := by
            have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2999)).mp hle; linarith only [this]
          have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg z)
          have h690 : (0 : ℝ) < 6 * (90 : ℝ) ^ 3 := by norm_num
          nlinarith only [hmul, h690, show 2999 * z * z ^ 2 = 6 * (90 : ℝ) ^ 3 * (2999 * ((z / 90) ^ 3 / 6)) by ring]
        have hZ2 : 0 ≤ A_z * Z_sup ^ 2 := by positivity
        linarith only [hAz2, hcube, hZ2]
    have hterm : ∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
        ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6) *
            Real.exp (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5) ≤
          90900 * E_sup * Real.exp (-c_bfh ℓ T) := fun ℓ hℓ => by
      obtain ⟨hℓ2, hℓK⟩ := Finset.mem_Icc.mp hℓ
      have hc1 := (hper ℓ hℓ).1
      have hb_pos := beta_j_pos (j := ℓ) hT200
      have hc_eq : c_bfh ℓ T = Real.exp (z_bfh ℓ T / 90) := by
        unfold c_bfh z_bfh
        rw [Real.rpow_def_of_pos hb_pos, Real.log_div one_ne_zero hb_pos.ne', Real.log_one, zero_sub]; congr 1; ring
      have hz_nn : 0 ≤ z_bfh ℓ T := (z_bfh_bounds hθ hθ1 hθ_gt hT200 (by omega) hℓK).1.le
      have hz_prev : z_bfh (ℓ - 1) T ≤ z_bfh ℓ T + 1 := by
        have hstep := beta_j_succ (j := ℓ - 1) (by omega) T
        rw [show ℓ - 1 + 1 = ℓ by omega] at hstep
        have hb_prev := beta_j_pos (j := ℓ - 1) hT200
        unfold z_bfh
        rw [hstep, show 1 / (101 / 100 * beta_j (ℓ - 1) T) = (100 / 101 : ℝ) * (1 / beta_j (ℓ - 1) T) by ring,
          Real.log_mul (by norm_num) (one_div_pos.mpr hb_prev).ne']
        have hlog : -1 ≤ Real.log (100 / 101 : ℝ) := by
          have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 100 / 101)
          norm_num at h1; linarith only [h1]
        linarith only [hlog]
      have hz_prev_sq : 1 + (z_bfh (ℓ - 1) T) ^ 2 ≤ 3 + 2 * (z_bfh ℓ T) ^ 2 := by
        have hnn : 0 ≤ z_bfh (ℓ - 1) T := (z_bfh_bounds hθ hθ1 hθ_gt hT200 (by omega) (by omega)).1.le
        have h1 := pow_le_pow_left₀ hnn hz_prev 2
        nlinarith only [h1, sq_nonneg (z_bfh ℓ T - 1)]
      have hK_diff : (K_bfh θ T : ℝ) - (ℓ : ℝ) ≤ 101 * z_bfh ℓ T := by
        have hstep : beta_j (K_bfh θ T) T = (101 / 100 : ℝ) ^ (K_bfh θ T - ℓ) * beta_j ℓ T := by
          unfold beta_j; rw [← mul_assoc, ← pow_add, show K_bfh θ T - ℓ + (ℓ - 1) = K_bfh θ T - 1 by omega]
        have hpow_le : (101 / 100 : ℝ) ^ (K_bfh θ T - ℓ) ≤ 1 / beta_j ℓ T := by
          rw [le_div_iff₀ hb_pos, ← hstep]
          exact (beta_j_K_bounds hθ hθ_gt hT200).2.trans (by linarith only [hθ1])
        have hlog := Real.log_le_log (by positivity) hpow_le; rw [Real.log_pow] at hlog
        have hlogr : (1 / 101 : ℝ) ≤ Real.log (101 / 100 : ℝ) := by
          have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 101 / 100); norm_num at h1; exact h1
        rw [Nat.cast_sub hℓK] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlogr (show (0 : ℝ) ≤ (K_bfh θ T : ℝ) - (ℓ : ℝ) by exact_mod_cast (by omega : 0 ≤ K_bfh θ T - ℓ))
        change ((K_bfh θ T : ℝ) - (ℓ : ℝ)) * Real.log (101 / 100) ≤ z_bfh ℓ T at hlog
        linarith only [hmul, hlog]
      have hK1_le : (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 ≤ 9090 * c_bfh ℓ T := by
        have hexp : z_bfh ℓ T / 90 + 1 ≤ c_bfh ℓ T := by rw [hc_eq]; linarith [Real.add_one_le_exp (z_bfh ℓ T / 90)]
        linarith only [hK_diff, hexp]
      have hpre : ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6) ≤ 90900 * Real.exp (1 + (z_bfh ℓ T) ^ 2) := by
        have hc2_le : (c_bfh ℓ T) ^ 2 ≤ Real.exp (1 + (z_bfh ℓ T) ^ 2) := by
          rw [hc_eq, ← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_; push_cast; nlinarith [sq_nonneg (z_bfh ℓ T - 1)]
        have h46 : 4 * c_bfh ℓ T + 6 ≤ 10 * c_bfh ℓ T := by linarith only [hc1]
        calc _ ≤ (9090 * c_bfh ℓ T) * (10 * c_bfh ℓ T) := mul_le_mul hK1_le h46 (by positivity) (by positivity)
          _ = 90900 * (c_bfh ℓ T) ^ 2 := by ring
          _ ≤ 90900 * Real.exp (1 + (z_bfh ℓ T) ^ 2) := mul_le_mul_of_nonneg_left hc2_le (by norm_num)
      have hexp : Real.exp (1 + (z_bfh ℓ T) ^ 2) *
          Real.exp (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5) ≤
          E_sup * Real.exp (-c_bfh ℓ T) := by
        dsimp only [E_sup]; rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 := hsup (z_bfh ℓ T) hz_nn; rw [← hc_eq] at h1
        have hCz_bd := mul_le_mul_of_nonneg_left hz_prev_sq hCz.le
        dsimp only [A_z] at h1 ⊢; linarith only [h1, hCz_bd, hCz, sq_nonneg (z_bfh ℓ T)]
      calc _ ≤ (90900 * Real.exp (1 + (z_bfh ℓ T) ^ 2)) *
              Real.exp (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5) :=
            mul_le_mul_of_nonneg_right hpre (Real.exp_pos _).le
        _ = 90900 * (Real.exp (1 + (z_bfh ℓ T) ^ 2) *
              Real.exp (2000 * c_bfh ℓ T + C_z * (1 + (z_bfh (ℓ - 1) T) ^ 2) - 5000 * c_bfh ℓ T + 5)) := by ring
        _ ≤ 90900 * (E_sup * Real.exp (-c_bfh ℓ T)) := mul_le_mul_of_nonneg_left hexp (by norm_num)
        _ = 90900 * E_sup * Real.exp (-c_bfh ℓ T) := by ring
    have hgeom : ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), Real.exp (-c_bfh ℓ T) ≤ 1 / (1 - Real.exp (-(1 : ℝ) / 10000)) := by
      have hsub : Finset.Icc 2 (K_bfh θ T) ⊆ Finset.Icc 1 (K_bfh θ T) := Finset.Icc_subset_Icc (by omega) le_rfl
      have hle_all : ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), Real.exp (-c_bfh ℓ T) ≤
          ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), Real.exp (-c_bfh ℓ T) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
      have hcl_ge : ∀ ℓ ∈ Finset.Icc 1 (K_bfh θ T), ((K_bfh θ T - ℓ : ℕ) : ℝ) / 10000 ≤ c_bfh ℓ T := fun ℓ hℓ => by
        obtain ⟨hℓ1, hℓK⟩ := Finset.mem_Icc.mp hℓ
        have hb_pos := beta_j_pos (j := ℓ) hT200; have hbK_pos := beta_j_pos (j := K_bfh θ T) hT200
        have hstep : beta_j (K_bfh θ T) T = (101 / 100 : ℝ) ^ (K_bfh θ T - ℓ) * beta_j ℓ T := by
          unfold beta_j; rw [← mul_assoc, ← pow_add, show K_bfh θ T - ℓ + (ℓ - 1) = K_bfh θ T - 1 by omega]
        have hcK_ge1 : 1 ≤ c_bfh (K_bfh θ T) T := by
          unfold c_bfh; rw [Real.rpow_neg hbK_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hbK_pos _)]
          exact Real.rpow_le_one hbK_pos.le ((beta_j_K_bounds hθ hθ_gt hT200).2.trans (by linarith only [hθ1])) (by norm_num)
        have hc_eq : c_bfh ℓ T = ((101 / 100 : ℝ) ^ (K_bfh θ T - ℓ)) ^ (1 / 90 : ℝ) * c_bfh (K_bfh θ T) T := by
          unfold c_bfh
          rw [hstep, Real.mul_rpow (by positivity) hb_pos.le, ← mul_assoc,
            ← Real.rpow_add (by positivity : (0 : ℝ) < (101 / 100 : ℝ) ^ (K_bfh θ T - ℓ))]
          norm_num
        have hpow_ge : ((K_bfh θ T - ℓ : ℕ) : ℝ) / 10000 ≤ ((101 / 100 : ℝ) ^ (K_bfh θ T - ℓ)) ^ (1 / 90 : ℝ) := by
          rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
          have hlogr : (1 / 101 : ℝ) ≤ Real.log (101 / 100 : ℝ) := by
            have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 101 / 100); norm_num at h1; exact h1
          have hnn : (0 : ℝ) ≤ ((K_bfh θ T - ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
          have hmul := mul_le_mul_of_nonneg_left hlogr hnn
          have h1 : ((K_bfh θ T - ℓ : ℕ) : ℝ) / 10000 ≤ ((K_bfh θ T - ℓ : ℕ) : ℝ) * Real.log (101 / 100 : ℝ) * (1 / 90) := by
            linarith only [hmul, hnn]
          exact h1.trans (by linarith [Real.add_one_le_exp (((K_bfh θ T - ℓ : ℕ) : ℝ) * Real.log (101 / 100 : ℝ) * (1 / 90))])
        rw [hc_eq]; exact hpow_ge.trans (le_mul_of_one_le_right (by positivity) hcK_ge1)
      have hreidx : ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), Real.exp (-(((K_bfh θ T - ℓ : ℕ) : ℝ) / 10000)) =
          ∑ m ∈ Finset.range (K_bfh θ T), (Real.exp (-(1 : ℝ) / 10000)) ^ m := by
        refine Finset.sum_nbij (fun ℓ => K_bfh θ T - ℓ) ?_ ?_ ?_ ?_
        · intro ℓ hℓ; have := Finset.mem_Icc.mp hℓ; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab; dsimp only at hab; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
        · intro m hm
          have hlt := Finset.mem_range.mp (Finset.mem_coe.mp hm)
          exact ⟨K_bfh θ T - m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro ℓ _; rw [← Real.exp_nat_mul]; congr 1; ring
      calc _ ≤ ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), Real.exp (-c_bfh ℓ T) := hle_all
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 (K_bfh θ T), Real.exp (-(((K_bfh θ T - ℓ : ℕ) : ℝ) / 10000)) :=
              Finset.sum_le_sum fun ℓ hℓ => Real.exp_le_exp.mpr (by linarith only [hcl_ge ℓ hℓ])
        _ = ∑ m ∈ Finset.range (K_bfh θ T), (Real.exp (-(1 : ℝ) / 10000)) ^ m := hreidx
        _ = (1 - (Real.exp (-(1 : ℝ) / 10000)) ^ K_bfh θ T) / (1 - Real.exp (-(1 : ℝ) / 10000)) := by
              rw [geom_sum_eq hq_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        _ ≤ 1 / (1 - Real.exp (-(1 : ℝ) / 10000)) := by
              refine div_le_div_of_nonneg_right ?_ (by linarith only [hq_lt1])
              have : 0 ≤ (Real.exp (-(1 : ℝ) / 10000)) ^ K_bfh θ T := by positivity
              linarith only [this]
    calc _ ≤ ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), 90900 * E_sup * Real.exp (-c_bfh ℓ T) := Finset.sum_le_sum hterm
      _ = 90900 * E_sup * ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), Real.exp (-c_bfh ℓ T) := (Finset.mul_sum _ _ _).symm
      _ ≤ 90900 * E_sup * (1 / (1 - Real.exp (-(1 : ℝ) / 10000))) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = M_61 := rfl
  · -- Tail bound `≤ exp(-3000 L_2 T)`
    have hK_le : (K_bfh θ T : ℝ) ≤ 4000 * L_2 T := by
      have hK := K_bfh_le_4000_L3 hθ (by linarith only [hθ1]) hT200
      have hL3 : L_3 T ≤ L_2 T := by change Real.log (L_2 T) ≤ L_2 T; linarith [Real.log_le_sub_one_of_pos hL2_pos]
      linarith only [hK, hL3]
    have hsum_le : ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6) ≤
        (4000 * L_2 T) ^ 2 * (10 * L_2 T) := by
      have hterm : ∀ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
          ((K_bfh θ T : ℝ) - (ℓ : ℝ) + 1) * (4 * c_bfh ℓ T + 6) ≤ 4000 * L_2 T * (10 * L_2 T) := fun ℓ hℓ => by
        obtain ⟨hℓ2, _⟩ := Finset.mem_Icc.mp hℓ
        have hc_le : c_bfh ℓ T ≤ L_2 T := by
          have h1 := (c_bfh_pos_and_anti (i := 1) (j := ℓ) (by omega) hT200).2
          rw [c_bfh_one_eq hT200] at h1
          exact h1.trans (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T) (by norm_num : (1 / 3 : ℝ) ≤ 1))
        have hK1 : (K_bfh θ T : ℝ) - (ℓ : ℝ) + 1 ≤ 4000 * L_2 T := by
          have hℓR : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
          linarith only [hK_le, hℓR]
        exact mul_le_mul hK1 (by linarith only [hc_le, hL2_huge]) (by have := (hper ℓ hℓ).1; linarith only [this]) (by positivity)
      have hcard : ((Finset.Icc 2 (K_bfh θ T)).card : ℝ) ≤ 4000 * L_2 T := by
        have h1 : (Finset.Icc 2 (K_bfh θ T)).card ≤ K_bfh θ T := by rw [Nat.card_Icc]; omega
        exact (by exact_mod_cast h1 : ((Finset.Icc 2 (K_bfh θ T)).card : ℝ) ≤ (K_bfh θ T : ℝ)).trans hK_le
      calc _ ≤ ∑ _ℓ ∈ Finset.Icc 2 (K_bfh θ T), (4000 * L_2 T * (10 * L_2 T)) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 2 (K_bfh θ T)).card : ℝ) * (4000 * L_2 T * (10 * L_2 T)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4000 * L_2 T) * (4000 * L_2 T * (10 * L_2 T)) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (4000 * L_2 T) ^ 2 * (10 * L_2 T) := by ring
    have hexp : (4000 * L_2 T) ^ 2 * (10 * L_2 T) ≤ Real.exp (1000 * L_2 T) := by
      have h1 : (4000 * L_2 T) ^ 2 * (10 * L_2 T) ≤ (L_2 T) ^ 4 := by
        have h4k : (4000 : ℝ) ^ 2 * 10 ≤ L_2 T := by linarith only [hL2_huge]
        have hmul := mul_le_mul_of_nonneg_right h4k (pow_nonneg hL2_pos.le 3)
        linarith only [hmul, show (4000 * L_2 T) ^ 2 * (10 * L_2 T) = (4000 ^ 2 * 10) * (L_2 T) ^ 3 by ring,
          show L_2 T * (L_2 T) ^ 3 = (L_2 T) ^ 4 by ring]
      have h4 : (L_2 T) ^ 4 ≤ Real.exp (4 * L_2 T) := by
        have := pow_le_pow_left₀ hL2_pos.le (by linarith [Real.add_one_le_exp (L_2 T)] : L_2 T ≤ Real.exp (L_2 T)) 4
        rwa [← Real.exp_nat_mul] at this
      exact h1.trans (h4.trans (Real.exp_le_exp.mpr (by linarith only [hL2_pos])))
    calc _ ≤ Real.exp (1000 * L_2 T) * Real.exp (-4000 * L_2 T) :=
          mul_le_mul_of_nonneg_right (hsum_le.trans hexp) (Real.exp_pos _).le
      _ = Real.exp (-3000 * L_2 T) := by rw [← Real.exp_add]; ring_nf

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_lemma61_length_and_markov` yields explicit `θ_61 ∈ (0, 1/10]` and `M_61 > 0`. -/
example : ∃ θ_61 M_61 : ℝ, 0 < θ_61 ∧ θ_61 ≤ 1 / 10 ∧ 0 < M_61 := by
  obtain ⟨θ_61, M_61, h1, h2, h3, _⟩ := bfh_lemma61_length_and_markov 1 1 one_pos one_pos
  exact ⟨θ_61, M_61, h1, h2, h3⟩

end MicroWindow.LargeLambda
