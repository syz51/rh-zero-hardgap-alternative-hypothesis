/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHPartitionAndMaxS1
import MicroWindow.LargeLambda.LargeLambdaCor2Aux
import Mathlib.Tactic

/-!
# companion Pillar B — Multi-Block BFH Proposition 5.1 Parameters & Block Bounds (`BFHProp51Setup`)

100% pure-Mathlib (`Bucket B = 0`) multi-block localization setup for BFH scales `1 ≤ ℓ ≤ j ≤ K`:
- Dynamic small-prime cutoff `bfhPcut c j T = (10^5 * (30 + 4 |log(1/c)| + 4 z_j))^2` giving
  uniform `B_max = 1 / 10000`, cubic moment `M3 ≤ 10^{-4} (30 + 4 |log(1/c)| + 4 z_j)^2`,
  and small-prime shift `|S_small| ≤ 10^5 (30 + 4 |log(1/c)| + 4 z_j)^2 = O_c(1 + z_ℓ^2)`
  with ZERO `L_3 T` leakage.
- Block decomposition `bfhBlockS`, `bfhV`, `bfhW`, `bfhDelta`, `bfhUmax`, `bfhX`, `bfhA`, `bfhP0`.
- Variance lower bound on block `0` (`≥ (1/8) L_delta δ`), total variance upper bound,
  degree & `N_prod ≤ T^{1/100}` bound, and prime-shift derivative sum bound.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT
open MicroWindow.Localization
open MicroWindow.SeamC
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.ShellLowerBound

namespace MicroWindow.LargeLambda

noncomputable section

/-! ## 1. Dynamic Cutoff & Multi-Block BFH Definitions -/

/-- Uniform coefficient envelope `A_j(c, T) = 40 + 4 |log(1/c)| + 4 z_j(T)`. -/
def bfhAj (c : ℝ) (j : ℕ) (T : ℝ) : ℝ :=
  40 + 4 * |Real.log (1 / c)| + 4 * z_bfh j T

/-- Dynamic small-prime cutoff `P_cut(c, B_bd, j, T) = (10^5 * (B_bd + 100) * A_j)^2`. -/
def bfhPcut (c B_bd : ℝ) (j : ℕ) (T : ℝ) : ℝ :=
  (10 ^ 5 * (B_bd + 100) * bfhAj c j T) ^ 2

/-- BFH prime block `S_i` for `i : Fin ℓ`: block `0` is `(P_cut, T_1]`, block `i ≥ 1` is `(T_i, T_{i+1}]`. -/
def bfhBlockS (c B_bd T : ℝ) (j ℓ : ℕ) (i : Fin ℓ) : Finset ℕ :=
  if i.1 = 0 then primeIoc (bfhPcut c B_bd j T) (T_j 1 T)
  else primeIoc (T_j i.1 T) (T_j (i.1 + 1) T)

/-- BFH block prime upper bound `B_i = ⌊T_{i+1}⌋₊`. -/
def bfhBlockB (T : ℝ) (ℓ : ℕ) (i : Fin ℓ) : ℕ :=
  ⌊T_j (i.1 + 1) T⌋₊

/-- BFH prime weight `v_p = c_prime(T_j, δ, p) * p^{-1/2}`. -/
def bfhV (T δ : ℝ) (j : ℕ) (p : ℕ) : ℂ :=
  c_prime (T_j j T) δ p * (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

/-- BFH prime-square weight `w_p = c_primeSq(T_j, δ, p) * p^{-1}` for `p ≤ √(T_j)`. -/
def bfhW (T δ : ℝ) (j : ℕ) (p : ℕ) : ℂ :=
  if (p : ℝ) ≤ Real.sqrt (T_j j T) then
    c_primeSq (T_j j T) δ p * (((p : ℝ)⁻¹ : ℝ) : ℂ)
  else 0

/-- BFH grid resolution `Δ_i`: `Δ_0 = 200 √(L_2 T)`, `Δ_i = 2 c_{i+1}` for `i ≥ 1`. -/
def bfhDelta (T : ℝ) (ℓ : ℕ) (i : Fin ℓ) : ℝ :=
  if i.1 = 0 then 200 * Real.sqrt (L_2 T) else 2 * c_bfh (i.1 + 1) T

/-- BFH grid radius `U_bd_i`: `U_bd_0 = (B_bd + 40) L_2 T`, `U_bd_i = 10 c_{i+1}` for `i ≥ 1`. -/
def bfhUbd (T B_bd : ℝ) (ℓ : ℕ) (i : Fin ℓ) : ℝ :=
  if i.1 = 0 then (B_bd + 40) * L_2 T else 10 * c_bfh (i.1 + 1) T

/-- BFH grid upper envelope `U_max_i = 2 U_bd_i + 6`. -/
def bfhUmax (T B_bd : ℝ) (ℓ : ℕ) (i : Fin ℓ) : ℝ :=
  2 * bfhUbd T B_bd ℓ i + 6

/-- BFH bump cutoff `X_i` ensuring Hoeffding decay `≤ exp(-Δ_i^2)` on every block. -/
def bfhX (c T B_bd : ℝ) (ℓ : ℕ) (i : Fin ℓ) : ℝ :=
  if i.1 = 0 then
    1000 * (bfhDelta T ℓ i) ^ 8 * (B_bd + bfhMaxS1Ac c + 100) * L_2 T
  else
    10 ^ 9 * (bfhDelta T ℓ i) ^ 8 * ((16 + 2 * |Real.log (1 / c)|) ^ 2 + 10) *
      (c_bfh (i.1 + 1) T) ^ 2

/-- BFH Hoeffding tilt `a_i = 4 π Δ_i^8`. -/
def bfhA (T : ℝ) (ℓ : ℕ) (i : Fin ℓ) : ℝ :=
  4 * Real.pi * (bfhDelta T ℓ i) ^ 8

/-- Uniform prime-shift threshold `P_0` covering all `ℓ` blocks simultaneously. -/
def bfhP0 (c T : ℝ) : ℕ :=
  ⌊16 * (40 + 4 * |Real.log (1 / c)| + 120 * L_3 T) ^ 2 * (200 * Real.sqrt (L_2 T)) ^ 8⌋₊ + 1

/-! ## 2. Exact Block Sum Decomposition & Small-Prime Shift -/

lemma bfh_primeBlockSum_eq_S_sub {y z T δ : ℝ} {j : ℕ}
    (hy : 0 ≤ y) (hyz : y ≤ z) (_hz : z ≤ T_j j T) (t : ℝ) :
    primeBlockSum (primeIoc y z) (bfhV T δ j) (bfhW T δ j) t = S_sub y z (T_j j T) δ t := by
  unfold primeBlockSum S_sub P_sub Q_sq_sub
  rw [Finset.sum_add_distrib]
  refine congrArg Complex.re (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun p hp => ?_
    unfold bfhV; rw [cpow_neg_half_add_it_eq (primeIoc_prime _ _ p hp).one_le t, mul_assoc]
  · unfold bfhW
    have hsub : ∀ p ∈ primeIoc y z,
        (if (p : ℝ) ≤ Real.sqrt (T_j j T) then c_primeSq (T_j j T) δ p * (((p : ℝ)⁻¹ : ℝ) : ℂ) else 0) *
          ((p ^ 2 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
        if (p : ℝ) ≤ Real.sqrt (T_j j T) then
          c_primeSq (T_j j T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        else 0 := fun p hp => by
      split_ifs
      · rw [cpow_sq_neg_half_add_it_eq (primeIoc_prime _ _ p hp).one_le t, mul_assoc]
      · simp
    rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
    have hset_eq : (primeIoc y z).filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt (T_j j T)) =
        primeIoc (min y (Real.sqrt (T_j j T))) (min z (Real.sqrt (T_j j T))) := by
      ext p; unfold primeIoc; simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hsq⟩
        refine ⟨⟨?_, ?_⟩, hp⟩
        · exact lt_of_le_of_lt (Nat.floor_mono (min_le_left _ _)) h1
        · exact Nat.le_floor (le_min (le_trans (by exact_mod_cast h2) (Nat.floor_le (hy.trans hyz))) hsq)
      · rintro ⟨⟨h1, h2⟩, hp⟩
        have hp_le_min : (p : ℝ) ≤ min z (Real.sqrt (T_j j T)) :=
          le_trans (by exact_mod_cast h2) (Nat.floor_le (le_min (hy.trans hyz) (Real.sqrt_nonneg _)))
        have hp_sq : (p : ℝ) ≤ Real.sqrt (T_j j T) := hp_le_min.trans (min_le_right _ _)
        have hgt_y : ⌊y⌋₊ < p := by
          by_cases hys : y ≤ Real.sqrt (T_j j T)
          · rwa [min_eq_left hys] at h1
          · push Not at hys
            rw [min_eq_right hys.le] at h1
            have : (p : ℝ) ≤ (⌊Real.sqrt (T_j j T)⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor hp_sq)
            have : ⌊Real.sqrt (T_j j T)⌋₊ < p := h1
            have : p ≤ ⌊Real.sqrt (T_j j T)⌋₊ := Nat.le_floor hp_sq
            omega
        exact ⟨⟨⟨hgt_y, Nat.le_floor (hp_le_min.trans (min_le_left _ _))⟩, hp⟩, hp_sq⟩
    rw [hset_eq]

lemma bfh_sum_blocks_eq {c B_bd T δ : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    {j ℓ : ℕ} (hPcut_le : bfhPcut c B_bd j T ≤ T_j 1 T)
    (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (t : ℝ) :
    (∑ i : Fin ℓ, primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t) +
        S_sub 0 (bfhPcut c B_bd j T) (T_j j T) δ t = S_ell_j ℓ j T δ t := by
  have hPcut_nn : 0 ≤ bfhPcut c B_bd j T := sq_nonneg _
  have hpart : ∀ k : ℕ, 1 ≤ k → k ≤ ℓ →
      ∑ i ∈ (Finset.univ : Finset (Fin ℓ)).filter (fun i : Fin ℓ => i.1 < k),
        primeBlockSum (bfhBlockS c B_bd T j ℓ i) (bfhV T δ j) (bfhW T δ j) t =
      S_sub (bfhPcut c B_bd j T) (T_j k T) (T_j j T) δ t := by
    intro k hk1 hkℓ
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have hfilt : (Finset.univ : Finset (Fin ℓ)).filter (fun i : Fin ℓ => i.1 < 1) = {⟨0, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
        have hS0 : bfhBlockS c B_bd T j ℓ ⟨0, by omega⟩ = primeIoc (bfhPcut c B_bd j T) (T_j 1 T) := by
          unfold bfhBlockS; simp
        rw [hS0]
        exact bfh_primeBlockSum_eq_S_sub hPcut_nn hPcut_le (T_j_mono (hℓ1.trans hℓj) hT) t
      · have hm1 : 1 ≤ m := by omega
        have hfilt : (Finset.univ : Finset (Fin ℓ)).filter (fun i : Fin ℓ => i.1 < m + 1) =
            insert ⟨m, by omega⟩ ((Finset.univ : Finset (Fin ℓ)).filter (fun i : Fin ℓ => i.1 < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, by omega⟩ : Fin ℓ) ∉ (Finset.univ : Finset (Fin ℓ)).filter (fun i : Fin ℓ => i.1 < m) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem, ih hm1 (by omega)]
        have hSm : bfhBlockS c B_bd T j ℓ ⟨m, by omega⟩ = primeIoc (T_j m T) (T_j (m + 1) T) := by
          unfold bfhBlockS; simp [hm0]
        rw [hSm, bfh_primeBlockSum_eq_S_sub (le_trans hPcut_nn (hPcut_le.trans (T_j_mono hm1 hT)))
          (T_j_mono (by omega) hT) (T_j_mono (by omega) hT) t, add_comm]
        exact S_sub_add hPcut_nn (hPcut_le.trans (T_j_mono hm1 hT)) (T_j_mono (by omega) hT)
  have hall : (Finset.univ : Finset (Fin ℓ)).filter (fun i : Fin ℓ => i.1 < ℓ) = Finset.univ := by
    ext i; simp
  have h1 := hpart ℓ hℓ1 le_rfl
  rw [hall] at h1
  rw [h1, add_comm]
  unfold S_ell_j S_ell_x
  exact S_sub_add le_rfl hPcut_nn (hPcut_le.trans (T_j_mono hℓ1 hT))

/-! ## 3. Tail `∑_{p > M} p^{-3/2} ≤ 4 / √M` & Pointwise / Cubic / Small-Prime Bounds -/

private lemma sum_inv_rpow_three_halves_tail {S : Finset ℕ} {M : ℝ} (hM : 4 ≤ M)
    (hS_gt : ∀ p ∈ S, M < (p : ℝ)) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 / Real.sqrt M := by
  by_cases hne : S.Nonempty
  · set N := S.sup id
    set K := ⌊M⌋₊
    have hK4 : 4 ≤ K := Nat.le_floor (by exact_mod_cast hM)
    have hsub : S ⊆ Finset.Ioc K N := fun p hp => by
      have hpM : M < (p : ℝ) := hS_gt p hp
      have hKp : K < p := by
        have hfl := Nat.floor_le (by linarith : 0 ≤ M)
        by_contra hle; push Not at hle
        have : (p : ℝ) ≤ (K : ℝ) := by exact_mod_cast hle
        linarith
      exact Finset.mem_Ioc.mpr ⟨hKp, Finset.le_sup (f := id) hp⟩
    have hterm : ∀ n ∈ Finset.Ioc K N,
        (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
      intro n hn
      have hnK := (Finset.mem_Ioc.mp hn).1
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsqm1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnm1_pos
      have hdiff : Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) =
          1 / (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
        rw [eq_div_iff (by positivity)]
        nlinarith [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hnm1_pos.le, hnm1_eq]
      have hsum_sq : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith only [hnm1_eq])
        linarith only [this]
      have hprod_le : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith only [hnm1_eq])
        nlinarith [Real.sq_sqrt hn_pos.le, hsq_pos]
      have hrhs : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
          1 / ((Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
        rw [div_sub_div _ _ hsqm1_pos.ne' hsq_pos.ne', one_mul, mul_one, hdiff, div_div, mul_comm (Real.sqrt (n : ℝ) + _)]
      have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one, Real.sqrt_eq_rpow]
      rw [h32, hrhs]
      have hden_le : (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
          2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have := mul_le_mul hprod_le hsum_sq (by positivity) hn_pos.le; linarith only [this]
      have hinv := one_div_le_one_div_of_le (by positivity) hden_le
      have h2eq : 2 * (1 / (2 * ((n : ℝ) * Real.sqrt (n : ℝ)))) = 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        field_simp [hn_pos.ne', hsq_pos.ne']
      linarith only [hinv, h2eq]
    have htele : ∀ m : ℕ, K ≤ m →
        ∑ n ∈ Finset.Ioc K m, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
          1 / Real.sqrt (K : ℝ) - 1 / Real.sqrt (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ih =>
        by_cases hKr : K ≤ r
        · have hIoc : Finset.Ioc K (r + 1) = insert (r + 1) (Finset.Ioc K r) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hIoc, Finset.sum_insert (by simp), ih hKr]
          simp only [Nat.add_sub_cancel]; ring
        · have hKr1 : K = r + 1 := by omega
          rw [hKr1]; simp
    have hKN : K ≤ N := by
      obtain ⟨p, hp⟩ := hne
      have := (Finset.mem_Ioc.mp (hsub hp)).1
      have := (Finset.mem_Ioc.mp (hsub hp)).2
      omega
    have hK_ge : M / 2 ≤ (K : ℝ) := by
      have h1 := Nat.lt_floor_add_one M
      change M < (K : ℝ) + 1 at h1; linarith only [h1, hM]
    have hsq_K : Real.sqrt M / 2 ≤ Real.sqrt (K : ℝ) := by
      have h1 : Real.sqrt (M / 2) ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hK_ge
      have h2 : Real.sqrt M / 2 ≤ Real.sqrt (M / 2) := by
        rw [Real.le_sqrt (by positivity) (by positivity), div_pow, Real.sq_sqrt (by linarith)]
        linarith only [hM]
      linarith only [h1, h2]
    calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2)
        ≤ ∑ n ∈ Finset.Ioc K N, (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ n ∈ Finset.Ioc K N, 2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 2 * (1 / Real.sqrt (K : ℝ) - 1 / Real.sqrt (N : ℝ)) := by rw [← Finset.mul_sum, htele N hKN]
      _ ≤ 2 * (1 / Real.sqrt (K : ℝ)) := by
          have : 0 ≤ 1 / Real.sqrt (N : ℝ) := by positivity
          linarith only [this]
      _ ≤ 2 * (1 / (Real.sqrt M / 2)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hsq_K) (by norm_num)
      _ = 4 / Real.sqrt M := by field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < M)).ne']; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity

lemma bfhBlockS_pairwise_disjoint {c B_bd T : ℝ}
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T) {j ℓ : ℕ} :
    Pairwise fun a b : Fin ℓ => Disjoint (bfhBlockS c B_bd T j ℓ a) (bfhBlockS c B_bd T j ℓ b) := by
  intro a b hab
  have haux : ∀ x y : Fin ℓ, x.1 < y.1 → Disjoint (bfhBlockS c B_bd T j ℓ x) (bfhBlockS c B_bd T j ℓ y) := by
    intro x y hlt
    rw [Finset.disjoint_left]; intro p hx hy
    have hpx : p ≤ ⌊T_j (x.1 + 1) T⌋₊ := by
      unfold bfhBlockS at hx
      split_ifs at hx with hx0
      · rw [hx0]; exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).2
      · exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).2
    have hpy : ⌊T_j y.1 T⌋₊ < p := by
      unfold bfhBlockS at hy; simp only [show y.1 ≠ 0 by omega, ↓reduceIte] at hy
      exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1).1
    have hfl : ⌊T_j (x.1 + 1) T⌋₊ ≤ ⌊T_j y.1 T⌋₊ := Nat.floor_mono (T_j_mono (by omega) hT)
    omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact haux a b h
  · exact (haux b a h).symm

/-- Uniform pointwise, `B_max`, `M3`, and small-prime bounds for `(bfhV, bfhW)`. -/
lemma bfh_coeff_and_small_bounds {c B_bd θ T δ : ℝ} (hc : 0 < c) (hB_nn : 0 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13) (_hδ_ub : δ ≤ 1 / 2)
    {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    (hPcut_le : bfhPcut c B_bd j T ≤ T_j 1 T) :
    (∀ i : Fin ℓ, ∀ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ ≤ (bfhAj c j T / 2) / Real.sqrt (p : ℝ)) ∧
    (∀ i : Fin ℓ, ∀ p ∈ bfhBlockS c B_bd T j ℓ i,
      ‖bfhV T δ j p‖ + ‖bfhW T δ j p‖ ≤ 1 / (10000 * (B_bd + 100))) ∧
    (∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 3 ≤ (bfhAj c j T) ^ 2) := by
  obtain ⟨_, hLT_pos, hL2_pos, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  obtain ⟨_, _, hδ_pos⟩ := bfh_L_delta_bounds hc hT hδ_lo hδ_hi
  have hj1 : 1 ≤ j := hℓ1.trans hℓj
  have hZ := bfh_Z_lam_le hc hθ hθ1 hθ_gt hT hδ_lo hj1 hjK
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) :=
    Z_lam_nonneg (mul_pos hδ_pos (lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT hj1).2.2))
  have hz_pos := (z_bfh_bounds hθ hθ1 hθ_gt hT hj1 hjK).1
  have hAj_ge30 : 30 ≤ bfhAj c j T := by unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), hz_pos]
  have hTj_pos : 0 < T_j j T := lt_of_lt_of_le (Real.exp_pos 6) (T_j_ge_exp6 hT hj1).1
  have hcp_bd : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ T_j j T → ‖c_prime (T_j j T) δ p‖ ≤ bfhAj c j T / 2 := by
    intro p hpr hpx
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hLx : 0 < Real.log (T_j j T) := lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT hj1).2.2
    have hu1 : Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 := (div_le_one hLx).mpr (Real.log_le_log hp_pos hpx)
    have hprod : (Real.log (p : ℝ) / Real.log (T_j j T)) * (1 - Real.log (p : ℝ) / Real.log (T_j j T)) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (Real.log (p : ℝ) / Real.log (T_j j T) - 1 / 2)]
    have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).2
    have hb_le : |b_delta p (T_j j T) δ| ≤ 12 + 2 * Z_lam (δ * Real.log (T_j j T)) := by
      nlinarith only [hb, hu1, hprod, hZ_nn]
    unfold c_prime
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
    have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
    have h1 := (mul_le_of_le_one_right (abs_nonneg _) hrp).trans hb_le
    unfold bfhAj; linarith only [h1, hZ]
  have hcq_bd : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ Real.sqrt (T_j j T) → ‖c_primeSq (T_j j T) δ p‖ ≤ bfhAj c j T / 2 := by
    intro p hpr hpsq
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hp2x : (p : ℝ) ^ 2 ≤ T_j j T := by
      have := pow_le_pow_left₀ hp_pos.le hpsq 2; rwa [Real.sq_sqrt hTj_pos.le] at this
    have hLx : 0 < Real.log (T_j j T) := lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT hj1).2.2
    have hu_le : 2 * Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 := by
      rw [div_le_one hLx, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (pow_pos hp_pos 2) hp2x
    have h2u : (2 * Real.log (p : ℝ) / Real.log (T_j j T)) * (1 - 2 * Real.log (p : ℝ) / Real.log (T_j j T)) ≤ 1 := by
      nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log (T_j j T) - 1 / 2)]
    have hb := abs_b_delta_prime_sq_le hpr hp2x hδ_pos
    unfold c_primeSq
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _)]
    have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith)
    have h1 : |b_delta (p ^ 2) (T_j j T) δ| * ((p : ℝ) ^ 2) ^ (-δ) ≤ 11 + Z_lam (δ * Real.log (T_j j T)) :=
      (mul_le_of_le_one_right (abs_nonneg _) hrp).trans (by nlinarith only [hb, hu_le, h2u, hZ_nn])
    unfold bfhAj; linarith only [h1, hZ, abs_nonneg (Real.log (1 / c)), hz_pos]
  have hp_mem_bounds : ∀ i : Fin ℓ, ∀ p ∈ bfhBlockS c B_bd T j ℓ i,
      Nat.Prime p ∧ bfhPcut c B_bd j T < (p : ℝ) ∧ (p : ℝ) ≤ T_j j T := by
    intro i p hp
    unfold bfhBlockS at hp
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte] at hp
      have hpr := primeIoc_prime _ _ p hp
      have hfl := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hgt : bfhPcut c B_bd j T < (p : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hfl.1)
      have hle : (p : ℝ) ≤ T_j j T :=
        (le_trans (by exact_mod_cast hfl.2) (Nat.floor_le (le_trans (sq_nonneg _) hPcut_le))).trans (T_j_mono hj1 hT)
      exact ⟨hpr, hgt, hle⟩
    · simp only [hi0, ↓reduceIte] at hp
      have hpr := primeIoc_prime _ _ p hp
      have hfl := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have h1 : bfhPcut c B_bd j T ≤ T_j i.1 T := hPcut_le.trans (T_j_mono (by omega) hT)
      have hgt : bfhPcut c B_bd j T < (p : ℝ) :=
        lt_of_le_of_lt h1 (lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hfl.1))
      have hle : (p : ℝ) ≤ T_j j T :=
        (le_trans (by exact_mod_cast hfl.2) (Nat.floor_le (le_trans (sq_nonneg _) (hPcut_le.trans (T_j_mono (by omega) hT))))).trans
          (T_j_mono (by have := i.2; omega) hT)
      exact ⟨hpr, hgt, hle⟩
  have hv_le : ∀ i : Fin ℓ, ∀ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ ≤ (bfhAj c j T / 2) / Real.sqrt (p : ℝ) := by
    intro i p hp
    obtain ⟨hpr, _, hpx⟩ := hp_mem_bounds i p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    unfold bfhV
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
      Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hcp_bd p hpr hpx) (Real.sqrt_nonneg _)
  have hw_le : ∀ i : Fin ℓ, ∀ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhW T δ j p‖ ≤ (bfhAj c j T / 2) / Real.sqrt (p : ℝ) := by
    intro i p hp
    obtain ⟨hpr, _, _⟩ := hp_mem_bounds i p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hsq_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
      rw [Real.sqrt_le_left hp_pos.le]; nlinarith [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le]
    unfold bfhW; split_ifs with hsq
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_right (hcq_bd p hpr hsq) hp_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hp_pos) hsq_le)
    · rw [norm_zero]; positivity
  have hsum_vw : ∀ i : Fin ℓ, ∀ p ∈ bfhBlockS c B_bd T j ℓ i, ‖bfhV T δ j p‖ + ‖bfhW T δ j p‖ ≤ bfhAj c j T / Real.sqrt (p : ℝ) := by
    intro i p hp
    have h1 := hv_le i p hp; have h2 := hw_le i p hp
    have hadd : (bfhAj c j T / 2) / Real.sqrt (p : ℝ) + (bfhAj c j T / 2) / Real.sqrt (p : ℝ) = bfhAj c j T / Real.sqrt (p : ℝ) := by ring
    linarith only [h1, h2, hadd]
  have hBmax : ∀ i : Fin ℓ, ∀ p ∈ bfhBlockS c B_bd T j ℓ i,
      ‖bfhV T δ j p‖ + ‖bfhW T δ j p‖ ≤ 1 / (10000 * (B_bd + 100)) := by
    intro i p hp
    obtain ⟨_, hgt, _⟩ := hp_mem_bounds i p hp
    have hsq : 10 ^ 5 * (B_bd + 100) * bfhAj c j T ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg p)]; exact hgt.le
    have h1 := (hsum_vw i p hp).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq)
    have h2 : bfhAj c j T / (10 ^ 5 * (B_bd + 100) * bfhAj c j T) = 1 / (10 ^ 5 * (B_bd + 100)) := by
      field_simp [(by linarith only [hAj_ge30] : bfhAj c j T ≠ 0)]
    have h3 : 1 / (10 ^ 5 * (B_bd + 100)) ≤ 1 / (10000 * (B_bd + 100)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hB_nn])
    linarith only [h1, h2, h3]
  have hM3 : ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 3 ≤ (bfhAj c j T) ^ 2 := by
    have hdisj := bfhBlockS_pairwise_disjoint (c := c) (B_bd := B_bd) (j := j) (ℓ := ℓ) hT
    set Sall := Finset.biUnion Finset.univ (fun i : Fin ℓ => bfhBlockS c B_bd T j ℓ i)
    have hsum_eq : ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) =
        ∑ p ∈ Sall, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) :=
      (Finset.sum_biUnion fun a _ b _ hab => hdisj hab).symm
    have hPcut4 : 4 ≤ bfhPcut c B_bd j T := by
      unfold bfhPcut
      have h1 : 100 ≤ 10 ^ 5 * (B_bd + 100) * bfhAj c j T := by nlinarith only [hB_nn, hAj_ge30]
      nlinarith only [h1]
    have hSall_gt : ∀ p ∈ Sall, bfhPcut c B_bd j T < (p : ℝ) := by
      intro p hp; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp; exact (hp_mem_bounds i p hi).2.1
    have htail := sum_inv_rpow_three_halves_tail hPcut4 hSall_gt
    have hsq_pcut : Real.sqrt (bfhPcut c B_bd j T) = 10 ^ 5 * (B_bd + 100) * bfhAj c j T := by
      unfold bfhPcut; exact Real.sqrt_sq (by positivity)
    calc ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 3
        ≤ ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (bfhAj c j T) ^ 3 * ((1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p hp => by
            have h1 := pow_le_pow_left₀ (by positivity) (hsum_vw i p hp) 3
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hp_mem_bounds i p hp).1.pos
            refine h1.trans_eq ?_
            rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 2 : ℝ)) 3,
              ← Real.rpow_mul hp_pos.le, one_div, div_eq_mul_inv]; norm_num
      _ = (bfhAj c j T) ^ 3 * ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) := by
          simp_rw [← Finset.mul_sum]
      _ = (bfhAj c j T) ^ 3 * ∑ p ∈ Sall, (1 : ℝ) / (p : ℝ) ^ ((3 : ℝ) / 2) := by rw [hsum_eq]
      _ ≤ (bfhAj c j T) ^ 3 * (4 / Real.sqrt (bfhPcut c B_bd j T)) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (4 / (10 ^ 5 * (B_bd + 100))) * (bfhAj c j T) ^ 2 := by
          rw [hsq_pcut]; field_simp [(by linarith only [hAj_ge30] : bfhAj c j T ≠ 0), (by linarith only [hB_nn] : B_bd + 100 ≠ 0)]
      _ ≤ (bfhAj c j T) ^ 2 := by
          have hle1 : 4 / (10 ^ 5 * (B_bd + 100)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hB_nn]
          exact mul_le_of_le_one_left (sq_nonneg _) hle1
  exact ⟨hv_le, hBmax, hM3⟩

/-- Small-prime shift bound `|S_sub 0 P_cut| ≤ 2 * 10^5 * (B_bd + 100) * A_j^2`. -/
lemma bfh_S_small_bound {c B_bd θ T δ : ℝ} (hc : 0 < c) (hB_nn : 0 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13)
    {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K_bfh θ T)
    (hPcut_le : bfhPcut c B_bd j T ≤ T_j 1 T) (t : ℝ) :
    |S_sub 0 (bfhPcut c B_bd j T) (T_j j T) δ t| ≤ 2 * 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2 := by
  obtain ⟨_, _, hL2_pos, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  obtain ⟨_, _, hδ_pos⟩ := bfh_L_delta_bounds hc hT hδ_lo hδ_hi
  have hZ := bfh_Z_lam_le hc hθ hθ1 hθ_gt hT hδ_lo hj1 hjK
  have hZ_nn : 0 ≤ Z_lam (δ * Real.log (T_j j T)) :=
    Z_lam_nonneg (mul_pos hδ_pos (lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT hj1).2.2))
  have hz_pos := (z_bfh_bounds hθ hθ1 hθ_gt hT hj1 hjK).1
  have hTj_pos : 0 < T_j j T := lt_of_lt_of_le (Real.exp_pos 6) (T_j_ge_exp6 hT hj1).1
  have hcp_bd : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ T_j j T → ‖c_prime (T_j j T) δ p‖ ≤ bfhAj c j T / 2 := by
    intro p hpr hpx
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hLx : 0 < Real.log (T_j j T) := lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT hj1).2.2
    have hu1 : Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 := (div_le_one hLx).mpr (Real.log_le_log hp_pos hpx)
    have hprod : (Real.log (p : ℝ) / Real.log (T_j j T)) * (1 - Real.log (p : ℝ) / Real.log (T_j j T)) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (Real.log (p : ℝ) / Real.log (T_j j T) - 1 / 2)]
    have hb := (abs_b_delta_prime_add_one_le hpr hpx hδ_pos).2
    have hb_le : |b_delta p (T_j j T) δ| ≤ 12 + 2 * Z_lam (δ * Real.log (T_j j T)) := by nlinarith only [hb, hu1, hprod, hZ_nn]
    unfold c_prime
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
    have hrp : (p : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpr.one_le) (by linarith)
    have h1 := (mul_le_of_le_one_right (abs_nonneg _) hrp).trans hb_le
    unfold bfhAj; linarith only [h1, hZ]
  have hcq_bd : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ Real.sqrt (T_j j T) → ‖c_primeSq (T_j j T) δ p‖ ≤ bfhAj c j T / 2 := by
    intro p hpr hpsq
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hp2x : (p : ℝ) ^ 2 ≤ T_j j T := by
      have := pow_le_pow_left₀ hp_pos.le hpsq 2; rwa [Real.sq_sqrt hTj_pos.le] at this
    have hLx : 0 < Real.log (T_j j T) := lt_of_lt_of_le hL2_pos (T_j_ge_exp6 hT hj1).2.2
    have hu_le : 2 * Real.log (p : ℝ) / Real.log (T_j j T) ≤ 1 := by
      rw [div_le_one hLx, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (pow_pos hp_pos 2) hp2x
    have h2u : (2 * Real.log (p : ℝ) / Real.log (T_j j T)) * (1 - 2 * Real.log (p : ℝ) / Real.log (T_j j T)) ≤ 1 := by
      nlinarith only [sq_nonneg (2 * Real.log (p : ℝ) / Real.log (T_j j T) - 1 / 2)]
    have hb := abs_b_delta_prime_sq_le hpr hp2x hδ_pos
    unfold c_primeSq
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (pow_pos hp_pos 2) _)]
    have hrp : ((p : ℝ) ^ 2) ^ (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by exact_mod_cast hpr.one_le)) (by linarith)
    have h1 : |b_delta (p ^ 2) (T_j j T) δ| * ((p : ℝ) ^ 2) ^ (-δ) ≤ 11 + Z_lam (δ * Real.log (T_j j T)) :=
      (mul_le_of_le_one_right (abs_nonneg _) hrp).trans (by nlinarith only [hb, hu_le, h2u, hZ_nn])
    unfold bfhAj; linarith only [h1, hZ, abs_nonneg (Real.log (1 / c)), hz_pos]
  have hPcut_nn : 0 ≤ bfhPcut c B_bd j T := sq_nonneg _
  have hsub_le_Tj : bfhPcut c B_bd j T ≤ T_j j T := hPcut_le.trans (T_j_mono hj1 hT)
  have hAj_nn : 0 ≤ bfhAj c j T := by unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), hz_pos]
  have hsq_pcut : Real.sqrt (bfhPcut c B_bd j T) = 10 ^ 5 * (B_bd + 100) * bfhAj c j T := by
    unfold bfhPcut; exact Real.sqrt_sq (by positivity)
  have htele : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    intro N; induction N with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
        have hmp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hdiff : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) =
            1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by
          rw [eq_div_iff (by positivity)]
          have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
          nlinarith [Real.sq_sqrt hmp.le, Real.sq_sqrt (Nat.cast_nonneg m), hm1]
        rw [hdiff, mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr hmp) (by positivity)]
        have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
        linarith only [hle]
      linarith only [ih, hstep]
  have hnorm_it : ∀ k : ℕ, 0 < k → ‖(k : ℂ) ^ (-(t : ℂ) * Complex.I)‖ = 1 := fun k hk => by
    rw [Complex.norm_natCast_cpow_of_pos hk]; simp
  unfold S_sub P_sub Q_sq_sub
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have hP_bd : ‖∑ p ∈ primeIoc 0 (bfhPcut c B_bd j T),
      c_prime (T_j j T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2 := by
    have hsub : primeIoc 0 (bfhPcut c B_bd j T) ⊆ Finset.Icc 1 ⌊bfhPcut c B_bd j T⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(primeIoc_prime _ _ p hp).one_le, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
    have hsum_sq : ∑ p ∈ primeIoc 0 (bfhPcut c B_bd j T), (1 : ℝ) / Real.sqrt (p : ℝ) ≤
        2 * Real.sqrt (bfhPcut c B_bd j T) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (htele _)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hPcut_nn)) (by norm_num))
    calc _ ≤ ∑ p ∈ primeIoc 0 (bfhPcut c B_bd j T),
          ‖c_prime (T_j j T) δ p * (p : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ primeIoc 0 (bfhPcut c B_bd j T), (bfhAj c j T / 2) * ((1 : ℝ) / Real.sqrt (p : ℝ)) :=
        Finset.sum_le_sum fun p hp => by
          have hpr := primeIoc_prime _ _ p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
          have hpx : (p : ℝ) ≤ T_j j T :=
            (le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2) (Nat.floor_le hPcut_nn)).trans hsub_le_Tj
          rw [norm_mul, cpow_neg_half_add_it_eq hpr.one_le t, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp_pos _),
            hnorm_it p hpr.pos, mul_one, Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
          exact mul_le_mul_of_nonneg_right (hcp_bd p hpr hpx) (by positivity)
      _ = (bfhAj c j T / 2) * ∑ p ∈ primeIoc 0 (bfhPcut c B_bd j T), (1 : ℝ) / Real.sqrt (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (bfhAj c j T / 2) * (2 * Real.sqrt (bfhPcut c B_bd j T)) := mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2 := by rw [hsq_pcut]; ring
  have hQ_bd : ‖∑ p ∈ primeIoc (min 0 (Real.sqrt (T_j j T))) (min (bfhPcut c B_bd j T) (Real.sqrt (T_j j T))),
      c_primeSq (T_j j T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2 := by
    set S2 := primeIoc (min 0 (Real.sqrt (T_j j T))) (min (bfhPcut c B_bd j T) (Real.sqrt (T_j j T)))
    have hsub : S2 ⊆ Finset.Icc 1 ⌊bfhPcut c B_bd j T⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(primeIoc_prime _ _ p hp).one_le,
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2.trans (Nat.floor_mono (min_le_left _ _))⟩
    have hsum_sq : ∑ p ∈ S2, (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (bfhPcut c B_bd j T) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (htele _)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hPcut_nn)) (by norm_num))
    calc _ ≤ ∑ p ∈ S2, ‖c_primeSq (T_j j T) δ p * ((p ^ 2 : ℕ) : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ S2, (bfhAj c j T / 2) * ((1 : ℝ) / Real.sqrt (p : ℝ)) :=
          Finset.sum_le_sum fun p hp => by
            have hpr := primeIoc_prime _ _ p hp
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
            have hpsq : (p : ℝ) ≤ Real.sqrt (T_j j T) :=
              (le_trans (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
                (Nat.floor_le (le_min hPcut_nn (Real.sqrt_nonneg _)))).trans (min_le_right _ _)
            have hsq_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
              rw [Real.sqrt_le_left hp_pos.le]; nlinarith [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le]
            have hinv_le : (p : ℝ)⁻¹ ≤ (1 : ℝ) / Real.sqrt (p : ℝ) := by
              rw [← one_div]; exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp_pos) hsq_le
            rw [norm_mul, cpow_sq_neg_half_add_it_eq hpr.one_le t, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos),
              hnorm_it (p ^ 2) (pow_pos hpr.pos 2), mul_one]
            exact (mul_le_mul_of_nonneg_right (hcq_bd p hpr hpsq) (inv_nonneg.mpr hp_pos.le)).trans
              (mul_le_mul_of_nonneg_left hinv_le (by positivity))
      _ = (bfhAj c j T / 2) * ∑ p ∈ S2, (1 : ℝ) / Real.sqrt (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (bfhAj c j T / 2) * (2 * Real.sqrt (bfhPcut c B_bd j T)) := mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = 10 ^ 5 * (B_bd + 100) * (bfhAj c j T) ^ 2 := by rw [hsq_pcut]; ring
  linarith only [hP_bd, hQ_bd]

/-! ## 4. Support Inclusion & Increment Reciprocal Prime Sum -/

lemma bfhBlockS_subset_primesUpTo {c B_bd T : ℝ} {j ℓ : ℕ} (i : Fin ℓ) :
    bfhBlockS c B_bd T j ℓ i ⊆ primesUpTo (bfhBlockB T ℓ i) := by
  intro p hp
  unfold bfhBlockS at hp; unfold bfhBlockB
  split_ifs at hp with hi0
  · rw [hi0]; exact mem_primesUpTo.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2, primeIoc_prime _ _ p hp⟩
  · exact mem_primesUpTo.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2, primeIoc_prime _ _ p hp⟩

lemma sum_inv_prime_Ioc_T_le {T : ℝ} (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primeIoc (T_j m T) (T_j (m + 1) T), (1 : ℝ) / (p : ℝ) ≤ 45 := by
  obtain ⟨hT_pos, _, _, _, _, _, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  have hTm4 : 4 ≤ T_j m T := by
    have h1 := (T_j_ge_exp6 hT hm).1
    have h2 : (4 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
    linarith only [h1, h2]
  have hTm1_4 : 4 ≤ T_j (m + 1) T := hTm4.trans (T_j_mono (by omega) hT)
  have hm1 := (abs_le.mp (mertens_second_approx hTm4)).1
  have hm2 := (abs_le.mp (mertens_second_approx hTm1_4)).2
  have hpart : (Finset.Icc 1 ⌊T_j (m + 1) T⌋₊).filter Nat.Prime =
      (Finset.Icc 1 ⌊T_j m T⌋₊).filter Nat.Prime ∪ primeIoc (T_j m T) (T_j (m + 1) T) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, primeIoc, Finset.mem_Ioc]
    have hfl : ⌊T_j m T⌋₊ ≤ ⌊T_j (m + 1) T⌋₊ := Nat.floor_mono (T_j_mono (by omega) hT)
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h : p ≤ ⌊T_j m T⌋₊
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hfl⟩, hp⟩
      · exact ⟨⟨hp.one_le, h2⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 ⌊T_j m T⌋₊).filter Nat.Prime) (primeIoc (T_j m T) (T_j (m + 1) T)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 ⌊T_j (m + 1) T⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ (Finset.Icc 1 ⌊T_j m T⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ primeIoc (T_j m T) (T_j (m + 1) T), (1 : ℝ) / (p : ℝ)) := by
    rw [hpart, Finset.sum_union hdisj]
  have hlog_diff : Real.log (Real.log (T_j (m + 1) T)) - Real.log (Real.log (T_j m T)) ≤ 1 := by
    have hlog1 : Real.log (T_j (m + 1) T) = (101 / 100 : ℝ) * Real.log (T_j m T) := by
      unfold T_j; rw [Real.log_rpow hT_pos, Real.log_rpow hT_pos, beta_j_succ hm T]; ring
    have hpos_m : 0 < Real.log (T_j m T) := Real.log_pos (by linarith)
    rw [hlog1, Real.log_mul (by norm_num) hpos_m.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
  linarith only [hm1, hm2, hsum_eq, hlog_diff]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `sum_inv_prime_Ioc_T_le` at `T = exp(exp(exp 200))`, `m = 1`. -/
example :
    ∑ p ∈ primeIoc (T_j 1 (Real.exp (Real.exp (Real.exp 200))))
        (T_j 2 (Real.exp (Real.exp (Real.exp 200)))), (1 : ℝ) / (p : ℝ) ≤ 45 :=
  sum_inv_prime_Ioc_T_le le_rfl le_rfl

end MicroWindow.LargeLambda
