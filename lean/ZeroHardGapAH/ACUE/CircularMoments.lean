import ZeroHardGapAH.ACUE.CircularKernel

/-!
# Exact Finite-$N$ $\mathrm{ACUE}(N)$ Correlations, $C_2^{(N)}(k)$, & Toeplitz Second Moment (`companion`, `prior-note`)

Builds directly on `ZeroHardGapAH.ACUE.CircularKernel` to prove end-to-end from Mathlib:
1. `acue_one_and_two_point_correlations`: $\mathbb{E}[n_a] = \frac{1}{2}$ and
   $\mathbb{E}[n_a n_b] = \frac{1}{4} - \lvert K_N(a, b)\rvert^2$ ($a \ne b$).
2. `acue_C2_exact`: $C_2^{(N)}(k) = \mathbb{E}_{\mathrm{ACUE}(N)}[\lvert p_k\rvert^2] = N^2$ if
   $2N \mid k$, else $\min(k \bmod 2N,\, 2N - k \bmod 2N)$ for all $N \ge 1, k \ge 1$.
3. `acue_charpoly_second_moment_exact`: $\mathbb{E}_{\mathrm{ACUE}(N)}[\lvert Z_S(z)\rvert^2] = \sum_{j=0}^N \lvert z\rvert^{2j}$
   via the exact tridiagonal Toeplitz determinant `det_tridiagToeplitz`.
-/

namespace ZeroHardGapAH

open scoped BigOperators Matrix ComplexConjugate
open Finset Matrix

/-! ## Section 1: Exact 1-Point, 2-Point Correlations & Exact $C_2^{(N)}(k)$ -/

/-- Exact 1-point and 2-point correlations of $\mathrm{ACUE}(N)$. -/
theorem acue_one_and_two_point_correlations {N : ℕ} (hN : 0 < N) :
    (∀ a : Fin (2 * N),
      (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
        (acueProb N S : ℂ) * (if a ∈ S then 1 else 0)) = (1 / 2 : ℂ)) ∧
    (∀ a b : Fin (2 * N), a ≠ b →
      (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
        (acueProb N S : ℂ) * (if a ∈ S ∧ b ∈ S then 1 else 0)) =
        (1 / 4 : ℂ) - projKernel N a b * projKernel N b a) := by
  have hsum1 : (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N, (acueProb N S : ℂ)) = 1 := by
    exact_mod_cast acueProb_sum_eq_one hN
  have h1pt : ∀ a : Fin (2 * N),
      (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
        (acueProb N S : ℂ) * (if a ∈ S then 1 else 0)) = (1 / 2 : ℂ) := by
    intro a
    let d : Fin (2 * N) → ℂ := fun x => if x = a then 2 else 1
    have hprod : ∀ S : Finset (Fin (2 * N)), (∏ x ∈ S, d x) = 1 + (if a ∈ S then 1 else 0) := fun S => by
      by_cases ha : a ∈ S
      · rw [ite_eq_left ha, ← Finset.mul_prod_erase S d ha]
        have hrest : (∏ x ∈ S.erase a, d x) = 1 :=
          Finset.prod_eq_one fun x hx => ite_eq_right (mem_erase.mp hx).1
        simp [d, hrest]; norm_num
      · rw [ite_eq_right ha, add_zero]
        exact Finset.prod_eq_one fun x hx => ite_eq_right (by rintro rfl; exact ha hx)
    have hM : (fourierBasis N)ᴴ * Matrix.diagonal d * fourierBasis N =
        1 + Matrix.replicateCol (Fin 1) (fun i => (fourierBasis N)ᴴ i a) *
            Matrix.replicateRow (Fin 1) (fun j => fourierBasis N a j) := by
      ext i j; rw [vhdv_entry]
      have hterm : ∀ x : Fin (2 * N), (fourierBasis N)ᴴ i x * d x * fourierBasis N x j =
          (fourierBasis N)ᴴ i x * fourierBasis N x j +
            (if x = a then (fourierBasis N)ᴴ i a * fourierBasis N a j else 0) := fun x => by
        by_cases hxa : x = a
        · subst hxa; simp [d]; ring
        · simp [d, hxa]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
      have hid := congrFun (congrFun (fourierBasis_conjTranspose_mul N hN) i) j
      simp only [Matrix.mul_apply] at hid
      rw [hid]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
        Matrix.replicateRow_apply, Fin.sum_univ_one]
    have hdet : ((fourierBasis N)ᴴ * Matrix.diagonal d * fourierBasis N).det =
        1 + projKernel N a a := by
      rw [hM, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, projKernel]
    have htot := acue_binet_prob hN d
    simp_rw [hprod, mul_add, mul_one, Finset.sum_add_distrib] at htot
    rw [hsum1, hdet, projKernel_diag N hN a] at htot
    linear_combination htot
  refine ⟨h1pt, fun a b hab => ?_⟩
  let d : Fin (2 * N) → ℂ := fun x => 1 + (if x = a then 1 else 0) + (if x = b then 1 else 0)
  have hprod : ∀ S : Finset (Fin (2 * N)),
      (∏ x ∈ S, d x) = 1 + (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) +
        (if a ∈ S ∧ b ∈ S then 1 else 0) := fun S => by
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
      rw [← Finset.mul_prod_erase S d ha, ← Finset.mul_prod_erase (S.erase a) d hb']
      have hrest : (∏ x ∈ (S.erase a).erase b, d x) = 1 := Finset.prod_eq_one fun x hx => by
        simp [d, (mem_erase.mp hx).1, (mem_erase.mp (mem_erase.mp hx).2).1]
      simp [d, ha, hb, hab, hab.symm, hrest]; norm_num
    · rw [← Finset.mul_prod_erase S d ha]
      have hrest : (∏ x ∈ S.erase a, d x) = 1 := Finset.prod_eq_one fun x hx => by
        have hxb : x ≠ b := by rintro rfl; exact hb (mem_of_mem_erase hx)
        simp [d, (mem_erase.mp hx).1, hxb]
      simp [d, ha, hb, hab, hrest]
    · rw [← Finset.mul_prod_erase S d hb]
      have hrest : (∏ x ∈ S.erase b, d x) = 1 := Finset.prod_eq_one fun x hx => by
        have hxa : x ≠ a := by rintro rfl; exact ha (mem_of_mem_erase hx)
        simp [d, hxa, (mem_erase.mp hx).1]
      simp [d, ha, hb, hab.symm, hrest]
    · have hrest : (∏ x ∈ S, d x) = 1 := Finset.prod_eq_one fun x hx => by
        have hxa : x ≠ a := by rintro rfl; exact ha hx
        have hxb : x ≠ b := by rintro rfl; exact hb hx
        simp [d, hxa, hxb]
      simp [ha, hb, hrest]
  let U : Matrix (Fin N) (Fin 2) ℂ := fun i k =>
    if k = 0 then (fourierBasis N)ᴴ i a else (fourierBasis N)ᴴ i b
  let W : Matrix (Fin 2) (Fin N) ℂ := fun k j =>
    if k = 0 then fourierBasis N a j else fourierBasis N b j
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  have hM : (fourierBasis N)ᴴ * Matrix.diagonal d * fourierBasis N = 1 + U * W := by
    ext i j; rw [vhdv_entry]
    have hterm : ∀ x : Fin (2 * N), (fourierBasis N)ᴴ i x * d x * fourierBasis N x j =
        (fourierBasis N)ᴴ i x * fourierBasis N x j +
          (if x = a then (fourierBasis N)ᴴ i a * fourierBasis N a j else 0) +
          (if x = b then (fourierBasis N)ᴴ i b * fourierBasis N b j else 0) := fun x => by
      by_cases hxa : x = a <;> by_cases hxb : x = b
      · exact absurd (hxa.symm.trans hxb) hab
      · subst hxa; simp [d, hxb]; ring
      · subst hxb; simp [d, hxa]; ring
      · simp [d, hxa, hxb]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
    have hid := congrFun (congrFun (fourierBasis_conjTranspose_mul N hN) i) j
    simp only [Matrix.mul_apply] at hid
    rw [hid]
    have hUW : (U * W) i j = (fourierBasis N)ᴴ i a * fourierBasis N a j +
        (fourierBasis N)ᴴ i b * fourierBasis N b j := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [U, W, ite_true, h10_ne, ite_false]
    rw [Matrix.add_apply, hUW]; ring
  have hdet : ((fourierBasis N)ᴴ * Matrix.diagonal d * fourierBasis N).det =
      1 + projKernel N a a + projKernel N b b +
        (projKernel N a a * projKernel N b b - projKernel N a b * projKernel N b a) := by
    rw [hM, Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
    have h00 : (W * U) 0 0 = projKernel N a a := by
      rw [Matrix.mul_apply]; simp only [W, U, ite_true]; rfl
    have h01 : (W * U) 0 1 = projKernel N a b := by
      rw [Matrix.mul_apply]; simp only [W, U, ite_true, h10_ne, ite_false]; rfl
    have h10 : (W * U) 1 0 = projKernel N b a := by
      rw [Matrix.mul_apply]; simp only [W, U, ite_true, h10_ne, ite_false]; rfl
    have h11 : (W * U) 1 1 = projKernel N b b := by
      rw [Matrix.mul_apply]; simp only [W, U, h10_ne, ite_false]; rfl
    simp only [Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne h10_ne, zero_add, h00, h01, h10, h11]
    ring
  have htot := acue_binet_prob hN d
  simp_rw [hprod, mul_add, mul_one, Finset.sum_add_distrib] at htot
  rw [hsum1, h1pt a, h1pt b, hdet, projKernel_diag N hN a, projKernel_diag N hN b] at htot
  linear_combination htot

/-- Exact second power-sum moment $C_2^{(N)}(k) = \mathbb{E}_{\mathrm{ACUE}(N)}[\lvert p_k\rvert^2]$. -/
noncomputable def acueC2 (N k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
    acueProb N S * ‖powerSum N k S‖ ^ 2

/-- Closed-form second power-sum formula on $\mathrm{ACUE}(N)$. -/
def acueC2Formula (N k : ℕ) : ℕ :=
  let r := k % (2 * N)
  if r = 0 then N ^ 2 else min r (2 * N - r)

/-- **Theorem (Exact $C_2^{(N)}(k)$ Closed Form for ALL $N \ge 1, k \ge 1$).** -/
theorem acue_C2_exact {N k : ℕ} (hN : 0 < N) :
    acueC2 N k = (acueC2Formula N k : ℝ) := by
  by_cases hdvd : 2 * N ∣ k
  · have hr0 : k % (2 * N) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    unfold acueC2 acueC2Formula; simp only [hr0, ite_true]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
        acueProb N S * ‖powerSum N k S‖ ^ 2 = acueProb N S * ((N ^ 2 : ℕ) : ℝ) := fun S hS => by
      rw [powerSum_dvd hN hdvd (mem_powersetCard.mp hS).2]; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, acueProb_sum_eq_one hN, one_mul]
  · set r : ℕ := k % (2 * N)
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
    have hr_lt : r < 2 * N := Nat.mod_lt k (by omega)
    have hform : acueC2Formula N k = min r (2 * N - r) := by
      unfold acueC2Formula; exact ite_eq_right (by omega)
    rw [hform]
    suffices hC : (acueC2 N k : ℂ) = (((min r (2 * N - r) : ℕ) : ℝ) : ℂ) by
      exact Complex.ofReal_injective hC
    have hLHS : (acueC2 N k : ℂ) =
        ∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
          (acueProb N S : ℂ) * (powerSum N k S * conj (powerSum N k S)) := by
      unfold acueC2; push_cast
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [hLHS]
    have hexpand : ∀ S : Finset (Fin (2 * N)),
        powerSum N k S * conj (powerSum N k S) =
          ∑ a : Fin (2 * N), ∑ b : Fin (2 * N),
            (if a ∈ S ∧ b ∈ S then 1 else 0) *
              (conj (omega2N N (a.val * k)) * omega2N N (b.val * k)) := fun S => by
      unfold powerSum; rw [map_sum, Finset.sum_mul_sum]; simp only [starRingEnd_self_apply]
      symm
      rw [← Finset.sum_subset (subset_univ S) (fun a _ ha => by simp [ha])]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [ha, true_and, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hexpand, Finset.mul_sum]; rw [Finset.sum_comm]
    have hswap2 :
        (∑ a : Fin (2 * N), ∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
          ∑ b : Fin (2 * N), (acueProb N S : ℂ) *
            ((if a ∈ S ∧ b ∈ S then 1 else 0) * (conj (omega2N N (a.val * k)) * omega2N N (b.val * k)))) =
        ∑ a : Fin (2 * N), ∑ b : Fin (2 * N),
          (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
            (acueProb N S : ℂ) * (if a ∈ S ∧ b ∈ S then 1 else 0)) *
            (conj (omega2N N (a.val * k)) * omega2N N (b.val * k)) :=
      Finset.sum_congr rfl fun a _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun S _ => by ring
    rw [hswap2]
    rcases acue_one_and_two_point_correlations hN with ⟨h1pt, h2pt⟩
    have hcorr : ∀ a b : Fin (2 * N),
        (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
          (acueProb N S : ℂ) * (if a ∈ S ∧ b ∈ S then 1 else 0)) =
        (1 / 4 : ℂ) + (if a = b then (1 / 2 : ℂ) else 0) - projKernel N a b * projKernel N b a := fun a b => by
      by_cases hab : a = b
      · subst hab; simp only [and_self, ite_true, projKernel_diag N hN a]; rw [h1pt a]; norm_num
      · simp only [ite_eq_right hab, add_zero]; exact h2pt a b hab
    simp_rw [hcorr, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hT1 : (∑ a : Fin (2 * N), ∑ b : Fin (2 * N),
        (1 / 4 : ℂ) * (conj (omega2N N (a.val * k)) * omega2N N (b.val * k))) = 0 := by
      have h0 : ∑ b : Fin (2 * N), omega2N N (b.val * k) = 0 := by
        rw [sum_omega2N_pow_nat N hN k, ite_eq_right hdvd]
      refine Finset.sum_eq_zero fun a _ => ?_
      calc ∑ b : Fin (2 * N), (1 / 4 : ℂ) * (conj (omega2N N (a.val * k)) * omega2N N (b.val * k))
          = ((1 / 4 : ℂ) * conj (omega2N N (a.val * k))) * ∑ b : Fin (2 * N), omega2N N (b.val * k) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by rw [h0, mul_zero]
    have hT2 : (∑ a : Fin (2 * N), ∑ b : Fin (2 * N),
        (if a = b then (1 / 2 : ℂ) else 0) * (conj (omega2N N (a.val * k)) * omega2N N (b.val * k))) =
        (N : ℂ) := by
      have hinner : ∀ a : Fin (2 * N),
          (∑ b : Fin (2 * N), (if a = b then (1 / 2 : ℂ) else 0) *
            (conj (omega2N N (a.val * k)) * omega2N N (b.val * k))) = (1 / 2 : ℂ) := fun a => by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
        rw [mul_comm (conj _), omega2N_mul_conj, mul_one]
      rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hT3 : (∑ a : Fin (2 * N), ∑ b : Fin (2 * N),
        (projKernel N a b * projKernel N b a) * (conj (omega2N N (a.val * k)) * omega2N N (b.val * k))) =
        ((N - min r (2 * N - r) : ℕ) : ℂ) := by
      have h2Nne : ((2 * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hz_ne := zeta2N_ne_zero N
      have hsub : ∀ a b : Fin (2 * N),
          (projKernel N a b * projKernel N b a) * (conj (omega2N N (a.val * k)) * omega2N N (b.val * k)) =
            ((2 * N : ℕ) : ℂ)⁻¹ * ((2 * N : ℕ) : ℂ)⁻¹ *
              ∑ l1 : Fin N, ∑ l2 : Fin N,
                (zeta2N N) ^ (((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ)) * (a.val : ℤ)) *
                (zeta2N N) ^ (((l2.val : ℤ) - (l1.val : ℤ) + (k : ℤ)) * (b.val : ℤ)) := fun a b => by
        rw [projKernel_apply, projKernel_apply]
        set S1 : ℂ := ∑ l1 : Fin N, omega2N N a.val ^ l1.val * conj (omega2N N b.val) ^ l1.val
        set S2 : ℂ := ∑ l2 : Fin N, omega2N N b.val ^ l2.val * conj (omega2N N a.val) ^ l2.val
        have hstep :
            (((2 * N : ℕ) : ℂ)⁻¹ * S1) * (((2 * N : ℕ) : ℂ)⁻¹ * S2) *
              (conj (omega2N N (a.val * k)) * omega2N N (b.val * k)) =
            ((2 * N : ℕ) : ℂ)⁻¹ * ((2 * N : ℕ) : ℂ)⁻¹ *
              (S1 * S2 * (conj (omega2N N (a.val * k)) * omega2N N (b.val * k))) := by ring
        rw [hstep]; congr 1; dsimp only [S1, S2]
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l1 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l2 _ => ?_
        have hgroup :
            omega2N N a.val ^ l1.val * conj (omega2N N b.val) ^ l1.val *
              (omega2N N b.val ^ l2.val * conj (omega2N N a.val) ^ l2.val) *
              (conj (omega2N N (a.val * k)) * omega2N N (b.val * k)) =
            (conj (omega2N N a.val) ^ l2.val * omega2N N a.val ^ l1.val * conj (omega2N N (a.val * k))) *
            (conj (omega2N N b.val) ^ l1.val * omega2N N b.val ^ l2.val * omega2N N (b.val * k)) := by ring
        rw [hgroup, zpow_conj_mul_pow, zpow_conj_mul_pow, conj_omega2N_eq_zpow, omega2N_eq_zpow,
          ← zpow_add₀ hz_ne, ← zpow_add₀ hz_ne]
        congr 1 <;> (congr 1; push_cast; ring)
      simp_rw [hsub, ← Finset.mul_sum]
      have hswap :
          (∑ a : Fin (2 * N), ∑ b : Fin (2 * N), ∑ l1 : Fin N, ∑ l2 : Fin N,
            (zeta2N N) ^ (((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ)) * (a.val : ℤ)) *
            (zeta2N N) ^ (((l2.val : ℤ) - (l1.val : ℤ) + (k : ℤ)) * (b.val : ℤ))) =
          ∑ l1 : Fin N, ∑ l2 : Fin N,
            (∑ a : Fin (2 * N), (zeta2N N) ^ (((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ)) * (a.val : ℤ))) *
            (∑ b : Fin (2 * N), (zeta2N N) ^ (((l2.val : ℤ) - (l1.val : ℤ) + (k : ℤ)) * (b.val : ℤ))) := by
        calc (∑ a : Fin (2 * N), ∑ b : Fin (2 * N), ∑ l1 : Fin N, ∑ l2 : Fin N, _)
            = ∑ a : Fin (2 * N), ∑ l1 : Fin N, ∑ b : Fin (2 * N), ∑ l2 : Fin N, _ :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ l1 : Fin N, ∑ a : Fin (2 * N), ∑ b : Fin (2 * N), ∑ l2 : Fin N, _ := Finset.sum_comm
          _ = ∑ l1 : Fin N, ∑ a : Fin (2 * N), ∑ l2 : Fin N, ∑ b : Fin (2 * N), _ :=
                Finset.sum_congr rfl fun l1 _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ l1 : Fin N, ∑ l2 : Fin N, ∑ a : Fin (2 * N), ∑ b : Fin (2 * N), _ :=
                Finset.sum_congr rfl fun l1 _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun l1 _ => Finset.sum_congr rfl fun l2 _ => by rw [Finset.sum_mul_sum]
      rw [hswap]; simp_rw [sum_omega2N_pow_int N hN]
      have hsimp :
          ((2 * N : ℕ) : ℂ)⁻¹ * ((2 * N : ℕ) : ℂ)⁻¹ *
            ∑ l1 : Fin N, ∑ l2 : Fin N,
              (if ((2 * N : ℕ) : ℤ) ∣ ((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ)) then ((2 * N : ℕ) : ℂ) else 0) *
              (if ((2 * N : ℕ) : ℤ) ∣ ((l2.val : ℤ) - (l1.val : ℤ) + (k : ℤ)) then ((2 * N : ℕ) : ℂ) else 0) =
          ∑ l1 : Fin N, ∑ l2 : Fin N,
            (if ((2 * N : ℕ) : ℤ) ∣ ((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ)) then (1 : ℂ) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l1 _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l2 _ => ?_
        have hiff : (((2 * N : ℕ) : ℤ) ∣ ((l2.val : ℤ) - (l1.val : ℤ) + (k : ℤ))) ↔
            (((2 * N : ℕ) : ℤ) ∣ ((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ))) := by
          rw [show (l2.val : ℤ) - (l1.val : ℤ) + (k : ℤ) = -((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ)) by ring, dvd_neg]
        by_cases h : ((2 * N : ℕ) : ℤ) ∣ ((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ))
        · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), ite_eq_left h]
          calc ((2 * N : ℕ) : ℂ)⁻¹ * ((2 * N : ℕ) : ℂ)⁻¹ * (((2 * N : ℕ) : ℂ) * ((2 * N : ℕ) : ℂ))
              = (((2 * N : ℕ) : ℂ)⁻¹ * ((2 * N : ℕ) : ℂ)) * (((2 * N : ℕ) : ℂ)⁻¹ * ((2 * N : ℕ) : ℂ)) := by ring
            _ = 1 := by rw [inv_mul_cancel₀ h2Nne, mul_one]
        · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h, mul_zero, mul_zero]
      rw [hsimp]
      have hdvd_iff : ∀ l1 l2 : Fin N,
          (((2 * N : ℕ) : ℤ) ∣ ((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ))) ↔
            (if r ≤ N then l1.val = l2.val + r else l2.val = l1.val + (2 * N - r)) := by
        intro l1 l2; have h1L := l1.isLt; have h2L := l2.isLt
        have hk : (k : ℤ) = ((2 * N : ℕ) : ℤ) * ((k / (2 * N) : ℕ) : ℤ) + (r : ℤ) := by
          exact_mod_cast (Nat.div_add_mod k (2 * N)).symm
        have hstep : (((2 * N : ℕ) : ℤ) ∣ ((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ))) ↔
            (((2 * N : ℕ) : ℤ) ∣ ((l1.val : ℤ) - (l2.val : ℤ) - (r : ℤ))) := by
          rw [show (l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ) =
            ((l1.val : ℤ) - (l2.val : ℤ) - (r : ℤ)) - ((2 * N : ℕ) : ℤ) * ((k / (2 * N) : ℕ) : ℤ) by rw [hk]; ring,
            dvd_sub_left (dvd_mul_right _ _)]
        rw [hstep]
        by_cases hrN : r ≤ N
        · rw [ite_eq_left hrN]; refine ⟨fun ⟨q, hq⟩ => ?_, fun hEq => ⟨0, by omega⟩⟩
          have hlo : -((2 * N : ℕ) : ℤ) < (l1.val : ℤ) - (l2.val : ℤ) - (r : ℤ) := by omega
          have hhi : (l1.val : ℤ) - (l2.val : ℤ) - (r : ℤ) < ((2 * N : ℕ) : ℤ) := by omega
          have hq0 : q = 0 := by nlinarith
          rw [hq0, mul_zero] at hq; omega
        · rw [ite_eq_right hrN]; refine ⟨fun ⟨q, hq⟩ => ?_, fun hEq => ⟨-1, by omega⟩⟩
          have hlo : -2 * ((2 * N : ℕ) : ℤ) < (l1.val : ℤ) - (l2.val : ℤ) - (r : ℤ) := by omega
          have hhi : (l1.val : ℤ) - (l2.val : ℤ) - (r : ℤ) < 0 := by omega
          have hqm1 : q = -1 := by nlinarith
          rw [hqm1] at hq; omega
      by_cases hrN : r ≤ N
      · rw [min_eq_left (by omega)]
        have hcount :
            (∑ l1 : Fin N, ∑ l2 : Fin N,
              (if ((2 * N : ℕ) : ℤ) ∣ ((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ)) then (1 : ℂ) else 0)) =
            ∑ l2 : Fin N, (if l2.val + r < N then (1 : ℂ) else 0) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l2 _ => ?_
          have h1 : ∀ l1 : Fin N,
              (if ((2 * N : ℕ) : ℤ) ∣ ((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ)) then (1 : ℂ) else 0) =
              (if l1.val = l2.val + r then (1 : ℂ) else 0) := fun l1 =>
            if_congr (by rw [hdvd_iff l1 l2, ite_eq_left hrN]) rfl rfl
          simp_rw [h1]
          by_cases hlt : l2.val + r < N
          · rw [ite_eq_left hlt]
            trans (∑ l1 : Fin N, if l1 = ⟨l2.val + r, hlt⟩ then (1 : ℂ) else 0)
            · exact Finset.sum_congr rfl fun l1 _ => if_congr (@Fin.ext_iff N l1 ⟨l2.val + r, hlt⟩).symm rfl rfl
            · simp
          · rw [ite_eq_right hlt]; exact Finset.sum_eq_zero fun l1 _ => ite_eq_right (by have := l1.isLt; omega)
        rw [hcount, Fin.sum_univ_eq_sum_range (fun j => if j + r < N then (1 : ℂ) else 0) N]
        have hfilt : (∑ j ∈ range N, if j + r < N then (1 : ℂ) else 0) = ∑ _j ∈ range (N - r), (1 : ℂ) := by
          rw [← Finset.sum_filter]; congr 1; ext j; simp only [mem_filter, mem_range]; omega
        rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      · rw [min_eq_right (by omega)]; set s : ℕ := 2 * N - r
        have hcount :
            (∑ l1 : Fin N, ∑ l2 : Fin N,
              (if ((2 * N : ℕ) : ℤ) ∣ ((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ)) then (1 : ℂ) else 0)) =
            ∑ l1 : Fin N, (if l1.val + s < N then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun l1 _ => ?_
          have h1 : ∀ l2 : Fin N,
              (if ((2 * N : ℕ) : ℤ) ∣ ((l1.val : ℤ) - (l2.val : ℤ) - (k : ℤ)) then (1 : ℂ) else 0) =
              (if l2.val = l1.val + s then (1 : ℂ) else 0) := fun l2 =>
            if_congr (by rw [hdvd_iff l1 l2, ite_eq_right hrN]) rfl rfl
          simp_rw [h1]
          by_cases hlt : l1.val + s < N
          · rw [ite_eq_left hlt]
            trans (∑ l2 : Fin N, if l2 = ⟨l1.val + s, hlt⟩ then (1 : ℂ) else 0)
            · exact Finset.sum_congr rfl fun l2 _ => if_congr (@Fin.ext_iff N l2 ⟨l1.val + s, hlt⟩).symm rfl rfl
            · simp
          · rw [ite_eq_right hlt]; exact Finset.sum_eq_zero fun l2 _ => ite_eq_right (by have := l2.isLt; omega)
        rw [hcount, Fin.sum_univ_eq_sum_range (fun j => if j + s < N then (1 : ℂ) else 0) N]
        have hfilt : (∑ j ∈ range N, if j + s < N then (1 : ℂ) else 0) = ∑ _j ∈ range (N - s), (1 : ℂ) := by
          rw [← Finset.sum_filter]; congr 1; ext j; simp only [mem_filter, mem_range]; omega
        rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hT1, hT2, hT3, zero_add, Nat.cast_sub (by omega : min r (2 * N - r) ≤ N),
      Complex.ofReal_natCast]
    ring

/-! ## Section 2: Exact Tridiagonal Toeplitz Second Moment $\mathbb{E}_{\mathrm{ACUE}(N)}[\lvert Z_S(z)\rvert^2]$ -/

/-- Characteristic polynomial $Z_S(z) = \prod_{a \in S} (1 - z\,\overline{\omega_a})$. -/
noncomputable def acueCharPoly (N : ℕ) (S : Finset (Fin (2 * N))) (z : ℂ) : ℂ :=
  ∏ a ∈ S, (1 - z * conj (omega2N N a.val))

/-- Tridiagonal Toeplitz matrix $T_n(z)$ with diagonal $1 + \lvert z\rvert^2$, superdiagonal $-z$, subdiagonal $-\bar{z}$. -/
def tridiagToeplitz (n : ℕ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    if i.val = j.val then 1 + z * conj z
    else if j.val = i.val + 1 then -z
    else if i.val = j.val + 1 then -(conj z)
    else 0

/-- Exact determinant of $T_n(z)$: $\det(T_n(z)) = \sum_{j=0}^n \lvert z\rvert^{2j}$. -/
lemma det_tridiagToeplitz (z : ℂ) :
    ∀ n : ℕ, (tridiagToeplitz n z).det = ∑ j ∈ range (n + 1), (z * conj z) ^ j := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => rw [Matrix.det_fin_one]; simp [tridiagToeplitz, Finset.sum_range_succ]
    | m + 2 =>
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hrest : ∑ j : Fin m,
          (-1 : ℂ) ^ ((j.succ.succ : Fin (m + 2)) : ℕ) *
            tridiagToeplitz (m + 2) z 0 j.succ.succ *
            ((tridiagToeplitz (m + 2) z).submatrix Fin.succ j.succ.succ.succAbove).det = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [tridiagToeplitz]
      rw [hrest, add_zero]
      have hsub0 : (tridiagToeplitz (m + 2) z).submatrix Fin.succ (0 : Fin (m + 2)).succAbove =
          tridiagToeplitz (m + 1) z := by ext i j; simp [tridiagToeplitz]
      have hsub1_det :
          ((tridiagToeplitz (m + 2) z).submatrix Fin.succ (Fin.succ 0).succAbove).det =
            -(conj z) * (tridiagToeplitz m z).det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have hcol0 : ∑ i : Fin m,
            (-1 : ℂ) ^ ((i.succ : Fin (m + 1)) : ℕ) *
              ((tridiagToeplitz (m + 2) z).submatrix Fin.succ (Fin.succ 0).succAbove) i.succ 0 *
              (((tridiagToeplitz (m + 2) z).submatrix Fin.succ (Fin.succ 0).succAbove).submatrix
                i.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [tridiagToeplitz, Fin.succAbove]
        rw [hcol0, add_zero]
        have hentry :
            ((tridiagToeplitz (m + 2) z).submatrix Fin.succ (Fin.succ 0).succAbove) 0 0 = -(conj z) := by
          simp [tridiagToeplitz, Fin.succAbove]
        have hsubsub :
            (((tridiagToeplitz (m + 2) z).submatrix Fin.succ (Fin.succ 0).succAbove).submatrix
              (0 : Fin (m + 1)).succAbove Fin.succ) = tridiagToeplitz m z := by
          ext i j
          have h1 : (Fin.succ (0 : Fin (m + 1))).succAbove j.succ = j.succ.succ := by
            apply Fin.ext; simp [Fin.succAbove]
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, h1, tridiagToeplitz, Fin.val_succ]
          simp
        rw [hentry, hsubsub]; simp
      have h00 : tridiagToeplitz (m + 2) z 0 0 = 1 + z * conj z := by simp [tridiagToeplitz]
      have h01 : tridiagToeplitz (m + 2) z 0 (Fin.succ 0) = -z := by simp [tridiagToeplitz]
      rw [h00, h01, hsub0, hsub1_det, ih (m + 1) (by omega), ih m (by omega)]
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul]
      set t : ℂ := z * conj z
      have hS1 : ∑ j ∈ range (m + 2), t ^ j = (∑ j ∈ range (m + 1), t ^ j) + t ^ (m + 1) :=
        Finset.sum_range_succ _ (m + 1)
      have hS2 : ∑ j ∈ range (m + 3), t ^ j = (∑ j ∈ range (m + 2), t ^ j) + t ^ (m + 2) :=
        Finset.sum_range_succ _ (m + 2)
      rw [hS2, hS1, pow_succ]
      ring

/-- **Theorem (Exact Characteristic Polynomial Second Moment on $\mathrm{ACUE}(N)$):**
$\mathbb{E}_{\mathrm{ACUE}(N)}[\lvert Z_S(z)\rvert^2] = \sum_{j=0}^N \lvert z\rvert^{2j}$ for all $N \ge 1, z \in \mathbb{C}$. -/
theorem acue_charpoly_second_moment_exact {N : ℕ} (hN : 0 < N) (z : ℂ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
        acueProb N S * ‖acueCharPoly N S z‖ ^ 2) =
      ∑ j ∈ range (N + 1), (‖z‖ ^ 2) ^ j := by
  suffices hC :
      (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
        (acueProb N S : ℂ) * (acueCharPoly N S z * conj (acueCharPoly N S z))) =
      ∑ j ∈ range (N + 1), (z * conj z) ^ j by
    have h1 : ∀ S, acueCharPoly N S z * conj (acueCharPoly N S z) = ((‖acueCharPoly N S z‖ ^ 2 : ℝ) : ℂ) :=
      fun S => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, h2] at hC; exact_mod_cast hC
  let d : Fin (2 * N) → ℂ := fun a =>
    (1 - z * conj (omega2N N a.val)) * (1 - conj z * omega2N N a.val)
  have hprod : ∀ S, acueCharPoly N S z * conj (acueCharPoly N S z) = ∏ a ∈ S, d a := fun S => by
    unfold acueCharPoly; rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by simp [d, map_sub, map_mul]
  simp_rw [hprod]; rw [acue_binet_prob hN d]
  have hmat : (fourierBasis N)ᴴ * Matrix.diagonal d * fourierBasis N = tridiagToeplitz N z := by
    ext i j; rw [vhdv_entry]
    have h2Nne : ((2 * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz_ne := zeta2N_ne_zero N
    have hexp : ∀ a : Fin (2 * N),
        (fourierBasis N)ᴴ i a * d a * fourierBasis N a j =
        ((2 * N : ℕ) : ℂ)⁻¹ *
          ((1 + z * conj z) * (zeta2N N) ^ (((j.val : ℤ) - (i.val : ℤ)) * (a.val : ℤ)) -
            z * (zeta2N N) ^ (((j.val : ℤ) - (i.val : ℤ) - 1) * (a.val : ℤ)) -
            conj z * (zeta2N N) ^ (((j.val : ℤ) - (i.val : ℤ) + 1) * (a.val : ℤ))) := fun a => by
      rw [fourierBasis_conj_apply, fourierBasis]
      have hd : d a = (1 + z * conj z) - z * conj (omega2N N a.val) - conj z * omega2N N a.val := by
        unfold d
        have h1 : (z * conj (omega2N N a.val)) * (conj z * omega2N N a.val) = z * conj z := by
          calc (z * conj (omega2N N a.val)) * (conj z * omega2N N a.val)
              = (z * conj z) * (omega2N N a.val * conj (omega2N N a.val)) := by ring
            _ = z * conj z := by rw [omega2N_mul_conj, mul_one]
        linear_combination h1
      rw [hd]
      have hp0 := zpow_conj_mul_pow N a.val i.val j.val
      have hpm : (zeta2N N) ^ (((j.val : ℤ) - (i.val : ℤ)) * (a.val : ℤ)) * conj (omega2N N a.val) =
          (zeta2N N) ^ (((j.val : ℤ) - (i.val : ℤ) - 1) * (a.val : ℤ)) := by
        rw [conj_omega2N_eq_zpow, ← zpow_add₀ hz_ne]; congr 1; ring
      have hpp : (zeta2N N) ^ (((j.val : ℤ) - (i.val : ℤ)) * (a.val : ℤ)) * omega2N N a.val =
          (zeta2N N) ^ (((j.val : ℤ) - (i.val : ℤ) + 1) * (a.val : ℤ)) := by
        rw [omega2N_eq_zpow, ← zpow_add₀ hz_ne]; congr 1; ring
      calc (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹ * conj (omega2N N a.val) ^ i.val) *
            ((1 + z * conj z) - z * conj (omega2N N a.val) - conj z * omega2N N a.val) *
            (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹ * omega2N N a.val ^ j.val)
          = ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹)) *
            ((1 + z * conj z) * (conj (omega2N N a.val) ^ i.val * omega2N N a.val ^ j.val) -
              z * ((conj (omega2N N a.val) ^ i.val * omega2N N a.val ^ j.val) * conj (omega2N N a.val)) -
              conj z * ((conj (omega2N N a.val) ^ i.val * omega2N N a.val ^ j.val) * omega2N N a.val)) := by ring
        _ = _ := by rw [inv_sqrt_2N_sq, hp0, hpm, hpp]
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_omega2N_pow_int N hN]
    have hi := i.isLt; have hj := j.isLt
    have hdvd_zero : ∀ m : ℤ, |m| < ((2 * N : ℕ) : ℤ) → (((2 * N : ℕ) : ℤ) ∣ m ↔ m = 0) := fun m hm => by
      refine ⟨fun ⟨q, hq⟩ => ?_, fun h => h ▸ dvd_zero _⟩
      have hq0 : q = 0 := by
        by_contra hqne
        have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
        rw [hq, abs_mul, abs_of_nonneg (by positivity)] at hm; nlinarith
      rw [hq, hq0, mul_zero]
    have hd0 := hdvd_zero ((j.val : ℤ) - (i.val : ℤ)) (by rw [abs_lt]; constructor <;> omega)
    have hdm := hdvd_zero ((j.val : ℤ) - (i.val : ℤ) - 1) (by rw [abs_lt]; constructor <;> omega)
    have hdp := hdvd_zero ((j.val : ℤ) - (i.val : ℤ) + 1) (by rw [abs_lt]; constructor <;> omega)
    simp only [hd0, hdm, hdp, tridiagToeplitz]
    by_cases h1 : i.val = j.val
    · rw [ite_eq_left h1, ite_eq_left (by omega : (j.val : ℤ) - (i.val : ℤ) = 0),
        ite_eq_right (by omega : (j.val : ℤ) - (i.val : ℤ) - 1 ≠ 0),
        ite_eq_right (by omega : (j.val : ℤ) - (i.val : ℤ) + 1 ≠ 0)]
      field_simp [h2Nne]; ring
    · rw [ite_eq_right h1]
      by_cases h2 : j.val = i.val + 1
      · rw [ite_eq_left h2, ite_eq_right (by omega : (j.val : ℤ) - (i.val : ℤ) ≠ 0),
          ite_eq_left (by omega : (j.val : ℤ) - (i.val : ℤ) - 1 = 0),
          ite_eq_right (by omega : (j.val : ℤ) - (i.val : ℤ) + 1 ≠ 0)]
        field_simp [h2Nne]; ring
      · rw [ite_eq_right h2]
        by_cases h3 : i.val = j.val + 1
        · rw [ite_eq_left h3, ite_eq_right (by omega : (j.val : ℤ) - (i.val : ℤ) ≠ 0),
            ite_eq_right (by omega : (j.val : ℤ) - (i.val : ℤ) - 1 ≠ 0),
            ite_eq_left (by omega : (j.val : ℤ) - (i.val : ℤ) + 1 = 0)]
          field_simp [h2Nne]; ring
        · rw [ite_eq_right h3, ite_eq_right (by omega : (j.val : ℤ) - (i.val : ℤ) ≠ 0),
            ite_eq_right (by omega : (j.val : ℤ) - (i.val : ℤ) - 1 ≠ 0),
            ite_eq_right (by omega : (j.val : ℤ) - (i.val : ℤ) + 1 ≠ 0)]
          ring
  rw [hmat, det_tridiagToeplitz]

/-- Single-period triangle sum: $\sum_{r'=1}^{2N-1} \min(r', 2N - r') = N^2$. -/
lemma sum_triangle_period (N : ℕ) :
    (∑ r' ∈ Ico 1 (2 * N), min r' (2 * N - r')) = N ^ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    have hsplit : Ico 1 (2 * (n + 1)) = (Ico 1 (n + 1)) ∪ (Ico (n + 1) (2 * (n + 1))) := by
      ext x; simp only [mem_union, mem_Ico]; omega
    have hdisj : Disjoint (Ico 1 (n + 1)) (Ico (n + 1) (2 * (n + 1))) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by simp only [mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hL : ∑ r' ∈ Ico 1 (n + 1), min r' (2 * (n + 1) - r') = ∑ r' ∈ range (n + 1), r' := by
      have h1 : ∑ r' ∈ Ico 1 (n + 1), min r' (2 * (n + 1) - r') = ∑ r' ∈ Ico 1 (n + 1), r' :=
        Finset.sum_congr rfl fun r' hr => by simp only [mem_Ico] at hr; exact min_eq_left (by omega)
      rw [h1, Finset.sum_range_succ' (fun r' => r') n, add_zero]
      refine Finset.sum_bij (fun r' _ => r' - 1) ?_ ?_ ?_ ?_
      · intro r' hr; simp only [mem_Ico, mem_range] at hr ⊢; omega
      · intro a ha b hb h; simp only [mem_Ico] at ha hb; omega
      · intro b hb; simp only [mem_range] at hb; exact ⟨b + 1, by simp only [mem_Ico]; omega, by omega⟩
      · intro r' hr; simp only [mem_Ico] at hr; omega
    have hR : ∑ r' ∈ Ico (n + 1) (2 * (n + 1)), min r' (2 * (n + 1) - r') =
        ∑ r' ∈ range (n + 2), r' := by
      have h1 : ∑ r' ∈ Ico (n + 1) (2 * (n + 1)), min r' (2 * (n + 1) - r') =
          ∑ r' ∈ Ico (n + 1) (2 * (n + 1)), (2 * (n + 1) - r') :=
        Finset.sum_congr rfl fun r' hr => by simp only [mem_Ico] at hr; exact min_eq_right (by omega)
      rw [h1, Finset.sum_range_succ' (fun r' => r') (n + 1), add_zero]
      refine Finset.sum_bij (fun r' _ => 2 * (n + 1) - r' - 1) ?_ ?_ ?_ ?_
      · intro r' hr; simp only [mem_Ico, mem_range] at hr ⊢; omega
      · intro a ha b hb h; simp only [mem_Ico] at ha hb; omega
      · intro b hb; simp only [mem_range] at hb
        exact ⟨2 * (n + 1) - (b + 1), by simp only [mem_Ico]; omega, by omega⟩
      · intro r' hr; simp only [mem_Ico] at hr; omega
    rw [hL, hR]
    have s1 := Finset.sum_range_id_mul_two (n + 1)
    have s2 := Finset.sum_range_id_mul_two (n + 2)
    rw [show n + 1 - 1 = n by omega] at s1
    rw [show n + 2 - 1 = n + 1 by omega] at s2
    have h2 : (∑ r' ∈ range (n + 1), r' + ∑ r' ∈ range (n + 2), r') * 2 = (n + 1) ^ 2 * 2 := by
      zify at s1 s2 ⊢; nlinarith
    exact Nat.mul_right_cancel (by decide : 0 < 2) h2

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Witness 1: Exact post-$N$ sawtooth descent $C_2^{(3)}(4) = 2$. -/
example : acueC2 3 4 = (2 : ℝ) := by
  rw [acue_C2_exact (N := 3) (k := 4) (by decide)]
  norm_num [acueC2Formula]

/-- Witness 2: Exact characteristic polynomial second moment at $N = 2$, $z = 1/2$. -/
example :
    (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      acueProb 2 S * ‖acueCharPoly 2 S (1 / 2 : ℂ)‖ ^ 2) =
    ∑ j ∈ range 3, (‖(1 / 2 : ℂ)‖ ^ 2) ^ j :=
  acue_charpoly_second_moment_exact (N := 2) (by decide) (1 / 2 : ℂ)

end ZeroHardGapAH
