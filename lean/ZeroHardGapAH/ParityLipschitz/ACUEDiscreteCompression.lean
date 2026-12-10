import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic
import ZeroHardGapAH.ACUE.CircularKernel
import ZeroHardGapAH.ACUE.AllLatticeMirsky
import ZeroHardGapAH.Core.PureAHAlgebra

/-!
# Genuine Discrete $\widetilde{\mathrm{ACUE}}(N)$ Residue Compression (`companion` Thm. 3(2))

Pure-Mathlib (`Bucket B = 0`, zero proxies) proof connecting the `2N`-th root-of-unity lattice
`Ω_{2N}` directly to the Vandermonde DPP partition function `dppPartition` and exact residue
expectation `allLatticeD`:
1. `dppPartition_omega2NSet_eq`: rectangular Fourier orthonormality `V_kᴴ * V_k = 1`, Cauchy–Binet
   (`Matrix.coeff_det_one_add_X_smul_eq_sum_minors` + `Matrix.det_one_add_mul_comm`), and
   `Matrix.det_vandermonde` prove `dppPartition (omega2NSet N) k = (2 N)^k` for all `N ≥ 1`,
   `k ≤ 2 N`.
2. `acue_discrete_J_minus1_compression`: combines `uniform_design_equality`,
   `dppPartition_omega2NSet_eq` (`k = N, N - 1`), `all_lattice_D_eq_det_ratio`, and
   `acue_vs_cue_closed_form_inequalities` to prove for every `N ≥ 2`:
   `allLatticeD (omega2NSet N) N = (N + 1) / (2 N)` and `1 / 2 < (N + 1) / (2 N) < 1`.
-/

set_option autoImplicit false

namespace ZeroHardGapAH.ParityLipschitz

open scoped BigOperators Matrix ComplexConjugate
open Finset Matrix Polynomial

/-- The `2N`-th root-of-unity lattice `Ω_{2N} ⊂ S¹`. -/
noncomputable def omega2NSet (N : ℕ) : Finset ℂ :=
  Finset.univ.image (fun a : Fin (2 * N) => omega2N N a.val)

/-- Rectangular Fourier basis `V_k(a, j) = (2N)^{-1/2} ω_a^j` (`Fin (2N) × Fin k`). -/
noncomputable def fourierBasisK (N k : ℕ) : Matrix (Fin (2 * N)) (Fin k) ℂ :=
  fun a j => (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * omega2N N a.val ^ j.val

/-- **Exact Cauchy–Binet Partition Function on `Ω_{2N}`:**
For EVERY `N ≥ 1` and `k ≤ 2 N`, `dppPartition (omega2NSet N) k = (2 N)^k`. -/
theorem dppPartition_omega2NSet_eq {N k : ℕ} (hN : 0 < N) (hk : k ≤ 2 * N) :
    dppPartition (omega2NSet N) k = ((2 * N : ℝ) ^ k) := by
  have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have h2Nne : ((2 * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv_sq : (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) =
      ((2 * N : ℕ) : ℂ)⁻¹ := by
    have hr : (Real.sqrt (2 * N))⁻¹ * (Real.sqrt (2 * N))⁻¹ = ((2 * N : ℕ) : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    have hC := congrArg (fun r : ℝ => (r : ℂ)) hr
    simpa [Complex.ofReal_mul, Complex.ofReal_inv] using hC
  -- Step 1: Orthonormality `V_kᴴ * V_k = 1`
  have hortho : (fourierBasisK N k)ᴴ * fourierBasisK N k = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ a : Fin (2 * N), (fourierBasisK N k)ᴴ i a * fourierBasisK N k a j =
        ((2 * N : ℕ) : ℂ)⁻¹ * (zeta2N N) ^ (((j.val : ℤ) - (i.val : ℤ)) * (a.val : ℤ)) := fun a => by
      simp only [Matrix.conjTranspose_apply, fourierBasisK, star_mul', Complex.star_def,
        map_inv₀, Complex.conj_ofReal, map_pow]
      calc (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹ * conj (omega2N N a.val) ^ i.val) *
            ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * omega2N N a.val ^ j.val)
          = ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹)) *
            (conj (omega2N N a.val) ^ i.val * omega2N N a.val ^ j.val) := by ring
        _ = _ := by rw [hinv_sq, zpow_conj_mul_pow]
    simp_rw [hterm, ← Finset.mul_sum, sum_omega2N_pow_int N hN]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left (by simp : ((2 * N : ℕ) : ℤ) ∣ (i.val : ℤ) - (i.val : ℤ)), ite_eq_left rfl,
          inv_mul_cancel₀ h2Nne]
    · have hne : (j.val : ℤ) - (i.val : ℤ) ≠ 0 := by intro h; exact hij (Fin.ext (by omega))
      have hndvd : ¬ (((2 * N : ℕ) : ℤ) ∣ (j.val : ℤ) - (i.val : ℤ)) := by
        intro ⟨q, hq⟩
        have hlt : |(j.val : ℤ) - (i.val : ℤ)| < ((2 * N : ℕ) : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have hq0 : q = 0 := by
          by_contra hqne
          have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
          rw [hq, abs_mul, abs_of_nonneg (by positivity)] at hlt; nlinarith
        rw [hq0, mul_zero] at hq; exact hne hq
      rw [ite_eq_right hndvd, ite_eq_right hij, mul_zero]
  -- Step 2: Cauchy–Binet `∑_{|S|=k} det(K_k|_{S×S}) = det(V_kᴴ * V_k) = 1`
  set K : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ := fourierBasisK N k * (fourierBasisK N k)ᴴ
  have hcb : (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard k,
      (K.submatrix (Subtype.val : S → Fin (2 * N)) (Subtype.val : S → Fin (2 * N))).det) = 1 := by
    have hLHS : (Matrix.det (1 + (Polynomial.X : ℂ[X]) • K.map Polynomial.C)).coeff k =
        ∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard k,
          (K.submatrix (Subtype.val : S → Fin (2 * N)) (Subtype.val : S → Fin (2 * N))).det :=
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors K k
    have hWA : Matrix.det (1 + (Polynomial.X : ℂ[X]) • K.map Polynomial.C) =
        Matrix.det (1 + (Polynomial.X : ℂ[X]) • (((fourierBasisK N k)ᴴ * fourierBasisK N k).map Polynomial.C)) := by
      have hAB : (Polynomial.X : ℂ[X]) • K.map Polynomial.C =
          ((fourierBasisK N k).map Polynomial.C) *
            ((Polynomial.X : ℂ[X]) • ((fourierBasisK N k)ᴴ).map Polynomial.C) := by
        rw [Matrix.map_mul, Matrix.mul_smul]
      rw [hAB, Matrix.det_one_add_mul_comm, Matrix.smul_mul, ← Matrix.map_mul]
    have hRHS : (Matrix.det (1 + (Polynomial.X : ℂ[X]) •
        (((fourierBasisK N k)ᴴ * fourierBasisK N k).map Polynomial.C))).coeff k = 1 := by
      rw [hortho, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
      have hpc : (Finset.univ : Finset (Fin k)).powersetCard k = {Finset.univ} := by
        ext s; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
        have h := Finset.card_eq_iff_eq_univ s; rwa [Fintype.card_fin] at h
      rw [hpc, Finset.sum_singleton]
      let e : (Finset.univ : Finset (Fin k)) ≃ Fin k :=
        { toFun := Subtype.val, invFun := fun x => ⟨x, Finset.mem_univ x⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact (Matrix.det_submatrix_equiv_self e _).trans Matrix.det_one
    rw [← hLHS, hWA, hRHS]
  -- Step 3: Identify each minor as `(2N)^{-k} * vandermondeSq (S.image ω)`
  have hminor : ∀ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard k,
      (K.submatrix (Subtype.val : S → Fin (2 * N)) (Subtype.val : S → Fin (2 * N))).det =
        ((((2 * N : ℝ) ^ k)⁻¹ * vandermondeSq (S.image (fun a : Fin (2 * N) => omega2N N a.val)) : ℝ) : ℂ) := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let e : Fin k ≃ S := (S.orderIsoOfFin hScard).toEquiv
    rw [(Matrix.det_submatrix_equiv_self e
      (K.submatrix (Subtype.val : S → Fin (2 * N)) (Subtype.val : S → Fin (2 * N)))).symm]
    set Vs : Matrix (Fin k) (Fin k) ℂ := (fourierBasisK N k).submatrix (fun i : Fin k => (e i).val) id
    have hKsub : (K.submatrix (Subtype.val : S → Fin (2 * N)) (Subtype.val : S → Fin (2 * N))).submatrix e e =
        Vs * Vsᴴ := by
      ext i j; simp [K, Vs, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hKsub, Matrix.det_mul, Matrix.det_conjTranspose]
    have hVs : Vs = (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) •
        Matrix.vandermonde (fun i : Fin k => omega2N N (e i).val.val) := by
      ext i j; simp [Vs, fourierBasisK, Matrix.vandermonde, Matrix.smul_apply]
    rw [hVs, Matrix.det_smul, Fintype.card_fin, Matrix.det_vandermonde, star_mul]
    have hscale : ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ k) *
        star ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ k) = (((2 * N : ℝ) ^ k)⁻¹ : ℝ) := by
      have hr : star ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ k) =
          (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ k := by simp
      rw [hr, ← mul_pow, hinv_sq, inv_pow]; push_cast; rfl
    have hprod_norm :
        (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val)) *
          star (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val)) =
        (vandermondeSq (S.image (fun a : Fin (2 * N) => omega2N N a.val)) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast; rw [norm_prod, ← Finset.prod_pow]
      have hstep1 : (∏ i : Fin k, (‖∏ j ∈ Finset.Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val)‖) ^ 2) =
          ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ‖omega2N N (e j).val.val - omega2N N (e i).val.val‖ ^ 2 :=
        Finset.prod_congr rfl fun i _ => by rw [norm_prod, ← Finset.prod_pow]
      rw [hstep1]
      have hreidx : vandermondeSq (S.image (fun a : Fin (2 * N) => omega2N N a.val)) =
          ∏ i : Fin k, ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i,
            ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖ := by
        unfold vandermondeSq
        rw [Finset.prod_image (fun a _ b _ h => omega2N_injective_fin N hN h)]
        symm
        refine Finset.prod_bij (fun (i : Fin k) _ => (e i).val) (fun i _ => (e i).property)
          (fun i₁ _ i₂ _ h => e.injective (Subtype.ext h))
          (fun a ha => ⟨e.symm ⟨a, ha⟩, Finset.mem_univ _, by simp⟩) (fun i _ => ?_)
        have herase : (S.image (fun a : Fin (2 * N) => omega2N N a.val)).erase (omega2N N (e i).val.val) =
            (S.erase (e i).val).image (fun a : Fin (2 * N) => omega2N N a.val) := by
          ext z; simp only [Finset.mem_erase, Finset.mem_image]
          constructor
          · rintro ⟨hne, ⟨b, hb, rfl⟩⟩
            exact ⟨b, ⟨fun heq => hne (by rw [heq]), hb⟩, rfl⟩
          · rintro ⟨b, ⟨hne, hb⟩, rfl⟩
            exact ⟨fun heq => hne (omega2N_injective_fin N hN heq), ⟨b, hb, rfl⟩⟩
        rw [herase, Finset.prod_image (fun a _ b _ h => omega2N_injective_fin N hN h)]
        refine Finset.prod_bij (fun (j : Fin k) _ => (e j).val) ?_
          (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)
        · intro j hj; rw [Finset.mem_erase] at hj ⊢
          exact ⟨fun h => hj.1 (e.injective (Subtype.ext h)), (e j).property⟩
        · intro b hb; rw [Finset.mem_erase] at hb
          refine ⟨e.symm ⟨b, hb.2⟩, Finset.mem_erase.mpr ⟨fun heq => hb.1 ?_, Finset.mem_univ _⟩, by simp⟩
          simpa using congrArg (fun x => (e x).val) heq
      rw [hreidx]
      have hsplit : (∏ i : Fin k, ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i,
            ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖) =
          (∏ i : Fin k, ∏ j ∈ Finset.Iio i, ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖) *
          (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hd : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
          Finset.disjoint_left.mpr fun x h1 h2 => lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
        have hu : Finset.Iio i ∪ Finset.Ioi i = (Finset.univ : Finset (Fin k)).erase i := by
          ext x; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
            Finset.mem_univ, and_true]; exact ne_iff_lt_or_gt.symm
        rw [← Finset.prod_union hd, hu]
      rw [hsplit]
      have hswap : (∏ i : Fin k, ∏ j ∈ Finset.Iio i, ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖) =
          ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ‖omega2N N (e j).val.val - omega2N N (e i).val.val‖ := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩)
          (fun p hp => by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢; exact hp)
          (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rw [h.1, h.2])
          (fun q hq => by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq; exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩)
          (fun _ _ => rfl)
      have hrev : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖) =
          ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ‖omega2N N (e j).val.val - omega2N N (e i).val.val‖ :=
        Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => norm_sub_rev _ _
      rw [hswap, hrev, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => by ring
    calc ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ k * _) * (star _ * star ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ k))
        = (((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ k) * star ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ k)) *
          ((∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val)) *
            star (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val))) := by ring
      _ = ((((2 * N : ℝ) ^ k)⁻¹ * vandermondeSq (S.image (fun a : Fin (2 * N) => omega2N N a.val)) : ℝ) : ℂ) := by
          rw [hscale, hprod_norm]; push_cast; rfl
  -- Step 4: Reindex `S ↦ S.image ω` to `dppPartition (omega2NSet N) k`
  rw [Finset.sum_congr rfl hminor] at hcb
  have hreal : (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard k,
      ((2 * N : ℝ) ^ k)⁻¹ * vandermondeSq (S.image (fun a : Fin (2 * N) => omega2N N a.val))) = 1 := by
    exact_mod_cast hcb
  rw [← Finset.mul_sum] at hreal
  have hbij : (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard k,
        vandermondeSq (S.image (fun a : Fin (2 * N) => omega2N N a.val))) =
      dppPartition (omega2NSet N) k := by
    unfold dppPartition omega2NSet
    refine Finset.sum_bij (fun S _ => S.image (fun a : Fin (2 * N) => omega2N N a.val)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S hS; rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.image_subset_image (Finset.subset_univ _),
        by rw [Finset.card_image_of_injective _ (omega2N_injective_fin N hN), hS.2]⟩
    · intro S₁ _ S₂ _ h
      ext a
      have ha : omega2N N a.val ∈ S₁.image (fun b : Fin (2 * N) => omega2N N b.val) ↔
          omega2N N a.val ∈ S₂.image (fun b : Fin (2 * N) => omega2N N b.val) := by rw [h]
      simp only [Finset.mem_image] at ha
      constructor
      · intro h1; rcases ha.mp ⟨a, h1, rfl⟩ with ⟨b, hb, hba⟩
        rwa [← omega2N_injective_fin N hN hba]
      · intro h2; rcases ha.mpr ⟨a, h2, rfl⟩ with ⟨b, hb, hba⟩
        rwa [← omega2N_injective_fin N hN hba]
    · intro T hT; rw [Finset.mem_powersetCard] at hT
      let S : Finset (Fin (2 * N)) := Finset.univ.filter fun a => omega2N N a.val ∈ T
      have hST : S.image (fun a : Fin (2 * N) => omega2N N a.val) = T := by
        ext z; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hz; rcases Finset.mem_image.mp (hT.1 hz) with ⟨a, _, rfl⟩; exact ⟨a, hz, rfl⟩
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hST⟩
      have hcard := congrArg Finset.card hST
      rwa [Finset.card_image_of_injective _ (omega2N_injective_fin N hN), hT.2] at hcard
  rw [hbij] at hreal
  have hpow_ne : ((2 * N : ℝ) ^ k) ≠ 0 := pow_ne_zero k h2Npos.ne'
  calc dppPartition (omega2NSet N) k
      = ((2 * N : ℝ) ^ k) * (((2 * N : ℝ) ^ k)⁻¹ * dppPartition (omega2NSet N) k) := by
          field_simp [hpow_ne]
    _ = (2 * N : ℝ) ^ k := by rw [hreal, mul_one]

/-- **Theorem (Exact Discrete $\widetilde{\mathrm{ACUE}}(N)$ Residue Compression — `companion` Thm. 3(2)):**
For every `N ≥ 2`:
1. `Ω_{2N}` is a `2N`-point unit-circle `(N - 1)`-design with `det G_N(Ω_{2N}) = (2N)^N`,
   `det G_{N-1}(Ω_{2N}) = (2N)^{N-1}`, and Cauchy–Binet partition functions
   `dppPartition (omega2NSet N) N = (2N)^N`, `dppPartition (omega2NSet N) (N - 1) = (2N)^{N-1}`;
2. The genuine discrete residue expectation equals
   `allLatticeD (omega2NSet N) N = (N + 1) / (2 N)` and satisfies
   `1 / 2 < (N + 1) / (2 N) < 1 = J_{-1}^{CUE}(N)`. -/
theorem acue_discrete_J_minus1_compression {N : ℕ} (hN : 2 ≤ N) :
    (omega2NSet N).card = 2 * N
    ∧ (latticeGram (omega2NSet N) N).det = ((2 * N : ℕ) : ℂ) ^ N
    ∧ (latticeGram (omega2NSet N) (N - 1)).det = ((2 * N : ℕ) : ℂ) ^ (N - 1)
    ∧ allLatticeD (omega2NSet N) N = ((N : ℝ) + 1) / (2 * (N : ℝ))
    ∧ (1 / 2 : ℝ) < ((N : ℝ) + 1) / (2 * (N : ℝ))
    ∧ ((N : ℝ) + 1) / (2 * (N : ℝ)) < 1 := by
  have hNpos : 0 < N := by omega
  have hcard : (omega2NSet N).card = 2 * N := by
    unfold omega2NSet
    rw [Finset.card_image_of_injective _ (omega2N_injective_fin N hNpos), Finset.card_fin]
  have hunit : ∀ x ∈ omega2NSet N, ‖x‖ = 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact omega2N_norm N a.val
  have hdesign : ∀ r : ℕ, 1 ≤ r → r < N → ∑ x ∈ omega2NSet N, x ^ r = 0 := by
    intro r hr1 hrN
    unfold omega2NSet
    rw [Finset.sum_image (fun a _ b _ h => omega2N_injective_fin N hNpos h)]
    have hpow : ∀ a : Fin (2 * N), omega2N N a.val ^ r = (zeta2N N) ^ ((r : ℤ) * (a.val : ℤ)) := by
      intro a
      rw [omega2N_eq_zeta2N_pow, ← pow_mul, mul_comm a.val r, ← zpow_natCast]
      push_cast; rfl
    simp_rw [hpow]
    rw [sum_omega2N_pow_int N hNpos (r : ℤ)]
    have hndvd : ¬ (((2 * N : ℕ) : ℤ) ∣ (r : ℤ)) := by
      intro ⟨q, hq⟩
      have hr_pos : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
      have hr_lt : (r : ℤ) < (N : ℤ) := by exact_mod_cast hrN
      have h2N : ((2 * N : ℕ) : ℤ) = 2 * (N : ℤ) := by push_cast; ring
      rw [h2N] at hq
      have hq_pos : 1 ≤ q := by nlinarith
      nlinarith
    rw [ite_eq_right hndvd]
  have hud := uniform_design_equality (by omega : 1 ≤ N) (by omega : N ≤ (omega2NSet N).card) hunit hdesign
  have hcbN := (dppPartition_omega2NSet_eq hNpos (by omega : N ≤ 2 * N)).symm
  have hcbNm1 := (dppPartition_omega2NSet_eq hNpos (by omega : N - 1 ≤ 2 * N)).symm
  have hallD := all_lattice_D_eq_det_ratio (by omega : 1 ≤ N) (by omega : N ≤ (omega2NSet N).card)
    hunit hcbN hcbNm1
  have hineq := ZeroHardGapAH.Core.PureAHAlgebra.acue_vs_cue_closed_form_inequalities hN
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  refine ⟨hcard, ?_, ?_, ?_, hineq.1, hineq.2.1⟩
  · rw [hud.1, hcard]
  · rw [hud.2.1, hcard]
  · rw [hallD, hcard, show 2 * N - N + 1 = N + 1 by omega]
    have hpow : (2 * (N : ℝ)) ^ N = (2 * (N : ℝ)) ^ (N - 1) * (2 * (N : ℝ)) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    have h2N0 : 2 * (N : ℝ) ≠ 0 := by positivity
    have hpow0 : (2 * (N : ℝ)) ^ (N - 1) ≠ 0 := pow_ne_zero (N - 1) h2N0
    rw [hpow]; push_cast; field_simp [h2N0, hpow0]

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness at `N = 2`: `dppPartition (omega2NSet 2) 2 = 16` and genuine discrete residue
expectation `allLatticeD (omega2NSet 2) 2 = 3/4 < 1`. -/
example :
    dppPartition (omega2NSet 2) 2 = (2 * (2 : ℝ)) ^ 2
    ∧ allLatticeD (omega2NSet 2) 2 = ((2 : ℝ) + 1) / (2 * (2 : ℝ))
    ∧ ((2 : ℝ) + 1) / (2 * (2 : ℝ)) < 1 :=
  ⟨dppPartition_omega2NSet_eq (N := 2) (k := 2) (by decide) (by decide),
   (acue_discrete_J_minus1_compression (N := 2) (by decide)).2.2.2.1,
   (acue_discrete_J_minus1_compression (N := 2) (by decide)).2.2.2.2.2⟩

end ZeroHardGapAH.ParityLipschitz
