import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import ZeroHardGapAH.ACUE.DeadBand

/-!
# All-Lattice OPUC Deletion Identity, Mirsky Mod-2 $\mathbb{F}_q[t]$ Anti-$\mathrm{ACUE}$ & Hard-Core Bandpass Separation (`companion`)

Certifies the Layer A algebraic, combinatorial, matrix-determinant, polynomial-residue,
number-theoretic parity, and asymptotic-exponent cores of Finding `companion` (`prior-note`,
`Goal B2.0` / `Goal E1.1`, `this-series` Stage `0E` Track 2):

1. **Theorem 1 (All-Lattice Vandermonde Deletion & Szegő OPUC Identity):**
   - `vandermonde_deletion_residue_identity`: For every finite set `S ⊂ S¹` and `a ∈ S`,
     `‖pfResidue S a‖² * vandermondeSq S = vandermondeSq (S.erase a)`.
   - `all_lattice_numerator_eq_incidence` & `all_lattice_D_eq_det_ratio`: Exact combinatorial
     `(M - N + 1)`-to-1 subset incidence proving
     `D_Λ(N) = (M - N + 1) * det G_{N-1}(Λ) / det G_N(Λ)` for every `M`-point lattice `Λ ⊂ S¹`.
   - `all_lattice_D_ge_design_floor`: From the Szegő–Verblunsky product
     `D_Λ(N) = (M - N + 1) / (M * ∏_{k=0}^{N-2} (1 - ‖α_k‖²))`, proves `D_Λ(N) ≥ (M - N + 1) / M`
     with equality **if and only if** `α_k = 0` for all `k < N - 1`.
   - `uniform_design_gram_eq_scalar` and `uniform_design_equality`:
     Directly computes `det G_k(Λ) = M^k` for every discrete `(N - 1)`-design `Λ ⊂ S¹`,
     yielding `D_Λ(N) = (M - N + 1) / M` (recovering `(N + 1) / (2N)` at `M = 2N` and
     `(N + 2) / (2N + 1)` at `M = 2N + 1`).

2. **Theorem 3 / Cycle-1 Leakage Gate (1st-Order Jitter Residue Identity & Mirsky Mod-2 Identities):**
   - `acue_first_order_jitter_residue_identity` & `acue_jitter_deadband_variance_coeff`:
     Differentiating `∏_{ω ∈ Ω} (1 - ω X) = 1 - X^{2N}` at `X = ω₀⁻¹` proves
     `Q₀(ω₀⁻¹) = 2N * A_{ω₀}(S)` identically, together with the exact variance coefficient
     `(2N)² * ((N + 1)/(2N)) * (2π η / N)² = 8π² (1 + 1/N) η²` and exact `π²`-cancellation
     `(8 / π²) H * (8 π² η²) = 64 η² H`.
   - `mirsky_tent_piecewise_linear_interpolation`: Proves exact integer coincidence `J₂(m) = I₂(m)`
     (zero discrete aliasing) and exact piecewise-linear interpolation
     `J₂(m + α) = (1 - α) I₂(m) + α I₂(m + 1)` for all `α ∈ ℝ`.
   - `mirsky_mod2_telescope`: Exact Mod-2 telescoping
     `I₂(m + 2) - I₂(m) ≡ f(m + 2L + 1)² - f(m + 1)² (mod 2)` for every `f : ℤ → ℤ` and `L ≥ 1`.

3. **Theorem 3 (`F_q[t]` Anti-ACUE) & Theorem 4 (Hard-Core `(m - 1)²` Bandpass Separation):**
   - `mobius_sum_mod2_eq_sqf_count` & `fq_mobius_mod2_variance_lb`: Unconditional Mod-2 variance
     lower bound `V_μ(n, h) ≥ P(S(A; h) ≡ 1 (mod 2))` valid across all prime powers `q` (both
     characteristic `2` and odd characteristic).
   - `fq_acue_exponential_collapse_ub` & `fq_acue_collapse_exponent_neg`: Exact `ACUẼ` upper bound
     `q^{2h + 3 - ⌈n/2⌉}` collapsing exponentially to `0` on `0 ≤ h < n/4 - 3/2`.
   - `hardcore_bandpass_exponent_gap`: Exact universal exponent separation
     `m² - (2m - 1) = (m - 1)² > 0` (`m ≥ 2`) and bandpass ratio bound `O(α₂^{(m-1)²})`.
-/

namespace ZeroHardGapAH

open scoped BigOperators Matrix ComplexConjugate
open Finset

/-! ## Part 1: Theorem 1 — All-Lattice Vandermonde Deletion & Szegő OPUC Identity -/

section AllLatticeOPUC

/-- Squared Vandermonde product `|Δ(S)|² = ∏_{a ∈ S} ∏_{b ∈ S \ {a}} ‖a - b‖` of a finite
set `S ⊂ ℂ`. Each unordered pair `{a, b}` appears twice (`‖a - b‖ * ‖b - a‖ = ‖a - b‖²`). -/
noncomputable def vandermondeSq (S : Finset ℂ) : ℝ :=
  ∏ a ∈ S, ∏ b ∈ S.erase a, ‖a - b‖

/-- Partial-fraction residue `A_a(S) = 1 / ∏_{b ∈ S \ {a}} (1 - b / a)` of `1 / ∏_{b ∈ S} (1 - b z)`
at `z = a⁻¹`. -/
noncomputable def pfResidue (S : Finset ℂ) (a : ℂ) : ℂ :=
  (∏ b ∈ S.erase a, (1 - b / a))⁻¹

/-- Vandermonde DPP partition function `Z_N(Λ) = ∑_{S ∈ \binom{Λ}{N}} |Δ(S)|²`. -/
noncomputable def dppPartition (Λ : Finset ℂ) (N : ℕ) : ℝ :=
  ∑ S ∈ Λ.powersetCard N, vandermondeSq S

/-- All-lattice residue-square expectation
`D_Λ(N) = E_{Λ, N}[∑_{a ∈ S} |A_a(S)|²]`. -/
noncomputable def allLatticeD (Λ : Finset ℂ) (N : ℕ) : ℝ :=
  (∑ S ∈ Λ.powersetCard N, vandermondeSq S * ∑ a ∈ S, ‖pfResidue S a‖ ^ 2) / dppPartition Λ N

/-- Exact deletion factorization of `vandermondeSq S` upon removing any element `a ∈ S`:
`|Δ(S)|² = (∏_{b ∈ S \ {a}} ‖a - b‖²) * |Δ(S \ {a})|²`. -/
lemma vandermondeSq_eq_mul_erase {S : Finset ℂ} {a : ℂ} (ha : a ∈ S) :
    vandermondeSq S = (∏ b ∈ S.erase a, ‖a - b‖ ^ 2) * vandermondeSq (S.erase a) := by
  unfold vandermondeSq
  rw [← Finset.mul_prod_erase S _ ha]
  have hinner :
      ∏ x ∈ S.erase a, ∏ y ∈ S.erase x, ‖x - y‖ =
        (∏ x ∈ S.erase a, ‖x - a‖) *
          ∏ x ∈ S.erase a, ∏ y ∈ (S.erase a).erase x, ‖x - y‖ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have hax : a ∈ S.erase x := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1.symm, ha⟩
    rw [← Finset.mul_prod_erase (S.erase x) _ hax]
    congr 1
    rw [Finset.erase_right_comm]
  rw [hinner]
  have hsymm : ∏ x ∈ S.erase a, ‖x - a‖ = ∏ b ∈ S.erase a, ‖a - b‖ :=
    Finset.prod_congr rfl (fun b _ => norm_sub_rev b a)
  rw [← mul_assoc, hsymm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun b _ => (sq ‖a - b‖).symm)

/-- **Theorem 1a (Vandermonde Deletion Residue Identity):**
For every finite set `S ⊂ S¹` (`∀ z ∈ S, ‖z‖ = 1`) and every `a ∈ S`,
`‖A_a(S)‖² * |Δ(S)|² = |Δ(S \ {a})|²`. -/
theorem vandermonde_deletion_residue_identity {S : Finset ℂ} {a : ℂ}
    (ha : a ∈ S) (hunit : ∀ z ∈ S, ‖z‖ = 1) :
    ‖pfResidue S a‖ ^ 2 * vandermondeSq S = vandermondeSq (S.erase a) := by
  have ha1 : ‖a‖ = 1 := hunit a ha
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha1
    norm_num at ha1
  have hprod_norm :
      ‖∏ b ∈ S.erase a, (1 - b / a)‖ ^ 2 = ∏ b ∈ S.erase a, ‖a - b‖ ^ 2 := by
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun b _ => ?_)
    have hsub : 1 - b / a = (a - b) / a := by
      field_simp [ha0]
    rw [hsub, norm_div, ha1, div_one]
  have hne : ∏ b ∈ S.erase a, ‖a - b‖ ^ 2 ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hba.symm))
  unfold pfResidue
  rw [norm_inv, inv_pow, hprod_norm, vandermondeSq_eq_mul_erase ha]
  field_simp [hne]

/-- Exact combinatorial `(M - N + 1)`-to-1 double-counting identity on `Λ ⊂ S¹`:
`∑_{S ∈ \binom{Λ}{N}} |Δ(S)|² ∑_{a ∈ S} |A_a(S)|² = (M - N + 1) ∑_{T ∈ \binom{Λ}{N-1}} |Δ(T)|²`. -/
lemma all_lattice_numerator_eq_incidence {Λ : Finset ℂ} {N : ℕ}
    (hN : 1 ≤ N) (hNM : N ≤ Λ.card) (hunit : ∀ z ∈ Λ, ‖z‖ = 1) :
    (∑ S ∈ Λ.powersetCard N, vandermondeSq S * ∑ a ∈ S, ‖pfResidue S a‖ ^ 2) =
      ((Λ.card - N + 1 : ℕ) : ℝ) * dppPartition Λ (N - 1) := by
  have hstep1 :
      ∑ S ∈ Λ.powersetCard N, vandermondeSq S * ∑ a ∈ S, ‖pfResidue S a‖ ^ 2 =
        ∑ S ∈ Λ.powersetCard N, ∑ a ∈ S, vandermondeSq (S.erase a) := by
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have hSsub : S ⊆ Λ := (Finset.mem_powersetCard.mp hS).1
    rw [mul_comm]
    exact vandermonde_deletion_residue_identity ha (fun z hz => hunit z (hSsub hz))
  rw [hstep1]
  -- Reindex `{(S, a) | S ∈ \binom{Λ}{N}, a ∈ S}` bijectively to `{(T, a) | T ∈ \binom{Λ}{N-1}, a ∈ Λ \ T}`
  have hbij :
      (∑ S ∈ Λ.powersetCard N, ∑ a ∈ S, vandermondeSq (S.erase a)) =
        ∑ T ∈ Λ.powersetCard (N - 1), ∑ _a ∈ Λ \ T, vandermondeSq T := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p => ⟨p.1.erase p.2, p.2⟩)
      (fun q => ⟨insert q.2 q.1, q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hS, haS⟩
      rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (Finset.erase_subset p.2 p.1).trans hSsub
      · rw [Finset.card_erase_of_mem haS, hScard]
      · exact Finset.mem_sdiff.mpr ⟨hSsub haS, Finset.notMem_erase p.2 p.1⟩
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hT, haT⟩
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      rcases Finset.mem_sdiff.mp haT with ⟨haΛ, haNotT⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · exact Finset.insert_subset haΛ hTsub
      · rw [Finset.card_insert_of_notMem haNotT, hTcard]
        omega
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨_, haS⟩
      ext <;> simp [Finset.insert_erase haS]
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨_, haT⟩
      have haNotT : q.2 ∉ q.1 := (Finset.mem_sdiff.mp haT).2
      ext <;> simp [Finset.erase_insert haNotT]
    · intro p _
      rfl
  rw [hbij]
  have hconst :
      ∑ T ∈ Λ.powersetCard (N - 1), ∑ _a ∈ Λ \ T, vandermondeSq T =
        ∑ T ∈ Λ.powersetCard (N - 1), ((Λ.card - N + 1 : ℕ) : ℝ) * vandermondeSq T := by
    refine Finset.sum_congr rfl (fun T hT => ?_)
    rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hTsub, hTcard]
    congr 2
    omega
  rw [hconst, ← Finset.mul_sum]
  rfl

/-- **Theorem 1b (All-Lattice Vandermonde Deletion Determinant-Ratio Identity):**
For any `M`-point lattice `Λ ⊂ S¹` (`1 ≤ N ≤ M`) with Cauchy–Binet Gram determinants
`detG_N = Z_N(Λ)` and `detG_Nm1 = Z_{N-1}(Λ)`,
`D_Λ(N) = (M - N + 1) * (detG_Nm1 / detG_N)`. -/
theorem all_lattice_D_eq_det_ratio {Λ : Finset ℂ} {N : ℕ} {detG_N detG_Nm1 : ℝ}
    (hN : 1 ≤ N) (hNM : N ≤ Λ.card) (hunit : ∀ z ∈ Λ, ‖z‖ = 1)
    (hCB_N : detG_N = dppPartition Λ N) (hCB_Nm1 : detG_Nm1 = dppPartition Λ (N - 1)) :
    allLatticeD Λ N = ((Λ.card - N + 1 : ℕ) : ℝ) * (detG_Nm1 / detG_N) := by
  unfold allLatticeD
  rw [all_lattice_numerator_eq_incidence hN hNM hunit, hCB_N, hCB_Nm1, mul_div_assoc]

/-- **Theorem 1c (Universal Szegő–Verblunsky Design Floor & Equality Characterization):**
For every `1 ≤ N ≤ M` and Verblunsky coefficients `α : ℕ → ℂ` with `‖α k‖ < 1` (`k < N - 1`),
setting `D = (M - N + 1) / (M * ∏_{k=0}^{N-2} (1 - ‖α k‖²))` satisfies
1. `D ≥ (M - N + 1) / M`, and
2. `D = (M - N + 1) / M ↔ ∀ k < N - 1, α k = 0` (the discrete `(N - 1)`-design condition). -/
theorem all_lattice_D_ge_design_floor {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (α : ℕ → ℂ) (hα : ∀ k < N - 1, ‖α k‖ < 1) :
    let P : ℝ := ∏ k ∈ Finset.range (N - 1), (1 - ‖α k‖ ^ 2)
    let D : ℝ := ((M - N + 1 : ℕ) : ℝ) / ((M : ℝ) * P)
    (((M - N + 1 : ℕ) : ℝ) / (M : ℝ) ≤ D) ∧
      (D = ((M - N + 1 : ℕ) : ℝ) / (M : ℝ) ↔ ∀ k < N - 1, α k = 0) := by
  intro P D
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_pos : (0 : ℝ) < ((M - N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_pos : ∀ k ∈ Finset.range (N - 1), (0 : ℝ) < 1 - ‖α k‖ ^ 2 := by
    intro k hk
    have hlt : ‖α k‖ < 1 := hα k (Finset.mem_range.mp hk)
    nlinarith [norm_nonneg (α k)]
  have hterm_le : ∀ k ∈ Finset.range (N - 1), 1 - ‖α k‖ ^ 2 ≤ (1 : ℝ) := by
    intro k _
    nlinarith [sq_nonneg ‖α k‖]
  have hP_pos : 0 < P := Finset.prod_pos hterm_pos
  have hP_le : P ≤ 1 := by
    calc P = ∏ k ∈ Finset.range (N - 1), (1 - ‖α k‖ ^ 2) := rfl
      _ ≤ ∏ _k ∈ Finset.range (N - 1), (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun k hk => (hterm_pos k hk).le) hterm_le
      _ = 1 := by simp
  have hMP_pos : 0 < (M : ℝ) * P := mul_pos hM_pos hP_pos
  have hle : ((M - N + 1 : ℕ) : ℝ) / (M : ℝ) ≤ D := by
    dsimp [D]
    rw [div_le_div_iff₀ hM_pos hMP_pos]
    have hnumM : 0 < ((M - N + 1 : ℕ) : ℝ) * (M : ℝ) := mul_pos hnum_pos hM_pos
    nlinarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    dsimp [D] at heq
    have hP_eq : P = 1 := by
      have hcross : ((M - N + 1 : ℕ) : ℝ) * (M : ℝ) = ((M - N + 1 : ℕ) : ℝ) * ((M : ℝ) * P) := by
        have := (div_eq_div_iff hMP_pos.ne' hM_pos.ne').mp heq
        linarith
      have hnumM : 0 < ((M - N + 1 : ℕ) : ℝ) * (M : ℝ) := mul_pos hnum_pos hM_pos
      nlinarith
    intro k hk
    have hk_mem : k ∈ Finset.range (N - 1) := Finset.mem_range.mpr hk
    have hrest_le : ∏ j ∈ (Finset.range (N - 1)).erase k, (1 - ‖α j‖ ^ 2) ≤ 1 := by
      calc ∏ j ∈ (Finset.range (N - 1)).erase k, (1 - ‖α j‖ ^ 2)
          ≤ ∏ _j ∈ (Finset.range (N - 1)).erase k, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun j hj => (hterm_pos j (Finset.mem_of_mem_erase hj)).le)
              (fun j hj => hterm_le j (Finset.mem_of_mem_erase hj))
        _ = 1 := by simp
    have hrest_pos : 0 < ∏ j ∈ (Finset.range (N - 1)).erase k, (1 - ‖α j‖ ^ 2) :=
      Finset.prod_pos (fun j hj => hterm_pos j (Finset.mem_of_mem_erase hj))
    have hsplit : (1 - ‖α k‖ ^ 2) * ∏ j ∈ (Finset.range (N - 1)).erase k, (1 - ‖α j‖ ^ 2) = 1 := by
      rw [Finset.mul_prod_erase (Finset.range (N - 1)) (fun j => 1 - ‖α j‖ ^ 2) hk_mem]
      exact hP_eq
    have h1mk : 1 - ‖α k‖ ^ 2 = 1 := by
      have hle1 := hterm_le k hk_mem
      nlinarith
    have hnorm0 : ‖α k‖ = 0 := by nlinarith [norm_nonneg (α k)]
    exact norm_eq_zero.mp hnorm0
  · intro hzero
    have hP_eq : P = 1 := by
      dsimp [P]
      refine Finset.prod_eq_one (fun k hk => ?_)
      rw [hzero k (Finset.mem_range.mp hk), norm_zero]
      norm_num
    dsimp [D]
    rw [hP_eq, mul_one]

/-- Toeplitz/Gram matrix `G_k(Λ)_{a,b} = ∑_{x ∈ Λ} x^{(b : ℤ) - (a : ℤ)}` on `Fin k`. -/
noncomputable def latticeGram (Λ : Finset ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a b => ∑ x ∈ Λ, x ^ ((b : ℤ) - (a : ℤ))

/-- On any discrete `(k - 1)`-design `Λ ⊂ S¹` (`∑_{x ∈ Λ} x^r = 0` for `1 ≤ r ≤ k - 1`),
the Gram matrix `G_k(Λ)` is the scalar matrix `|Λ| • I_k`. -/
lemma uniform_design_gram_eq_scalar {Λ : Finset ℂ} {k : ℕ}
    (hunit : ∀ x ∈ Λ, ‖x‖ = 1)
    (hdesign : ∀ r : ℕ, 1 ≤ r → r < k → ∑ x ∈ Λ, x ^ r = 0) :
    latticeGram Λ k = (Λ.card : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext a b
  simp only [latticeGram, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ↓reduceIte, mul_zero]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · set r : ℕ := b.val - a.val with hr_def
      have hr1 : 1 ≤ r := by omega
      have hrk : r < k := by omega
      have hexp : ∀ x ∈ Λ, x ^ ((b : ℤ) - (a : ℤ)) = x ^ r := by
        intro x _
        have hsub : ((b : ℤ) - (a : ℤ)) = (r : ℤ) := by omega
        rw [hsub, zpow_natCast]
      rw [Finset.sum_congr rfl hexp]
      exact hdesign r hr1 hrk
    · set r : ℕ := a.val - b.val with hr_def
      have hr1 : 1 ≤ r := by omega
      have hrk : r < k := by omega
      have hexp : ∀ x ∈ Λ, x ^ ((b : ℤ) - (a : ℤ)) = conj (x ^ r) := by
        intro x hx
        have hx1 : ‖x‖ = 1 := hunit x hx
        have hx_inv : x⁻¹ = conj x := by
          have hmul : x * conj x = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx1]
            norm_num
          exact eq_inv_of_mul_eq_one_right hmul |>.symm
        have hsub : ((b : ℤ) - (a : ℤ)) = -(r : ℤ) := by omega
        rw [hsub, zpow_neg, zpow_natCast, ← inv_pow, hx_inv, map_pow]
      rw [Finset.sum_congr rfl hexp, ← map_sum, hdesign r hr1 hrk, map_zero]

/-- **Theorem 1d (Exact Design Determinant & Equality `D_Λ(N) = (M - N + 1) / M`):**
For any discrete `(N - 1)`-design `Λ ⊂ S¹` of size `M = |Λ| ≥ N ≥ 1`,
`det G_N(Λ) = M^N`, `det G_{N-1}(Λ) = M^{N-1}`, and
`(M - N + 1) * (det G_{N-1}(Λ) / det G_N(Λ)) = (M - N + 1) / M`. -/
theorem uniform_design_equality {Λ : Finset ℂ} {N : ℕ}
    (hN : 1 ≤ N) (hNM : N ≤ Λ.card) (hunit : ∀ x ∈ Λ, ‖x‖ = 1)
    (hdesign : ∀ r : ℕ, 1 ≤ r → r < N → ∑ x ∈ Λ, x ^ r = 0) :
    (latticeGram Λ N).det = (Λ.card : ℂ) ^ N ∧
      (latticeGram Λ (N - 1)).det = (Λ.card : ℂ) ^ (N - 1) ∧
      ((Λ.card - N + 1 : ℕ) : ℂ) * ((latticeGram Λ (N - 1)).det / (latticeGram Λ N).det) =
        ((Λ.card - N + 1 : ℕ) : ℂ) / (Λ.card : ℂ) := by
  have hGN : latticeGram Λ N = (Λ.card : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) :=
    uniform_design_gram_eq_scalar hunit hdesign
  have hGNm1 : latticeGram Λ (N - 1) = (Λ.card : ℂ) • (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) :=
    uniform_design_gram_eq_scalar hunit (fun r hr1 hrlt => hdesign r hr1 (by omega))
  have hdetN : (latticeGram Λ N).det = (Λ.card : ℂ) ^ N := by
    rw [hGN, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hdetNm1 : (latticeGram Λ (N - 1)).det = (Λ.card : ℂ) ^ (N - 1) := by
    rw [hGNm1, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hM0 : (Λ.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hdetN, hdetNm1, ?_⟩
  rw [hdetN, hdetNm1]
  have hpow : (Λ.card : ℂ) ^ N = (Λ.card : ℂ) ^ (N - 1) * (Λ.card : ℂ) := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  rw [hpow]
  have hpow0 : (Λ.card : ℂ) ^ (N - 1) ≠ 0 := pow_ne_zero (N - 1) hM0
  field_simp [hM0, hpow0]

end AllLatticeOPUC

/-! ## Part 2: Cycle-1 1st-Order Jitter Residue Identity & Mirsky Mod-2 Identities -/

section JitterAndMirsky

/-- **Theorem 3a (Cycle-1 Exact 1st-Order Jitter Residue Identity `Q₀(ω₀⁻¹) = 2N A_{ω₀}`):**
For any `2N`-point root set `Ω ⊂ ℂ` satisfying the cyclotomic factorization
`∏_{ω ∈ Ω} (1 - ω X) = 1 - X^{2N}` in `ℂ[X]`, every subset `S ⊆ Ω`, and every `ω₀ ∈ S`
with `ω₀^{2N} = 1`, evaluating the complementary polynomial `Q₀(z) = ∏_{η ∈ Ω \ S} (1 - η z)`
at `z = ω₀⁻¹` yields `Q₀(ω₀⁻¹) = 2N * A_{ω₀}(S)` identically. -/
theorem acue_first_order_jitter_residue_identity {N : ℕ} (hN : 1 ≤ N)
    {Ω S : Finset ℂ} (hS : S ⊆ Ω) {ω₀ : ℂ} (hω₀ : ω₀ ∈ S)
    (hpow : ω₀ ^ (2 * N) = 1)
    (hfac : ∏ ω ∈ Ω, (1 - Polynomial.C ω * Polynomial.X) = 1 - Polynomial.X ^ (2 * N)) :
    (∏ η ∈ Ω \ S, (1 - η / ω₀)) = (2 * N : ℂ) * pfResidue S ω₀ := by
  have hω₀_ne : ω₀ ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hpow
    norm_num at hpow
  -- Split `Ω = {ω₀} ∪ (S.erase ω₀) ∪ (Ω \ S)` in `ℂ[X]`
  have hsplit_union : S ∪ (Ω \ S) = Ω := Finset.union_sdiff_of_subset hS
  have hdisj : Disjoint S (Ω \ S) := Finset.disjoint_sdiff
  have hprod_split :
      (1 - Polynomial.C ω₀ * Polynomial.X) *
          ((∏ ω ∈ S.erase ω₀, (1 - Polynomial.C ω * Polynomial.X)) *
            (∏ η ∈ Ω \ S, (1 - Polynomial.C η * Polynomial.X))) =
        1 - Polynomial.X ^ (2 * N) := by
    rw [← mul_assoc, Finset.mul_prod_erase S (fun ω => 1 - Polynomial.C ω * Polynomial.X) hω₀,
      ← Finset.prod_union hdisj, hsplit_union, hfac]
  -- Differentiate both sides in `ℂ[X]` and evaluate at `z = ω₀⁻¹`
  have hderiv := congr_arg Polynomial.derivative hprod_split
  have heval := congr_arg (Polynomial.eval ω₀⁻¹) hderiv
  have hlin_eval : Polynomial.eval ω₀⁻¹ (1 - Polynomial.C ω₀ * Polynomial.X) = 0 := by
    simp [mul_inv_cancel₀ hω₀_ne]
  have hlin_deriv :
      Polynomial.derivative (1 - Polynomial.C ω₀ * Polynomial.X) = -Polynomial.C ω₀ := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
  rw [Polynomial.derivative_mul, hlin_deriv, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_mul, hlin_eval, zero_mul, add_zero] at heval
  have hrhs_deriv :
      Polynomial.eval ω₀⁻¹ (Polynomial.derivative (1 - Polynomial.X ^ (2 * N) : Polynomial ℂ)) =
        -(2 * N : ℂ) * ω₀ := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, Polynomial.derivative_X_pow,
      Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hinv_pow : (ω₀⁻¹) ^ (2 * N - 1) = ω₀ := by
      have hmul : (ω₀⁻¹) ^ (2 * N - 1) * ω₀⁻¹ = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * N), inv_pow, hpow, inv_one]
      calc (ω₀⁻¹) ^ (2 * N - 1) = (ω₀⁻¹) ^ (2 * N - 1) * (ω₀⁻¹ * ω₀) := by
            rw [inv_mul_cancel₀ hω₀_ne, mul_one]
        _ = ((ω₀⁻¹) ^ (2 * N - 1) * ω₀⁻¹) * ω₀ := by ring
        _ = ω₀ := by rw [hmul, one_mul]
    rw [hinv_pow]
    push_cast
    ring
  rw [hrhs_deriv] at heval
  simp only [Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, div_eq_mul_inv] at heval ⊢
  have hcancel :
      (∏ ω ∈ S.erase ω₀, (1 - ω * ω₀⁻¹)) * (∏ η ∈ Ω \ S, (1 - η * ω₀⁻¹)) = (2 * N : ℂ) := by
    have : (-ω₀) * ((∏ ω ∈ S.erase ω₀, (1 - ω * ω₀⁻¹)) * (∏ η ∈ Ω \ S, (1 - η * ω₀⁻¹))) =
        (-ω₀) * (2 * N : ℂ) := by
      calc (-ω₀) * ((∏ ω ∈ S.erase ω₀, (1 - ω * ω₀⁻¹)) * (∏ η ∈ Ω \ S, (1 - η * ω₀⁻¹)))
          = -(2 * N : ℂ) * ω₀ := heval
        _ = (-ω₀) * (2 * N : ℂ) := by ring
    exact mul_left_cancel₀ (neg_ne_zero.mpr hω₀_ne) this
  have hden_ne : (∏ ω ∈ S.erase ω₀, (1 - ω * ω₀⁻¹)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcancel
    have h2N : (2 * N : ℂ) ≠ 0 := by
      exact_mod_cast (show 2 * N ≠ 0 by omega)
    exact h2N hcancel.symm
  unfold pfResidue
  simp only [div_eq_mul_inv]
  calc ∏ η ∈ Ω \ S, (1 - η * ω₀⁻¹)
      = ((∏ ω ∈ S.erase ω₀, (1 - ω * ω₀⁻¹)) * ∏ η ∈ Ω \ S, (1 - η * ω₀⁻¹)) *
          (∏ ω ∈ S.erase ω₀, (1 - ω * ω₀⁻¹))⁻¹ := by
            rw [mul_comm (∏ ω ∈ S.erase ω₀, _), mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]
    _ = (2 * (N : ℂ)) * (∏ ω ∈ S.erase ω₀, (1 - ω * ω₀⁻¹))⁻¹ := by rw [hcancel]

/-- **Theorem 3a' (Exact Dead-Band Variance Coefficient & `π²`-Cancellation Rigidity Law):**
Combining `D(N) = (N + 1) / (2N)` with `Q₀(ω₀⁻¹) = 2N A_{ω₀}` gives:
1. `(2N)² * ((N + 1) / (2N)) * (2π η / N)² = 8 π² (1 + 1 / N) η²`;
2. `(8 / π²) * H * (8 π² η²) = 64 η² H` (exact `π²` cancellation). -/
theorem acue_jitter_deadband_variance_coeff {N : ℕ} (hN : 1 ≤ N) (η H : ℝ) :
    ((2 * (N : ℝ)) ^ 2 * (((N : ℝ) + 1) / (2 * (N : ℝ)))) * ((2 * Real.pi * η / (N : ℝ)) ^ 2) =
      8 * Real.pi ^ 2 * (1 + 1 / (N : ℝ)) * η ^ 2 ∧
    (8 / Real.pi ^ 2) * H * (8 * Real.pi ^ 2 * η ^ 2) = 64 * η ^ 2 * H := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor <;> field_simp [hN0, hpi0] <;> ring

/-- Exact piecewise-constant integral `∫_0^L M(⌊m + α + u⌋) du` for `m : ℤ`, `L : ℕ`, `α ∈ [0, 1]`. -/
noncomputable def stepIntegralM (M : ℤ → ℝ) (m : ℤ) (L : ℕ) (α : ℝ) : ℝ :=
  if L = 0 then 0
  else (1 - α) * M m + (∑ k ∈ Finset.Icc 1 (L - 1), M (m + (k : ℤ))) + α * M (m + (L : ℤ))

/-- Continuous shifted-difference tent integral `J₂(m + α; L) = ∫_0^L (M(⌊m+α+L+u⌋) - M(⌊m+α+u⌋)) du`. -/
noncomputable def mirskyJ2 (M : ℤ → ℝ) (m : ℤ) (L : ℕ) (α : ℝ) : ℝ :=
  stepIntegralM M (m + (L : ℤ)) L α - stepIntegralM M m L α

/-- Discrete integer tent sum `I₂(m; L) = ∑_{r=1}^{2L-1} min(r, 2L - r) f(m + r)`. -/
noncomputable def mirskyI2 (f : ℤ → ℝ) (m : ℤ) (L : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (2 * L - 1), ((min r (2 * L - r) : ℕ) : ℝ) * f (m + (r : ℤ))

/-- Auxiliary Abel summation identity `mirskyI2 f m L = ∑_{k=0}^{L-1} (M(m + L + k) - M(m + k))`
when `f(k) = M(k) - M(k - 1)`. -/
lemma mirskyI2_eq_sum_diff (M f : ℤ → ℝ) (hf : ∀ k : ℤ, f k = M k - M (k - 1))
    (m : ℤ) {L : ℕ} (hL : 1 ≤ L) :
    mirskyI2 f m L =
      (∑ k ∈ Finset.range L, M (m + (L : ℤ) + (k : ℤ))) -
        (∑ k ∈ Finset.range L, M (m + (k : ℤ))) := by
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · simp [mirskyI2, hf]
    · have ih_val := ih hLpos
      -- Compare `I₂(m; L + 1) - I₂(m; L)` directly via the tent weight increment
      have hsub : Finset.Icc 1 (2 * L - 1) ⊆ Finset.Icc 1 (2 * (L + 1) - 1) := by
        intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      have hsdiff :
          Finset.Icc 1 (2 * (L + 1) - 1) \ Finset.Icc 1 (2 * L - 1) = {2 * L, 2 * L + 1} := by
        ext r; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton]; omega
      have hI_diff :
          mirskyI2 f m (L + 1) - mirskyI2 f m L =
            (∑ r ∈ Finset.Icc (L + 1) (2 * L), f (m + (r : ℤ))) +
              (∑ r ∈ Finset.Icc (L + 1) (2 * L + 1), f (m + (r : ℤ))) := by
        unfold mirskyI2
        rw [← Finset.sum_sdiff hsub, hsdiff]
        have hpair : (2 * L : ℕ) ≠ 2 * L + 1 := by omega
        rw [Finset.sum_pair hpair]
        have hmin1 : min (2 * L) (2 * (L + 1) - 2 * L) = 2 := by omega
        have hmin2 : min (2 * L + 1) (2 * (L + 1) - (2 * L + 1)) = 1 := by omega
        rw [hmin1, hmin2]
        have hdiff_inner :
            (∑ r ∈ Finset.Icc 1 (2 * L - 1), ((min r (2 * (L + 1) - r) : ℕ) : ℝ) * f (m + (r : ℤ))) -
              (∑ r ∈ Finset.Icc 1 (2 * L - 1), ((min r (2 * L - r) : ℕ) : ℝ) * f (m + (r : ℤ))) =
              ∑ r ∈ Finset.Icc (L + 1) (2 * L - 1), 2 * f (m + (r : ℤ)) := by
          rw [← Finset.sum_sub_distrib]
          have hsub_hi : Finset.Icc (L + 1) (2 * L - 1) ⊆ Finset.Icc 1 (2 * L - 1) := by
            intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
          rw [← Finset.sum_subset hsub_hi]
          · refine Finset.sum_congr rfl (fun r hr => ?_)
            have h1 : L + 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have h2 : r ≤ 2 * L - 1 := (Finset.mem_Icc.mp hr).2
            have hmA : min r (2 * (L + 1) - r) = 2 * (L + 1) - r := by omega
            have hmB : min r (2 * L - r) = 2 * L - r := by omega
            rw [hmA, hmB]
            have hcast : ((2 * (L + 1) - r : ℕ) : ℝ) - ((2 * L - r : ℕ) : ℝ) = 2 := by
              have hle1 : r ≤ 2 * L := by omega
              have hle2 : r ≤ 2 * (L + 1) := by omega
              rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
              push_cast; ring
            calc ((2 * (L + 1) - r : ℕ) : ℝ) * f (m + (r : ℤ)) -
                  ((2 * L - r : ℕ) : ℝ) * f (m + (r : ℤ))
                = (((2 * (L + 1) - r : ℕ) : ℝ) - ((2 * L - r : ℕ) : ℝ)) * f (m + (r : ℤ)) := by ring
              _ = 2 * f (m + (r : ℤ)) := by rw [hcast]
          · intro r hr hnot
            have h1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have h2 : r ≤ 2 * L - 1 := (Finset.mem_Icc.mp hr).2
            have hrL : r ≤ L := by
              simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
              omega
            have hmA : min r (2 * (L + 1) - r) = r := by omega
            have hmB : min r (2 * L - r) = r := by omega
            rw [hmA, hmB, sub_self]
        -- Combine `{2L, 2L+1}` with `∑_{r=L+1}^{2L-1} 2 f(m+r)`
        have hIcc1 : Finset.Icc (L + 1) (2 * L) = insert (2 * L) (Finset.Icc (L + 1) (2 * L - 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc (L + 1) (2 * L + 1) = insert (2 * L + 1) (Finset.Icc (L + 1) (2 * L)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : 2 * L ∉ Finset.Icc (L + 1) (2 * L - 1) := by simp; omega
        have hnot2 : 2 * L + 1 ∉ Finset.Icc (L + 1) (2 * L) := by simp
        rw [hIcc2, Finset.sum_insert hnot2, hIcc1, Finset.sum_insert hnot1]
        have htwo : ∑ r ∈ Finset.Icc (L + 1) (2 * L - 1), 2 * f (m + (r : ℤ)) =
            2 * ∑ r ∈ Finset.Icc (L + 1) (2 * L - 1), f (m + (r : ℤ)) := by
          rw [Finset.mul_sum]
        have hrearr :
            ((2 : ℕ) : ℝ) * f (m + ((2 * L : ℕ) : ℤ)) +
              ((1 : ℕ) : ℝ) * f (m + ((2 * L + 1 : ℕ) : ℤ)) +
              (∑ r ∈ Finset.Icc 1 (2 * L - 1), ((min r (2 * (L + 1) - r) : ℕ) : ℝ) * f (m + (r : ℤ))) -
              (∑ r ∈ Finset.Icc 1 (2 * L - 1), ((min r (2 * L - r) : ℕ) : ℝ) * f (m + (r : ℤ))) =
            ((2 : ℕ) : ℝ) * f (m + ((2 * L : ℕ) : ℤ)) +
              ((1 : ℕ) : ℝ) * f (m + ((2 * L + 1 : ℕ) : ℤ)) +
              ((∑ r ∈ Finset.Icc 1 (2 * L - 1), ((min r (2 * (L + 1) - r) : ℕ) : ℝ) * f (m + (r : ℤ))) -
                (∑ r ∈ Finset.Icc 1 (2 * L - 1), ((min r (2 * L - r) : ℕ) : ℝ) * f (m + (r : ℤ)))) := by ring
        rw [hrearr, hdiff_inner, htwo]
        push_cast; ring
      -- Telescope `∑_{r=a}^b (M(m + r) - M(m + r - 1)) = M(m + b) - M(m + a - 1)`
      have htele : ∀ a b : ℕ, a ≤ b →
          ∑ r ∈ Finset.Icc a b, f (m + (r : ℤ)) = M (m + (b : ℤ)) - M (m + (a : ℤ) - 1) := by
        intro a b hab
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0
          simp [hf]
        | succ b ihb =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · simp [hf]
          · have hstep : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : b + 1 ∉ Finset.Icc a b := by simp
            rw [hstep, Finset.sum_insert hnot, ihb (by omega), hf]
            have hidx : m + ((b + 1 : ℕ) : ℤ) - 1 = m + (b : ℤ) := by push_cast; ring
            rw [hidx]; ring
      have ht1 := htele (L + 1) (2 * L) (by omega)
      have ht2 := htele (L + 1) (2 * L + 1) (by omega)
      -- Compare RHS difference
      have hrhs1 :
          ∑ k ∈ Finset.range (L + 1), M (m + ((L + 1 : ℕ) : ℤ) + (k : ℤ)) =
            (∑ k ∈ Finset.range L, M (m + (L : ℤ) + (k : ℤ))) - M (m + (L : ℤ)) +
              M (m + ((2 * L : ℕ) : ℤ)) + M (m + ((2 * L + 1 : ℕ) : ℤ)) := by
        rw [Finset.sum_range_succ]
        have hshift :
            ∑ k ∈ Finset.range L, M (m + ((L + 1 : ℕ) : ℤ) + (k : ℤ)) =
              ∑ k ∈ Finset.range L, M (m + (L : ℤ) + ((k + 1 : ℕ) : ℤ)) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          congr 1; push_cast; ring
        have hzero_term : M (m + (L : ℤ) + ((0 : ℕ) : ℤ)) = M (m + (L : ℤ)) := by simp
        have hlast_term : M (m + ((L + 1 : ℕ) : ℤ) + (L : ℤ)) = M (m + ((2 * L + 1 : ℕ) : ℤ)) := by
          congr 1; push_cast; ring
        have hL_term :
            ∑ k ∈ Finset.range L, M (m + (L : ℤ) + ((k + 1 : ℕ) : ℤ)) + M (m + (L : ℤ)) =
              (∑ k ∈ Finset.range L, M (m + (L : ℤ) + (k : ℤ))) + M (m + ((2 * L : ℕ) : ℤ)) := by
          have h1 := Finset.sum_range_succ' (fun k : ℕ => M (m + (L : ℤ) + (k : ℤ))) L
          have h2 := Finset.sum_range_succ (fun k : ℕ => M (m + (L : ℤ) + (k : ℤ))) L
          have hLL : M (m + (L : ℤ) + (L : ℤ)) = M (m + ((2 * L : ℕ) : ℤ)) := by
            congr 1; push_cast; ring
          rw [hzero_term] at h1
          rw [hLL] at h2
          linarith
        rw [hshift, hlast_term]
        linarith
      have hrhs2 :
          ∑ k ∈ Finset.range (L + 1), M (m + (k : ℤ)) =
            (∑ k ∈ Finset.range L, M (m + (k : ℤ))) + M (m + (L : ℤ)) :=
        Finset.sum_range_succ _ _
      have hidx_L : m + ((L + 1 : ℕ) : ℤ) - 1 = m + (L : ℤ) := by push_cast; ring
      rw [hidx_L] at ht1 ht2
      linarith

/-- **Theorem 3b (Zero Discrete Aliasing & Exact Piecewise-Linear Tent Interpolation):**
For `f(k) = M(k) - M(k - 1)`, `L ≥ 1`, `m : ℤ`, and every `α : ℝ`:
1. `J₂(m; L) = I₂(m; L)` identically at every integer `m` (zero discrete aliasing);
2. `J₂(m + α; L) = (1 - α) I₂(m; L) + α I₂(m + 1; L)` identically. -/
theorem mirsky_tent_piecewise_linear_interpolation (M f : ℤ → ℝ)
    (hf : ∀ k : ℤ, f k = M k - M (k - 1)) (m : ℤ) {L : ℕ} (hL : 1 ≤ L) (α : ℝ) :
    mirskyJ2 M m L 0 = mirskyI2 f m L ∧
      mirskyJ2 M m L α = (1 - α) * mirskyI2 f m L + α * mirskyI2 f (m + 1) L := by
  have hstep_lin : ∀ a : ℤ,
      stepIntegralM M a L α =
        (1 - α) * (∑ k ∈ Finset.range L, M (a + (k : ℤ))) +
          α * (∑ k ∈ Finset.range L, M (a + 1 + (k : ℤ))) := by
    intro a
    unfold stepIntegralM
    have hL0 : L ≠ 0 := by omega
    simp only [hL0, ↓reduceIte]
    have hsum0 :
        ∑ k ∈ Finset.range L, M (a + (k : ℤ)) =
          M a + ∑ k ∈ Finset.Icc 1 (L - 1), M (a + (k : ℤ)) := by
      have hsplit : Finset.range L = insert 0 (Finset.Icc 1 (L - 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp
    have hsum1 :
        ∑ k ∈ Finset.range L, M (a + 1 + (k : ℤ)) =
          (∑ k ∈ Finset.Icc 1 (L - 1), M (a + (k : ℤ))) + M (a + (L : ℤ)) := by
      have hreindex :
          ∑ k ∈ Finset.range L, M (a + 1 + (k : ℤ)) =
            ∑ j ∈ Finset.Icc 1 L, M (a + (j : ℤ)) := by
        refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
        · intro k₁ _ k₂ _ h; dsimp only at h; omega
        · intro j hj
          have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
          refine ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro k _; congr 1; push_cast; ring
      rw [hreindex]
      have hsplit : Finset.Icc 1 L = insert L (Finset.Icc 1 (L - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), add_comm]
    rw [hsum0, hsum1]
    ring
  have hinterp : mirskyJ2 M m L α = (1 - α) * mirskyI2 f m L + α * mirskyI2 f (m + 1) L := by
    unfold mirskyJ2
    rw [hstep_lin (m + (L : ℤ)), hstep_lin m, mirskyI2_eq_sum_diff M f hf m hL,
      mirskyI2_eq_sum_diff M f hf (m + 1) hL]
    have hshift :
        ∑ k ∈ Finset.range L, M (m + (L : ℤ) + 1 + (k : ℤ)) =
          ∑ k ∈ Finset.range L, M (m + 1 + (L : ℤ) + (k : ℤ)) :=
      Finset.sum_congr rfl (fun k _ => by congr 1; ring)
    rw [hshift]
    ring
  refine ⟨?_, hinterp⟩
  have h0 := hstep_lin (m + (L : ℤ))
  have hzero : mirskyJ2 M m L 0 = (1 - 0) * mirskyI2 f m L + 0 * mirskyI2 f (m + 1) L := by
    unfold mirskyJ2
    rw [mirskyI2_eq_sum_diff M f hf m hL]
    have hstep0 : ∀ a : ℤ, stepIntegralM M a L 0 = ∑ k ∈ Finset.range L, M (a + (k : ℤ)) := by
      intro a
      unfold stepIntegralM
      have hL0 : L ≠ 0 := by omega
      simp only [hL0, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero]
      have hsplit : Finset.range L = insert 0 (Finset.Icc 1 (L - 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp
    rw [hstep0 (m + (L : ℤ)), hstep0 m]
    ring
  linarith

/-- Integer-valued discrete tent sum `I₂^{ℤ}(m; L) = ∑_{r=1}^{2L-1} min(r, 2L - r) f(m + r)`. -/
def mirskyI2Int (f : ℤ → ℤ) (m : ℤ) (L : ℕ) : ℤ :=
  ∑ r ∈ Finset.Icc 1 (2 * L - 1), ((min r (2 * L - r) : ℕ) : ℤ) * f (m + (r : ℤ))

/-- **Theorem 3c (Exact Mod-2 Mirsky Tent Telescope):**
For EVERY integer-valued function `f : ℤ → ℤ` (in particular `f = μ`), `L ≥ 1`, and `m : ℤ`:
`I₂(m + 2) - I₂(m) ≡ f(m + 2L + 1)² - f(m + 1)² (mod 2)`. -/
theorem mirsky_mod2_telescope (f : ℤ → ℤ) (m : ℤ) {L : ℕ} (hL : 1 ≤ L) :
    mirskyI2Int f (m + 2) L - mirskyI2Int f m L ≡
      f (m + ((2 * L + 1 : ℕ) : ℤ)) ^ 2 - f (m + 1) ^ 2 [ZMOD 2] := by
  have hsq_mod2 : ∀ z : ℤ, z ^ 2 ≡ z [ZMOD 2] := by
    intro z
    rw [Int.modEq_iff_dvd]
    have hfac : z - z ^ 2 = -(z * (z - 1)) := by ring
    rw [hfac, dvd_neg]
    rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (z - 1), by rw [hk]; ring⟩
    · exact ⟨z * k, by rw [hk]; ring⟩
  have htarget :
      f (m + ((2 * L + 1 : ℕ) : ℤ)) - f (m + 1) ≡
        f (m + ((2 * L + 1 : ℕ) : ℤ)) ^ 2 - f (m + 1) ^ 2 [ZMOD 2] :=
    (hsq_mod2 _).symm.sub (hsq_mod2 _).symm
  refine Int.ModEq.trans ?_ htarget
  -- Reindex `I₂(m + 2)` to `s = r + 2 ∈ [3, 2L + 1]` and evaluate every coefficient on `s ∈ [1, 2L + 1]`
  let w : ℕ → ℤ := fun r => if r ≤ 2 * L then ((min r (2 * L - r) : ℕ) : ℤ) else 0
  have hI_m : mirskyI2Int f m L = ∑ s ∈ Finset.Icc 1 (2 * L + 1), w s * f (m + (s : ℤ)) := by
    unfold mirskyI2Int
    have hsub : Finset.Icc 1 (2 * L - 1) ⊆ Finset.Icc 1 (2 * L + 1) := by
      intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun s hs => ?_)
      have hs2L : s ≤ 2 * L := by have := (Finset.mem_Icc.mp hs).2; omega
      simp [w, hs2L]
    · intro s hs hnot
      have h1 := (Finset.mem_Icc.mp hs).1
      have h2 := (Finset.mem_Icc.mp hs).2
      have hge : s = 2 * L ∨ s = 2 * L + 1 := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        omega
      rcases hge with rfl | rfl <;> simp [w]
  have hI_m2 :
      mirskyI2Int f (m + 2) L =
        ∑ s ∈ Finset.Icc 1 (2 * L + 1), (if 3 ≤ s then w (s - 2) else 0) * f (m + (s : ℤ)) := by
    unfold mirskyI2Int
    have hreindex :
        ∑ r ∈ Finset.Icc 1 (2 * L - 1), ((min r (2 * L - r) : ℕ) : ℤ) * f (m + 2 + (r : ℤ)) =
          ∑ s ∈ Finset.Icc 3 (2 * L + 1), w (s - 2) * f (m + (s : ℤ)) := by
      refine Finset.sum_nbij (fun r => r + 2) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ _ r₂ _ h; dsimp only at h; omega
      · intro s hs
        have hs' := Finset.mem_Icc.mp (Finset.mem_coe.mp hs)
        refine ⟨s - 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro r hr
        have hr2L : r ≤ 2 * L := by have := (Finset.mem_Icc.mp hr).2; omega
        simp only [Nat.add_sub_cancel, w, hr2L, ↓reduceIte]
        congr 2; push_cast; ring
    rw [hreindex]
    have hsub : Finset.Icc 3 (2 * L + 1) ⊆ Finset.Icc 1 (2 * L + 1) := by
      intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun s hs => ?_)
      have h3 : 3 ≤ s := (Finset.mem_Icc.mp hs).1
      simp [h3]
    · intro s hs hnot
      have h2 := (Finset.mem_Icc.mp hs).2
      have hlt : ¬ (3 ≤ s) := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        omega
      simp [hlt]
  rw [hI_m2, hI_m, ← Finset.sum_sub_distrib]
  -- Split off `s = 1` and `s = 2L + 1`; every interior term `2 ≤ s ≤ 2L` has even coefficient
  have h1_mem : 1 ∈ Finset.Icc 1 (2 * L + 1) := by simp
  have hlast_mem : 2 * L + 1 ∈ (Finset.Icc 1 (2 * L + 1)).erase 1 := by
    simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ hlast_mem]
  have hterm1 :
      (if 3 ≤ 1 then w (1 - 2) else 0) * f (m + ((1 : ℕ) : ℤ)) -
        w 1 * f (m + ((1 : ℕ) : ℤ)) = -f (m + 1) := by
    have hmin1 : min 1 (2 * L - 1) = 1 := by omega
    have hw1 : w 1 = 1 := by
      dsimp [w]
      rw [ite_eq_left (by omega : 1 ≤ 2 * L), hmin1]
      rfl
    rw [ite_eq_right (by omega : ¬ 3 ≤ 1), hw1]
    simp
  have hterm_last :
      (if 3 ≤ 2 * L + 1 then w (2 * L + 1 - 2) else 0) * f (m + ((2 * L + 1 : ℕ) : ℤ)) -
        w (2 * L + 1) * f (m + ((2 * L + 1 : ℕ) : ℤ)) = f (m + ((2 * L + 1 : ℕ) : ℤ)) := by
    have h3 : 3 ≤ 2 * L + 1 := by omega
    have hsub2 : 2 * L + 1 - 2 = 2 * L - 1 := by omega
    have hmin_last : min (2 * L - 1) (2 * L - (2 * L - 1)) = 1 := by omega
    have hw_prev : w (2 * L - 1) = 1 := by
      dsimp [w]
      rw [ite_eq_left (by omega : 2 * L - 1 ≤ 2 * L), hmin_last]
      rfl
    have hw_last : w (2 * L + 1) = 0 := by
      dsimp [w]
      rw [ite_eq_right (by omega : ¬ 2 * L + 1 ≤ 2 * L)]
    rw [ite_eq_left h3, hsub2, hw_prev, hw_last]
    ring
  rw [hterm1, hterm_last]
  have hinterior :
      ∑ s ∈ ((Finset.Icc 1 (2 * L + 1)).erase 1).erase (2 * L + 1),
        ((if 3 ≤ s then w (s - 2) else 0) * f (m + (s : ℤ)) - w s * f (m + (s : ℤ))) ≡ 0 [ZMOD 2] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum (fun s hs => ?_)
    have hne_last : s ≠ 2 * L + 1 := (Finset.mem_erase.mp hs).1
    have hs' := Finset.mem_erase.mp (Finset.mem_erase.mp hs).2
    have hne1 : s ≠ 1 := hs'.1
    have h1 := (Finset.mem_Icc.mp hs'.2).1
    have h2 := (Finset.mem_Icc.mp hs'.2).2
    have hfac :
        (if 3 ≤ s then w (s - 2) else 0) * f (m + (s : ℤ)) - w s * f (m + (s : ℤ)) =
          ((if 3 ≤ s then w (s - 2) else 0) - w s) * f (m + (s : ℤ)) := by ring
    rw [hfac]
    refine dvd_mul_of_dvd_left ?_ _
    have hs2L : s ≤ 2 * L := by omega
    by_cases hs2 : s = 2
    · subst hs2
      rw [ite_eq_right (by omega : ¬ 3 ≤ 2), zero_sub, dvd_neg]
      dsimp [w]
      rw [ite_eq_left hs2L]
      have hmin2 : min 2 (2 * L - 2) = 2 ∨ min 2 (2 * L - 2) = 0 := by omega
      rcases hmin2 with hm | hm
      · rw [hm]; exact dvd_refl 2
      · rw [hm]; exact dvd_zero 2
    · have h3 : 3 ≤ s := by omega
      have hs2_le : s - 2 ≤ 2 * L := by omega
      simp only [h3, ↓reduceIte, w, hs2_le, hs2L]
      by_cases hA : s ≤ L
      · have hm1 : min (s - 2) (2 * L - (s - 2)) = s - 2 := by omega
        have hm2 : min s (2 * L - s) = s := by omega
        rw [hm1, hm2]
        refine ⟨-1, ?_⟩
        omega
      · by_cases hB : s = L + 1
        · subst hB
          have hm1 : min (L + 1 - 2) (2 * L - (L + 1 - 2)) = L - 1 := by omega
          have hm2 : min (L + 1) (2 * L - (L + 1)) = L - 1 := by omega
          rw [hm1, hm2, sub_self]
          exact dvd_zero 2
        · have hm1 : min (s - 2) (2 * L - (s - 2)) = 2 * L - (s - 2) := by omega
          have hm2 : min s (2 * L - s) = 2 * L - s := by omega
          rw [hm1, hm2]
          refine ⟨1, ?_⟩
          omega
  have hcomb :
      -f (m + 1) + (f (m + ((2 * L + 1 : ℕ) : ℤ)) +
        ∑ s ∈ ((Finset.Icc 1 (2 * L + 1)).erase 1).erase (2 * L + 1),
          ((if 3 ≤ s then w (s - 2) else 0) * f (m + (s : ℤ)) - w s * f (m + (s : ℤ)))) ≡
        -f (m + 1) + (f (m + ((2 * L + 1 : ℕ) : ℤ)) + 0) [ZMOD 2] :=
    Int.ModEq.add_left _ (Int.ModEq.add_left _ hinterior)
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hcomb

end JitterAndMirsky

/-! ## Part 3: Theorem 3 ($\mathbb{F}_q[t]$ Anti-$\mathrm{ACUE}$) & Theorem 4 (Bandpass `(m - 1)²` Law) -/

section FqMirskyAndBandpass

/-- For any Möbius-valued function `μ : ι → ℤ` taking values in `{-1, 0, 1}`, the signed sum
`∑_{f ∈ I} μ(f)` has the exact same parity as the squarefree count `#{f ∈ I : μ(f) ≠ 0}`. -/
lemma mobius_sum_mod2_eq_sqf_count {ι : Type*} [DecidableEq ι] (I : Finset ι) (μ : ι → ℤ)
    (hμ : ∀ f ∈ I, μ f = -1 ∨ μ f = 0 ∨ μ f = 1) :
    (∑ f ∈ I, μ f) ≡ ((I.filter (fun f => μ f ≠ 0)).card : ℤ) [ZMOD 2] := by
  have hcard :
      ((I.filter (fun f => μ f ≠ 0)).card : ℤ) =
        ∑ f ∈ I, (if μ f ≠ 0 then (1 : ℤ) else 0) := by
    rw [Finset.sum_boole]
  rw [hcard, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun f hf => ?_)
  rcases hμ f hf with h | h | h <;> simp [h]

/-- **Theorem 3d (Unconditional $\mathbb{F}_q[t]$ Mirsky Mod-2 Variance Lower Bound):**
For any nonempty finite family `Ω` (e.g. `ℳ_n`), integer short-interval Möbius sums
`N_mu : Ω → ℤ`, and squarefree counts `S_sqf : Ω → ℕ` satisfying `N_mu A ≡ S_sqf A (mod 2)`
for every `A ∈ Ω` (valid in ALL characteristics, including `char = 2`):
`(1 / |Ω|) ∑_{A ∈ Ω} (N_mu A)² ≥ #{A ∈ Ω : Odd (S_sqf A)} / |Ω|`. -/
theorem fq_mobius_mod2_variance_lb {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (N_mu : Ω → ℤ) (S_sqf : Ω → ℕ)
    (hmod : ∀ A : Ω, N_mu A ≡ (S_sqf A : ℤ) [ZMOD 2]) :
    (((Finset.univ.filter (fun A : Ω => S_sqf A % 2 = 1)).card : ℝ) / (Fintype.card Ω : ℝ)) ≤
      (∑ A : Ω, (N_mu A : ℝ) ^ 2) / (Fintype.card Ω : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine div_le_div_of_nonneg_right ?_ hpos.le
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  calc ∑ _A ∈ Finset.univ.filter (fun A : Ω => S_sqf A % 2 = 1), (1 : ℝ)
      = ∑ A : Ω, if S_sqf A % 2 = 1 then (1 : ℝ) else 0 := by
          rw [Finset.sum_filter]
    _ ≤ ∑ A : Ω, (N_mu A : ℝ) ^ 2 := by
          refine Finset.sum_le_sum (fun A _ => ?_)
          split_ifs with hodd
          · have hne : N_mu A ≠ 0 := by
              intro h0
              have hm := hmod A
              rw [h0] at hm
              have hdvd : (2 : ℤ) ∣ (S_sqf A : ℤ) := Int.modEq_zero_iff_dvd.mp hm.symm
              omega
            have habs : (1 : ℤ) ≤ |N_mu A| := Int.one_le_abs hne
            have hreal : (1 : ℝ) ≤ |(N_mu A : ℝ)| := by exact_mod_cast habs
            nlinarith [sq_abs (N_mu A : ℝ)]
          · positivity

/-- **Theorem 3e (Exponential Collapse Upper Bound for $\widetilde{\mathrm{ACUE}}$ in $\mathbb{F}_q[t]$):**
For every prime power `q ≥ 2`, `n ≥ 2`, and `0 ≤ h ≤ n - 2`, if `V_acue` is bounded above by the
sum of at most `q^{⌊n/2⌋ + 1}` surviving low-conductor even characters (each contributing `≤ q^n`)
divided by `q^{2(n - h - 1)}`, then
`V_acue ≤ q^{2h + 3 - ⌈n/2⌉}`.
In particular, on `0 ≤ h < n / 4 - 3 / 2` (including `h = 0` for all `n ≥ 7`), the exponent
`2h + 3 - ⌈n/2⌉` is strictly negative and `V_acue → 0` exponentially in `n`. -/
theorem fq_acue_exponential_collapse_ub {q n h : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hh : h ≤ n - 2)
    {n_surv : ℕ} (hsurv : n_surv ≤ q ^ (n / 2 + 1)) {V_acue : ℝ}
    (hV : V_acue ≤ ((n_surv : ℝ) * (q : ℝ) ^ n) / (q : ℝ) ^ (2 * (n - h - 1))) :
    V_acue ≤ (q : ℝ) ^ (((2 * h + 3 : ℕ) : ℤ) - (((n + 1) / 2 : ℕ) : ℤ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hsurv_r : (n_surv : ℝ) ≤ (q : ℝ) ^ (n / 2 + 1) := by exact_mod_cast hsurv
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (2 * (n - h - 1)) := pow_pos hq_pos _
  have hexp_eq :
      ((q : ℝ) ^ (n / 2 + 1) * (q : ℝ) ^ n) / (q : ℝ) ^ (2 * (n - h - 1)) =
        (q : ℝ) ^ (((2 * h + 3 : ℕ) : ℤ) - (((n + 1) / 2 : ℕ) : ℤ)) := by
    rw [← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hq_ne]
    congr 1
    omega
  calc V_acue
      ≤ ((n_surv : ℝ) * (q : ℝ) ^ n) / (q : ℝ) ^ (2 * (n - h - 1)) := hV
    _ ≤ ((q : ℝ) ^ (n / 2 + 1) * (q : ℝ) ^ n) / (q : ℝ) ^ (2 * (n - h - 1)) := by
        refine div_le_div_of_nonneg_right ?_ hpow_pos.le
        exact mul_le_mul_of_nonneg_right hsurv_r (pow_nonneg hq_pos.le n)
    _ = (q : ℝ) ^ (((2 * h + 3 : ℕ) : ℤ) - (((n + 1) / 2 : ℕ) : ℤ)) := hexp_eq

/-- Strict exponential decay (`< 1`) of `q^{2h + 3 - ⌈n/2⌉}` whenever `4 h + 6 < n`. -/
lemma fq_acue_collapse_exponent_neg {n h : ℕ} (hrange : 4 * h + 6 < n) :
    (((2 * h + 3 : ℕ) : ℤ) - (((n + 1) / 2 : ℕ) : ℤ)) < 0 := by
  omega

/-- **Theorem 4 (Universal Hard-Core `(m - 1)²` Bandpass Exponent Gap):**
For every integer `m ≥ 1` and `α₂ > 0`:
1. The exponent gap between `CUE` (`α₂^{-m²}`) and any hard-core ensemble (`α₂^{-(2m - 1)}`)
   equals `m² - (2m - 1) = (m - 1)²` (strictly positive for every `m ≥ 2`);
2. Any hard-core bandpass moment `M_hc ≤ C_hc * α₂^{-(2m - 1)}` and `CUE` moment
   `c_cue * α₂^{-m²} ≤ M_cue` (`c_cue > 0`) satisfy
   `M_hc / M_cue ≤ (C_hc / c_cue) * α₂^{(m - 1)²}`. -/
theorem hardcore_bandpass_exponent_gap {m : ℕ} (hm : 1 ≤ m)
    {α₂ C_hc c_cue M_hc M_cue : ℝ} (hα : 0 < α₂) (hCh : 0 ≤ C_hc) (hCc : 0 < c_cue)
    (h_hc : M_hc ≤ C_hc * α₂ ^ (-((2 * m - 1 : ℕ) : ℤ)))
    (h_cue : c_cue * α₂ ^ (-((m ^ 2 : ℕ) : ℤ)) ≤ M_cue) :
    ((m : ℤ) ^ 2 - (2 * (m : ℤ) - 1) = ((m : ℤ) - 1) ^ 2) ∧
      M_hc / M_cue ≤ (C_hc / c_cue) * α₂ ^ ((m - 1) ^ 2) := by
  refine ⟨by ring, ?_⟩
  have hpow_cue_pos : 0 < α₂ ^ (-((m ^ 2 : ℕ) : ℤ)) := zpow_pos hα _
  have hpow_hc_pos : 0 < α₂ ^ (-((2 * m - 1 : ℕ) : ℤ)) := zpow_pos hα _
  have hM_cue_pos : 0 < M_cue := lt_of_lt_of_le (mul_pos hCc hpow_cue_pos) h_cue
  have hC_hc_div :
      (C_hc * α₂ ^ (-((2 * m - 1 : ℕ) : ℤ))) / (c_cue * α₂ ^ (-((m ^ 2 : ℕ) : ℤ))) =
        (C_hc / c_cue) * α₂ ^ ((m - 1) ^ 2) := by
    rw [mul_div_mul_comm, ← zpow_sub₀ hα.ne']
    congr 1
    rw [← zpow_natCast]
    congr 1
    have h2m : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by omega
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [h2m, Nat.cast_pow, Nat.cast_pow, hm1]
    ring
  have hle_step :
      M_hc / M_cue ≤
        (C_hc * α₂ ^ (-((2 * m - 1 : ℕ) : ℤ))) / (c_cue * α₂ ^ (-((m ^ 2 : ℕ) : ℤ))) := by
    rw [div_le_div_iff₀ hM_cue_pos (mul_pos hCc hpow_cue_pos)]
    exact mul_le_mul h_hc h_cue (mul_pos hCc hpow_cue_pos).le (mul_nonneg hCh hpow_hc_pos.le)
  rw [← hC_hc_div]
  exact hle_step

end FqMirskyAndBandpass

/-! ## Part 4: Concrete Non-Vacuity Witnesses (`audit_lean.py --require-witnesses`) -/

section ConcreteWitnesses

/-- Witness 1: `vandermonde_deletion_residue_identity` on the 2-point unit-circle set `{1, -1}`. -/
example :
    ‖pfResidue ({(1 : ℂ), (-1 : ℂ)} : Finset ℂ) (1 : ℂ)‖ ^ 2 *
        vandermondeSq ({(1 : ℂ), (-1 : ℂ)} : Finset ℂ) =
      vandermondeSq (({(1 : ℂ), (-1 : ℂ)} : Finset ℂ).erase (1 : ℂ)) :=
  vandermonde_deletion_residue_identity (by simp) (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp)

/-- Witness 2: `all_lattice_D_ge_design_floor` at `M = 10, N = 5` with zero Verblunsky coefficients
attains the exact design floor `3 / 5 = (N + 1) / (2N)`. -/
example :
    ((10 - 5 + 1 : ℕ) : ℝ) / ((10 : ℝ) * ∏ _k ∈ Finset.range (5 - 1), (1 - ‖(0 : ℂ)‖ ^ 2)) =
      ((10 - 5 + 1 : ℕ) : ℝ) / (10 : ℝ) := by
  exact (all_lattice_D_ge_design_floor (M := 10) (N := 5) (by omega) (by omega)
    (fun _ => (0 : ℂ)) (fun _ _ => by simp)).2.mpr (fun _ _ => rfl)

/-- Witness 3: `uniform_design_equality` on the 4-point 1-design `Ω₄ = {1, i, -1, -i}` at `N = 2`
gives `det G₂ = 16`, `det G₁ = 4`, and `(4 - 2 + 1) * (4 / 16) = 3 / 4 = (N + 1) / (2N)`. -/
example :
    let Ω₄ : Finset ℂ := {1, Complex.I, -1, -Complex.I}
    (latticeGram Ω₄ 2).det = (Ω₄.card : ℂ) ^ 2 ∧
      (latticeGram Ω₄ 1).det = (Ω₄.card : ℂ) ^ 1 ∧
      ((Ω₄.card - 2 + 1 : ℕ) : ℂ) * ((latticeGram Ω₄ 1).det / (latticeGram Ω₄ 2).det) =
        ((Ω₄.card - 2 + 1 : ℕ) : ℂ) / (Ω₄.card : ℂ) := by
  intro Ω₄
  have h1 : (1 : ℂ) ∉ ({Complex.I, -1, -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff]
    norm_num
  have h2 : (Complex.I : ℂ) ∉ ({(-1 : ℂ), -Complex.I} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff]
    norm_num
  have h3 : (-1 : ℂ) ∉ ({(-Complex.I : ℂ)} : Finset ℂ) := by
    simp only [Finset.mem_singleton, Complex.ext_iff]
    norm_num
  have hcard : Ω₄.card = 4 := by
    simp [Ω₄, Finset.card_insert_of_notMem, h1, h2, h3]
  refine uniform_design_equality (Λ := Ω₄) (N := 2) (by omega) (by omega) ?_ ?_
  · intro x hx
    simp only [Ω₄, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · intro r hr1 hr2
    have hr : r = 1 := by omega
    subst hr
    simp only [Ω₄, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_singleton, pow_one]
    ring

/-- Witness 4: `acue_first_order_jitter_residue_identity` on `Ω₂ = {1, -1}` (`N = 1`),
`S = {1}`, `ω₀ = 1` confirms `Q₀(1) = 1 - (-1) = 2 = 2 * 1 * A₁({1})`. -/
example :
    (∏ η ∈ ({(1 : ℂ), (-1 : ℂ)} : Finset ℂ) \ {(1 : ℂ)}, (1 - η / (1 : ℂ))) =
      (2 * (1 : ℕ) : ℂ) * pfResidue ({(1 : ℂ)} : Finset ℂ) (1 : ℂ) := by
  refine acue_first_order_jitter_residue_identity (N := 1) (by omega) (by simp) (by simp)
    (by norm_num) ?_
  have hne : (1 : ℂ) ≠ (-1 : ℂ) := by norm_num
  rw [Finset.prod_pair hne]
  simp only [Polynomial.C_1, Polynomial.C_neg]
  ring

/-- Witness 5: `mirsky_tent_piecewise_linear_interpolation` and `mirsky_mod2_telescope`
at `L = 2, m = 0, α = 1 / 4` on `f(k) = 1`. -/
example :
    mirskyJ2 (fun k : ℤ => (k : ℝ)) 0 2 (1 / 4) =
      (1 - 1 / 4) * mirskyI2 (fun _ => (1 : ℝ)) 0 2 +
        (1 / 4) * mirskyI2 (fun _ => (1 : ℝ)) 1 2 ∧
    mirskyI2Int (fun _ => (1 : ℤ)) 2 2 - mirskyI2Int (fun _ => (1 : ℤ)) 0 2 ≡
      (1 : ℤ) ^ 2 - (1 : ℤ) ^ 2 [ZMOD 2] :=
  ⟨(mirsky_tent_piecewise_linear_interpolation (fun k : ℤ => (k : ℝ)) (fun _ => (1 : ℝ))
      (fun k => by push_cast; ring) 0 (by omega) (1 / 4)).2,
    mirsky_mod2_telescope (fun _ => (1 : ℤ)) 0 (by omega)⟩

/-- Witness 6: `fq_mobius_mod2_variance_lb`, `fq_acue_exponential_collapse_ub` at `q = 2, n = 10, h = 0`,
and `hardcore_bandpass_exponent_gap` at `m = 4, α₂ = 1 / 4` (`(m - 1)² = 9`). -/
example :
    ((((Finset.univ.filter (fun A : Fin 2 => (A.val % 2) = 1)).card : ℝ) / (Fintype.card (Fin 2) : ℝ)) ≤
      (∑ A : Fin 2, ((A.val : ℤ) : ℝ) ^ 2) / (Fintype.card (Fin 2) : ℝ)) ∧
    (((((2 ^ 6 : ℕ) : ℝ) * (2 : ℝ) ^ 10) / (2 : ℝ) ^ 18) ≤
      (2 : ℝ) ^ (((2 * 0 + 3 : ℕ) : ℤ) - (((10 + 1) / 2 : ℕ) : ℤ))) ∧
    ((4 : ℤ) ^ 2 - (2 * (4 : ℤ) - 1) = ((4 : ℤ) - 1) ^ 2 ∧
      ((1 : ℝ) * (1 / 4 : ℝ) ^ (-((2 * 4 - 1 : ℕ) : ℤ))) /
        ((1 : ℝ) * (1 / 4 : ℝ) ^ (-((4 ^ 2 : ℕ) : ℤ))) ≤
      ((1 : ℝ) / (1 : ℝ)) * (1 / 4 : ℝ) ^ ((4 - 1) ^ 2)) :=
  ⟨fq_mobius_mod2_variance_lb (fun A : Fin 2 => (A.val : ℤ)) (fun A : Fin 2 => A.val)
      (fun _ => Int.ModEq.refl _),
    fq_acue_exponential_collapse_ub (q := 2) (n := 10) (h := 0) (by omega) (by omega) (by omega)
      (n_surv := 2 ^ 6) (by norm_num) le_rfl,
    hardcore_bandpass_exponent_gap (m := 4) (by omega) (α₂ := 1 / 4) (C_hc := 1) (c_cue := 1)
      (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl⟩

end ConcreteWitnesses

end ZeroHardGapAH
