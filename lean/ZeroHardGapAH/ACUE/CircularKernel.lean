import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Exact Finite-$N$ $\mathrm{ACUE}(N)$ Circular Projection Kernel & Cauchy–Binet (`companion`, `prior-note`)

Self-contained, zero-`sorry`, zero-external-axiom Mathlib foundation for $\mathrm{ACUE}(N)$
on the $2N$-th roots of unity $\Omega_{2N} = \{\omega_a = e^{i\pi a / N} : a \in \mathrm{Fin}(2N)\}$:
1. Roots of unity, power sums $p_k(S)$, orthogonality, and complement/periodicity identities.
2. Exact Vandermonde particle–hole symmetry $W(S^c) = W(S)$ (`vandermondeSq2N_compl`).
3. Fourier projection kernel $K_N = V V^{\mathsf{H}}$, diagonal Cauchy–Binet (`acue_cauchy_binet_diag`),
   and `acueWeightC_eq_vandermonde` ($\det(K_N|_{S\times S}) = (2N)^{-N} W(S)$).
-/

namespace ZeroHardGapAH

open scoped BigOperators Matrix ComplexConjugate
open Finset Matrix Polynomial

/-! ## Section 1: $2N$-th Roots of Unity & Power Sums -/

/-- The $2N$-th root of unity $\omega_a = \exp(i \pi a / N)$. -/
noncomputable def omega2N (N : ℕ) (a : ℕ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (a : ℂ) / (N : ℂ))

/-- Base $2N$-th root of unity $\zeta_{2N} = \exp(i \pi / N)$. -/
noncomputable def zeta2N (N : ℕ) : ℂ :=
  Complex.exp (Complex.I * Real.pi / (N : ℂ))

lemma zeta2N_ne_zero (N : ℕ) : zeta2N N ≠ 0 := Complex.exp_ne_zero _

lemma omega2N_eq_zeta2N_pow (N a : ℕ) : omega2N N a = (zeta2N N) ^ a := by
  unfold omega2N zeta2N
  rw [← Complex.exp_nat_mul]; congr 1; ring

lemma omega2N_norm (N a : ℕ) : ‖omega2N N a‖ = 1 := by
  unfold omega2N
  have h : Complex.I * Real.pi * (a : ℂ) / (N : ℂ) =
      (((Real.pi * (a : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma omega2N_conj (N a : ℕ) :
    conj (omega2N N a) = Complex.exp (-(Complex.I * Real.pi * (a : ℂ) / (N : ℂ))) := by
  unfold omega2N
  rw [← Complex.exp_conj]; congr 1
  simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

lemma omega2N_eq_zpow (N a : ℕ) : omega2N N a = (zeta2N N) ^ (a : ℤ) := by
  rw [omega2N_eq_zeta2N_pow, zpow_natCast]

lemma conj_omega2N_eq_zpow (N a : ℕ) : conj (omega2N N a) = (zeta2N N) ^ (-(a : ℤ)) := by
  rw [omega2N_conj, zeta2N, ← Complex.exp_int_mul]; congr 1; push_cast; ring

lemma omega2N_mul_conj (N a : ℕ) : omega2N N a * conj (omega2N N a) = 1 := by
  rw [omega2N_conj, omega2N, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

lemma omega2N_add (N a b : ℕ) : omega2N N (a + b) = omega2N N a * omega2N N b := by
  simp only [omega2N_eq_zeta2N_pow, pow_add]

lemma omega2N_two_mul (N : ℕ) (hN : 0 < N) : omega2N N (2 * N) = 1 := by
  unfold omega2N
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have harg : Complex.I * Real.pi * ((2 * N : ℕ) : ℂ) / (N : ℂ) = 2 * Real.pi * Complex.I := by
    push_cast; field_simp [hNc]
  rw [harg, Complex.exp_two_pi_mul_I]

lemma omega2N_mul_two_mul (N m : ℕ) (hN : 0 < N) : omega2N N (2 * N * m) = 1 := by
  rw [omega2N_eq_zeta2N_pow, pow_mul, ← omega2N_eq_zeta2N_pow, omega2N_two_mul N hN, one_pow]

lemma omega2N_period (N a : ℕ) (hN : 0 < N) : omega2N N (a + 2 * N) = omega2N N a := by
  rw [omega2N_add, omega2N_two_mul N hN, mul_one]

lemma omega2N_mod (N a : ℕ) (hN : 0 < N) : omega2N N (a % (2 * N)) = omega2N N a := by
  have hdiv : 2 * N * (a / (2 * N)) + a % (2 * N) = a := Nat.div_add_mod a (2 * N)
  conv_rhs => rw [← hdiv]
  rw [omega2N_add, omega2N_mul_two_mul N _ hN, one_mul]

lemma omega2N_ne_one {N a : ℕ} (hN : 0 < N) (ha0 : 0 < a) (ha : a < 2 * N) :
    omega2N N a ≠ 1 := by
  unfold omega2N; intro h; rw [Complex.exp_eq_one_iff] at h; rcases h with ⟨n, hn⟩
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : Complex.I * Real.pi * (a : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) :=
    (div_eq_iff hNc).mp hn
  have hEq : (a : ℂ) = 2 * (n : ℂ) * (N : ℂ) :=
    mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (by linear_combination h1)
  have hRe : (a : ℝ) = 2 * (n : ℝ) * (N : ℝ) := by
    have := congrArg Complex.re hEq; simpa using this
  have hInt : (a : ℤ) = 2 * n * (N : ℤ) := by
    have hR : ((a : ℤ) : ℝ) = ((2 * n * (N : ℤ) : ℤ) : ℝ) := by push_cast; exact hRe
    exact Int.cast_injective hR
  have : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha0
  have : (a : ℤ) < 2 * (N : ℤ) := by exact_mod_cast ha
  have : 0 < n := by nlinarith
  have : n < 1 := by nlinarith
  omega

lemma omega2N_injective_fin (N : ℕ) (hN : 0 < N) :
    Function.Injective (fun a : Fin (2 * N) => omega2N N a.val) := by
  intro a b hab; dsimp only at hab; by_contra hne
  have hval : a.val ≠ b.val := fun h => hne (Fin.ext h)
  have hne0 : ∀ m, omega2N N m ≠ 0 := fun m hz => by have := omega2N_norm N m; simp [hz] at this
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hdiff : omega2N N (b.val - a.val) = 1 :=
      mul_left_cancel₀ (hne0 a.val) (by rw [← omega2N_add, Nat.add_sub_of_le hlt.le, hab, mul_one])
    exact omega2N_ne_one hN (Nat.sub_pos_of_lt hlt) (by omega) hdiff
  · have hdiff : omega2N N (a.val - b.val) = 1 :=
      mul_left_cancel₀ (hne0 b.val) (by rw [← omega2N_add, Nat.add_sub_of_le hgt.le, hab, mul_one])
    exact omega2N_ne_one hN (Nat.sub_pos_of_lt hgt) (by omega) hdiff

/-- Geometric orthogonality on $\Omega_{2N}$. -/
lemma sum_omega2N_pow_int (N : ℕ) (hN : 0 < N) (m : ℤ) :
    (∑ a : Fin (2 * N), (zeta2N N) ^ (m * (a.val : ℤ))) =
      if ((2 * N : ℕ) : ℤ) ∣ m then ((2 * N : ℕ) : ℂ) else 0 := by
  have hz_ne := zeta2N_ne_zero N
  have hz2N : (zeta2N N) ^ (2 * N) = 1 := by
    rw [← omega2N_eq_zeta2N_pow]; exact omega2N_two_mul N hN
  set r : ℂ := (zeta2N N) ^ m
  have hterm : ∀ a : Fin (2 * N), (zeta2N N) ^ (m * (a.val : ℤ)) = r ^ a.val := fun a => by
    rw [zpow_mul, zpow_natCast]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun a => r ^ a) (2 * N)]
  by_cases hdvd : ((2 * N : ℕ) : ℤ) ∣ m
  · rw [ite_eq_left hdvd]; rcases hdvd with ⟨q, rfl⟩
    have hr1 : r = 1 := by
      show (zeta2N N) ^ (((2 * N : ℕ) : ℤ) * q) = 1
      rw [zpow_mul, zpow_natCast, hz2N, one_zpow]
    simp [hr1]
  · rw [ite_eq_right hdvd]
    have hr_ne : r ≠ 1 := by
      intro hr1
      set rem : ℕ := (m % ((2 * N : ℕ) : ℤ)).toNat
      have hMpos : (0 : ℤ) < ((2 * N : ℕ) : ℤ) := by positivity
      have hmod_nn : 0 ≤ m % ((2 * N : ℕ) : ℤ) := Int.emod_nonneg m hMpos.ne'
      have hmod_lt : m % ((2 * N : ℕ) : ℤ) < ((2 * N : ℕ) : ℤ) := Int.emod_lt_of_pos m hMpos
      have hrem_cast : (rem : ℤ) = m % ((2 * N : ℕ) : ℤ) := Int.toNat_of_nonneg hmod_nn
      have hrem_pos : 0 < rem := by
        by_contra h0; exact hdvd (Int.dvd_of_emod_eq_zero (by omega))
      have hdiv : ((2 * N : ℕ) : ℤ) * (m / ((2 * N : ℕ) : ℤ)) + (rem : ℤ) = m := by
        rw [hrem_cast]; exact Int.mul_ediv_add_emod m ((2 * N : ℕ) : ℤ)
      have hom1 : omega2N N rem = 1 := by
        rw [omega2N_eq_zpow]
        have : (zeta2N N) ^ m = (zeta2N N) ^ (rem : ℤ) := by
          conv_lhs => rw [← hdiv]
          rw [zpow_add₀ hz_ne, zpow_mul, zpow_natCast, hz2N, one_zpow, one_mul]
        rw [← this]; exact hr1
      exact omega2N_ne_one hN hrem_pos (by omega) hom1
    have hgeom := geom_sum_mul r (2 * N)
    have hr2N : r ^ (2 * N) = 1 := by
      show ((zeta2N N) ^ m) ^ (2 * N) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz2N, one_zpow]
    rw [hr2N, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)

lemma sum_omega2N_pow_nat (N : ℕ) (hN : 0 < N) (k : ℕ) :
    (∑ a : Fin (2 * N), omega2N N (a.val * k)) =
      if 2 * N ∣ k then ((2 * N : ℕ) : ℂ) else 0 := by
  have h1 := sum_omega2N_pow_int N hN (k : ℤ)
  have hlhs : (∑ a : Fin (2 * N), omega2N N (a.val * k)) =
      ∑ a : Fin (2 * N), (zeta2N N) ^ ((k : ℤ) * (a.val : ℤ)) :=
    Finset.sum_congr rfl fun a _ => by rw [omega2N_eq_zpow, mul_comm a.val k]; push_cast; rfl
  rw [hlhs, h1]
  by_cases h : 2 * N ∣ k
  · rw [ite_eq_left (Int.ofNat_dvd.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hc => h (Int.ofNat_dvd.mp hc)), ite_eq_right h]

/-- Power sum $p_k(S) = \sum_{a \in S} \omega_a^{-k}$. -/
noncomputable def powerSum (N : ℕ) (k : ℕ) (S : Finset (Fin (2 * N))) : ℂ :=
  ∑ a ∈ S, conj (omega2N N (a.val * k))

lemma powerSum_dvd {N k : ℕ} (hN : 0 < N) (hdvd : 2 * N ∣ k)
    {S : Finset (Fin (2 * N))} (hS : S.card = N) :
    powerSum N k S = (N : ℂ) := by
  unfold powerSum; rcases hdvd with ⟨m, rfl⟩
  have hterm : ∀ a ∈ S, conj (omega2N N (a.val * (2 * N * m))) = 1 := fun a _ => by
    rw [show a.val * (2 * N * m) = 2 * N * (a.val * m) by ring, omega2N_mul_two_mul N _ hN, map_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS, nsmul_eq_mul, mul_one]

lemma powerSum_compl_of_not_dvd {N k : ℕ} (hN : 0 < N) (hndvd : ¬ (2 * N ∣ k))
    (S : Finset (Fin (2 * N))) :
    powerSum N k Sᶜ = -powerSum N k S := by
  unfold powerSum
  have htot : ∑ a : Fin (2 * N), conj (omega2N N (a.val * k)) = 0 := by
    rw [← map_sum, sum_omega2N_pow_nat N hN k, ite_eq_right hndvd, map_zero]
  have hsplit := Finset.sum_add_sum_compl S (fun a : Fin (2 * N) => conj (omega2N N (a.val * k)))
  rw [htot] at hsplit; exact eq_neg_of_add_eq_zero_right hsplit

lemma powerSum_period {N k : ℕ} (hN : 0 < N) (S : Finset (Fin (2 * N))) :
    powerSum N (k + 2 * N) S = powerSum N k S := by
  unfold powerSum; refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_add, omega2N_add, show a.val * (2 * N) = 2 * N * a.val by ring,
    omega2N_mul_two_mul N _ hN, mul_one]

lemma powerSum_mod {N k : ℕ} (hN : 0 < N) (S : Finset (Fin (2 * N))) :
    powerSum N (k % (2 * N)) S = powerSum N k S := by
  unfold powerSum; refine Finset.sum_congr rfl fun a _ => ?_
  have hdiv : 2 * N * (k / (2 * N)) + k % (2 * N) = k := Nat.div_add_mod k (2 * N)
  have h : omega2N N (a.val * k) = omega2N N (a.val * (k % (2 * N))) := by
    conv_lhs => rw [← hdiv]
    rw [mul_add, omega2N_add,
      show a.val * (2 * N * (k / (2 * N))) = 2 * N * (a.val * (k / (2 * N))) by ring,
      omega2N_mul_two_mul N _ hN, one_mul]
  rw [h]

lemma powerSum_sub_multiple {N m j : ℕ} (hN : 0 < N) (hjm : j ≤ 2 * m * N)
    (S : Finset (Fin (2 * N))) :
    powerSum N (2 * m * N - j) S = conj (powerSum N j S) := by
  unfold powerSum; rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [starRingEnd_self_apply]
  have hsum : omega2N N (a.val * (2 * m * N - j)) * omega2N N (a.val * j) = 1 := by
    rw [← omega2N_add, ← mul_add, Nat.sub_add_cancel hjm,
      show a.val * (2 * m * N) = 2 * N * (a.val * m) by ring, omega2N_mul_two_mul N _ hN]
  have hne : omega2N N (a.val * (2 * m * N - j)) ≠ 0 := fun hz => by
    have := omega2N_norm N (a.val * (2 * m * N - j)); simp [hz] at this
  exact mul_left_cancel₀ hne (by rw [omega2N_mul_conj, hsum])

/-! ## Section 2: Vandermonde Weight & Exact Particle–Hole Symmetry -/

/-- Squared Vandermonde weight $W(S) = \lvert\Delta(S)\rvert^2$. -/
noncomputable def vandermondeSq2N (N : ℕ) (S : Finset (Fin (2 * N))) : ℝ :=
  ∏ a ∈ S, ∏ b ∈ S.erase a, ‖omega2N N a.val - omega2N N b.val‖

lemma norm_omega2N_sub_shift (N : ℕ) (hN : 0 < N) (a b : Fin (2 * N)) :
    ‖omega2N N a.val - omega2N N b.val‖ =
      ‖(1 : ℂ) - omega2N N ((b.val + 2 * N - a.val) % (2 * N))‖ := by
  have ha := a.isLt
  have hmul : omega2N N a.val * omega2N N ((b.val + 2 * N - a.val) % (2 * N)) = omega2N N b.val := by
    rw [omega2N_mod N _ hN, ← omega2N_add,
      show a.val + (b.val + 2 * N - a.val) = b.val + 2 * N by omega, omega2N_period N _ hN]
  have hfac : omega2N N a.val - omega2N N b.val =
      omega2N N a.val * (1 - omega2N N ((b.val + 2 * N - a.val) % (2 * N))) := by
    rw [mul_sub, mul_one, hmul]
  rw [hfac, norm_mul, omega2N_norm, one_mul]

private lemma cyclic_sub_mod_eq (M a b : ℕ) (ha : a < M) (hb : b < M) :
    (b + M - a) % M = if a ≤ b then b - a else b + M - a := by
  by_cases h : a ≤ b
  · rw [ite_eq_left h, show b + M - a = (b - a) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]

private lemma cyclic_add_mod_eq (M a c : ℕ) (ha : a < M) (hc : c < M) :
    (c + a) % M = if c + a < M then c + a else c + a - M := by
  by_cases h : c + a < M
  · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
  · rw [ite_eq_right h]
    have hsplit : c + a = (c + a - M) + M := by omega
    conv_lhs => rw [hsplit]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma full_circle_chord_prod_const (N : ℕ) (hN : 0 < N) (a : Fin (2 * N)) :
    (∏ b ∈ (Finset.univ : Finset (Fin (2 * N))).erase a, ‖omega2N N a.val - omega2N N b.val‖) =
      ∏ c ∈ (Finset.univ : Finset (Fin (2 * N))).erase ⟨0, by omega⟩,
        ‖(1 : ℂ) - omega2N N c.val‖ := by
  have ha := a.isLt
  rw [Finset.prod_congr rfl (fun b _ => norm_omega2N_sub_shift N hN a b)]
  refine Finset.prod_bij (fun b _ => ⟨(b.val + 2 * N - a.val) % (2 * N), Nat.mod_lt _ (by omega)⟩)
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb; have hbL := b.isLt; rw [mem_erase] at hb ⊢
    refine ⟨fun h0 => hb.1 (Fin.ext ?_), mem_univ _⟩
    have hv : (b.val + 2 * N - a.val) % (2 * N) = 0 := congrArg Fin.val h0
    rw [cyclic_sub_mod_eq (2 * N) a.val b.val ha hbL] at hv
    split_ifs at hv <;> omega
  · intro b₁ _ b₂ _ heq; have h1 := b₁.isLt; have h2 := b₂.isLt
    have hv : (b₁.val + 2 * N - a.val) % (2 * N) = (b₂.val + 2 * N - a.val) % (2 * N) :=
      congrArg Fin.val heq
    rw [cyclic_sub_mod_eq (2 * N) a.val b₁.val ha h1, cyclic_sub_mod_eq (2 * N) a.val b₂.val ha h2] at hv
    exact Fin.ext (by split_ifs at hv <;> omega)
  · intro c hc; have hcL := c.isLt; rw [mem_erase] at hc
    refine ⟨⟨(c.val + a.val) % (2 * N), Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
    · rw [mem_erase]; refine ⟨fun heq => hc.1 (Fin.ext ?_), mem_univ _⟩
      have hv : (c.val + a.val) % (2 * N) = a.val := congrArg Fin.val heq
      rw [cyclic_add_mod_eq (2 * N) a.val c.val ha hcL] at hv
      change c.val = 0
      split_ifs at hv <;> omega
    · apply Fin.ext; dsimp only
      have hcaL : (c.val + a.val) % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
      rw [cyclic_sub_mod_eq (2 * N) a.val ((c.val + a.val) % (2 * N)) ha hcaL,
        cyclic_add_mod_eq (2 * N) a.val c.val ha hcL]
      by_cases h1 : c.val + a.val < 2 * N
      · simp only [ite_eq_left h1, show a.val ≤ c.val + a.val by omega, ite_true]; omega
      · simp only [ite_eq_right h1, show ¬ (a.val ≤ c.val + a.val - 2 * N) by omega, ite_false]; omega

/-- **Theorem (Exact Vandermonde Particle–Hole Symmetry on $\Omega_{2N}$):**
For every $N \ge 1$ and every $N$-element subset $S \subset \mathrm{Fin}(2N)$, $W(S^c) = W(S)$. -/
theorem vandermondeSq2N_compl {N : ℕ} (hN : 0 < N)
    {S : Finset (Fin (2 * N))} (hS : S.card = N) :
    vandermondeSq2N N Sᶜ = vandermondeSq2N N S := by
  set C : ℝ := ∏ c ∈ (Finset.univ : Finset (Fin (2 * N))).erase ⟨0, by omega⟩,
    ‖(1 : ℂ) - omega2N N c.val‖
  have hcross_pos : 0 < ∏ a ∈ S, ∏ b ∈ Sᶜ, ‖omega2N N a.val - omega2N N b.val‖ :=
    Finset.prod_pos fun a ha => Finset.prod_pos fun b hb => by
      rw [norm_pos_iff, sub_ne_zero]
      exact fun heq => (mem_compl.mp hb) (omega2N_injective_fin N hN heq ▸ ha)
  have hsplit : ∀ T : Finset (Fin (2 * N)),
      vandermondeSq2N N T * (∏ a ∈ T, ∏ b ∈ Tᶜ, ‖omega2N N a.val - omega2N N b.val‖) = C ^ T.card := by
    intro T; unfold vandermondeSq2N; rw [← Finset.prod_mul_distrib]
    have hinner : ∀ a ∈ T,
        (∏ b ∈ T.erase a, ‖omega2N N a.val - omega2N N b.val‖) *
          (∏ b ∈ Tᶜ, ‖omega2N N a.val - omega2N N b.val‖) = C := fun a ha => by
      have hdisj : Disjoint (T.erase a) Tᶜ :=
        Finset.disjoint_left.mpr fun x hx hxc => (mem_compl.mp hxc) (mem_of_mem_erase hx)
      have hunion : (T.erase a) ∪ Tᶜ = (Finset.univ : Finset (Fin (2 * N))).erase a := by
        ext x; simp only [mem_union, mem_erase, mem_compl, mem_univ, and_true]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · simp [hxa, em]
      rw [← Finset.prod_union hdisj, hunion]; exact full_circle_chord_prod_const N hN a
    rw [Finset.prod_congr rfl hinner, Finset.prod_const]
  have hSc_card : Sᶜ.card = N := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  have hcross_symm :
      (∏ a ∈ Sᶜ, ∏ b ∈ (Sᶜ)ᶜ, ‖omega2N N a.val - omega2N N b.val‖) =
        ∏ a ∈ S, ∏ b ∈ Sᶜ, ‖omega2N N a.val - omega2N N b.val‖ := by
    rw [compl_compl, Finset.prod_comm]
    exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => norm_sub_rev _ _
  have hS_eq := hsplit S; rw [hS] at hS_eq
  have hSc_eq := hsplit Sᶜ; rw [hcross_symm, hSc_card] at hSc_eq
  exact mul_right_cancel₀ hcross_pos.ne' (hSc_eq.trans hS_eq.symm)

/-! ## Section 3: Fourier Projection Kernel, Cauchy–Binet & Vandermonde Weights -/

/-- Orthonormal $2N \times N$ Fourier basis $V_{a, \ell} = (2N)^{-1/2}\omega_a^\ell$. -/
noncomputable def fourierBasis (N : ℕ) : Matrix (Fin (2 * N)) (Fin N) ℂ :=
  fun a l => ((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹ * (omega2N N a.val) ^ l.val

/-- Rank-$N$ $\mathrm{ACUE}(N)$ projection kernel $K_N = V V^{\mathsf{H}}$. -/
noncomputable def projKernel (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  fourierBasis N * (fourierBasis N)ᴴ

lemma inv_sqrt_2N_sq (N : ℕ) :
    (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) =
      ((2 * N : ℕ) : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

lemma fourierBasis_conj_apply (N : ℕ) (i : Fin N) (x : Fin (2 * N)) :
    (fourierBasis N)ᴴ i x =
      (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * (conj (omega2N N x.val)) ^ i.val := by
  simp only [Matrix.conjTranspose_apply, fourierBasis, star_mul', star_pow, Complex.star_def,
    map_inv₀, Complex.conj_ofReal, mul_comm]

lemma zpow_conj_mul_pow (N a i j : ℕ) :
    (conj (omega2N N a)) ^ i * (omega2N N a) ^ j =
      (zeta2N N) ^ (((j : ℤ) - (i : ℤ)) * (a : ℤ)) := by
  rw [conj_omega2N_eq_zpow, omega2N_eq_zpow,
    ← zpow_natCast ((zeta2N N) ^ _), ← zpow_natCast ((zeta2N N) ^ _),
    ← zpow_mul, ← zpow_mul, ← zpow_add₀ (zeta2N_ne_zero N)]
  congr 1; ring

lemma fourierBasis_conjTranspose_mul (N : ℕ) (hN : 0 < N) :
    (fourierBasis N)ᴴ * fourierBasis N = (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ x : Fin (2 * N), (fourierBasis N)ᴴ i x * fourierBasis N x j) =
      ((2 * N : ℕ) : ℂ)⁻¹ * ∑ x : Fin (2 * N),
        (zeta2N N) ^ (((j.val : ℤ) - (i.val : ℤ)) * (x.val : ℤ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [fourierBasis_conj_apply, fourierBasis]
    calc ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * conj (omega2N N x.val) ^ i.val) *
          ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * omega2N N x.val ^ j.val)
        = ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹)) *
            (conj (omega2N N x.val) ^ i.val * omega2N N x.val ^ j.val) := by ring
      _ = ((2 * N : ℕ) : ℂ)⁻¹ * (zeta2N N) ^ (((j.val : ℤ) - (i.val : ℤ)) * (x.val : ℤ)) := by
            rw [inv_sqrt_2N_sq, zpow_conj_mul_pow]
  rw [hsum, sum_omega2N_pow_int N hN ((j.val : ℤ) - (i.val : ℤ))]
  have h2Nne : ((2 * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hij : i = j
  · subst hij; rw [sub_self, ite_eq_left (dvd_zero _), ite_eq_left rfl, inv_mul_cancel₀ h2Nne]
  · have hndvd : ¬ (((2 * N : ℕ) : ℤ) ∣ ((j.val : ℤ) - (i.val : ℤ))) := by
      rintro ⟨q, hq⟩
      have hi := i.isLt; have hj := j.isLt
      have hne : (j.val : ℤ) - (i.val : ℤ) ≠ 0 := fun h => hij (Fin.ext (by omega))
      have hlt : |(j.val : ℤ) - (i.val : ℤ)| < ((2 * N : ℕ) : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have hq0 : q = 0 := by
        by_contra hqne
        have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
        rw [hq, abs_mul, abs_of_nonneg (by positivity)] at hlt; nlinarith
      rw [hq0, mul_zero] at hq; exact hne hq
    rw [ite_eq_right hndvd, ite_eq_right hij, mul_zero]

lemma projKernel_apply (N : ℕ) (a b : Fin (2 * N)) :
    projKernel N a b = ((2 * N : ℕ) : ℂ)⁻¹ * ∑ l : Fin N,
      (omega2N N a.val) ^ l.val * (conj (omega2N N b.val)) ^ l.val := by
  change (∑ l : Fin N, fourierBasis N a l * (fourierBasis N)ᴴ l b) = _
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [fourierBasis, fourierBasis_conj_apply]
  calc ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * omega2N N a.val ^ l.val) *
        ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * conj (omega2N N b.val) ^ l.val)
      = ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹)) *
          (omega2N N a.val ^ l.val * conj (omega2N N b.val) ^ l.val) := by ring
    _ = ((2 * N : ℕ) : ℂ)⁻¹ * (omega2N N a.val ^ l.val * conj (omega2N N b.val) ^ l.val) := by
          rw [inv_sqrt_2N_sq]

lemma projKernel_diag (N : ℕ) (hN : 0 < N) (a : Fin (2 * N)) :
    projKernel N a a = (1 / 2 : ℂ) := by
  rw [projKernel_apply]
  have hterm : ∀ l : Fin N, omega2N N a.val ^ l.val * conj (omega2N N a.val) ^ l.val = 1 := fun l => by
    rw [← mul_pow, omega2N_mul_conj, one_pow]
  rw [Finset.sum_congr rfl (fun l _ => hterm l), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast; field_simp [hNc]

/-- The $\mathrm{ACUE}(N)$ DPP subset weight $\det(K_N|_{S \times S})$. -/
noncomputable def acueWeightC (N : ℕ) (S : Finset (Fin (2 * N))) : ℂ :=
  ((projKernel N).submatrix (Subtype.val : S → Fin (2 * N)) (Subtype.val : S → Fin (2 * N))).det

/-- **Theorem (Diagonal Cauchy–Binet Identity for $\mathrm{ACUE}(N)$).** -/
theorem acue_cauchy_binet_diag (N : ℕ) (d : Fin (2 * N) → ℂ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
        acueWeightC N S * ∏ a ∈ S, d a) =
      ((fourierBasis N)ᴴ * Matrix.diagonal d * fourierBasis N).det := by
  set M : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ := Matrix.diagonal d * projKernel N
  have hLHS :
      (det (1 + (X : ℂ[X]) • M.map C)).coeff N =
        ∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
          acueWeightC N S * ∏ a ∈ S, d a := by
    rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hsub : M.submatrix (Subtype.val : S → Fin (2 * N)) (Subtype.val : S → Fin (2 * N)) =
        Matrix.diagonal (fun a : S => d a.val) *
          (projKernel N).submatrix (Subtype.val : S → Fin (2 * N)) (Subtype.val : S → Fin (2 * N)) := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.submatrix_apply]
      change (Matrix.diagonal d * projKernel N) i.val j.val = d i.val * projKernel N i.val j.val
      rw [Matrix.diagonal_mul]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal, mul_comm]; congr 1; exact Finset.prod_coe_sort S d
  have hAB : (X : ℂ[X]) • M.map C =
      ((Matrix.diagonal d * fourierBasis N).map C) *
        ((X : ℂ[X]) • ((fourierBasis N)ᴴ).map C) := by
    have hM : M = (Matrix.diagonal d * fourierBasis N) * (fourierBasis N)ᴴ := by
      simp [M, projKernel, Matrix.mul_assoc]
    rw [hM, Matrix.map_mul, Matrix.mul_smul]
  have hWA : det (1 + (X : ℂ[X]) • M.map C) =
      det (1 + (X : ℂ[X]) • (((fourierBasis N)ᴴ * Matrix.diagonal d * fourierBasis N).map C)) := by
    rw [hAB, Matrix.det_one_add_mul_comm, Matrix.smul_mul, ← Matrix.map_mul, Matrix.mul_assoc]
  have hRHS :
      (det (1 + (X : ℂ[X]) • (((fourierBasis N)ᴴ * Matrix.diagonal d * fourierBasis N).map C))).coeff N =
        ((fourierBasis N)ᴴ * Matrix.diagonal d * fourierBasis N).det := by
    rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    have hpc : (Finset.univ : Finset (Fin N)).powersetCard N = {Finset.univ} := by
      ext s; simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
      have h := Finset.card_eq_iff_eq_univ s
      rwa [Fintype.card_fin] at h
    rw [hpc, Finset.sum_singleton]
    let e : (Finset.univ : Finset (Fin N)) ≃ Fin N :=
      { toFun := Subtype.val, invFun := fun x => ⟨x, mem_univ x⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact Matrix.det_submatrix_equiv_self e _
  rw [← hLHS, hWA, hRHS]

/-- **Theorem (Projection Minor = Normalized Squared Vandermonde Weight).** -/
theorem acueWeightC_eq_vandermonde {N : ℕ} (_hN : 0 < N)
    {S : Finset (Fin (2 * N))} (hS : S.card = N) :
    acueWeightC N S = (((2 * N : ℝ) ^ N)⁻¹ * vandermondeSq2N N S : ℝ) := by
  let e : Fin N ≃ S := (S.orderIsoOfFin hS).toEquiv
  have hsub_eq :
      ((projKernel N).submatrix (Subtype.val : S → Fin (2 * N)) (Subtype.val : S → Fin (2 * N))).det =
        ((projKernel N).submatrix (fun i : Fin N => (e i).val) (fun i : Fin N => (e i).val)).det :=
    (Matrix.det_submatrix_equiv_self e
      ((projKernel N).submatrix (Subtype.val : S → Fin (2 * N)) (Subtype.val : S → Fin (2 * N)))).symm
  unfold acueWeightC; rw [hsub_eq]
  set Vs : Matrix (Fin N) (Fin N) ℂ :=
    (fourierBasis N).submatrix (fun i : Fin N => (e i).val) id
  have hK : (projKernel N).submatrix (fun i : Fin N => (e i).val) (fun i : Fin N => (e i).val) =
      Vs * Vsᴴ := by
    ext i j; simp [projKernel, Vs, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hK, Matrix.det_mul, Matrix.det_conjTranspose]
  have hVs : Vs = (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) •
      Matrix.vandermonde (fun i : Fin N => omega2N N (e i).val.val) := by
    ext i j; simp [Vs, fourierBasis, Matrix.vandermonde, Matrix.smul_apply]
  rw [hVs, Matrix.det_smul, Fintype.card_fin, Matrix.det_vandermonde]
  have hscale :
      ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ N) *
        star ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ N) = (((2 * N : ℝ) ^ N)⁻¹ : ℝ) := by
    have hr : star ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ N) =
        (((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ N := by simp
    rw [hr, ← mul_pow, inv_sqrt_2N_sq, inv_pow]; push_cast; rfl
  have hprod_norm :
      (∏ i : Fin N, ∏ j ∈ Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val)) *
        star (∏ i : Fin N, ∏ j ∈ Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val)) =
      (vandermondeSq2N N S : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast; rw [norm_prod, ← Finset.prod_pow]
    have hstep1 :
        (∏ i : Fin N, (‖∏ j ∈ Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val)‖) ^ 2) =
          ∏ i : Fin N, ∏ j ∈ Ioi i, ‖omega2N N (e j).val.val - omega2N N (e i).val.val‖ ^ 2 :=
      Finset.prod_congr rfl fun i _ => by rw [norm_prod, ← Finset.prod_pow]
    rw [hstep1]
    have hreidx : vandermondeSq2N N S =
        ∏ i : Fin N, ∏ j ∈ (Finset.univ : Finset (Fin N)).erase i,
          ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖ := by
      unfold vandermondeSq2N
      symm
      refine Finset.prod_bij (fun (i : Fin N) _ => (e i).val)
        (fun i _ => (e i).property)
        (fun i₁ _ i₂ _ h => e.injective (Subtype.ext h))
        (fun a ha => ⟨e.symm ⟨a, ha⟩, mem_univ _, by simp⟩) (fun i _ => ?_)
      refine Finset.prod_bij (fun (j : Fin N) _ => (e j).val) ?_
        (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)
      · intro j hj; rw [mem_erase] at hj ⊢
        exact ⟨fun h => hj.1 (e.injective (Subtype.ext h)), (e j).property⟩
      · intro b hb; rw [mem_erase] at hb
        refine ⟨e.symm ⟨b, hb.2⟩, mem_erase.mpr ⟨fun heq => hb.1 ?_, mem_univ _⟩, by simp⟩
        simpa using congrArg (fun x => (e x).val) heq
    rw [hreidx]
    have hsplit_pair :
        (∏ i : Fin N, ∏ j ∈ (Finset.univ : Finset (Fin N)).erase i,
          ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖) =
        (∏ i : Fin N, ∏ j ∈ Iio i, ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖) *
        (∏ i : Fin N, ∏ j ∈ Ioi i, ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hdisj : Disjoint (Iio i) (Ioi i) :=
        Finset.disjoint_left.mpr fun x h1 h2 => lt_asymm (mem_Iio.mp h1) (mem_Ioi.mp h2)
      have hunion : Iio i ∪ Ioi i = (Finset.univ : Finset (Fin N)).erase i := by
        ext x; simp only [mem_union, mem_Iio, mem_Ioi, mem_erase, mem_univ, and_true]
        exact ne_iff_lt_or_gt.symm
      rw [← Finset.prod_union hdisj, hunion]
    rw [hsplit_pair]
    have hswap :
        (∏ i : Fin N, ∏ j ∈ Iio i, ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖) =
        ∏ i : Fin N, ∏ j ∈ Ioi i, ‖omega2N N (e j).val.val - omega2N N (e i).val.val‖ := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp; simp only [mem_sigma, mem_univ, mem_Iio, mem_Ioi, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; rw [h.1, h.2]
      · intro q hq; simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hq
        exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
    have hrev :
        (∏ i : Fin N, ∏ j ∈ Ioi i, ‖omega2N N (e i).val.val - omega2N N (e j).val.val‖) =
        ∏ i : Fin N, ∏ j ∈ Ioi i, ‖omega2N N (e j).val.val - omega2N N (e i).val.val‖ :=
      Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => norm_sub_rev _ _
    rw [hswap, hrev, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => by ring
  rw [star_mul]
  calc ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ N *
          ∏ i : Fin N, ∏ j ∈ Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val)) *
        (star (∏ i : Fin N, ∏ j ∈ Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val)) *
          star ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ N))
      = ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ N * star ((((Real.sqrt (2 * N) : ℝ) : ℂ)⁻¹) ^ N)) *
        ((∏ i : Fin N, ∏ j ∈ Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val)) *
          star (∏ i : Fin N, ∏ j ∈ Ioi i, (omega2N N (e j).val.val - omega2N N (e i).val.val))) := by ring
    _ = (((2 * N : ℝ) ^ N)⁻¹ : ℝ) * (vandermondeSq2N N S : ℂ) := by rw [hscale, hprod_norm]
    _ = (((2 * N : ℝ) ^ N)⁻¹ * vandermondeSq2N N S : ℝ) := by push_cast; rfl

/-- Real $\mathrm{ACUE}(N)$ probability mass function $\mathbb{P}_{\mathrm{ACUE}(N)}(S) = (2N)^{-N} W(S)$. -/
noncomputable def acueProb (N : ℕ) (S : Finset (Fin (2 * N))) : ℝ :=
  ((2 * N : ℝ) ^ N)⁻¹ * vandermondeSq2N N S

lemma acueProb_compl {N : ℕ} (hN : 0 < N) {S : Finset (Fin (2 * N))} (hS : S.card = N) :
    acueProb N Sᶜ = acueProb N S := by unfold acueProb; rw [vandermondeSq2N_compl hN hS]

lemma acueProb_nonneg (N : ℕ) (S : Finset (Fin (2 * N))) : 0 ≤ acueProb N S := by
  unfold acueProb vandermondeSq2N
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity) N))
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)

lemma acueProb_sum_eq_one {N : ℕ} (hN : 0 < N) :
    (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N, acueProb N S) = 1 := by
  have h := acue_cauchy_binet_diag N (fun _ => (1 : ℂ))
  simp only [Finset.prod_const_one, mul_one, Matrix.diagonal_one, Matrix.mul_one,
    fourierBasis_conjTranspose_mul N hN, Matrix.det_one] at h
  have hcast :
      (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N, (acueProb N S : ℂ)) = 1 := by
    rw [← h]
    exact Finset.sum_congr rfl fun S hS =>
      (acueWeightC_eq_vandermonde hN (mem_powersetCard.mp hS).2).symm
  exact_mod_cast hcast

lemma acue_binet_prob {N : ℕ} (hN : 0 < N) (d : Fin (2 * N) → ℂ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
      (acueProb N S : ℂ) * ∏ x ∈ S, d x) =
    ((fourierBasis N)ᴴ * Matrix.diagonal d * fourierBasis N).det := by
  rw [← acue_cauchy_binet_diag N d]
  exact Finset.sum_congr rfl fun S hS => by
    rw [acueWeightC_eq_vandermonde hN (mem_powersetCard.mp hS).2]; rfl

lemma vhdv_entry (N : ℕ) (d : Fin (2 * N) → ℂ) (i j : Fin N) :
    ((fourierBasis N)ᴴ * Matrix.diagonal d * fourierBasis N) i j =
      ∑ x : Fin (2 * N), (fourierBasis N)ᴴ i x * d x * fourierBasis N x j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diagonal_mul]; ring

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Witness 1: Vandermonde particle–hole symmetry on $S_{\mathrm{arc}}(2) = \{0, 1\} \subset \mathrm{Fin}(4)$. -/
example :
    vandermondeSq2N 2 ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 4))ᶜ =
      vandermondeSq2N 2 ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 4)) :=
  vandermondeSq2N_compl (N := 2) (by decide) (by decide)

/-- Witness 2: $\mathrm{ACUE}(2)$ probabilities sum to $1$. -/
example : (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, acueProb 2 S) = 1 :=
  acueProb_sum_eq_one (N := 2) (by decide)

end ZeroHardGapAH
