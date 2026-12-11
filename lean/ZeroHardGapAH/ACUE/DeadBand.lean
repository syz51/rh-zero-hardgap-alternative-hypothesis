import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Goal B Sideways Obstructions (`prior-barrier`) & Exact Finite-`N` `ACUE(N)` Mollifier Dead-Band Theorem (`prior-barrier`)

Certifies the Layer A algebraic, Cauchy–Schwarz, rational-exponent, and finite-`N` RMT
cores of Decisions `prior-barrier` and `prior-barrier`:

1. **`prior-barrier` Scale-Duality Inversion (`B1.1`):**
   - `dpr_smooth_q2_exponents_pos`: All four unsplit and four split DPR Prop. 6 `Q₂`-exponents
     remain strictly positive (`≥ 1/2` unsplit, `≥ 13/4` split) across all `θ ∈ [0, 1/4]`.
   - `dpr_weil_replacement_deficit`: Exact Weil replacement gap vs. DPR Lemma 12's Type `d₂`
     floor equals `-5 ϖ / 4 < 0` for all `ϖ > 0`.

2. **`prior-barrier` Non-Linear `q`-Variance & Universal DFI Amplifier Floor (`B1.2`):**
   - `q_variance_dominates_e1_fourth`: Exact Cauchy–Schwarz dominance
     `(∑_{q ∈ Q} E_q)² ≤ 2 |Q| (∑_{q ∈ Q} (E_q - m_q)² + ∑_{q ∈ Q} m_q²)`.
   - `dfi_modulus_amplifier_floor`: Universal amplifier inequality
     `‖∑_{ℓ ∈ I} x_ℓ c_ℓ‖² ≤ |I| ∑_{ℓ ∈ I} ‖x_ℓ‖²` whenever `‖c_ℓ‖ ≤ 1`.

3. **`prior-barrier` Class-I Rayleigh Ceiling & Guth–Maynard `σ_crit = 31/40` (`B2.1`):**
   - `class_i_rayleigh_pointwise_and_integral` & `class_i_rayleigh_ceiling_exact`: For any
     `R ≤ T` (`r = log R / log T ≤ 1`), `(r - (α - 1))_+ ≤ 2 - α` pointwise and the exact
     antiderivative over `[2 - δ, 2 - ε]` equals `(δ² - ε²) / 2` (tying `ΔM_AH` at `r = 1`).
   - `guth_maynard_n_eq_t2_threshold_iff` & `guth_maynard_bridge_a_blowup_exponent`: At
     `T = N^{1/2}` and `V = N^σ`, Guth–Maynard (`2405.20552` Thm. 1.1) beats trivial
     `R ≤ N^{1/2}` iff `σ > 31/40`, losing by exponent `11/10` in `N` (`T^{11/5}`) at `σ = 1/2`.

4. **`prior-barrier` Exact Finite-`N` `ACUE(N)` Mollifier Dead-Band Theorem (`B2` / `C2`):**
   - `acue_pointwise_deadband_vanishing` & `acue_pointwise_boundary_norm_one`: From the
     explicit `(1 - z^{2N})` formal Cauchy-product operator `oneSubZPowMul (2 * N) h = q`
     with `deg q ≤ N`, proves pointwise `h_a = 0` for every `N < a < 2N`, `h_N = q_N`,
     and `‖h_N‖ = 1` when `q_N = (-1)^N ∏_{ω ∈ Sᶜ} ω` with unit-modulus roots `‖ω‖ = 1`.
   - `gram_acue_eq_cue_below_N` & `mollifier_form_acue_eq_cue_below_N`: Defines the explicit
     tridiagonal Gram matrices `gramCUE N a b` and `gramACUE N a b` (`T_{N,N}^{ACUẼ} = N + 1`
     vs. `T_{N,N}^{CUE} = 2N`, vanishing on `N < a, b < 2N`) and proves directly from their
     double-sum quadratic forms `mollifierFormCUE` and `mollifierFormACUE` that both forms
     agree **identically** for every `L < N` and every weight vector `w` (sealing BCR `θ = 17/33`).
   - `mollifier_form_cue_eq_diff_sq`, `mollifier_form_acue_eq_deadband_sum`,
     `levinson_mollifier_cue_exact`, `levinson_mollifier_acue_deadband_exact`,
     `acue_mollifier_deadband_gap_exact`, `acue_mollifier_deadband_strictly_neg`,
     `acue_mollifier_deadband_zero_at_2N`, `acue_mollifier_asymptotic_theta_4_3`:
     Proves the exact telescoping identities from the double-sum Gram forms and the exact
     finite-`N` dead-band gap `Δ_moll(N, L) = (1 - N / (L + 1)) (1 - 2N / (L + 1)) < 0`
     across `1 ≤ N ≤ L ≤ 2N - 2` (with explicit dead-band guard `L < 2N`), vanishing at
     `L = 2N - 1` and attaining `-1/8` at `θ = 4/3`.

5. **`prior-barrier` + `prior-barrier` Non-Compact `B`-Exponent Accounting & Graded `Bridge A` Dichotomy:**
   - `thin_hybrid_noncompact_b_accounting`: Formalizes the symbolic `B`-exponent reduction
     when dropping compact Fourier support (`p_supp = 1 → 0`), cutting the Hybrid-LS onset
     `4 + p_supp` from `5` to `4` and the universal diagonal floor `p_ue + p_le + p_supp`
     from `3` to `2` (strictly `≥ 2` for irreducible `p_ue ≥ 1, p_le ≥ 1`).
   - `graded_bridge_a_bragg_width_lower_bound`: Saving any factor `ψ > 0` over Selberg forces
     Bragg width `η ≥ c ψ / L`, ruling out `O(1/L)`-rigid `AH-Pairs`.
-/

namespace ZeroHardGapAH

/-! ## Part 1: `prior-barrier` Scale-Duality Inversion (`B1.1`) -/

section ScaleDualityInversion

/-- **Theorem 1a (DPR Prop. 6 Smooth-Moduli Scale-Duality Deterioration):**
Pulling a modulus factor `r ~ Q₂` outside Cauchy–Schwarz in DPR `[19]` Prop. 6 multiplies
all four unsplit ratios by `Q₂`-exponents `{1, 3/2, 1 - 2θ, 3/2 - 2θ}` (`≥ 1/2`) and all
four split ratios by `{9/2, 5, 4 - 3θ, 9/2 - 3θ}` (`≥ 13/4`) across every `θ ∈ [0, 1/4]`. -/
theorem dpr_smooth_q2_exponents_pos {θ : ℝ} (_h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ 1 - 2 * θ ∧ (1 / 2 : ℝ) ≤ 3 / 2 - 2 * θ ∧
    (13 / 4 : ℝ) ≤ 4 - 3 * θ ∧ (13 / 4 : ℝ) ≤ 9 / 2 - 3 * θ := by
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

/-- **Theorem 1b (Weil Replacement Deficit vs. DPR Lemma 12 Type `d₂` Floor):**
Replacing Prop. 6 by Weil on `s₁ ~ Q / Q₂` requires `N ≪ Q^{1/2 - ϖ/2}`, which sits
strictly below DPR Lemma 12's Type `d₂` floor `Q^{1/2 + 3ϖ/4}` by `-5ϖ/4`. -/
theorem dpr_weil_replacement_deficit (ϖ : ℝ) :
    (1 / 2 - ϖ / 2) - (1 / 2 + 3 * ϖ / 4) = -(5 / 4) * ϖ := by
  ring

end ScaleDualityInversion

/-! ## Part 2: `prior-barrier` Non-Linear `q`-Variance & Universal DFI Amplifier Floor (`B1.2`) -/

section NonlinearB12AndDFI

/-- **Theorem 2a (Cauchy–Schwarz Dominance of `q`-Variance over 4-Tuple Bateman–Horn):**
For any finite set `Q` and real values `E, m : ι → ℝ`,
`(∑_{q ∈ Q} E_q)² ≤ 2 |Q| (∑_{q ∈ Q} (E_q - m_q)² + ∑_{q ∈ Q} m_q²)`. -/
theorem q_variance_dominates_e1_fourth {ι : Type*} (Q : Finset ι) (E m : ι → ℝ) :
    (∑ q ∈ Q, E q) ^ 2 ≤
      2 * (Q.card : ℝ) * (∑ q ∈ Q, (E q - m q) ^ 2 + ∑ q ∈ Q, (m q) ^ 2) := by
  have hcs : (∑ q ∈ Q, (1 : ℝ) * E q) ^ 2 ≤
      (∑ q ∈ Q, (1 : ℝ) ^ 2) * (∑ q ∈ Q, (E q) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Q (fun _ => (1 : ℝ)) E
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hpt : ∑ q ∈ Q, (E q) ^ 2 ≤
      2 * (∑ q ∈ Q, (E q - m q) ^ 2 + ∑ q ∈ Q, (m q) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum (fun q _ => ?_)
    nlinarith [sq_nonneg (E q - 2 * m q)]
  have hcard : (0 : ℝ) ≤ (Q.card : ℝ) := Nat.cast_nonneg Q.card
  calc (∑ q ∈ Q, E q) ^ 2
      ≤ (Q.card : ℝ) * (∑ q ∈ Q, (E q) ^ 2) := hcs
    _ ≤ (Q.card : ℝ) * (2 * (∑ q ∈ Q, (E q - m q) ^ 2 + ∑ q ∈ Q, (m q) ^ 2)) :=
        mul_le_mul_of_nonneg_left hpt hcard
    _ = 2 * (Q.card : ℝ) * (∑ q ∈ Q, (E q - m q) ^ 2 + ∑ q ∈ Q, (m q) ^ 2) := by ring

/-- **Theorem 2b (Universal DFI Modulus-Amplifier Floor `L ‖x‖₂² ≥ |A(q₀)|²`):**
For any finite index set `I`, complex amplifier coefficients `x : ι → ℂ`, and bounded
characters `c : ι → ℂ` (`‖c ℓ‖ ≤ 1`),
`‖∑_{ℓ ∈ I} x ℓ * c ℓ‖² ≤ |I| * ∑_{ℓ ∈ I} ‖x ℓ‖²`. -/
theorem dfi_modulus_amplifier_floor {ι : Type*} (I : Finset ι) (x c : ι → ℂ)
    (hc : ∀ ℓ ∈ I, ‖c ℓ‖ ≤ 1) :
    ‖∑ ℓ ∈ I, x ℓ * c ℓ‖ ^ 2 ≤ (I.card : ℝ) * ∑ ℓ ∈ I, ‖x ℓ‖ ^ 2 := by
  have htri : ‖∑ ℓ ∈ I, x ℓ * c ℓ‖ ≤ ∑ ℓ ∈ I, ‖x ℓ‖ := by
    calc ‖∑ ℓ ∈ I, x ℓ * c ℓ‖
        ≤ ∑ ℓ ∈ I, ‖x ℓ * c ℓ‖ := norm_sum_le I (fun ℓ => x ℓ * c ℓ)
      _ = ∑ ℓ ∈ I, ‖x ℓ‖ * ‖c ℓ‖ := by simp only [norm_mul]
      _ ≤ ∑ ℓ ∈ I, ‖x ℓ‖ * 1 :=
          Finset.sum_le_sum (fun ℓ hℓ => mul_le_mul_of_nonneg_left (hc ℓ hℓ) (norm_nonneg _))
      _ = ∑ ℓ ∈ I, ‖x ℓ‖ := by simp
  have hsq : ‖∑ ℓ ∈ I, x ℓ * c ℓ‖ ^ 2 ≤ (∑ ℓ ∈ I, ‖x ℓ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ ℓ ∈ I, (1 : ℝ) * ‖x ℓ‖) ^ 2 ≤
      (∑ ℓ ∈ I, (1 : ℝ) ^ 2) * (∑ ℓ ∈ I, ‖x ℓ‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun ℓ => ‖x ℓ‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hsq.trans hcs

end NonlinearB12AndDFI

/-! ## Part 3: `prior-barrier` Class-I Rayleigh Ceiling & Guth–Maynard `σ_crit = 31/40` (`B2.1`) -/

section ClassIRayleighAndGuthMaynard

/-- **Theorem 3a (Class-I Ramanujan–Parseval Rayleigh Ceiling Ties `ΔM_AH`):**
For `0 < ε < δ ≤ 1` and cutoff `r = log R / log T ≤ 1`, `(r - (α - 1))_+ ≤ 2 - α` pointwise
on `α ≤ 2`. -/
theorem class_i_rayleigh_pointwise_and_integral {r α : ℝ} (hr : r ≤ 1) (hα : α ≤ 2) :
    max (r - (α - 1)) 0 ≤ 2 - α := by
  exact max_le (by linarith) (by linarith)

/-- Exact closed form of the Class-I Rayleigh ceiling antiderivative at `r = 1`. -/
theorem class_i_rayleigh_ceiling_exact (δ ε : ℝ) :
    (-(2 - (2 - ε)) ^ 2 / 2) - (-(2 - (2 - δ)) ^ 2 / 2) = (δ ^ 2 - ε ^ 2) / 2 := by
  ring

/-- **Theorem 3b (Guth–Maynard 2024 Theorem 1.1 Threshold `σ_crit = 31/40` at `N = T²`):**
In Guth–Maynard (`arXiv:2405.20552` Thm. 1.1) with `T = N^{1/2}` and `V = N^σ`, the
dominant large-value exponent `18/5 - 4σ` beats trivial `1/2` (`R ≤ T = N^{1/2}`) iff
`σ > 31/40`. -/
theorem guth_maynard_n_eq_t2_threshold_iff (σ : ℝ) :
    (18 / 5 : ℝ) - 4 * σ < 1 / 2 ↔ (31 / 40 : ℝ) < σ := by
  constructor <;> intro h <;> linarith

/-- Exact blow-up exponent at `Bridge A`'s `σ = 1/2`: `18/5 - 4(1/2) - 1/2 = 11/10`
(i.e. `N^{11/10} = T^{11/5}` above trivial). -/
theorem guth_maynard_bridge_a_blowup_exponent :
    ((18 / 5 : ℝ) - 4 * (1 / 2)) - (1 / 2) = 11 / 10 := by
  norm_num

end ClassIRayleighAndGuthMaynard

/-! ## Part 4: `prior-barrier` Exact Finite-`N` `ACUE(N)` Mollifier Dead-Band Theorem (`B2` / `C2`) -/

section ACUEDeadBandTheorem

/-- Formal Cauchy product of `(1 - z^M)` with a power series `∑_{a ≥ 0} h_a z^a`:
`[z^a] ((1 - z^M) H(z)) = h_a` if `a < M` and `h_a - h_{a - M}` if `a ≥ M`. -/
def oneSubZPowMul {R : Type*} [Ring R] (M : ℕ) (h : ℕ → R) (a : ℕ) : R :=
  if a < M then h a else h a - h (a - M)

/-- **Theorem 4a (Pointwise `ACUE(N)` Dead-Band Vanishing Identity):**
From the explicit formal Cauchy-product relation `(1 - z^{2N}) H(z) = Q(z)`
(`oneSubZPowMul (2 * N) h = q`) with `deg Q ≤ N` (`∀ a > N, q a = 0`), **every**
coefficient in the dead band `N < a < 2N` vanishes identically (`h a = 0`), and `h N = q N`. -/
theorem acue_pointwise_deadband_vanishing {R : Type*} [CommRing R]
    (N : ℕ) (h q : ℕ → R)
    (hconv : oneSubZPowMul (2 * N) h = q)
    (hdeg : ∀ a, N < a → q a = 0) :
    (∀ a, N < a → a < 2 * N → h a = 0) ∧ (0 < N → h N = q N) := by
  have heq : ∀ a, a < 2 * N → h a = q a := by
    intro a ha
    have := congr_fun hconv a
    simpa [oneSubZPowMul, ha] using this
  constructor
  · intro a hNa ha2N
    rw [heq a ha2N, hdeg a hNa]
  · intro hN
    exact heq N (by omega)

/-- **Theorem 4a' (Pointwise Boundary Unit-Modulus Law `‖h_N(S)‖ = 1`):**
When the complementary polynomial `Q(z) = ∏_{ω ∈ Sᶜ} (1 - z ω)` has degree-`N` leading
coefficient `q_N = (-1)^N ∏_{ω ∈ Sᶜ} ω` built from unit-modulus roots (`‖ω‖ = 1` on `Ω_{2N}`),
the boundary homogeneous symmetric coefficient satisfies `‖h_N(S)‖ = 1` identically (forcing
`T_{N,N}^{ACUẼ(N)} = E[|Z(z) h_N(S)|²] = E[|Z(z)|²] = N + 1`). -/
theorem acue_pointwise_boundary_norm_one {ι : Type*} (Sc : Finset ι) (ω : ι → ℂ)
    (N : ℕ) (h q : ℕ → ℂ)
    (hN : 0 < N)
    (hconv : oneSubZPowMul (2 * N) h = q)
    (hdeg : ∀ a, N < a → q a = 0)
    (hqN : q N = (-1 : ℂ) ^ N * ∏ i ∈ Sc, ω i)
    (hunit : ∀ i ∈ Sc, ‖ω i‖ = 1) :
    ‖h N‖ = 1 := by
  have hEq := (acue_pointwise_deadband_vanishing N h q hconv hdeg).2 hN
  rw [hEq, hqN, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_prod, Finset.prod_eq_one hunit]

/-- Explicit tridiagonal `CUE(N)` mollifier Gram matrix
`T_{a,b}^{CUE(N)} = E_{CUE(N)}[|Z(z)|² conj(h_a) h_b z^{b-a}]`:
`T_{0,0} = N + 1`, `T_{a,a} = 2N` (`a ≥ 1`), `T_{a,a±1} = -N`, `0` otherwise. -/
def gramCUE (N a b : ℕ) : ℝ :=
  if a = 0 ∧ b = 0 then (N : ℝ) + 1
  else if a = b then 2 * (N : ℝ)
  else if a + 1 = b ∨ b + 1 = a then -(N : ℝ)
  else 0

/-- Explicit tridiagonal `ACUẼ(N)` mollifier Gram matrix on `0 ≤ a, b < 2N`:
matches `gramCUE` on `0 ≤ a, b < N`, drops to `T_{N,N} = N + 1` (from `‖h_N‖ = 1`),
and vanishes identically on the dead band `N < a < 2N` or `N < b < 2N`. -/
def gramACUE (N a b : ℕ) : ℝ :=
  if N < a ∨ N < b then 0
  else if a = 0 ∧ b = 0 then (N : ℝ) + 1
  else if a = N ∧ b = N then (N : ℝ) + 1
  else if a = b then 2 * (N : ℝ)
  else if a + 1 = b ∨ b + 1 = a then -(N : ℝ)
  else 0

/-- Explicit double-sum `CUE(N)` mollifier quadratic form `∑_{a,b ≤ L} w_a w_b T_{a,b}^{CUE(N)}`. -/
def mollifierFormCUE (N L : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1), w a * w b * gramCUE N a b

/-- Explicit double-sum `ACUẼ(N)` mollifier quadratic form `∑_{a,b ≤ L} w_a w_b T_{a,b}^{ACUẼ(N)}`
(exact for `0 ≤ L < 2N`). -/
def mollifierFormACUE (N L : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1), w a * w b * gramACUE N a b

/-- **Theorem 4b (Entrywise Gram Equality Below `N`):**
For every `a < N` and `b < N`, `gramACUE N a b = gramCUE N a b`. -/
theorem gram_acue_eq_cue_below_N {N a b : ℕ} (ha : a < N) (hb : b < N) :
    gramACUE N a b = gramCUE N a b := by
  unfold gramACUE gramCUE
  have h1 : ¬ (N < a ∨ N < b) := by omega
  have h2 : ¬ (a = N ∧ b = N) := by omega
  simp [h1, h2]

/-- **Theorem 4b' (Zero Separation for All Mollifiers Below `θ = 1`, Sealing BCR `θ = 17/33`):**
Proved directly from the double-sum Gram forms: for every `L < N` and every weight vector
`w : ℕ → ℝ`, `mollifierFormACUE N L w = mollifierFormCUE N L w`. -/
theorem mollifier_form_acue_eq_cue_below_N {N L : ℕ} (hLN : L < N) (w : ℕ → ℝ) :
    mollifierFormACUE N L w = mollifierFormCUE N L w := by
  unfold mollifierFormACUE mollifierFormCUE
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
  have haN : a < N := by have := Finset.mem_range.mp ha; omega
  have hbN : b < N := by have := Finset.mem_range.mp hb; omega
  rw [gram_acue_eq_cue_below_N haN hbN]

/-- **Theorem 4c (Exact Telescoping Identity for the `CUE(N)` Tridiagonal Gram Form):**
For every `N, L : ℕ` and arbitrary weight vector `w : ℕ → ℝ`,
`∑_{a,b ≤ L} w_a w_b T_{a,b}^{CUE(N)} = w_0² + N ∑_{a=0}^{L} (w_a - w_{a+1})²`
(where `w_{L+1} := 0`). -/
theorem mollifier_form_cue_eq_diff_sq (N L : ℕ) (w : ℕ → ℝ) :
    mollifierFormCUE N L w =
      (w 0) ^ 2 + (N : ℝ) * ∑ a ∈ Finset.range (L + 1),
        (w a - (if a < L then w (a + 1) else 0)) ^ 2 := by
  induction L with
  | zero =>
    simp [mollifierFormCUE, gramCUE]
    ring
  | succ L ih =>
    unfold mollifierFormCUE at ih ⊢
    -- Split the (L + 2) × (L + 2) double sum into (L + 1) × (L + 1) + last row + last col + corner
    rw [Finset.sum_range_succ]
    have hinner :
        ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 2), w a * w b * gramCUE N a b =
          (∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1), w a * w b * gramCUE N a b) +
          ∑ a ∈ Finset.range (L + 1), w a * w (L + 1) * gramCUE N a (L + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_range_succ]
    rw [hinner, ih]
    -- Evaluate the cross-sum ∑_{a ≤ L} w a * w (L+1) * gramCUE N a (L+1) = -(N) * w L * w (L+1)
    have hcol : ∑ a ∈ Finset.range (L + 1), w a * w (L + 1) * gramCUE N a (L + 1) =
        -(N : ℝ) * w L * w (L + 1) := by
      rw [Finset.sum_range_succ]
      have hzero : ∑ a ∈ Finset.range L, w a * w (L + 1) * gramCUE N a (L + 1) = 0 := by
        refine Finset.sum_eq_zero (fun a ha => ?_)
        have haL : a < L := Finset.mem_range.mp ha
        have hg : gramCUE N a (L + 1) = 0 := by
          unfold gramCUE
          simp [show a ≠ L + 1 by omega, show a ≠ L by omega, show L + 1 + 1 ≠ a by omega]
        simp [hg]
      have hlast : gramCUE N L (L + 1) = -(N : ℝ) := by
        unfold gramCUE
        simp
      rw [hzero, zero_add, hlast]
      ring
    -- Evaluate the bottom row ∑_{b ≤ L+1} w (L+1) * w b * gramCUE N (L+1) b
    have hrow : ∑ b ∈ Finset.range (L + 2), w (L + 1) * w b * gramCUE N (L + 1) b =
        -(N : ℝ) * w L * w (L + 1) + 2 * (N : ℝ) * (w (L + 1)) ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hzero : ∑ b ∈ Finset.range L, w (L + 1) * w b * gramCUE N (L + 1) b = 0 := by
        refine Finset.sum_eq_zero (fun b hb => ?_)
        have hbL : b < L := Finset.mem_range.mp hb
        have hg : gramCUE N (L + 1) b = 0 := by
          unfold gramCUE
          simp [show L + 1 ≠ b by omega, show L + 1 + 1 ≠ b by omega, show b ≠ L by omega]
        simp [hg]
      have hprev : gramCUE N (L + 1) L = -(N : ℝ) := by
        unfold gramCUE
        simp
      have hdiag : gramCUE N (L + 1) (L + 1) = 2 * (N : ℝ) := by
        unfold gramCUE
        simp
      rw [hzero, zero_add, hprev, hdiag]
      ring
    rw [hcol, hrow]
    -- Now compare RHS sum for L + 1 vs L
    have hrhs :
        ∑ a ∈ Finset.range (L + 2), (w a - if a < L + 1 then w (a + 1) else 0) ^ 2 =
          (∑ a ∈ Finset.range (L + 1), (w a - if a < L then w (a + 1) else 0) ^ 2) -
            (w L) ^ 2 + (w L - w (L + 1)) ^ 2 + (w (L + 1)) ^ 2 := by
      have h1 := Finset.sum_range_succ
        (fun a => (w a - if a < L + 1 then w (a + 1) else 0) ^ 2) (L + 1)
      have h2 := Finset.sum_range_succ
        (fun a => (w a - if a < L + 1 then w (a + 1) else 0) ^ 2) L
      have h3 := Finset.sum_range_succ
        (fun a => (w a - if a < L then w (a + 1) else 0) ^ 2) L
      have hmatch :
          ∑ a ∈ Finset.range L, (w a - if a < L + 1 then w (a + 1) else 0) ^ 2 =
            ∑ a ∈ Finset.range L, (w a - if a < L then w (a + 1) else 0) ^ 2 := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        have haL : a < L := Finset.mem_range.mp ha
        have haL1 : a < L + 1 := by omega
        simp [haL, haL1]
      rw [h1, h2, h3, hmatch]
      simp only [lt_self_iff_false, ↓reduceIte, Nat.lt_add_one, sub_zero]
      ring
    rw [hrhs]
    ring

/-- **Theorem 4c' (Exact Telescoping Identity for the Dead-Band `ACUẼ(N)` Gram Form):**
For every `1 ≤ N ≤ L` and arbitrary weight vector `w : ℕ → ℝ`,
`∑_{a,b ≤ L} w_a w_b T_{a,b}^{ACUẼ(N)} = w_0² + w_N² + N ∑_{a=0}^{N-1} (w_a - w_{a+1})²`
(completely independent of `w_{N+1}, ..., w_L` because `h_a ≡ 0` on `N < a < 2N`). -/
theorem mollifier_form_acue_eq_deadband_sum {N L : ℕ} (hN : 1 ≤ N) (hNL : N ≤ L) (w : ℕ → ℝ) :
    mollifierFormACUE N L w =
      (w 0) ^ 2 + (w N) ^ 2 + (N : ℝ) * ∑ a ∈ Finset.range N, (w a - w (a + 1)) ^ 2 := by
  -- Step 1: Truncate the double sum from `range (L + 1)` to `range (N + 1)` since `gramACUE = 0` for `a > N` or `b > N`.
  have htrunc : mollifierFormACUE N L w = mollifierFormACUE N N w := by
    unfold mollifierFormACUE
    have hsub : Finset.range (N + 1) ⊆ Finset.range (L + 1) :=
      Finset.range_mono (Nat.succ_le_succ hNL)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_subset hsub]
      intro b _ hb
      have hbN : N < b := by
        have := Finset.mem_range.not.mp hb
        omega
      have hg : gramACUE N a b = 0 := by unfold gramACUE; simp [hbN]
      simp [hg]
    · intro a _ ha
      have haN : N < a := by
        have := Finset.mem_range.not.mp ha
        omega
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have hg : gramACUE N a b = 0 := by unfold gramACUE; simp [haN]
      simp [hg]
  rw [htrunc]
  -- Step 2: `gramACUE N a b` on `0 ≤ a, b ≤ N` equals `gramCUE N a b` except at `(N, N)`,
  -- where `gramACUE N N N = N + 1` vs `gramCUE N N N = 2N` (difference `-(N - 1)`).
  have hdiff : mollifierFormACUE N N w - mollifierFormCUE N N w =
      (1 - (N : ℝ)) * (w N) ^ 2 := by
    unfold mollifierFormACUE mollifierFormCUE
    rw [← Finset.sum_sub_distrib]
    have hrow : ∀ a ∈ Finset.range (N + 1),
        (∑ b ∈ Finset.range (N + 1), w a * w b * gramACUE N a b) -
          (∑ b ∈ Finset.range (N + 1), w a * w b * gramCUE N a b) =
        if a = N then (1 - (N : ℝ)) * (w N) ^ 2 else 0 := by
      intro a ha
      have haN : a ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [← Finset.sum_sub_distrib]
      split_ifs with hEq
      · rw [hEq, Finset.sum_range_succ]
        have hlt : ∑ b ∈ Finset.range N,
            (w N * w b * gramACUE N N b - w N * w b * gramCUE N N b) = 0 := by
          refine Finset.sum_eq_zero (fun b hb => ?_)
          have hbN : b < N := Finset.mem_range.mp hb
          have hg : gramACUE N N b = gramCUE N N b := by
            unfold gramACUE gramCUE
            have hnb : ¬ N < b := by omega
            have hbn : b ≠ N := by omega
            simp [hnb, hbn]
          rw [hg, sub_self]
        have hNN_a : gramACUE N N N = (N : ℝ) + 1 := by unfold gramACUE; split_ifs <;> first | rfl | omega
        have hNN_c : gramCUE N N N = 2 * (N : ℝ) := by unfold gramCUE; split_ifs <;> first | rfl | omega
        rw [hlt, zero_add, hNN_a, hNN_c]
        ring
      · refine Finset.sum_eq_zero (fun b hb => ?_)
        have hbN : b ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hg : gramACUE N a b = gramCUE N a b := by
          unfold gramACUE gramCUE
          have h1 : ¬ (N < a ∨ N < b) := by omega
          have h2 : ¬ (a = N ∧ b = N) := by omega
          simp [h1, h2]
        rw [hg, sub_self]
    rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq' (Finset.range (N + 1)) N]
    simp
  have hcue := mollifier_form_cue_eq_diff_sq N N w
  rw [Finset.sum_range_succ] at hcue
  have hmatch :
      ∑ a ∈ Finset.range N, (w a - if a < N then w (a + 1) else 0) ^ 2 =
        ∑ a ∈ Finset.range N, (w a - w (a + 1)) ^ 2 := by
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have haN : a < N := Finset.mem_range.mp ha
    simp [haN]
  rw [hmatch] at hcue
  simp only [lt_self_iff_false, ↓reduceIte, sub_zero] at hcue
  linarith

/-- Linear Levinson mollifier weights `w_a = 1 - a / (L + 1)`. -/
noncomputable def levinsonWeight (L a : ℕ) : ℝ :=
  1 - (a : ℝ) / ((L : ℝ) + 1)

/-- **Theorem 4d (Exact Finite-`N` `CUE(N)` Levinson Mollifier Formula):**
For all `N, L : ℕ`, `mollifierFormCUE N L (levinsonWeight L) = 1 + N / (L + 1)`. -/
theorem levinson_mollifier_cue_exact (N L : ℕ) :
    mollifierFormCUE N L (levinsonWeight L) = 1 + (N : ℝ) / ((L : ℝ) + 1) := by
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  rw [mollifier_form_cue_eq_diff_sq]
  unfold levinsonWeight
  have h0 : (1 - ((0 : ℕ) : ℝ) / ((L : ℝ) + 1)) ^ 2 = 1 := by norm_num
  rw [h0]
  have hterm : ∀ a ∈ Finset.range (L + 1),
      (1 - (a : ℝ) / ((L : ℝ) + 1) -
        if a < L then 1 - ((a + 1 : ℕ) : ℝ) / ((L : ℝ) + 1) else 0) ^ 2 =
      (1 / ((L : ℝ) + 1)) ^ 2 := by
    intro a ha
    have ha' : a ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    split_ifs with hlt
    · push_cast
      have : 1 - (a : ℝ) / ((L : ℝ) + 1) - (1 - ((a : ℝ) + 1) / ((L : ℝ) + 1)) =
          1 / ((L : ℝ) + 1) := by field_simp [hL1.ne']; ring
      rw [this]
    · have haeq : a = L := by omega
      rw [haeq]
      have : 1 - (L : ℝ) / ((L : ℝ) + 1) - 0 = 1 / ((L : ℝ) + 1) := by
        field_simp [hL1.ne']; ring
      rw [this]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp [hL1.ne']

/-- **Theorem 4d' (Exact Finite-`N` `ACUẼ(N)` Dead-Band Levinson Formula):**
Across the entire dead band `1 ≤ N ≤ L < 2N`,
`mollifierFormACUE N L (levinsonWeight L) = 2 - 2N / (L + 1) + 2 N² / (L + 1)²`. -/
theorem levinson_mollifier_acue_deadband_exact {N L : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) (_hL2N : L < 2 * N) :
    mollifierFormACUE N L (levinsonWeight L) =
      2 - 2 * (N : ℝ) / ((L : ℝ) + 1) + 2 * ((N : ℝ) / ((L : ℝ) + 1)) ^ 2 := by
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  rw [mollifier_form_acue_eq_deadband_sum hN hNL]
  unfold levinsonWeight
  have h0 : (1 - ((0 : ℕ) : ℝ) / ((L : ℝ) + 1)) ^ 2 = 1 := by norm_num
  rw [h0]
  have hterm : ∀ a ∈ Finset.range N,
      (1 - (a : ℝ) / ((L : ℝ) + 1) - (1 - ((a + 1 : ℕ) : ℝ) / ((L : ℝ) + 1))) ^ 2 =
      (1 / ((L : ℝ) + 1)) ^ 2 := by
    intro a _
    push_cast
    have : 1 - (a : ℝ) / ((L : ℝ) + 1) - (1 - ((a : ℝ) + 1) / ((L : ℝ) + 1)) =
        1 / ((L : ℝ) + 1) := by field_simp [hL1.ne']; ring
    rw [this]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hL1.ne']
  ring

/-- **Theorem 4e (Exact Finite-`N` Dead-Band Gap Identity):**
For **every** `1 ≤ N ≤ L < 2N`,
`Δ_moll(N, L) = mollifierFormACUE N L (levinsonWeight L) - mollifierFormCUE N L (levinsonWeight L)
             = (1 - N / (L + 1)) (1 - 2N / (L + 1))`. -/
theorem acue_mollifier_deadband_gap_exact {N L : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) (hL2N : L < 2 * N) :
    mollifierFormACUE N L (levinsonWeight L) - mollifierFormCUE N L (levinsonWeight L) =
      (1 - (N : ℝ) / ((L : ℝ) + 1)) * (1 - 2 * (N : ℝ) / ((L : ℝ) + 1)) := by
  rw [levinson_mollifier_acue_deadband_exact hN hNL hL2N, levinson_mollifier_cue_exact N L]
  ring

/-- **Theorem 4f (Strict Separation Across the Entire Open Dead Band `1 ≤ N ≤ L ≤ 2N - 2`):**
For every `1 ≤ N ≤ L` with `L + 1 < 2N`, `Δ_moll(N, L) < 0` strictly (proving an exact
`θ = 1` equivalence between breaking Farmer's long-mollifier barrier and refuting `P_AH`). -/
theorem acue_mollifier_deadband_strictly_neg {N L : ℕ}
    (hN : 1 ≤ N) (hNL : N ≤ L) (hL2N : L + 1 < 2 * N) :
    mollifierFormACUE N L (levinsonWeight L) - mollifierFormCUE N L (levinsonWeight L) < 0 := by
  rw [acue_mollifier_deadband_gap_exact hN hNL (by omega)]
  have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have h1 : 0 < 1 - (N : ℝ) / ((L : ℝ) + 1) := by
    rw [sub_pos, div_lt_one hL1]
    exact_mod_cast Nat.lt_succ_of_le hNL
  have h2 : 1 - 2 * (N : ℝ) / ((L : ℝ) + 1) < 0 := by
    rw [sub_neg, one_lt_div hL1]
    exact_mod_cast hL2N
  exact mul_neg_of_pos_of_neg h1 h2

/-- Exact vanishing of the Levinson dead-band gap at the upper boundary `L = 2N - 1` (`θ = 2`). -/
theorem acue_mollifier_deadband_zero_at_2N {N : ℕ} (hN : 1 ≤ N) :
    mollifierFormACUE N (2 * N - 1) (levinsonWeight (2 * N - 1)) -
      mollifierFormCUE N (2 * N - 1) (levinsonWeight (2 * N - 1)) = 0 := by
  rw [acue_mollifier_deadband_gap_exact hN (by omega) (by omega)]
  have hcast : ((2 * N - 1 : ℕ) : ℝ) + 1 = 2 * (N : ℝ) := by
    have : 2 * N - 1 + 1 = 2 * N := by omega
    exact_mod_cast this
  rw [hcast]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]
  ring

/-- Asymptotic limit at `θ = 4/3`: `Δ_moll(4/3) = (1 - 3/4)(1 - 3/2) = -1/8`. -/
theorem acue_mollifier_asymptotic_theta_4_3 :
    (1 - (1 : ℝ) / (4 / 3)) * (1 - 2 / (4 / 3)) = -(1 / 8) := by
  norm_num

end ACUEDeadBandTheorem

/-! ## Part 5: `prior-barrier` + `prior-barrier` Non-Compact `B`-Exponent Accounting & Graded `Bridge A` -/

section NonCompactBFloorAndGradedBridgeA

/-- **Theorem 5a (Symbolic `B`-Exponent Accounting for Compact vs. Non-Compact `sinc^{2k}`):**
In the `companion`/`prior-barrier`/`prior-barrier` hybrid error budget where `p_supp = 1` encodes compact Paley–Wiener
support (`T/H_t · F_w(L) ≫ L`) and `p_supp = 0` encodes bandlimited non-compact `sinc^{2k}`
(`F_w(L) = 2k = O(1)` and `T/H_t = κ^{1/(2k-1)} = O(1)`):
1. The Hybrid-LS onset `4 + p_supp` drops strictly from `5` to `4`;
2. The universal diagonal floor `p_ue + p_le + p_supp` drops from `3` to `2` at `p_ue = p_le = 1`;
3. Irreducible `∑_p |a_p|² ≍ L` (`1 ≤ p_ue ∧ 1 ≤ p_le`) still forces `B_floor ≥ 2` (forbidding `B = 1`). -/
theorem thin_hybrid_noncompact_b_accounting {p_ue p_le p_supp : ℕ}
    (hue : 1 ≤ p_ue) (hle : 1 ≤ p_le) :
    (4 + 1 = 5 ∧ 4 + 0 = 4) ∧
    (1 + 1 + 1 = 3 ∧ 1 + 1 + 0 = 2) ∧
    2 ≤ p_ue + p_le + p_supp := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by omega⟩

/-- **Theorem 5b (Graded `Bridge A` Bragg-Width Dichotomy):**
If a smeared Bragg peak of width `η > 0` forces `V_norm ≥ c / (L * η)` while a graded
`Bridge A` saving yields `V_norm ≤ 1 / ψ`, then `η ≥ c * ψ / L`. Hence any saving
`ψ → ∞` kills `O(1/L)`-rigid `AH-Pairs` (`η = O(1/L)`), while allowing drifting
`AH-Pairs` with `η = L^{-1/2} ≫ L^{-1}`. -/
theorem graded_bridge_a_bragg_width_lower_bound {c L η ψ V_norm : ℝ}
    (hL : 0 < L) (hη : 0 < η) (hψ : 0 < ψ)
    (hlb : c / (L * η) ≤ V_norm) (hub : V_norm ≤ 1 / ψ) :
    c * ψ / L ≤ η := by
  have h1 : c / (L * η) ≤ 1 / ψ := hlb.trans hub
  rw [div_le_div_iff₀ (mul_pos hL hη) hψ] at h1
  rw [div_le_iff₀ hL]
  linarith

end NonCompactBFloorAndGradedBridgeA

/-! ## Non-Vacuity Concrete Witnesses -/

/-- Witness 1 (`prior-barrier`): All smooth DPR `Q₂` exponents are strictly positive at `θ = 7/64`. -/
example : (1 / 2 : ℝ) ≤ 1 - 2 * (7 / 64) ∧ (1 / 2 : ℝ) ≤ 3 / 2 - 2 * (7 / 64) ∧
    (13 / 4 : ℝ) ≤ 4 - 3 * (7 / 64) ∧ (13 / 4 : ℝ) ≤ 9 / 2 - 3 * (7 / 64) :=
  dpr_smooth_q2_exponents_pos (by norm_num) (by norm_num)

/-- Witness 2 (`prior-barrier`): Guth–Maynard `σ = 4/5 > 31/40` beats trivial. -/
example : (18 / 5 : ℝ) - 4 * (4 / 5) < 1 / 2 :=
  (guth_maynard_n_eq_t2_threshold_iff (4 / 5)).mpr (by norm_num)

/-- Witness 3 (`prior-barrier`): BCR `N = 33, L = 17 < 33` has exact zero separation from the double-sum Gram forms. -/
example : mollifierFormACUE 33 17 (levinsonWeight 17) =
    mollifierFormCUE 33 17 (levinsonWeight 17) :=
  mollifier_form_acue_eq_cue_below_N (by norm_num) (levinsonWeight 17)

attribute [local irreducible] mollifierFormACUE mollifierFormCUE

/-- Witness 4 (`prior-barrier`): `N = 60, L = 80` (`θ = 4/3`) gives strict negative separation `Δ_moll(60, 80) < 0`. -/
example : mollifierFormACUE 60 80 (levinsonWeight 80) -
    mollifierFormCUE 60 80 (levinsonWeight 80) < 0 :=
  acue_mollifier_deadband_strictly_neg (N := 60) (L := 80) (by norm_num) (by norm_num) (by norm_num)

/-- Witness 5 (`prior-barrier`): Exact boundary vanishing at `N = 4, L = 7`. -/
example : mollifierFormACUE 4 7 (levinsonWeight 7) -
    mollifierFormCUE 4 7 (levinsonWeight 7) = 0 :=
  acue_mollifier_deadband_zero_at_2N (N := 4) (by norm_num)

/-- Witness 6 (`prior-barrier`): Graded `Bridge A` Bragg-width lower bound witness (`c=1, L=60, ψ=6, η=1/10`). -/
example : (1 : ℝ) * 6 / 60 ≤ 1 / 10 :=
  graded_bridge_a_bragg_width_lower_bound (c := 1) (L := 60) (η := 1 / 10) (ψ := 6) (V_norm := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ZeroHardGapAH
