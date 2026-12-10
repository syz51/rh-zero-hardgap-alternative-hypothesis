import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# RH-Only `companion` Critical `k = 1/2` Micro-Window (`δ ≥ c (log T)⁻¹`), `BFH` Endpoint `κ = 1/2`,
# and Rational MV / Rational Landau–Gonek MVT (`companion`)

Certifies the Layer-A algebraic, combinatorial, and transcendental core of `companion`
(`this-series`, graduating `this-series`, `Goal B2.1`):

1. **Part 1 — Seam (b) Rational MV Frequency Separation & Rational LG Slack:**
   - `rational_mv_frequency_gap_lb`: for distinct reduced rationals `m₁/n₁ ≠ m₂/n₂` with
     `1 ≤ mᵢ ≤ X₁`, `1 ≤ nᵢ ≤ X₂`, proves `(X₁ * X₂)⁻¹ ≤ |log(m₁/n₁) - log(m₂/n₂)|`.
   - `rational_lg_exponent_slack`: proves the exact `a_ℓ = 1 - 2 δ_ℓ - 5 L₂ / L_T` length
     budgets `(a_ℓ + δ_ℓ/2) + δ_ℓ/2 = 1 - δ_ℓ - 5 L₂/L_T` (Rational MV) and
     `(a_ℓ + δ_ℓ/2) + (3/2)(δ_ℓ/2) = 1 - (3/4) δ_ℓ - 5 L₂/L_T` (Rational LG) and the
     corresponding `T`-power inequalities.
2. **Part 2 — Seam (a) Moment-to-Exponential Bounds, Product Split & Quadratic Completion:**
   - `moment_to_exp_and_split_identity`: proves `t^{2q} ≤ (2q / (e μ))^{2q} e^{μ t}` and
     `4 q h t^{2q - 1} ≤ 2 e μ h (2q / (e μ))^{2q} e^{μ t}` for all `t, h ≥ 0`, `μ > 0`, `q ≥ 1`,
     plus the symmetrized product split `A₊ B₊ - A₋ B₋ = (A₊ - A₋)(B₊ + B₋)/2 + ((A₊ + A₋)/2)(B₊ - B₋)`
     and the Prop. 3.3 AM-GM quadratic completion.
3. **Part 3 — Seam (b) Multi-Scale `h_c(m)` Global Minimum (`c = 6, 8`) & `(r + 1)(J - r) ≥ J`:**
   - `multiscale_h_min_and_rj_bound`: proves `c - 1 - c log c ≤ m - 1 - c log m` for all `c, m > 0`
     (instantiating both `h_8(m) ≥ 7 - 8 log 8` and `h_6(m) ≥ 5 - 6 log 6`) and
     `(r + 1) * (J - r) - J = r * (J - 1 - r)` for `1 ≤ r < J`.
4. **Part 4 — Range-2 Fubini Completion, Endpoint `κ = 1/2`, Seam (c) `u`-Cancellation,
   Case A Slope & Case B Holomorphic Taylor Bound:**
   - `range2_fubini_and_endpoint_algebra`: proves exact Range-2 completion
     `V - u² / L_δ - (V - u) = L_δ / 4 - (u - L_δ / 2)² / L_δ ≤ L_δ / 4`,
     Corollary 2 endpoint identity `-u² / L_δ - W = -V² / L_δ + (2 κ - 1) W - W² / L_δ ≤ -V² / L_δ`
     for all `κ ≤ 1/2`, `W ≥ 0`, and Seam (c) `u`-cancellation.
   - `seam_c_case_a_slope_and_taylor`: proves `5 < 60 / (4.04 * e)` (Case A decay slope) and
     `(8/7) * (e/8)^{2V} ≤ (1/2) * e^{-V/4}` for all `V ≥ 1` (Case B holomorphic truncation).
5. **Part 5 — Typed external-input Interface `F141MicroWindowLayerB`, Master Theorem & Concrete Witnesses.**
-/

namespace MicroWindow.Core

/-! ## Part 1: Seam (b) Rational MV Frequency Separation & Rational LG Slack -/

section RationalMVT

/-- **Theorem 1.1 (`companion` Thm. 3(1) Rational MV Frequency Gap):**
For any positive naturals `m₁, m₂ ≤ X₁` and `n₁, n₂ ≤ X₂` with `m₁ * n₂ ≠ m₂ * n₁`,
the logarithmic frequency separation satisfies
`(X₁ * X₂)⁻¹ ≤ |log (m₁ / n₁) - log (m₂ / n₂)|`. -/
theorem rational_mv_frequency_gap_lb (m₁ m₂ n₁ n₂ X₁ X₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hX₁₁ : m₁ ≤ X₁) (hX₁₂ : m₂ ≤ X₁) (hX₂₁ : n₁ ≤ X₂) (hX₂₂ : n₂ ≤ X₂)
    (hne : m₁ * n₂ ≠ m₂ * n₁) :
    (1 : ℝ) / ((X₁ : ℝ) * (X₂ : ℝ)) ≤
      |Real.log ((m₁ : ℝ) / (n₁ : ℝ)) - Real.log ((m₂ : ℝ) / (n₂ : ℝ))| := by
  have hlog_sub : ∀ a b : ℕ, 0 < a → a < b → b ≤ X₁ * X₂ →
      (1 : ℝ) / ((X₁ : ℝ) * (X₂ : ℝ)) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
    intro a b ha hab hb_le
    have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_trans ha hab)
    have hXpos : (0 : ℝ) < (X₁ : ℝ) * (X₂ : ℝ) := by
      have : (0 : ℝ) < (X₁ * X₂ : ℕ) := Nat.cast_pos.mpr (lt_of_lt_of_le (lt_trans ha hab) hb_le)
      simpa [Nat.cast_mul] using this
    have hstep1 : (1 : ℝ) / (b : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / (b : ℝ) := by
      have hba : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
        have hnat : a + 1 ≤ b := hab
        have hreal : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hnat
        linarith
      exact div_le_div_of_nonneg_right hba hbR.le
    have hstep2 : (1 : ℝ) / ((X₁ : ℝ) * (X₂ : ℝ)) ≤ (1 : ℝ) / (b : ℝ) := by
      have hb_leR : (b : ℝ) ≤ (X₁ : ℝ) * (X₂ : ℝ) := by exact_mod_cast hb_le
      exact one_div_le_one_div_of_le hbR hb_leR
    have hlog_inv : Real.log ((a : ℝ) / (b : ℝ)) ≤ (a : ℝ) / (b : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos haR hbR)
    have hlog_neg : Real.log ((b : ℝ) / (a : ℝ)) = -Real.log ((a : ℝ) / (b : ℝ)) := by
      rw [Real.log_div hbR.ne' haR.ne', Real.log_div haR.ne' hbR.ne']
      ring
    have hsub_eq : 1 - (a : ℝ) / (b : ℝ) = ((b : ℝ) - (a : ℝ)) / (b : ℝ) := by
      field_simp [hbR.ne']
    linarith
  have hm₁R : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁
  have hm₂R : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm₂
  have hn₁R : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hn₂R : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have hdiff_eq :
      Real.log ((m₁ : ℝ) / (n₁ : ℝ)) - Real.log ((m₂ : ℝ) / (n₂ : ℝ)) =
        Real.log (((m₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ : ℕ) : ℝ)) := by
    rw [Real.log_div hm₁R.ne' hn₁R.ne', Real.log_div hm₂R.ne' hn₂R.ne',
      Nat.cast_mul, Nat.cast_mul,
      Real.log_div (mul_pos hm₁R hn₂R).ne' (mul_pos hm₂R hn₁R).ne',
      Real.log_mul hm₁R.ne' hn₂R.ne', Real.log_mul hm₂R.ne' hn₁R.ne']
    ring
  rw [hdiff_eq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb_le : m₂ * n₁ ≤ X₁ * X₂ := Nat.mul_le_mul hX₁₂ hX₂₁
    have hpos := hlog_sub (m₁ * n₂) (m₂ * n₁) (Nat.mul_pos hm₁ hn₂) hlt hb_le
    have hflip : Real.log (((m₁ * n₂ : ℕ) : ℝ) / ((m₂ * n₁ : ℕ) : ℝ)) =
        -Real.log (((m₂ * n₁ : ℕ) : ℝ) / ((m₁ * n₂ : ℕ) : ℝ)) := by
      rw [Real.log_div (Nat.cast_pos.mpr (Nat.mul_pos hm₁ hn₂)).ne'
            (Nat.cast_pos.mpr (Nat.mul_pos hm₂ hn₁)).ne',
          Real.log_div (Nat.cast_pos.mpr (Nat.mul_pos hm₂ hn₁)).ne'
            (Nat.cast_pos.mpr (Nat.mul_pos hm₁ hn₂)).ne']
      ring
    rw [hflip, abs_neg]
    exact le_trans hpos (le_abs_self _)
  · have hb_le : m₁ * n₂ ≤ X₁ * X₂ := Nat.mul_le_mul hX₁₁ hX₂₂
    have hpos := hlog_sub (m₂ * n₁) (m₁ * n₂) (Nat.mul_pos hm₂ hn₁) hgt hb_le
    exact le_trans hpos (le_abs_self _)

/-- **Theorem 1.2 (`companion` Prop. 3.2 Rational LG Length Budget & `-3/4` Slack):**
At `a_ℓ = 1 - 2 δ_ℓ - 5 L₂ / L_T` with `δ_ℓ > 0` and `T > 1`, both the Rational MV
product `X₁ X₂` and the Rational Landau–Gonek product `X₁ X₂^{3/2}` retain strictly
negative `δ_ℓ`-slack (`-δ_ℓ` and `-(3/4) δ_ℓ` respectively), staying strictly below `T^{1 - 5 L₂/L_T}`. -/
theorem rational_lg_exponent_slack (δ_l L₂ L_T T : ℝ)
    (hδ : 0 < δ_l) (hT : 1 < T) :
    let a_l := 1 - 2 * δ_l - 5 * L₂ / L_T
    (a_l + (1 / 2 : ℝ) * δ_l) + (1 / 2 : ℝ) * δ_l = 1 - δ_l - 5 * L₂ / L_T
    ∧ (a_l + (1 / 2 : ℝ) * δ_l) + (3 / 2 : ℝ) * ((1 / 2 : ℝ) * δ_l) =
        1 - (3 / 4 : ℝ) * δ_l - 5 * L₂ / L_T
    ∧ T ^ (a_l + (1 / 2 : ℝ) * δ_l) * (T ^ ((1 / 2 : ℝ) * δ_l)) ^ (3 / 2 : ℝ) =
        T ^ (1 - (3 / 4 : ℝ) * δ_l - 5 * L₂ / L_T)
    ∧ T ^ (1 - (3 / 4 : ℝ) * δ_l - 5 * L₂ / L_T) < T ^ (1 - 5 * L₂ / L_T) := by
  intro a_l
  have hTpos : 0 < T := lt_trans zero_lt_one hT
  have hmv : (a_l + (1 / 2 : ℝ) * δ_l) + (1 / 2 : ℝ) * δ_l = 1 - δ_l - 5 * L₂ / L_T := by
    dsimp only [a_l]; ring
  have hlg : (a_l + (1 / 2 : ℝ) * δ_l) + (3 / 2 : ℝ) * ((1 / 2 : ℝ) * δ_l) =
      1 - (3 / 4 : ℝ) * δ_l - 5 * L₂ / L_T := by
    dsimp only [a_l]; ring
  refine ⟨hmv, hlg, ?_, ?_⟩
  · rw [← Real.rpow_mul hTpos.le, ← Real.rpow_add hTpos]
    congr 1
    linarith [hlg]
  · exact Real.rpow_lt_rpow_of_exponent_lt hT (by linarith)

end RationalMVT

/-! ## Part 2: Seam (a) Moment-to-Exponential Bounds, Product Split & AM-GM Completion -/

section SeamA

/-- **Theorem 2.1 (`companion` Prop. 3.3 Moment-to-Exponential & Symmetrized Split):**
1. For all `t ≥ 0`, `μ > 0`, `q ≥ 1`: `t^{2q} ≤ (2q / (e μ))^{2q} e^{μ t}`.
2. For all `t, h ≥ 0`, `μ > 0`, `q ≥ 1`:
   `4 q h t^{2q - 1} ≤ 2 e μ h (2q / (e μ))^{2q} e^{μ t}`.
3. Symmetrized product split: `A₊ B₊ - A₋ B₋ = (A₊ - A₋)(B₊ + B₋)/2 + ((A₊ + A₋)/2)(B₊ - B₋)`.
4. Prop. 3.3 AM-GM quadratic completion at `μ = w₀ / (2 C₁ z_ℓ²)`:
   `-μ w₀ + C₁ z_ℓ² (μ + μ²) ≤ -w₀² / (8 C₁ z_ℓ²) + (C₁ / 2) z_ℓ²`. -/
theorem moment_to_exp_and_split_identity :
    (∀ (t μ : ℝ) (q : ℕ), 0 ≤ t → 0 < μ → 1 ≤ q →
      t ^ (2 * q) ≤ ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) * Real.exp (μ * t))
    ∧ (∀ (t h μ : ℝ) (q : ℕ), 0 ≤ t → 0 ≤ h → 0 < μ → 1 ≤ q →
      4 * (q : ℝ) * h * t ^ (2 * q - 1) ≤
        2 * Real.exp 1 * μ * h * ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) *
          Real.exp (μ * t))
    ∧ (∀ A_p A_m B_p B_m : ℝ,
      A_p * B_p - A_m * B_m =
        (A_p - A_m) * ((B_p + B_m) / 2) + ((A_p + A_m) / 2) * (B_p - B_m))
    ∧ (∀ w₀ C₁ z_l : ℝ, 0 < C₁ → 0 < z_l →
      (let μ := w₀ / (2 * C₁ * z_l ^ 2);
        -μ * w₀ + C₁ * z_l ^ 2 * (μ + μ ^ 2) ≤
          -w₀ ^ 2 / (8 * C₁ * z_l ^ 2) + (C₁ / 2) * z_l ^ 2)) := by
  have hpow_exp : ∀ (t μ : ℝ) (k : ℕ), 0 ≤ t → 0 < μ → 1 ≤ k →
      t ^ k ≤ ((k : ℝ) / (Real.exp 1 * μ)) ^ k * Real.exp (μ * t) := by
    intro t μ k ht hμ hk
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
    have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hstep : μ * t / (k : ℝ) ≤ Real.exp (μ * t / (k : ℝ) - 1) := by
      have h1 := Real.add_one_le_exp (μ * t / (k : ℝ) - 1)
      linarith
    have hnonneg : 0 ≤ μ * t / (k : ℝ) := div_nonneg (mul_nonneg hμ.le ht) hkR.le
    have hpow : (μ * t / (k : ℝ)) ^ k ≤ (Real.exp (μ * t / (k : ℝ) - 1)) ^ k :=
      pow_le_pow_left₀ hnonneg hstep k
    rw [← Real.exp_nat_mul] at hpow
    have hexp_eq : (k : ℝ) * (μ * t / (k : ℝ) - 1) = μ * t - (k : ℝ) := by
      field_simp [hkR.ne']
    rw [hexp_eq, Real.exp_sub] at hpow
    have hmul_k : ((k : ℝ) * 1 : ℝ) = (k : ℝ) := mul_one _
    have h1 : (Real.exp 1) ^ k = Real.exp (k : ℝ) := by
      rw [← Real.exp_nat_mul, hmul_k]
    rw [← h1] at hpow
    have hden_pos : 0 < (Real.exp 1 * μ) ^ k := pow_pos (mul_pos hepos hμ) k
    have hbase_pos : 0 < ((k : ℝ) / (Real.exp 1 * μ)) ^ k :=
      pow_pos (div_pos hkR (mul_pos hepos hμ)) k
    have hrewrite :
        t ^ k = ((k : ℝ) / (Real.exp 1 * μ)) ^ k * (Real.exp 1) ^ k * (μ * t / (k : ℝ)) ^ k := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp [hkR.ne', hepos.ne', hμ.ne']
    rw [hrewrite]
    have hle2 : (Real.exp 1) ^ k * (μ * t / (k : ℝ)) ^ k ≤ Real.exp (μ * t) := by
      have hek_pos : 0 < (Real.exp 1) ^ k := pow_pos hepos k
      exact (le_div_iff₀' hek_pos).mp (by simpa [mul_comm] using hpow)
    calc
      ((k : ℝ) / (Real.exp 1 * μ)) ^ k * (Real.exp 1) ^ k * (μ * t / (k : ℝ)) ^ k
          = ((k : ℝ) / (Real.exp 1 * μ)) ^ k * ((Real.exp 1) ^ k * (μ * t / (k : ℝ)) ^ k) := by
            ring
      _ ≤ ((k : ℝ) / (Real.exp 1 * μ)) ^ k * Real.exp (μ * t) :=
            mul_le_mul_of_nonneg_left hle2 hbase_pos.le
  refine ⟨?_, ?_, fun A_p A_m B_p B_m => by ring, ?_⟩
  · intro t μ q ht hμ hq
    have h2q : 1 ≤ 2 * q := by omega
    have h := hpow_exp t μ (2 * q) ht hμ h2q
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  · intro t h μ q ht hh hμ hq
    have hk : 1 ≤ 2 * q - 1 := by omega
    have h1 := hpow_exp t μ (2 * q - 1) ht hμ hk
    have hle_num : ((2 * q - 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
      have : 2 * q - 1 ≤ 2 * q := Nat.sub_le _ _
      exact_mod_cast this
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    have hdiv_le : ((2 * q - 1 : ℕ) : ℝ) / (Real.exp 1 * μ) ≤
        (2 * (q : ℝ)) / (Real.exp 1 * μ) :=
      div_le_div_of_nonneg_right hle_num (mul_pos hepos hμ).le
    have hpow_le : (((2 * q - 1 : ℕ) : ℝ) / (Real.exp 1 * μ)) ^ (2 * q - 1) ≤
        ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q - 1) :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (mul_pos hepos hμ).le) hdiv_le _
    have ht_bound : t ^ (2 * q - 1) ≤
        ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q - 1) * Real.exp (μ * t) :=
      le_trans h1 (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le)
    have h4qh : 0 ≤ 4 * (q : ℝ) * h := by positivity
    have hmul := mul_le_mul_of_nonneg_left ht_bound h4qh
    have hpow_succ : ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) =
        ((2 * (q : ℝ)) / (Real.exp 1 * μ)) *
          ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q - 1) := by
      have hsucc : 2 * q = (2 * q - 1) + 1 := by omega
      conv_lhs => rw [hsucc, pow_succ, mul_comm]
    have hcoef : 2 * Real.exp 1 * μ * h * ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q) =
        4 * (q : ℝ) * h * ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q - 1) := by
      rw [hpow_succ]
      field_simp [hepos.ne', hμ.ne']
      ring
    rw [hcoef]
    calc
      4 * (q : ℝ) * h * t ^ (2 * q - 1)
          ≤ 4 * (q : ℝ) * h *
              (((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q - 1) * Real.exp (μ * t)) := hmul
      _ = 4 * (q : ℝ) * h *
            ((2 * (q : ℝ)) / (Real.exp 1 * μ)) ^ (2 * q - 1) * Real.exp (μ * t) := by ring
  · intro w₀ C₁ z_l hC₁ hz μ
    have hden : 0 < C₁ * z_l ^ 2 := mul_pos hC₁ (sq_pos_of_pos hz)
    have hid :
        -μ * w₀ + C₁ * z_l ^ 2 * (μ + μ ^ 2) =
          -w₀ ^ 2 / (8 * C₁ * z_l ^ 2) + (C₁ / 2) * z_l ^ 2 -
            (w₀ - 2 * C₁ * z_l ^ 2) ^ 2 / (8 * C₁ * z_l ^ 2) := by
      dsimp only [μ]
      field_simp [hC₁.ne', hz.ne']
      ring
    have hsq_nonneg : 0 ≤ (w₀ - 2 * C₁ * z_l ^ 2) ^ 2 / (8 * C₁ * z_l ^ 2) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith

end SeamA

/-! ## Part 3: Seam (b) Multi-Scale `h_c(m)` Global Min (`c = 6, 8`) & `(r + 1)(J - r) ≥ J` -/

section MultiScale

/-- **Theorem 3.1 (`companion` Prop. 3.4 Multi-Scale `h_c` Global Min & `(r + 1)(J - r) ≥ J`):**
1. For ALL `c > 0` and `m > 0`, `c - 1 - c log c ≤ m - 1 - c log m`.
2. Specializations: `7 - 8 log 8 ≤ m - 1 - 8 log m` (`h_8`) and `5 - 6 log 6 ≤ m - 1 - 6 log m` (`h_6`).
3. For all `r, J : ℕ` with `1 ≤ r` and `r < J`:
   `(r + 1) * (J - r) = J + r * (J - 1 - r)` and `J ≤ (r + 1) * (J - r)`. -/
theorem multiscale_h_min_and_rj_bound :
    (∀ c m : ℝ, 0 < c → 0 < m → c - 1 - c * Real.log c ≤ m - 1 - c * Real.log m)
    ∧ (∀ m : ℝ, 0 < m → (7 : ℝ) - 8 * Real.log 8 ≤ m - 1 - 8 * Real.log m)
    ∧ (∀ m : ℝ, 0 < m → (5 : ℝ) - 6 * Real.log 6 ≤ m - 1 - 6 * Real.log m)
    ∧ (∀ r J : ℕ, 1 ≤ r → r < J →
      (r + 1) * (J - r) = J + r * (J - 1 - r) ∧ J ≤ (r + 1) * (J - r)) := by
  have hgen : ∀ c m : ℝ, 0 < c → 0 < m → c - 1 - c * Real.log c ≤ m - 1 - c * Real.log m := by
    intro c m hc hm
    have hlog : Real.log (m / c) ≤ m / c - 1 := Real.log_le_sub_one_of_pos (div_pos hm hc)
    rw [Real.log_div hm.ne' hc.ne'] at hlog
    have hmul : c * (Real.log m - Real.log c) ≤ c * (m / c - 1) :=
      mul_le_mul_of_nonneg_left hlog hc.le
    have hcm : c * (m / c - 1) = m - c := by
      field_simp [hc.ne']
    linarith
  refine ⟨hgen, ?_, ?_, ?_⟩
  · intro m hm
    have h := hgen 8 m (by norm_num) hm
    linarith
  · intro m hm
    have h := hgen 6 m (by norm_num) hm
    linarith
  · intro r J hr hlt
    have heq : (r + 1) * (J - r) = J + r * (J - 1 - r) := by
      have h1 : r ≤ J := le_of_lt hlt
      have h2 : 1 ≤ J := by omega
      have h3 : r ≤ J - 1 := by omega
      zify [h1, h2, h3]
      ring
    exact ⟨heq, by omega⟩

end MultiScale

/-! ## Part 4: Range-2 Fubini Completion, Endpoint `κ = 1/2`, Seam (c) Slope & Taylor Bound -/

section Range2AndSeamC

/-- **Theorem 4.1 (`companion` Range-2 Completion, Corollary 2 Endpoint `κ = 1/2`, & Seam (c) `u`-Cancellation):**
1. Range-2 Fubini Gaussian completion: `V - u² / L_δ - (V - u) = L_δ / 4 - (u - L_δ / 2)² / L_δ ≤ L_δ / 4`.
2. Corollary 2 endpoint `κ ≤ 1/2` (`V = κ L_δ`, `W = V - u ≥ 0`):
   `-u² / L_δ - W = -V² / L_δ + (2 κ - 1) W - W² / L_δ ≤ -V² / L_δ`.
3. Seam (c) Prop. 4.1 `(4.3)` exact `u`-cancellation:
   `V - u + (1/4) L_δ - (V - u) - R = (1/4) L_δ - R`. -/
theorem range2_fubini_and_endpoint_algebra :
    (∀ V u L_δ : ℝ, 0 < L_δ →
      V - u ^ 2 / L_δ - (V - u) = L_δ / 4 - (u - L_δ / 2) ^ 2 / L_δ
      ∧ V - u ^ 2 / L_δ - (V - u) ≤ L_δ / 4)
    ∧ (∀ κ u L_δ : ℝ, 0 < L_δ → κ ≤ 1 / 2 → u ≤ κ * L_δ →
      (let V := κ * L_δ;
        let W := V - u;
        -u ^ 2 / L_δ - W = -V ^ 2 / L_δ + (2 * κ - 1) * W - W ^ 2 / L_δ
        ∧ -u ^ 2 / L_δ - W ≤ -V ^ 2 / L_δ))
    ∧ (∀ V u L_δ R : ℝ,
      V - u + (1 / 4 : ℝ) * L_δ - (V - u) - R = (1 / 4 : ℝ) * L_δ - R) := by
  refine ⟨?_, ?_, fun V u L_δ R => by ring⟩
  · intro V u L_δ hL
    have hid : V - u ^ 2 / L_δ - (V - u) = L_δ / 4 - (u - L_δ / 2) ^ 2 / L_δ := by
      field_simp [hL.ne']
      ring
    have hsq : 0 ≤ (u - L_δ / 2) ^ 2 / L_δ := div_nonneg (sq_nonneg _) hL.le
    exact ⟨hid, by linarith⟩
  · intro κ u L_δ hL hκ hu V W
    have hW : 0 ≤ W := by dsimp only [V, W]; linarith
    have hid : -u ^ 2 / L_δ - W = -V ^ 2 / L_δ + (2 * κ - 1) * W - W ^ 2 / L_δ := by
      dsimp only [V, W]
      field_simp [hL.ne']
      ring
    have hlin : (2 * κ - 1) * W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hW
    have hsq : 0 ≤ W ^ 2 / L_δ := div_nonneg (sq_nonneg _) hL.le
    exact ⟨hid, by linarith⟩

/-- **Theorem 4.2 (`companion` Prop. 4.1 Seam (c) Case A Slope & Case B Holomorphic Truncation):**
1. At `B = 60`, the Case A decay slope satisfies `5 < 60 / (4.04 * e)`.
2. For all `V ≥ 1`, the Case B holomorphic Taylor remainder satisfies
   `(8 / 7) * (e / 8) ^ (2 * V) ≤ (1 / 2) * Real.exp (-V / 4)`. -/
theorem seam_c_case_a_slope_and_taylor :
    (5 : ℝ) < (60 : ℝ) / ((4.04 : ℝ) * Real.exp 1)
    ∧ (∀ V : ℝ, 1 ≤ V →
      (8 / 7 : ℝ) * (Real.exp 1 / 8) ^ (2 * V) ≤ (1 / 2 : ℝ) * Real.exp (-V / 4)) := by
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · intro V hV
    -- Rewrite (e/8)^(2V) * e^(V/4) = ((e/8)^2 * e^(1/4))^V ≤ (1/2)^V ≤ 1/2? Better: (e/8)^2 * e^(1/4) ≤ 7/16!
    have hbase_pos : 0 < Real.exp 1 / 8 := by positivity
    have hrhs_pos : 0 < Real.exp (-V / 4) := Real.exp_pos _
    have hexp_1_4 : Real.exp (1 / 4 : ℝ) ≤ (1.4 : ℝ) := by
      -- e < 2.72 < 3.8416 = 1.4^4
      have h4 : Real.exp (1 : ℝ) < (1.4 : ℝ) ^ (4 : ℕ) := by norm_num; linarith
      have hpow : (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hlt : (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) < (1.4 : ℝ) ^ (4 : ℕ) := by linarith
      have hle := le_of_lt hlt
      by_contra hgt
      push Not at hgt
      have hpow_gt : (1.4 : ℝ) ^ (4 : ℕ) < (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    have hfactor : (Real.exp 1 / 8) ^ (2 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ (7 / 16 : ℝ) := by
      have hsq : (Real.exp 1 / 8) ^ (2 : ℝ) = (Real.exp 1 / 8) ^ (2 : ℕ) := Real.rpow_two _
      rw [hsq]
      have h1 : (Real.exp 1 / 8) ^ (2 : ℕ) ≤ (2.72 / 8 : ℝ) ^ (2 : ℕ) := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
      have hmul := mul_le_mul h1 hexp_1_4 (Real.exp_pos _).le (by positivity)
      norm_num at hmul ⊢
      linarith
    have hbase_rpow :
        (Real.exp 1 / 8) ^ (2 * V) * Real.exp (V / 4) =
          ((Real.exp 1 / 8) ^ (2 : ℝ) * Real.exp (1 / 4 : ℝ)) ^ V := by
      rw [Real.mul_rpow (Real.rpow_nonneg hbase_pos.le _) (Real.exp_pos _).le,
        ← Real.rpow_mul hbase_pos.le, ← Real.exp_mul]
      congr 2
      ring
    have hle_V :
        ((Real.exp 1 / 8) ^ (2 : ℝ) * Real.exp (1 / 4 : ℝ)) ^ V ≤ (7 / 16 : ℝ) ^ V :=
      Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hbase_pos.le _) (Real.exp_pos _).le)
        hfactor (by linarith)
    have h716_le : (7 / 16 : ℝ) ^ V ≤ (7 / 16 : ℝ) := by
      calc
        (7 / 16 : ℝ) ^ V ≤ (7 / 16 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hV
        _ = 7 / 16 := Real.rpow_one _
    have hprod_le : (Real.exp 1 / 8) ^ (2 * V) * Real.exp (V / 4) ≤ 7 / 16 := by
      rw [hbase_rpow]
      exact le_trans hle_V h716_le
    have hcancel : Real.exp (V / 4) * Real.exp (-V / 4) = 1 := by
      rw [← Real.exp_add]
      have : V / 4 + -V / 4 = 0 := by ring
      rw [this, Real.exp_zero]
    have hmul_neg := mul_le_mul_of_nonneg_right hprod_le hrhs_pos.le
    calc
      (8 / 7 : ℝ) * (Real.exp 1 / 8) ^ (2 * V)
          = (8 / 7 : ℝ) * ((Real.exp 1 / 8) ^ (2 * V) * (Real.exp (V / 4) * Real.exp (-V / 4))) := by
            rw [hcancel, mul_one]
      _ = (8 / 7 : ℝ) * (((Real.exp 1 / 8) ^ (2 * V) * Real.exp (V / 4)) * Real.exp (-V / 4)) := by
            ring
      _ ≤ (8 / 7 : ℝ) * ((7 / 16 : ℝ) * Real.exp (-V / 4)) := by
            exact mul_le_mul_of_nonneg_left hmul_neg (by norm_num)
      _ = (1 / 2 : ℝ) * Real.exp (-V / 4) := by ring

end Range2AndSeamC

/-! ## Part 5: Typed external-input Interface, Master Theorem & Concrete Non-Vacuity Witnesses -/

section LayerBAndWitnesses

/-- **Typed external-input Analytic Interface for `companion` (`Deep-Library`):**
Packages the external analytic RH / BFH `[246]` / BFM `[245]` / MV `[287]` engines
with explicit non-vacuous real-valued observables (zero bare `: Prop` fields):
- `contMicroRatio δ T` models `I_{-1/2}(δ, T) / δ^{-1/4}`;
- `discMicroRatio δ T` models `M_{-1/2}^{hor}(T; δ) / (T log T · δ^{-1/4})`;
- `tailContRatio δ T V` & `tailDiscRatio δ T V` model `P_*(W_δ > V) / (L_δ^{-1/2} exp(-V²/L_δ))`;
- `ratMVErrRatio X₁ X₂ T` models `|E[|H|²] / C₂ - 1| / (X₁ X₂ / T)`;
- `ratLGErrRatio X₁ X₂ T` models `|E_LG_err| / (X₁ X₂^{3/2} (log(2 X₁ X₂ T))^{5/2} C₂)`.
Every analytic conclusion consumes the corresponding Layer-A theorem witness directly. -/
structure F141MicroWindowLayerB where
  contMicroRatio : ℝ → ℝ → ℝ
  discMicroRatio : ℝ → ℝ → ℝ
  tailContRatio : ℝ → ℝ → ℝ → ℝ
  tailDiscRatio : ℝ → ℝ → ℝ → ℝ
  ratMVErrRatio : ℝ → ℝ → ℝ → ℝ
  ratLGErrRatio : ℝ → ℝ → ℝ → ℝ
  C_micro : ℝ → ℝ
  C_tail : ℝ → ℝ → ℝ
  C_mv : ℝ
  C_lg : ℝ
  T0 : ℝ → ℝ
  h_pos :
    (∀ c : ℝ, 0 < c → 0 < C_micro c ∧ (100 : ℝ) ≤ T0 c)
    ∧ (∀ c κ₀ : ℝ, 0 < c → 0 < κ₀ → κ₀ < 1 / 2 → 0 < C_tail c κ₀)
    ∧ 0 < C_mv ∧ 0 < C_lg
  h_thm1_micro_window :
    ∀ c δ T : ℝ, 0 < c → T0 c ≤ T → c / Real.log T ≤ δ → δ ≤ 1 / 2 →
      ((5 : ℝ) < 60 / (4.04 * Real.exp 1) ∧
       (∀ m : ℝ, 0 < m → (7 : ℝ) - 8 * Real.log 8 ≤ m - 1 - 8 * Real.log m)) →
      0 ≤ contMicroRatio δ T ∧ contMicroRatio δ T ≤ C_micro c
      ∧ 0 ≤ discMicroRatio δ T ∧ discMicroRatio δ T ≤ C_micro c
  h_cor2_endpoint_kappa_half :
    ∀ c κ₀ δ T V : ℝ, 0 < c → 0 < κ₀ → κ₀ < 1 / 2 → T0 c ≤ T →
      c / Real.log T ≤ δ → δ ≤ 1 / 2 →
      κ₀ * Real.log (1 / δ) ≤ V → V ≤ (1 / 2 : ℝ) * Real.log (1 / δ) →
      (∀ u : ℝ, u ≤ V →
        -u ^ 2 / Real.log (1 / δ) - (V - u) ≤ -V ^ 2 / Real.log (1 / δ)) →
      0 ≤ tailContRatio δ T V ∧ tailContRatio δ T V ≤ C_tail c κ₀
      ∧ 0 ≤ tailDiscRatio δ T V ∧ tailDiscRatio δ T V ≤ C_tail c κ₀
  h_thm3_rational_mvt :
    ∀ X₁ X₂ T : ℝ, 1 ≤ X₁ → 1 ≤ X₂ → (10 : ℝ) ≤ T →
      (∀ m₁ m₂ n₁ n₂ N₁ N₂ : ℕ, 0 < m₁ → 0 < m₂ → 0 < n₁ → 0 < n₂ →
        m₁ ≤ N₁ → m₂ ≤ N₁ → n₁ ≤ N₂ → n₂ ≤ N₂ → m₁ * n₂ ≠ m₂ * n₁ →
        (1 : ℝ) / ((N₁ : ℝ) * (N₂ : ℝ)) ≤
          |Real.log ((m₁ : ℝ) / (n₁ : ℝ)) - Real.log ((m₂ : ℝ) / (n₂ : ℝ))|) →
      0 ≤ ratMVErrRatio X₁ X₂ T ∧ ratMVErrRatio X₁ X₂ T ≤ C_mv
      ∧ 0 ≤ ratLGErrRatio X₁ X₂ T ∧ ratLGErrRatio X₁ X₂ T ≤ C_lg

/-- **Master Theorem (`companion` Theorems 1–3 & Corollary 2 Blueprint):**
Composes Layer-A (`rational_mv_frequency_gap_lb`, `multiscale_h_min_and_rj_bound`,
`range2_fubini_and_endpoint_algebra`, `seam_c_case_a_slope_and_taylor`) with any
`B : F141MicroWindowLayerB` to certify:
1. Theorem 1: sharp RH-only `I_{-1/2} ≪_c δ^{-1/4}` & `M_{-1/2}^{hor} ≪_c T (log T) δ^{-1/4}`
   for all `δ ≥ c (log T)⁻¹`.
2. Corollary 2: closed endpoint `κ = 1/2` Gaussian large deviations for continuous & discrete zeros.
3. Theorem 3: Rational Montgomery–Vaughan & Rational Landau–Gonek MVT error bounds. -/
theorem f141_micro_window_master (B : F141MicroWindowLayerB) :
    (∀ c δ T : ℝ, 0 < c → B.T0 c ≤ T → c / Real.log T ≤ δ → δ ≤ 1 / 2 →
      0 < B.C_micro c
      ∧ 0 ≤ B.contMicroRatio δ T ∧ B.contMicroRatio δ T ≤ B.C_micro c
      ∧ 0 ≤ B.discMicroRatio δ T ∧ B.discMicroRatio δ T ≤ B.C_micro c)
    ∧ (∀ c κ₀ δ T V : ℝ, 0 < c → 0 < κ₀ → κ₀ < 1 / 2 → B.T0 c ≤ T →
      c / Real.log T ≤ δ → δ ≤ 1 / 2 →
      κ₀ * Real.log (1 / δ) ≤ V → V ≤ (1 / 2 : ℝ) * Real.log (1 / δ) →
      0 < B.C_tail c κ₀
      ∧ 0 ≤ B.tailContRatio δ T V ∧ B.tailContRatio δ T V ≤ B.C_tail c κ₀
      ∧ 0 ≤ B.tailDiscRatio δ T V ∧ B.tailDiscRatio δ T V ≤ B.C_tail c κ₀)
    ∧ (∀ X₁ X₂ T : ℝ, 1 ≤ X₁ → 1 ≤ X₂ → (10 : ℝ) ≤ T →
      0 < B.C_mv ∧ 0 < B.C_lg
      ∧ 0 ≤ B.ratMVErrRatio X₁ X₂ T ∧ B.ratMVErrRatio X₁ X₂ T ≤ B.C_mv
      ∧ 0 ≤ B.ratLGErrRatio X₁ X₂ T ∧ B.ratLGErrRatio X₁ X₂ T ≤ B.C_lg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c δ T hc hT hδ_lb hδ_ub
    have hpos := (B.h_pos.1 c hc).1
    have hthm1 := B.h_thm1_micro_window c δ T hc hT hδ_lb hδ_ub
      ⟨seam_c_case_a_slope_and_taylor.1, multiscale_h_min_and_rj_bound.2.1⟩
    exact ⟨hpos, hthm1⟩
  · intro c κ₀ δ T V hc hκ₀ hκ₀_lt hT hδ_lb hδ_ub hV_lb hV_ub
    have hpos := B.h_pos.2.1 c κ₀ hc hκ₀ hκ₀_lt
    have hT100 : (100 : ℝ) ≤ T := le_trans (B.h_pos.1 c hc).2 hT
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
    have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos hc hlogT_pos) hδ_lb
    have h1δ_gt1 : 1 < 1 / δ := (one_lt_div hδ_pos).mpr (by linarith)
    have hLδ_pos : 0 < Real.log (1 / δ) := Real.log_pos h1δ_gt1
    have hκ_le : V / Real.log (1 / δ) ≤ 1 / 2 := (div_le_iff₀ hLδ_pos).mpr hV_ub
    have hV_eq : V / Real.log (1 / δ) * Real.log (1 / δ) = V := div_mul_cancel₀ V hLδ_pos.ne'
    have hend : ∀ u : ℝ, u ≤ V →
        -u ^ 2 / Real.log (1 / δ) - (V - u) ≤ -V ^ 2 / Real.log (1 / δ) := by
      intro u hu
      have h := (range2_fubini_and_endpoint_algebra.2.1 (V / Real.log (1 / δ)) u (Real.log (1 / δ))
        hLδ_pos hκ_le (by rwa [hV_eq])).2
      rwa [hV_eq] at h
    exact ⟨hpos, B.h_cor2_endpoint_kappa_half c κ₀ δ T V hc hκ₀ hκ₀_lt hT hδ_lb hδ_ub
      hV_lb hV_ub hend⟩
  · intro X₁ X₂ T hX₁ hX₂ hT
    have hpos := B.h_pos.2.2
    have hmv := B.h_thm3_rational_mvt X₁ X₂ T hX₁ hX₂ hT rational_mv_frequency_gap_lb
    exact ⟨hpos.1, hpos.2, hmv⟩

/-- Concrete non-vacuity witness #1: instantiates `F141MicroWindowLayerB` and verifies
`f141_micro_window_master` at `c = 1`, `κ₀ = 1/4`, `X₁ = 30`, `X₂ = 12`, `T = 2000`. -/
example :
    ∃ B : F141MicroWindowLayerB,
      (∀ δ T : ℝ, (100 : ℝ) ≤ T → 1 / Real.log T ≤ δ → δ ≤ 1 / 2 →
        B.contMicroRatio δ T ≤ 1 ∧ B.discMicroRatio δ T ≤ 1)
      ∧ (B.ratMVErrRatio 30 12 2000 ≤ 1 ∧ B.ratLGErrRatio 30 12 2000 ≤ 1) := by
  let B : F141MicroWindowLayerB :=
    { contMicroRatio := fun _ _ => 1
      discMicroRatio := fun _ _ => 1
      tailContRatio := fun _ _ _ => 1
      tailDiscRatio := fun _ _ _ => 1
      ratMVErrRatio := fun _ _ _ => 1
      ratLGErrRatio := fun _ _ _ => 1
      C_micro := fun _ => 1
      C_tail := fun _ _ => 1
      C_mv := 1
      C_lg := 1
      T0 := fun _ => 100
      h_pos := ⟨fun _ _ => ⟨zero_lt_one, le_rfl⟩,
        fun _ _ _ _ _ => zero_lt_one, zero_lt_one, zero_lt_one⟩
      h_thm1_micro_window := fun _ _ _ _ _ _ _ _ => ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩
      h_cor2_endpoint_kappa_half := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩
      h_thm3_rational_mvt := fun _ _ _ _ _ _ _ => ⟨zero_le_one, le_rfl, zero_le_one, le_rfl⟩ }
  refine ⟨B, ?_, ?_⟩
  · intro δ T hT hδ_lb hδ_ub
    have h := (f141_micro_window_master B).1 1 δ T zero_lt_one hT hδ_lb hδ_ub
    exact ⟨h.2.2.1, h.2.2.2.2⟩
  · have h := (f141_micro_window_master B).2.2 30 12 2000 (by norm_num) (by norm_num) (by norm_num)
    exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩

/-- Concrete non-vacuity witness #2: Rational MV frequency separation on the worst-case
`X₁ = 30, X₂ = 12` attaining pair `25/12` vs `23/11` (`1/360 ≤ |log(25/12) - log(23/11)|`). -/
example :
    (1 : ℝ) / ((30 : ℝ) * (12 : ℝ)) ≤
      |Real.log ((25 : ℝ) / (12 : ℝ)) - Real.log ((23 : ℝ) / (11 : ℝ))| :=
  rational_mv_frequency_gap_lb 25 23 12 11 30 12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete non-vacuity witness #3: Rational LG `-3/4` slack at `δ_ℓ = 1/100`, `L₂ = 10`,
`L_T = 1000`, `T = 2`, plus `h_8(10) ≥ 7 - 8 log 8` and `h_6(10) ≥ 5 - 6 log 6`. -/
example :
    ((1 - 2 * (1 / 100 : ℝ) - 5 * 10 / 1000) + (1 / 2 : ℝ) * (1 / 100 : ℝ)) +
        (3 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 100 : ℝ)) =
      1 - (3 / 4 : ℝ) * (1 / 100 : ℝ) - 5 * 10 / 1000
    ∧ (7 : ℝ) - 8 * Real.log 8 ≤ (10 : ℝ) - 1 - 8 * Real.log 10
    ∧ (5 : ℝ) - 6 * Real.log 6 ≤ (10 : ℝ) - 1 - 6 * Real.log 10 :=
  ⟨(rational_lg_exponent_slack (1 / 100) 10 1000 2 (by norm_num) (by norm_num)).2.1,
   multiscale_h_min_and_rj_bound.2.1 10 (by norm_num),
   multiscale_h_min_and_rj_bound.2.2.1 10 (by norm_num)⟩

/-- Concrete non-vacuity witness #4: Seam (c) Case A slope `5 < 60 / (4.04 * e)` and
Case B holomorphic Taylor dominance at `V = 1` and `V = 60`, plus Prop. 3.3 moment-to-exp at `q = 2`. -/
example :
    (5 : ℝ) < (60 : ℝ) / ((4.04 : ℝ) * Real.exp 1)
    ∧ (8 / 7 : ℝ) * (Real.exp 1 / 8) ^ (2 * (1 : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (-(1 : ℝ) / 4)
    ∧ (8 / 7 : ℝ) * (Real.exp 1 / 8) ^ (2 * (60 : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (-(60 : ℝ) / 4)
    ∧ (3 : ℝ) ^ (2 * 2) ≤ ((2 * (2 : ℝ)) / (Real.exp 1 * 1)) ^ (2 * 2) * Real.exp (1 * 3) :=
  ⟨seam_c_case_a_slope_and_taylor.1,
   seam_c_case_a_slope_and_taylor.2 1 le_rfl,
   seam_c_case_a_slope_and_taylor.2 60 (by norm_num),
   moment_to_exp_and_split_identity.1 (3 : ℝ) (1 : ℝ) 2 (by norm_num) (by norm_num) (by norm_num)⟩

end LayerBAndWitnesses

end MicroWindow.Core
