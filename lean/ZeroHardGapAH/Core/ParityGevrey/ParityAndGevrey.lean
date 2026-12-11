/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Chowla-Free Parity Strict Pure `AH` & Gevrey-$G^\sigma$ `Weak Bal16` Lifting (`companion`)

Layer-A pure-Mathlib core for `companion` Theorems 1–2 and Fake B radius exponents
(graduating Wave 35A `this-series`):
1. `mobius_parity_mod_two_sqf`: any `{-1, 0, 1}`-valued arithmetic function satisfies
   `f(n) ≡ f(n)^2 (mod 2)` and hence `|∑_{n ∈ S} f(n)| ≥ 1` whenever `∑_{n ∈ S} f(n)^2` is odd;
2. `parity_uv_plus_edge_margin_cL_one`: exact sharp-box UV tail `6 / π^4` plus shifted edge
   `I_{-1}(c_L) / (π^2 (2 c_L - 1))` fails at `c_L = 3/5` (`> 1/2`) and succeeds with `> 2.5x`
   margin at `c_L = 1` (`< 1/5 < 1/2`);
3. `gevrey_two_var_balance_lp` & `gevrey_parity_ceiling`: exact 2-variable Gevrey-$G^\sigma$
   exponent balance `E^* = (1 - γ) / σ` (`LP3–LP6`) and parity ceiling `γ ≤ 1 - σ` (`LP7–LP9`);
4. `fake_b_radius_exponents`: exact `Re(s) = 1/4` Fake B prime-radius ceilings `r_sup^* = 4/3`
   (`LP10`) and `r_L2^* = 2` (`LP11`).
-/

namespace ZeroHardGapAH.Core.ParityGevrey

/-- **Parity Identity (`761` Thm. 2B(1)):**
If `f : ℕ → ℤ` takes values in `{-1, 0, 1}` (equivalently `f n ^ 2 = 0 ∨ f n ^ 2 = 1`,
as for `μ(n)`), then `f n ≡ f n ^ 2 [ZMOD 2]` pointwise, `∑_{n ∈ S} f n ≡ ∑_{n ∈ S} f n ^ 2 [ZMOD 2]`,
and whenever the squarefree count `∑_{n ∈ S} f n ^ 2` is odd, `(∑_{n ∈ S} f n) ^ 2 ≥ 1`. -/
theorem mobius_parity_mod_two_sqf (f : ℕ → ℤ)
    (hf : ∀ n, f n = -1 ∨ f n = 0 ∨ f n = 1) (S : Finset ℕ) :
    (∀ n, f n ≡ f n ^ 2 [ZMOD 2])
    ∧ (∑ n ∈ S, f n) ≡ (∑ n ∈ S, f n ^ 2) [ZMOD 2]
    ∧ (Odd (∑ n ∈ S, f n ^ 2) → (1 : ℤ) ≤ (∑ n ∈ S, f n) ^ 2) := by
  have hpt : ∀ n, f n ≡ f n ^ 2 [ZMOD 2] := by
    intro n
    rcases hf n with h | h | h <;> simp [h, Int.ModEq]
  have hsum : (∑ n ∈ S, f n) ≡ (∑ n ∈ S, f n ^ 2) [ZMOD 2] := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (hpt a).add ih
  refine ⟨hpt, hsum, ?_⟩
  intro hodd
  have hne : ∑ n ∈ S, f n ≠ 0 := by
    intro h0
    have hmod : (0 : ℤ) ≡ (∑ n ∈ S, f n ^ 2) [ZMOD 2] := h0 ▸ hsum
    rcases hodd with ⟨k, hk⟩
    rw [hk] at hmod
    have hrem : (0 : ℤ) % 2 = (2 * k + 1) % 2 := hmod
    omega
  have hpos : (0 : ℤ) < (∑ n ∈ S, f n) ^ 2 := sq_pos_of_ne_zero hne
  omega

/-- **Parity Sharp-Box Lower Bound (`761` Thm. 2B(1)):**
If at least `K_odd` out of `M` shifts in a dyadic window have odd squarefree count (so each
contributes `≥ 1` to the squared sum), then the normalized shell energy satisfies
`(1 / (H * M)) * ∑_{j ∈ I} (s j)^2 ≥ (K_odd / M) / H`. -/
theorem parity_sharp_box_lower_bound {ι : Type*} (I I_odd : Finset ι)
    (s : ι → ℝ) (H : ℝ) (hH : 0 < H) (hsub : I_odd ⊆ I)
    (hodd : ∀ j ∈ I_odd, (1 : ℝ) ≤ (s j) ^ 2) :
    (I_odd.card : ℝ) / (H * (I.card : ℝ)) ≤
      (∑ j ∈ I, (s j) ^ 2) / (H * (I.card : ℝ)) := by
  by_cases hI : I.card = 0
  · simp [hI]
  · have hMpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
    have hden : 0 < H * (I.card : ℝ) := mul_pos hH hMpos
    apply div_le_div_of_nonneg_right _ hden.le
    calc
      (I_odd.card : ℝ) = ∑ _j ∈ I_odd, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ I_odd, (s j) ^ 2 := Finset.sum_le_sum fun j hj => hodd j hj
      _ ≤ ∑ j ∈ I, (s j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => sq_nonneg (s j)

/-- **Chowla-Free Parity vs. UV + Shifted Edge Margin (`761` Thm. 2B(1)):**
1. At `c_L = 1` with `I_{-1}(1) ≤ 1.182`, the combined sharp-box UV + shifted-edge constant
   `6 / π^4 + I_{-1}(1) / (π^2 * (2 * 1 - 1))` is strictly below `1 / 5` (giving `> 2.5x`
   margin below the parity floor `1 / 2`, zero `Tao15` needed).
2. Conversely, at `c_L = 3 / 5` with `I_{-1}(3/5) ≥ 1.407`, the edge term alone
   `I_{-1}(3/5) / (π^2 * (2 * (3/5) - 1))` exceeds `1 / 2`, proving `c_L = 3/5` fails. -/
theorem parity_uv_plus_edge_margin_cL_one (I1 I35 : ℝ)
    (hI1 : I1 ≤ 1.182) (hI35 : 1.407 ≤ I35) :
    6 / Real.pi ^ 4 + I1 / (Real.pi ^ 2 * (2 * (1 : ℝ) - 1)) < 1 / 5
    ∧ (1 / 2 : ℝ) < I35 / (Real.pi ^ 2 * (2 * (3 / 5 : ℝ) - 1)) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hpi2_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hpi4_lo : (3.1415 : ℝ) ^ 4 < Real.pi ^ 4 := by nlinarith
  have hpi2_pos : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hpi4_pos : (0 : ℝ) < Real.pi ^ 4 := by positivity
  constructor
  · have h1 : 6 / Real.pi ^ 4 < 6 / (3.1415 : ℝ) ^ 4 :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hpi4_lo
    have h2 : I1 / (Real.pi ^ 2 * (2 * (1 : ℝ) - 1)) ≤ 1.182 / (3.1415 : ℝ) ^ 2 := by
      have hsimpl : Real.pi ^ 2 * (2 * (1 : ℝ) - 1) = Real.pi ^ 2 := by ring
      rw [hsimpl]
      calc
        I1 / Real.pi ^ 2 ≤ 1.182 / Real.pi ^ 2 := div_le_div_of_nonneg_right hI1 hpi2_pos.le
        _ ≤ 1.182 / (3.1415 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hpi2_lo.le
    linarith [show (6 : ℝ) / (3.1415 : ℝ) ^ 4 + 1.182 / (3.1415 : ℝ) ^ 2 < 1 / 5 by norm_num]
  · have hden_eq : Real.pi ^ 2 * (2 * (3 / 5 : ℝ) - 1) = Real.pi ^ 2 / 5 := by ring
    rw [hden_eq]
    have hden_pos : (0 : ℝ) < Real.pi ^ 2 / 5 := by positivity
    calc
      (1 / 2 : ℝ) < 1.407 / ((3.1416 : ℝ) ^ 2 / 5) := by norm_num
      _ ≤ 1.407 / (Real.pi ^ 2 / 5) :=
        div_le_div_of_nonneg_left (by norm_num) hden_pos (by linarith)
      _ ≤ I35 / (Real.pi ^ 2 / 5) := div_le_div_of_nonneg_right hI35 hden_pos.le

/-- Optimal 2-variable Gevrey-$G^\sigma$ `F_k`-`∂̄` decay exponent `E^*(σ, γ) = (1 - γ) / σ`. -/
noncomputable def gevreyDecayExp (σ γ : ℝ) : ℝ := (1 - γ) / σ

/-- **2-Variable Gevrey-$G^\sigma$ `F_k`-`∂̄` Exponent Balance (`761` Thm. 2B(2), `LP3–LP6`):**
For Gevrey index `σ ≥ 1` and drift exponent `γ ≤ 1`:
1. Every `(E, κ, η)` obeying edge decay `E + η ≤ 1`, `∂̄` decay `E ≤ κ`,
   Taylor non-blowup `(σ - 1) κ + γ - η ≤ 0`, and Gamma convergence `σ κ + γ ≤ 1`
   satisfies `E ≤ (1 - γ) / σ`;
2. When `1 - σ ≤ γ ≤ 1` (so `0 ≤ E^* ≤ 1`), `(E^*, κ^*, η^*) = ((1-γ)/σ, (1-γ)/σ, 1 - (1-γ)/σ)`
   is feasible and attains `E = (1 - γ) / σ`;
3. Exact specialization at `γ = 1/2` gives `1/2, 1/3, 1/4, 1/6` for `σ = 1, 3/2, 2, 3`. -/
theorem gevrey_two_var_balance_lp (σ γ : ℝ) (hσ : 1 ≤ σ) :
    (∀ E κ η : ℝ,
      E + η ≤ 1 → E ≤ κ → (σ - 1) * κ + γ - η ≤ 0 → σ * κ + γ ≤ 1 →
      E ≤ gevreyDecayExp σ γ)
    ∧ (1 - σ ≤ γ → γ ≤ 1 →
      let E_star := gevreyDecayExp σ γ
      let η_star := 1 - E_star
      0 ≤ E_star ∧ 0 ≤ η_star ∧ η_star ≤ 1
      ∧ E_star + η_star ≤ 1 ∧ E_star ≤ E_star
      ∧ (σ - 1) * E_star + γ - η_star ≤ 0
      ∧ σ * E_star + γ ≤ 1)
    ∧ gevreyDecayExp 1 (1 / 2) = 1 / 2
    ∧ gevreyDecayExp (3 / 2) (1 / 2) = 1 / 3
    ∧ gevreyDecayExp 2 (1 / 2) = 1 / 4
    ∧ gevreyDecayExp 3 (1 / 2) = 1 / 6 := by
  have hσ_pos : 0 < σ := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E κ η _ hEκ _ hgam
    unfold gevreyDecayExp
    rw [le_div_iff₀ hσ_pos]
    have hmul : E * σ ≤ κ * σ := mul_le_mul_of_nonneg_right hEκ hσ_pos.le
    linarith
  · intro hγlo hγhi
    dsimp only [gevreyDecayExp]
    have hE_nonneg : 0 ≤ (1 - γ) / σ := div_nonneg (by linarith) hσ_pos.le
    have hE_le1 : (1 - γ) / σ ≤ 1 := by
      rw [div_le_one hσ_pos]
      linarith
    have hσmul : σ * ((1 - γ) / σ) = 1 - γ := mul_div_cancel₀ (1 - γ) hσ_pos.ne'
    refine ⟨hE_nonneg, by linarith, by linarith, by linarith, le_rfl, ?_, by linarith⟩
    have hident : (σ - 1) * ((1 - γ) / σ) + γ - (1 - (1 - γ) / σ) = 0 := by
      calc
        (σ - 1) * ((1 - γ) / σ) + γ - (1 - (1 - γ) / σ)
            = σ * ((1 - γ) / σ) + γ - 1 := by ring
        _ = (1 - γ) + γ - 1 := by rw [hσmul]
        _ = 0 := by ring
    linarith
  · unfold gevreyDecayExp; norm_num
  · unfold gevreyDecayExp; norm_num
  · unfold gevreyDecayExp; norm_num
  · unfold gevreyDecayExp; norm_num

/-- **Gevrey-$G^\sigma$ Sharp-Cutoff Parity Ceiling (`761` Thm. 2B(2)(ii), `LP7–LP9`):**
Requiring `E ≥ 1` (`η ≤ 0`, `κ ≥ 1`) to beat the parity floor `e^{-ω/2}` forces `γ ≤ 1 - σ`,
attained at `(γ, κ, η) = (1 - σ, 1, 0)` (exact values `0, -1, -2` for `σ = 1, 2, 3`). -/
theorem gevrey_parity_ceiling (σ : ℝ) (hσ : 1 ≤ σ) :
    (∀ γ κ η : ℝ,
      η ≤ 0 → 1 ≤ κ → (σ - 1) * κ + γ - η ≤ 0 → σ * κ + γ ≤ 1 → γ ≤ 1 - σ)
    ∧ ((σ - 1) * (1 : ℝ) + (1 - σ) - 0 ≤ 0 ∧ σ * (1 : ℝ) + (1 - σ) ≤ 1)
    ∧ (1 - (1 : ℝ) = 0 ∧ 1 - (2 : ℝ) = -1 ∧ 1 - (3 : ℝ) = -2) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro γ κ η _ hκ _ hgam
    have hmul : σ * 1 ≤ σ * κ := mul_le_mul_of_nonneg_left hκ (by linarith)
    linarith
  · constructor <;> linarith

/-- **Gevrey Strict Upgrade Over `companion` `F_0` (`761` Thm. 2B(2)(i)):**
For any `σ ≥ 1` and every `γ ∈ [1/2, 1)`, `gevreyDecayExp σ γ > 0`, extending `companion`+`TT25`
strictly past `γ < 1/2` (`ψ = o(√L_2)`) all the way up to `γ < 1` (`ψ = o(L_2 / (log L_2)^σ)`). -/
theorem gevrey_strict_upgrade_past_half (σ γ : ℝ) (hσ : 1 ≤ σ) (hγ : γ < 1) :
    0 < gevreyDecayExp σ γ := by
  unfold gevreyDecayExp
  exact div_pos (by linarith) (by linarith)

/-- **Fake B Prime-Radius Ceilings on `Re(s) = 1/4` (`761` Thm. 2C(2), `LP10–LP11`):**
1. Sup bound `(3/4) r ≤ 1 ↔ r ≤ 4/3` (`r_sup^* = 4/3`);
2. `L^2`-average bound `(1/2) r ≤ 1 ↔ r ≤ 2` (`r_L2^* = 2`). -/
theorem fake_b_radius_exponents (r : ℝ) :
    ((3 / 4 : ℝ) * r ≤ 1 ↔ r ≤ 4 / 3)
    ∧ ((1 / 2 : ℝ) * r ≤ 1 ↔ r ≤ 2) := by
  constructor <;> constructor <;> intro h <;> linarith

/-! ### Concrete Witnesses -/

example : gevreyDecayExp 1 (3 / 4) = 1 / 4 ∧ 0 < gevreyDecayExp 2 (3 / 4) := by
  exact ⟨by unfold gevreyDecayExp; norm_num, gevrey_strict_upgrade_past_half 2 (3 / 4) (by norm_num) (by norm_num)⟩

example : 6 / Real.pi ^ 4 + (1.1816 : ℝ) / (Real.pi ^ 2 * (2 * (1 : ℝ) - 1)) < 1 / 5 :=
  (parity_uv_plus_edge_margin_cL_one 1.1816 1.408 (by norm_num) (by norm_num)).1

end ZeroHardGapAH.Core.ParityGevrey
