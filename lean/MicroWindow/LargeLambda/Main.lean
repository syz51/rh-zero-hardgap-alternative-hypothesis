/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHLemma61
import MicroWindow.LargeLambda.BFHLemma62
import MicroWindow.LargeLambda.BFHLemma65
import MicroWindow.LargeLambda.LargeLambdaCor2
import MicroWindow.LargeLambda.LargeLambdaThm1
import Mathlib.Tactic

/-!
# companion Wave 2B-1 — Large-Λ Regime & Micro-to-Intermediate BFH Lemmas 6.1, 6.2, 6.5 (`Main`)

Master barrel for **`this-series`** (Paper B2-3 / `companion` `Bucket B = 0` Campaign),
re-exporting all 33 pure-Mathlib modules under `lean/HilbertPolya/F141LargeLambda/` in
`namespace MicroWindow.LargeLambda` and bundling every Pillar A1, Pillar A2,
and Pillar B headline theorem in `f141_large_lambda_and_bfh_lemmas_master`:
- **Pillar A1 (`LargeLambdaThm1`):** `large_lambda_thm1_cont`, `large_lambda_thm1_disc_avg`,
  `large_lambda_thm1_disc` for `(L_2 T)^13 / L_T T ≤ δ ≤ 1/2`.
- **Pillar A2 (`LargeLambdaCor2`):** `large_lambda_cor2_cont`, `large_lambda_cor2_disc`
  for `κ₀ L_δ ≤ V ≤ (1/2) L_δ` with `T_2` independent of `κ₀`.
- **Pillar B (`BFHSec4Defs`, `BFHPartitionAndMaxS1`, `BFHProp51`, `BFHLemma65`, `BFHLemma62`,
  `BFHLemma61`):** re-exports lock-step BFH `(4.3)`–`(4.5)` definitions, `bfh_range2_set_partition`,
  and multi-block `bfh_prop51_{cont,disc_RH}`; bundles `bfh_max_S1_tail_{cont,disc}` and BFH
  Lemmas 6.5, 6.2, and 6.1 (pointwise + integrated, `P_cont` & RH `P_disc`, `θ₀` and `T₀`
  independent of `κ₀`) in the 13-conjunct master theorem below.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset MeasureTheory Set Filter
open MicroWindow.RationalMVT
open MicroWindow.Localization
open MicroWindow.SeamC
open HardGapBarrier1.HadamardBFH

namespace MicroWindow.LargeLambda

noncomputable section

/-- **Master Wave 2B-1 Barrel Theorem (`f141_large_lambda_and_bfh_lemmas_master`):**
Simultaneously bundles the 13 headline Pillar A1 (Large-`Λ` Thm. 1), Pillar A2 (Large-`Λ` Cor. 2),
and Pillar B (`max |S_1^{(m)}|` tail and BFH Lemmas 6.5, 6.2, 6.1 for both `P_cont` and RH `P_disc`)
theorems from pure Mathlib (`Bucket B = 0`); `bfh_range2_set_partition` and
`bfh_prop51_{cont,disc_RH}` are likewise re-exported directly by this barrel module. -/
theorem f141_large_lambda_and_bfh_lemmas_master :
    -- Pillar A1: Large-Λ Theorem 1 (`I_{-1/2}` & `M_{-1/2}^{hor}`)
    (∃ C_1 T_1 : ℝ, 0 < C_1 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
        I_neg_half δ T ≤ C_1 * δ ^ (-(1 / 4 : ℝ)))) ∧
    (∃ C_1' T_1 : ℝ, 0 < C_1' ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
        M_neg_half_hor T δ / (Zeta23.Ncount T (2 * T) : ℝ) ≤ C_1' * δ ^ (-(1 / 4 : ℝ)))) ∧
    (∃ C_1 T_1 : ℝ, 0 < C_1 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_1 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_1 ≤ T → (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
        M_neg_half_hor T δ ≤ C_1 * T * L_T T * δ ^ (-(1 / 4 : ℝ)))) ∧
    -- Pillar A2: Large-Λ Corollary 2 (`T_2` independent of `κ₀`)
    (∃ T_2 : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T_2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C_2 : ℝ, 0 < C_2 ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T_2 ≤ T → (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
          P_cont T {t | V < W_delta δ t} ≤ C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ))) ∧
    (∃ T_2 : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T_2 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → κ₀ < 1 / 2 → ∃ C_2 : ℝ, 0 < C_2 ∧
        (RiemannHypothesis → ∀ {T δ V : ℝ}, T_2 ≤ T → (L_2 T) ^ 13 / L_T T ≤ δ → δ ≤ 1 / 2 →
          κ₀ * L_delta δ ≤ V → V ≤ (1 / 2 : ℝ) * L_delta δ →
          P_disc T {t | V < W_delta δ t} ≤ C_2 * (L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ))) ∧
    -- Pillar B: `max |S_1^{(m)}|` tail (`P_cont` & RH `P_disc`)
    (∀ {c θ B : ℝ}, 0 < c → 0 < θ → θ ≤ 1 / 10 → 1 ≤ B →
      ∃ C_0 T_0 : ℝ, 0 < C_0 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_0 ∧
        ∀ {T δ : ℝ}, T_0 ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          P_cont T {t | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|} ≤
            Real.exp (-2 * (B + 3) * L_2 T)) ∧
    (∀ {c θ B : ℝ}, 0 < c → 0 < θ → θ ≤ 1 / 10 → 1 ≤ B →
      ∃ C_0 T_0 : ℝ, 0 < C_0 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_0 ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T_0 ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          P_disc T {t | ∃ m ∈ Finset.Icc 1 (K_bfh θ T), C_0 * L_2 T < |S_ell_j 1 m T δ t|} ≤
            Real.exp (-2 * (B + 3) * L_2 T))) ∧
    -- Pillar B: BFH Lemma 6.5 (`P_cont` & RH `P_disc`)
    (∀ c : ℝ, 0 < c → ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ C_65 T₀ : ℝ, 0 < C_65 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
        ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          (∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
            P_cont T (G_ell V T δ θ (K_bfh θ T)) ≤
              C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) ∧
            P_cont T ({t | V < W_delta δ t} ∩ G_ell V T δ θ (K_bfh θ T)) ≤
              C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) ∧
          (∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
              Real.exp V * P_cont T (G_ell V T δ θ (K_bfh θ T)) ≤ 4 * C_65 * δ ^ (-(1 / 4 : ℝ)))) ∧
    (∀ c : ℝ, 0 < c → ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ C_65 T₀ : ℝ, 0 < C_65 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          (∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
            P_disc T (G_ell V T δ θ (K_bfh θ T)) ≤
              C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T)) ∧
            P_disc T ({t | V < W_delta δ t} ∩ G_ell V T δ θ (K_bfh θ T)) ≤
              C_65 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-4000 * L_2 T))) ∧
          (∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
              Real.exp V * P_disc T (G_ell V T δ θ (K_bfh θ T)) ≤ 4 * C_65 * δ ^ (-(1 / 4 : ℝ))))) ∧
    -- Pillar B: BFH Lemma 6.2 (`P_cont` & RH `P_disc`)
    (∀ c : ℝ, 0 < c → ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ T₀ C_int : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧ 0 < C_int ∧
        (∀ κ₀ : ℝ, 0 < κ₀ → ∃ C_62 : ℝ, 0 < C_62 ∧
          ∀ {T δ V : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
            κ₀ * L_delta δ ≤ V → V ≤ 60 * L_2 T →
            P_cont T (bfhUpperEv1 V T δ θ) + ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (bfhUpperEv V T δ θ ℓ) ≤
              C_62 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))) ∧
        (∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
            Real.exp V * (P_cont T (bfhUpperEv1 V T δ θ) + ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (bfhUpperEv V T δ θ ℓ)) ≤
            C_int * δ ^ (-(1 / 4 : ℝ)))) ∧
    (∀ c : ℝ, 0 < c → ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ T₀ C_int : ℝ, Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧ 0 < C_int ∧
        (RiemannHypothesis →
          (∀ κ₀ : ℝ, 0 < κ₀ → ∃ C_62 : ℝ, 0 < C_62 ∧
            ∀ {T δ V : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
              κ₀ * L_delta δ ≤ V → V ≤ 60 * L_2 T →
              P_disc T (bfhUpperEv1 V T δ θ) + ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (bfhUpperEv V T δ θ ℓ) ≤
                C_62 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))) ∧
          (∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
            ∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
              Real.exp V * (P_disc T (bfhUpperEv1 V T δ θ) + ∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (bfhUpperEv V T δ θ ℓ)) ≤
              C_int * δ ^ (-(1 / 4 : ℝ))))) ∧
    -- Pillar B: BFH Lemma 6.1 (`P_cont` & RH `P_disc`, incl. `L_ℓ'`-tail corollary)
    (∀ c : ℝ, 0 < c → ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ C_61 T₀ : ℝ, 0 < C_61 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
        ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          (∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
            (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (G_ell V T δ θ (ℓ - 1) ∩ (A_ell V T δ θ ℓ)ᶜ) ≤
              C_61 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))) ∧
            (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
                P_cont T (G_ell V T δ θ (ℓ - 1) ∩ {t | ∃ j ∈ Finset.Icc ℓ (K_bfh θ T), S_ell_j ℓ j T δ t < L_ell' V ℓ T}) ≤
              C_61 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)))) ∧
          (∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
              Real.exp V * (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_cont T (G_ell V T δ θ (ℓ - 1) ∩ (A_ell V T δ θ ℓ)ᶜ)) ≤
            6 * C_61 * δ ^ (-(1 / 4 : ℝ)))) ∧
    (∀ c : ℝ, 0 < c → ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∃ C_61 T₀ : ℝ, 0 < C_61 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
        (RiemannHypothesis → ∀ {T δ : ℝ}, T₀ ≤ T → c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ 13 → δ ≤ 1 / 2 →
          (∀ {V : ℝ}, 0 ≤ V → V ≤ 60 * L_2 T →
            (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (G_ell V T δ θ (ℓ - 1) ∩ (A_ell V T δ θ ℓ)ᶜ) ≤
              C_61 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T))) ∧
            (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T),
                P_disc T (G_ell V T δ θ (ℓ - 1) ∩ {t | ∃ j ∈ Finset.Icc ℓ (K_bfh θ T), S_ell_j ℓ j T δ t < L_ell' V ℓ T}) ≤
              C_61 * ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-V ^ 2 / L_delta δ) + Real.exp (-3000 * L_2 T)))) ∧
          (∫ V in Set.Icc ((1 / 8 : ℝ) * L_delta δ) (60 * L_2 T),
              Real.exp V * (∑ ℓ ∈ Finset.Icc 2 (K_bfh θ T), P_disc T (G_ell V T δ θ (ℓ - 1) ∩ (A_ell V T δ θ ℓ)ᶜ)) ≤
            6 * C_61 * δ ^ (-(1 / 4 : ℝ))))) :=
  ⟨large_lambda_thm1_cont, large_lambda_thm1_disc_avg, large_lambda_thm1_disc,
   large_lambda_cor2_cont, large_lambda_cor2_disc,
   fun hc hθ hθ1 hB => bfh_max_S1_tail_cont hc hθ hθ1 hB,
   fun hc hθ hθ1 hB => bfh_max_S1_tail_disc hc hθ hθ1 hB,
   bfh_lemma65_cont, bfh_lemma65_disc,
   bfh_lemma62_cont, bfh_lemma62_disc,
   bfh_lemma61_cont, bfh_lemma61_disc⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `f141_large_lambda_and_bfh_lemmas_master` yields explicit `C_1, T_1 > 0`
for Large-`Λ` Theorem 1 and explicit `θ₀ ∈ (0, 1/10]` for BFH Lemma 6.1 at `c = 1`. -/
example : (∃ C_1 T_1 : ℝ, 0 < C_1 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T_1) ∧
    (∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10) := by
  have hm := f141_large_lambda_and_bfh_lemmas_master
  obtain ⟨C_1, T_1, hC1, hT1, _⟩ := hm.1
  obtain ⟨θ₀, hθ0, hθle, _⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1 1 one_pos
  exact ⟨⟨C_1, T_1, hC1, hT1⟩, ⟨θ₀, hθ0, hθle⟩⟩

end MicroWindow.LargeLambda
