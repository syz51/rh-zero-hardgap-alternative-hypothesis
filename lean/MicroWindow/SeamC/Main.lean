/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamC.MicroCoreDefs
import MicroWindow.SeamC.MicroLayerCake
import MicroWindow.SeamC.BFHWeightBounds
import MicroWindow.SeamC.BFHVarianceAndMoments
import MicroWindow.SeamC.BFHMomentsDiscAndReal
import MicroWindow.SeamC.BFHArchimedeanUniform
import MicroWindow.SeamC.BFHLemma21Uniform
import MicroWindow.SeamC.BFLemma22
import MicroWindow.SeamC.BFHLemma71Helpers
import MicroWindow.SeamC.BFHLemma71Blocks
import MicroWindow.SeamC.BFHLemma71Engine
import MicroWindow.SeamC.BFHLemma71
import MicroWindow.SeamC.SeamCCaseA
import MicroWindow.SeamC.SeamCHolomorphicSteinhaus
import MicroWindow.SeamC.SeamCTiltedMoments
import MicroWindow.SeamC.SeamCCaseBRemainders
import MicroWindow.SeamC.SeamCCaseBTiltedBlocks
import MicroWindow.SeamC.SeamCCaseBSetup
import MicroWindow.SeamC.SeamCCaseBEngine
import MicroWindow.SeamC.SeamCProp41

/-!
# companion Wave 1 Track B — Master Barrel (`MicroWindow.SeamC.Main`)

100% pure-Mathlib (zero `sorry`, zero custom `axiom`, zero `native_decide`, zero external-input
structures / `Bucket B = 0`) formalization of Paper B2-3 (`companion`) Seam (c) and its
supporting BF / BFH analytic-number-theory lemmas under `RiemannHypothesis`:

1. **Core Definitions & Layer-Cake** (`F141CoreDefs`, `F141LayerCake`):
   raw-Mathlib companion observables `W_delta`, `I_neg_half`, `M_neg_half_hor`, `P_cont`, `P_disc`,
   Steinhaus product measure `steinhausMeasure`, BFH prime blocks, and exact layer-cake bounds.
2. **Uniform BFH Lemmas 2.1–2.5 & BF Lemma 2.2** (`BFHWeightBounds`, `BFHVarianceAndMoments`,
   `BFHMomentsDiscAndReal`, `BFHArchimedeanUniform`, `BFHLemma21Uniform`, `BFLemma22`):
   uniform Archimedean bound (no `lam_min`), `bfh_lemma21_uniform`, `W_delta_le_prime_sq_uniform`,
   `bf_lemma22_sharp`, `bf_lemma22_pointwise_littlewood`, `bfh_lemma23_variance_P1`,
   and continuous + discrete RH prime / prime-square / real-part moments.
3. **BFH Lemma 7.1 Extreme Tail** (`BFHLemma71Helpers`, `BFHLemma71Blocks`, `BFHLemma71Engine`,
   `BFHLemma71`): `bfh_lemma71_prob_cont`, `bfh_lemma71_prob_disc`,
   `bfh_lemma71_tail_integral_cont`, `bfh_lemma71_tail_integral_disc` on `[V₀, C_* L_T]`.
4. **Proposition 4.1 — Seam (c) Holomorphic `E₁^{hol}` Tilt** (`SeamCCaseA`,
   `SeamCHolomorphicSteinhaus`, `SeamCTiltedMoments`, `SeamCCaseBRemainders`,
   `SeamCCaseBTiltedBlocks`, `SeamCCaseBSetup`, `SeamCCaseBEngine`, `SeamCProp41`):
   fixed-`x₀` holomorphic tilt `E1_hol`, sharp `(4.1)` indicator bound, exact FTC Steinhaus
   prime-shift bound `steinhaus_E1_hol_prime_shift_le`, continuous & discrete RH tilted moments
   (`seam_c_tilted_moment_cont`, `seam_c_tilted_moment_disc`), and full Proposition 4.1
   (`seam_c_prop41_cont`, `seam_c_prop41_disc`, `seam_c_prop41_both`).
-/

set_option autoImplicit false

namespace MicroWindow.SeamC

/-- Master Wave 1B Track B bundle: packages BF Lemma 2.2 Littlewood ceiling,
BFH Lemma 7.1 extreme tail integrals (`P_cont` and `P_disc`), and Proposition 4.1 Seam (c)
(`seam_c_prop41_both`) under `RiemannHypothesis` (uniform BFH Lemma 2.1 is exported alongside as
`bfh_lemma21_uniform` / `W_delta_le_prime_sq_uniform`). -/
theorem f141_seam_c_track_b_bundle {c C_star C0' ε : ℝ}
    (hc : 0 < c) (hCs : 1 ≤ C_star) (hC0' : 1 ≤ C0') (hε : 0 < ε) :
    (∃ C_BF T_BF : ℝ, 1 ≤ C_BF ∧ Real.exp (Real.exp 3) ≤ T_BF ∧
      (RiemannHypothesis → ∀ {T δ t : ℝ},
        T_BF ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → t ∈ Set.Icc T (2 * T) →
        W_delta δ t ≤ C_BF * L_T T)) ∧
    (∃ T_71c : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_71c ∧
      (RiemannHypothesis → ∀ {T δ C0'' : ℝ}, T_71c ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → (10 ^ 7 : ℝ) ≤ C0'' →
        ∫ V in (V0 C0'' T)..(C_star * L_T T), Real.exp V * P_cont T {t | V < W_delta δ t} ≤ ε)) ∧
    (∃ T_71d : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_71d ∧
      (RiemannHypothesis → ∀ {T δ C0'' : ℝ}, T_71d ≤ T → c / L_T T ≤ δ → δ ≤ 1 / 2 → (10 ^ 7 : ℝ) ≤ C0'' →
        ∫ V in (V0 C0'' T)..(C_star * L_T T), Real.exp V * P_disc T {t | V < W_delta δ t} ≤ ε)) ∧
    (∃ T_41 : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_41 ∧
      (RiemannHypothesis → ∀ {T δ : ℝ}, T_41 ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (1 / 2 : ℝ) →
        (∫ V in (60 * L_2 T)..(V0 C0' T),
            Real.exp V * P_cont T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))) ∧
        (∫ V in (60 * L_2 T)..(V0 C0' T),
            Real.exp V * P_disc T {t | V < W_delta δ t} ≤ ε * δ ^ (-(1 / 4 : ℝ))))) :=
  ⟨bf_lemma22_pointwise_littlewood hc,
   bfh_lemma71_tail_integral_cont hc hCs hε,
   bfh_lemma71_tail_integral_disc hc hCs hε,
   seam_c_prop41_both hc hC0' hε⟩

/-! ## Master Concrete Non-Vacuity Witnesses -/

/-- Master non-vacuity witness exercising all four Track B headline interfaces simultaneously:
BFH Lemma 2.1 (`bfh_lemma21_uniform`), BF Lemma 2.2 (`bf_lemma22_pointwise_littlewood`),
BFH Lemma 7.1 (`bfh_lemma71_tail_integral_cont` / `_disc`), and Proposition 4.1
(`seam_c_prop41_both`). -/
example :
    (∃ C : ℝ, 0 < C) ∧
    (∃ C_bf T_bf : ℝ, 1 ≤ C_bf ∧ Real.exp (Real.exp 3) ≤ T_bf) ∧
    (∃ T_71c T_71d : ℝ,
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_71c ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_71d) ∧
    (∃ T_41 : ℝ, Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T_41) := by
  obtain ⟨C, hC, _⟩ := bfh_lemma21_uniform
  obtain ⟨C_bf, T_bf, hCbf, hTbf, _⟩ := bf_lemma22_pointwise_littlewood (c := 1) (by norm_num)
  obtain ⟨T_71c, h71c, _⟩ := bfh_lemma71_tail_integral_cont (c := 1) (C_star := 100) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T_71d, h71d, _⟩ := bfh_lemma71_tail_integral_disc (c := 1) (C_star := 100) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T_41, h41, _⟩ := seam_c_prop41_both (c := 1) (C0' := 10 ^ 7) (ε := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨C, hC⟩, ⟨C_bf, T_bf, hCbf, hTbf⟩, ⟨T_71c, T_71d, h71c, h71d⟩, ⟨T_41, h41⟩⟩

end MicroWindow.SeamC
