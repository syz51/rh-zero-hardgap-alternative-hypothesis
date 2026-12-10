/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.SeamAB.BFHMultiScaleDefs
import MicroWindow.SeamAB.BFHMultiScaleVariance
import MicroWindow.SeamAB.GlobalTiltAssembly
import MicroWindow.SeamAB.GlobalTiltBlock1
import MicroWindow.SeamAB.GlobalTiltDerivBlock1
import MicroWindow.SeamAB.GlobalTiltSumEngine
import MicroWindow.SeamAB.PrimeBlockCubicMGF
import MicroWindow.SeamAB.PrimeBlockHaarAndMertens
import MicroWindow.SeamAB.PrimeBlockRatBridge
import MicroWindow.SeamAB.Prop32BlockGridBounds
import MicroWindow.SeamAB.Prop32BlockParams
import MicroWindow.SeamAB.Prop32GridBridge
import MicroWindow.SeamAB.Prop32GridCover
import MicroWindow.SeamAB.Prop32MarkovCorollaries
import MicroWindow.SeamAB.Prop32MultiscaleSetup
import MicroWindow.SeamAB.Prop32OnGellj
import MicroWindow.SeamAB.Prop32RatShift
import MicroWindow.SeamAB.Prop32SigmaCollapse
import MicroWindow.SeamAB.SeamACumulant
import MicroWindow.SeamAB.SeamAK1Flip
import MicroWindow.SeamAB.SeamAParams
import MicroWindow.SeamAB.SeamAPointwiseBridge
import MicroWindow.SeamAB.SeamAProp33
import MicroWindow.SeamAB.SeamARatShift
import MicroWindow.SeamAB.SeamATiltedMGF
import MicroWindow.SeamAB.SeamBBlockBounds
import MicroWindow.SeamAB.SeamBBlockQr
import MicroWindow.SeamAB.SeamBHelpers
import MicroWindow.SeamAB.SeamBProp34
import MicroWindow.SeamAB.SeamBSplit
import MicroWindow.SeamAB.TwoTiltBerryEsseen
import MicroWindow.SeamAB.TwoTiltSmallBall

/-!
# companion Wave 2A-2 — Pure-Mathlib Master Barrel (`F141SeamAB.Main`)

100% pure-Mathlib (`Bucket B = 0`, zero `sorry`, zero custom axioms, zero external-input structures)
formalization of **companion Wave 2A-2** (`this-series`, `S01` Props. 2.2, 2.3 & 3.1 / `companion`
Props. 3.2, 3.3 & 3.4) over the locked BFH `(4.3)`–`(4.5)` multi-scale event `G_ell_j V T δ ℓ j u`
across the full uniform micro-window range `c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T) ^ 13`:
1. **Concrete Proposition 3.2 on `G_ℓ^{(j)}(u)`** (`Prop32OnGellj`, `Prop32MarkovCorollaries`):
   continuous (unconditional) & discrete (under `RiemannHypothesis`) mean-value bounds
   `prop32_G_ell_j_both`, `prop32_G_ell_j_cont`, `prop32_G_ell_j_disc`, plus homogeneous prime and
   prime-square Markov corollaries.
2. **Proposition 3.3 / Seam (a) Moment-Tilt Bound** (`SeamAProp33`):
   `P_*(G_ℓ^{(j)}(u) ∩ {S_ℓ^{(x)} - S_ℓ^{(j)} > w₀}) ≤ C * σ⁻¹ * exp(-u²/(2σ²) - 10 W)`
   for both `P_cont` (unconditional) and `P_disc` (under `RiemannHypothesis`) via joint
   two-exponential tilting (`lam * Y + (±μ) * F`), exact `F^q` half-period shift splitting, and
   `F141MicroWindow.moment_to_exp_and_split_identity`.
3. **Proposition 3.4 / Seam (b) Upgraded BFH Lemmas 6.3–6.4** (`SeamBProp34`):
   `P_*({V < W_δ} ∩ G_ℓ^{(j)}(u)) ≤ C * (L_δ)^{-1/2} * exp(-u²/L_δ - W - W/(2 log W) + C' * z_ℓ²)`
   for both `P_cont` and `P_disc` under `RiemannHypothesis`, consuming `F141SeamC.W_delta_le_prime_sq_uniform`,
   `F141SeamC.sigma_r_sq_le`, and `F141MicroWindow.multiscale_h_min_and_rj_bound`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Complex Real Finset MeasureTheory Set
open HardGapBarrier1
open MicroWindow.Core
open MicroWindow.RationalMVT
open MicroWindow.SeamC
open MicroWindow.Localization

namespace MicroWindow.SeamAB

noncomputable section

/-- **Master Theorem for companion Wave 2A-2 (100% Pure-Mathlib, Zero external-input):**
For any `c > 0`, `B ≥ 1`, `C0 ≥ 1`, bundles all three headline companion Wave 2A-2 theorems uniformly
over the locked BFH `(4.3)`–`(4.5)` multi-scale event `G_ell_j V T δ ℓ j u` across the full
uniform micro-window range `c / L_T T ≤ δ`, `δ * L_T T ≤ (L_2 T) ^ 13`:
1. **Proposition 3.2** (`prop32_G_ell_j_both`): concrete continuous + RH discrete bound on `G_ℓ^{(j)}(u)`.
2. **Proposition 3.3 / Seam (a)** (`f141_prop33_seam_a_both`): moment-tilt tail bound `exp(-10 W)`.
3. **Proposition 3.4 / Seam (b)** (`f141_prop34_seam_b_both`): upgraded BFH Lemmas 6.3–6.4 bound
   `C * (L_δ)^{-1/2} * exp(-u² / L_δ - W - W / (2 log W) + C' * z_ℓ²)`. -/
theorem f141_seam_ab_master {c B C0 : ℝ} (hc : 0 < c) (hB : 1 ≤ B) (hC0 : 1 ≤ C0) :
    (∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j X_Q q₀ : ℕ} {S_Q : Finset ℕ} {q : ℕ → ℂ},
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (U_ell' V ℓ T)) →
        (ℓ = 1 → |u| ≤ (B + C0 + 2) * L_2 T) →
        1 ≤ X_Q → (X_Q : ℝ) ≤ T ^ (a_ell (100 * (B + C0 + 10)) ℓ T) →
        (∀ p ∈ S_Q, Nat.Prime p ∧ T_j ℓ T < (p : ℝ)) →
        (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactors ⊆ S_Q) →
        (∀ n ∈ Finset.Icc 1 X_Q, q n ≠ 0 → n.primeFactorsList.length = q₀) →
        (E_cont T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
            ‖∑ n ∈ Finset.Icc 1 X_Q, q n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
          C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
            (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)))) ∧
        (RiemannHypothesis →
          E_disc T (fun t => if t ∈ G_ell_j V T δ ℓ j u then
            ‖∑ n ∈ Finset.Icc 1 X_Q, q n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 else 0) ≤
          C * (∑ n ∈ Finset.Icc 1 X_Q, ‖q n‖ ^ 2) *
            (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ))))) ∧
    (∃ C θ₀ T₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        let J := ⌊Real.log W⌋₊
        let x := T ^ ((J : ℝ) / W)
        let M_val := min (J : ℝ) (Real.log (J : ℝ) + Real.log (δ * L_T T))
        let w₀ := W * M_val / (4 * (J : ℝ))
        (P_cont T (G_ell_j V T δ ℓ j u ∩ {t | w₀ < S_ell_x ℓ x T δ t - S_ell_j ℓ j T δ t}) ≤
          C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W)) ∧
        (RiemannHypothesis →
          P_disc T (G_ell_j V T δ ℓ j u ∩ {t | w₀ < S_ell_x ℓ x T δ t - S_ell_j ℓ j T δ t}) ≤
          C * (Real.sqrt (sigma_sq_ell_j ℓ j T δ))⁻¹ *
            Real.exp (-(u ^ 2 / (2 * sigma_sq_ell_j ℓ j T δ)) - 10 * W))) ∧
    (∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ ∧
      ∀ {θ T δ V u : ℝ} {ℓ j : ℕ},
        RiemannHypothesis →
        0 < θ → θ ≤ θ₀ → T₀ ≤ T →
        c / L_T T ≤ δ → δ * L_T T ≤ (L_2 T) ^ (13 : ℕ) →
        0 < V → V ≤ B * L_2 T →
        1 ≤ ℓ → ℓ ≤ j → j ≤ K_bfh θ T →
        (2 ≤ ℓ → u ∈ Set.Icc (L_ell' V ℓ T) (L_ell V ℓ T)) →
        (ℓ = 1 → u ∈ Set.Icc (-C0 * L_2 T) (L_ell V 1 T + 1)) →
        let W := V - u
        P_cont T ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤
          C * (Real.sqrt (L_delta δ))⁻¹ *
            Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C' * (z_bfh ℓ T) ^ 2) ∧
        P_disc T ({t | V < W_delta δ t} ∩ G_ell_j V T δ ℓ j u) ≤
          C * (Real.sqrt (L_delta δ))⁻¹ *
            Real.exp (-(u ^ 2 / L_delta δ) - W - W / (2 * Real.log W) + C' * (z_bfh ℓ T) ^ 2)) :=
  ⟨prop32_G_ell_j_both hc hB hC0, f141_prop33_seam_a_both hc hB hC0, f141_prop34_seam_b_both hc hB hC0⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `f141_seam_ab_master` instantiated at `c = 1, B = 60, C0 = 100`. -/
example :
    ∃ C C' θ₀ T₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
      Real.exp (Real.exp (Real.exp (Real.exp 3))) ≤ T₀ := by
  obtain ⟨_, _, C, C', θ₀, T₀, hC, hC', hθ₀, hθ₁, hT₀, _⟩ :=
    f141_seam_ab_master (c := 1) (B := 60) (C0 := 100) one_pos (by norm_num) (by norm_num)
  exact ⟨C, C', θ₀, T₀, hC, hC', hθ₀, hθ₁, hT₀⟩

end MicroWindow.SeamAB
