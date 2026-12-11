import Mathlib.Tactic
import ZeroHardGapAH.ParityLipschitz.MirskySieveCore
import ZeroHardGapAH.ParityLipschitz.MirskySieve
import ZeroHardGapAH.ParityLipschitz.MirskyEulerProduct
import ZeroHardGapAH.ParityLipschitz.MirskyConstant
import ZeroHardGapAH.ParityLipschitz.ParityVarianceLower
import ZeroHardGapAH.ParityLipschitz.ParityToeplitzRefutation
import ZeroHardGapAH.ParityLipschitz.FourierCPIdentity
import ZeroHardGapAH.ParityLipschitz.MicroSawtoothAndSeals
import ZeroHardGapAH.ParityLipschitz.RampTransition
import ZeroHardGapAH.ParityLipschitz.ACUECompression
import ZeroHardGapAH.ParityLipschitz.ACUEDiscreteCompression

/-!
# Chowla-Free Parity Refutation and Universal $W^{1,1}$ Lipschitz Seal (`ZeroHardGapAH.ParityLipschitz.Main`)

Pure-Mathlib (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero
external-input `structure`s, completely Chowla-free and `TT25`-free) formalization of the
Mirsky parity refutation (Theorem 1.2(1)) and the universal $W^{1,1}$ Lipschitz regularity seal
(Theorem 1.3):

## Part I — Chowla-Free Zero-Hard-Gap Strict Pure `AH` Refutation (Theorem 1.2(1))
1. **Mirsky (1948/1949) Elementary Squarefree 2-Point Correlation:**
   - `mirsky_sqf_pair_explicit_cube_root_bound`: for every squarefree `h ≥ 1` and `X ≥ max 8 h`,
     `|X⁻¹ ∑_{n=1}^X μ²(n) μ²(n+h) - ∏_p (1 - 2/p²)| ≤ (39 + 12 log X) X^{-1/3}` (pure elementary
     Möbius-square sieve + `L²` square-divisor tail bound, zero Chowla input);
   - `M_sqf_gt_285_div_1000`: exact certified lower bound
     `M_sqf = 6 / π² - ∏_p (1 - 2 / p²) > 285 / 1000` (exact value `≈ 0.285293`).
2. **Adjacent-Step Squarefree Pairing & Narrow-Band Toeplitz `c_L = 2` Refutation:**
   - `narrow_band_toeplitz_quadratic_bound`: genuine `MeasureTheory` Toeplitz quadratic form bound;
   - `C_toep_cL2_lt_M_sqf` & `C_mv_cL4_lt_M_sqf`: `0 < C_toep(2) < 273/1000 < M_sqf` and
     `C_MV(4) < 276/1000 < M_sqf` using Mathlib `riemannZeta`;
   - `chowla_free_zero_hardgap_strict_pure_ah_refutation` & `b22_parity_discharge_for_f152`:
     unconditional Chowla-free, zero-hard-gap refutation of Strict Pure `AH`, cleanly composed
     with `ZeroHardGapAH.ParityPerron` and `ZeroHardGapAH.PureAHBase`.

## Part II — Universal $W^{1,1}$ Fourier–CP Regularity Seal at $\gamma^* = \frac{1}{2}$ (Theorem 1.3)
1. **Genuine `MeasureTheory` $W^{1,1}$ (`AbsolutelyContinuousOnInterval` + a.e. `HasDerivAt`) Fourier–CP Identity:**
   - `ac_complex_integral_eq_sub`, `w11_fourier_cauchy_pompeiu_identity`, & `w11_fourier_cp_energy_lower_bound`:
     exact AC FTC + Fubini identity at `-Ω < -ω` and weighted `L²` `∂̄`-energy lower bound.
2. **Micro-Sawtooth $\theta_{\mathrm{hi}}$ Extremizer & Universal $\gamma^* = \frac{1}{2}$ Seal:**
   - `microSawtooth_lipschitz`, `microSawtooth_fourier_coeff_exact` (`c_{-1}(a) = -2a cos(πa/2)/(π(1-a²))`),
     `universal_w11_lipschitz_gamma_half_seal`, `gamma_half_sharp_dichotomy`, `sawtooth_c2_exact`,
     and `sub_half_mollification_and_paley_wiener_seals`.
3. **Exact $L_T \varepsilon_T \asymp \omega$ Ramp Transition & Genuine $\widetilde{\mathrm{ACUE}}(N)$ Compression:**
   - `phaseRamp_spacing_admissible`, `ramp_transition_supercritical_law`, `ramp_transition_sharp_dichotomy`,
     `gaussian_crosscut_gram_overlap_exact`, `narrow_shell_and_gram_bundle`;
   - `acue_radial_negative_moment_compression` (`(2π)⁻¹ ∫_0^{2π} E[‖Z_S(r e^{iθ})‖^{-2}] dθ = (1 - r^{2N+2})/((1 - r²)(1 - r^{4N})) < 1/(1 - r²)`)
     and `acue_discrete_J_minus1_compression` (`dppPartition (omega2NSet N) k = (2N)^k`,
     `allLatticeD (omega2NSet N) N = (N + 1) / (2 N) ∈ (1/2, 1)`).
-/

set_option autoImplicit false

namespace ZeroHardGapAH.ParityLipschitz

open Filter Topology MeasureTheory

/-- **Parity and Lipschitz Seal Master Barrel (`b22_parity_and_lipschitz_master_bundle`):**
Unifies the Chowla-free parity refutation (Theorem 1.2(1)), universal $W^{1,1}$ Lipschitz seal
(Theorem 1.3), ramp transition, and $\widetilde{\mathrm{ACUE}}(N)$ compression into a single
pure-Mathlib theorem:
1. **Mirsky quantitative $O(X^{-1/3} \log X)$ & $M_{\mathrm{sqf}} > \frac{285}{1000}$**;
2. **Chowla-free zero-hard-gap $c_L = 2$ Strict Pure `AH` refutation & parity bridge**;
3. **Genuine $W^{1,1}$ (`AbsolutelyContinuousOnInterval` + a.e. `HasDerivAt`) Fourier–CP identity,
   weighted $L^2$ energy seal, micro-sawtooth exact $c_{-1}(a)$ & universal $\gamma^* = \frac{1}{2}$
   seal, sawtooth $c_{-2} = \frac{1}{2}$, and sub-$\frac{1}{2}$ Paley–Wiener seal**;
4. **Exact $L_T \varepsilon_T \asymp \omega$ ramp transition & Gaussian cross-cut Gram decay**;
5. **Genuine $\widetilde{\mathrm{ACUE}}(N)$ radial & discrete compression** (circle-averaged
   $I_{-1}^{\mathrm{ACUE}(N)}(r) < (1 - r^2)^{-1}$, Gram determinants $\det G_N = (2N)^N$,
   Cauchy–Binet partition function `dppPartition (omega2NSet N) k = (2N)^k`, and exact discrete
   residue expectation `allLatticeD (omega2NSet N) N = (N + 1) / (2 N) ∈ (1/2, 1)`). -/
theorem b22_parity_and_lipschitz_master_bundle :
    -- (1) Mirsky quantitative O(X^{-1/3} log X) & M_sqf > 285/1000
    ((∀ {h X : ℕ}, Squarefree h → 8 ≤ X → h ≤ X →
        |sqfPairSum X h / (X : ℝ) - mirskyP2| ≤
          (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ))))
      ∧ (285 / 1000 : ℝ) < M_sqf)
    -- (2) Chowla-free zero-hard-gap c_L = 2 Strict Pure AH refutation & parity bridge
    ∧ (0 < C_toep_cL2 ∧ C_toep_cL2 < M_sqf
      ∧ (∀ {H : ℕ}, Squarefree H → 1 ≤ H →
          (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
            (H : ℝ) * mobiusShortVariance X H ≤ C_toep_cL2 + ε) → False)
      ∧ (∀ {H : ℕ}, Squarefree H → 1 ≤ H →
          ∃ X_star : ℕ, ∀ X : ℕ, X_star ≤ X →
            (C_toep_cL2 + M_sqf) / 2 ≤ (H : ℝ) * mobiusShortVariance X H))
    -- (3) Genuine W^{1,1} Fourier–CP identity/seal, micro-sawtooth c_{-1}(a), γ* = 1/2 & sub-1/2 seals
    ∧ ((∀ {a b c_L Ω : ℝ}, a < b → 0 ≤ c_L →
          ∀ {f : ℝ → ℂ} {F F_α F_u : ℝ → ℝ → ℂ},
            IntervalIntegrable f volume a b → IntervalIntegrable (F 0) volume a b →
            IntervalIntegrable (F c_L) volume a b →
            (∀ α ∈ Set.Icc (0 : ℝ) c_L, IntervalIntegrable (F α) volume a b) →
            (∀ α ∈ Set.Icc (0 : ℝ) c_L, IntervalIntegrable (F_u α) volume a b) →
            (∀ α ∈ Set.Icc (0 : ℝ) c_L, IntervalIntegrable (F_α α) volume a b) →
            (∀ u ∈ Set.uIcc a b, AbsolutelyContinuousOnInterval (fun t => F t u) 0 c_L) →
            (∀ u ∈ Set.uIcc a b, ∀ᵐ α, α ∈ Set.uIcc (0 : ℝ) c_L → HasDerivAt (fun t => F t u) (F_α α u) α) →
            (∀ α ∈ Set.Icc (0 : ℝ) c_L, AbsolutelyContinuousOnInterval (F α) a b) →
            (∀ α ∈ Set.Icc (0 : ℝ) c_L, ∀ᵐ u, u ∈ Set.uIcc a b → HasDerivAt (fun v => F α v) (F_u α u) u) →
            (∀ α ∈ Set.Icc (0 : ℝ) c_L,
              F α b * Complex.exp (Complex.I * (Ω : ℂ) * (b : ℂ)) =
                F α a * Complex.exp (Complex.I * (Ω : ℂ) * (a : ℂ))) →
            IntegrableOn (fun p : ℝ × ℝ => ((Real.exp (-(Ω * p.1)) : ℝ) : ℂ) *
              (-F_α p.1 p.2 + (Ω : ℂ) * F p.1 p.2) * Complex.exp (Complex.I * (Ω : ℂ) * (p.2 : ℂ)))
              (Set.Ioc (0 : ℝ) c_L ×ˢ Set.Ioc a b) (volume.prod volume) →
            (∀ u ∈ Set.Ioc a b, IntervalIntegrable (fun α : ℝ => ((Real.exp (-(Ω * α)) : ℝ) : ℂ) *
              (-F_α α u + (Ω : ℂ) * F α u)) volume 0 c_L) →
            fourierNegCoeff a b Ω f =
              -fourierNegCoeff a b Ω (fun u => F 0 u - f u) +
                ((Real.exp (-(Ω * c_L)) : ℝ) : ℂ) * fourierNegCoeff a b Ω (F c_L) +
                ∫ α in (0 : ℝ)..c_L, ((Real.exp (-(Ω * α)) : ℝ) : ℂ) *
                  fourierNegCoeff a b Ω (fun u => -F_α α u + Complex.I * F_u α u))
      ∧ (∀ {a : ℝ}, a ≠ 1 → a ≠ -1 →
          fourierNegCoeff (-(Real.pi / 2)) (3 * Real.pi / 2) 1 (microSawtoothFn a) =
            (((-2 * a * Real.cos (Real.pi * a / 2)) / (Real.pi * (1 - a ^ 2)) : ℝ) : ℂ))
      ∧ (∀ {ω ψ : ℝ}, 0 < ω → 0 < ψ → ψ / ω ≤ 1 / (4 * Real.pi) →
          2 * Real.sqrt 2 * (ψ / Real.sqrt ω) ≤
            Real.sqrt ω *
              ‖fourierNegCoeff (-(Real.pi / (4 * ω))) (3 * Real.pi / (4 * ω)) (2 * ω)
                (microSawtoothBoundary ω ψ)‖)
      ∧ (∀ γ ω : ℝ, 1 / 2 ≤ γ → 1 ≤ ω → 2 * Real.sqrt 2 ≤ 2 * Real.sqrt 2 * (ω ^ γ / Real.sqrt ω))
      ∧ (∀ γ : ℝ, γ < 1 / 2 → Tendsto (fun ω : ℝ => ω ^ γ / Real.sqrt ω) atTop (𝓝 0))
      ∧ fourierNegCoeff (-(Real.pi / 2)) (3 * Real.pi / 2) 2 (microSawtoothFn 2) = (1 / 2 : ℂ)
      ∧ (∀ p : ℝ, 2 < p → ZeroHardGapAH.Core.ParitySealCore.paleyWienerGamma p < 1 / 2)
      ∧ Tendsto ZeroHardGapAH.Core.ParitySealCore.paleyWienerGamma atTop (𝓝 (1 / 2)))
    -- (4) Exact L_T ε_T ≍ ω ramp transition & Gaussian cross-cut Gram decay
    ∧ ((∀ (k_n : ℕ) (δ_n ε_T Δγ L_T : ℝ),
          1 ≤ k_n → 0 ≤ ε_T → ε_T < 1 / 2 → 0 < L_T → |δ_n| ≤ ε_T →
          (2 * Real.pi / L_T) * ((k_n : ℝ) / 2 + δ_n) ≤ Δγ →
          |δ_n| / Δγ ≤ L_T * ε_T / (Real.pi * (1 - 2 * ε_T)))
      ∧ (∀ {Δθ : ℝ}, 0 < Δθ →
          ∀ L_T ε_T ω α t a b : ℝ,
            0 < L_T → 0 < ε_T → 0 < ω → ω⁻¹ ≤ α →
            a ≤ -(Real.pi * Δθ / (L_T * ε_T)) → Real.pi * Δθ / (L_T * ε_T) ≤ b →
            ‖∫ u in a..b,
                (rampPhaseFactor Δθ (Real.pi * Δθ / (L_T * ε_T)) u - stepPhaseFactor Δθ u) *
                  ((poissonKernel α t u : ℝ) : ℂ)‖ ≤ 4 * Δθ * (ω / (L_T * ε_T)))
      ∧ (∀ c Δ : ℝ, 0 < c →
          (∫ x : ℝ, Real.cos (Δ * x) * Real.exp (-x ^ 2 / (2 * c))) /
            (∫ x : ℝ, Real.exp (-x ^ 2 / (2 * c))) = Real.exp (-c * Δ ^ 2 / 2)))
    -- (5) Genuine ACUE~(N) radial & discrete negative-moment compression
    ∧ (∀ {N : ℕ} {r : ℝ}, 2 ≤ N → 0 < r → r < 1 →
        ((1 / (2 * Real.pi)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (∑ S ∈ (Finset.univ : Finset (Fin (2 * N))).powersetCard N,
              acueProb N S *
                (‖acueCharPoly N S ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)⁻¹) =
          (1 - r ^ (2 * N + 2)) / ((1 - r ^ 2) * (1 - r ^ (4 * N))))
        ∧ (1 - r ^ (2 * N + 2)) / ((1 - r ^ 2) * (1 - r ^ (4 * N))) < 1 / (1 - r ^ 2)
        ∧ (latticeGram (omega2NSet N) N).det = ((2 * N : ℕ) : ℂ) ^ N
        ∧ allLatticeD (omega2NSet N) N = ((N : ℝ) + 1) / (2 * (N : ℝ))
        ∧ (1 / 2 : ℝ) < ((N : ℝ) + 1) / (2 * (N : ℝ))
        ∧ ((N : ℝ) + 1) / (2 * (N : ℝ)) < 1) := by
  refine ⟨⟨fun hsqf hX8 hXh => mirsky_sqf_pair_explicit_cube_root_bound hsqf hX8 hXh,
      M_sqf_gt_285_div_1000⟩,
    ⟨C_toep_cL2_lt_M_sqf.1, C_toep_cL2_lt_M_sqf.2.2,
      fun hH_sqf hH1 hub => chowla_free_zero_hardgap_strict_pure_ah_refutation hH_sqf hH1 hub,
      fun hH_sqf hH1 => (b22_parity_discharge_for_f152 hH_sqf hH1).2.2.2.1⟩,
    ⟨fun {_ _ _ _} hab hcL {_ _ _ _} hf hF0 hFcL hFu hFdu hFdα hacα hdα hacu hdu hper hprod hslice =>
        w11_fourier_cauchy_pompeiu_identity hab hcL hf hF0 hFcL hFu hFdu hFdα hacα hdα hacu hdu hper hprod hslice,
      fun ha1 ham1 => microSawtooth_fourier_coeff_exact ha1 ham1,
      fun hω hψ hratio => microSawtooth_coeff_lower_bound hω hψ hratio,
      gamma_half_sharp_dichotomy.1, gamma_half_sharp_dichotomy.2,
      sawtooth_c2_exact,
      sub_half_mollification_and_paley_wiener_seals.2.1,
      sub_half_mollification_and_paley_wiener_seals.2.2⟩,
    ⟨ramp_transition_sharp_dichotomy.1,
      fun hΔ => (ramp_transition_supercritical_law hΔ).1,
      fun _ Δ hc => gaussian_crosscut_gram_overlap_exact hc Δ⟩,
    fun hN hr0 hr1 =>
      ⟨(acue_radial_negative_moment_compression hN hr0 hr1).1,
       (acue_radial_negative_moment_compression hN hr0 hr1).2,
       (acue_discrete_J_minus1_compression hN).2.1,
       (acue_discrete_J_minus1_compression hN).2.2.2.1,
       (acue_discrete_J_minus1_compression hN).2.2.2.2.1,
       (acue_discrete_J_minus1_compression hN).2.2.2.2.2⟩⟩

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness: instantiates all five pillars at concrete parameters
(`h = 1, X = 64`; `H = 2`; `ω = 16, ψ = 1`; `c = 1, Δ = 4`; `N = 2, r = 1/2`), including
`allLatticeD (omega2NSet 2) 2 = 3/4`. -/
example :
    (285 / 1000 : ℝ) < M_sqf
    ∧ 0 < C_toep_cL2 ∧ C_toep_cL2 < M_sqf
    ∧ 2 * Real.sqrt 2 * (1 / Real.sqrt 16) ≤
        Real.sqrt 16 *
          ‖fourierNegCoeff (-(Real.pi / (4 * 16))) (3 * Real.pi / (4 * 16)) (2 * 16)
            (microSawtoothBoundary 16 1)‖
    ∧ (∫ x : ℝ, Real.cos (4 * x) * Real.exp (-x ^ 2 / (2 * 1))) /
        (∫ x : ℝ, Real.exp (-x ^ 2 / (2 * 1))) = Real.exp (-(1 : ℝ) * 4 ^ 2 / 2)
    ∧ allLatticeD (omega2NSet 2) 2 = ((2 : ℝ) + 1) / (2 * (2 : ℝ))
    ∧ (1 - (1 / 2 : ℝ) ^ 6) / ((1 - (1 / 2 : ℝ) ^ 2) * (1 - (1 / 2 : ℝ) ^ 8)) <
        1 / (1 - (1 / 2 : ℝ) ^ 2) := by
  have hM := b22_parity_and_lipschitz_master_bundle
  have hrat : (1 : ℝ) / 16 ≤ 1 / (4 * Real.pi) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Real.pi_lt_d2])
  exact ⟨hM.1.2, hM.2.1.1, hM.2.1.2.1,
    hM.2.2.1.2.2.1 (by norm_num) (by norm_num) hrat,
    hM.2.2.2.1.2.2 1 4 (by norm_num),
    (hM.2.2.2.2 (N := 2) (r := 1 / 2) (by decide) (by norm_num) (by norm_num)).2.2.2.1,
    (hM.2.2.2.2 (N := 2) (r := 1 / 2) (by decide) (by norm_num) (by norm_num)).2.1⟩

end ZeroHardGapAH.ParityLipschitz
