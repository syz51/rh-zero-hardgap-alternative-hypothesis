/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import ZeroHardGapAH.ChowlaShell.Main
import ZeroHardGapAH.ShortExpSum.Main
import ZeroHardGapAH.PilatteDecoupling.Main
import ZeroHardGapAH.NonPretentious.Main
import ZeroHardGapAH.ParityLipschitz.Main
import ZeroHardGapAH.PureAHBase.Main
import ZeroHardGapAH.MergedClumps.Main
import MultiscaleBulk.Bulk.Main

/-!
# Table B — Formalized Classical and External Prerequisites (`KnownExternalInputs`)

Strictly segregated from Table A (`Statement*.lean`, `comparator-*.json`, and `Headline.lean`).
Every declaration here formalizes a classical or previously published theorem directly from Mathlib
for end-to-end formal-verification completeness; none is claimed as new mathematics.

1. `known_tt25_chowla_shell_covariance`: Unconditional Tao–Teräväinen (2025, `arXiv:2512.01739v2`
   Thm. 3.1(ii)) two-point logarithmic Chowla & 2-sided Plancherel shell covariance;
2. `known_mrt15_short_exp_sum`: Unconditional Matomäki–Radziwiłł–Tao (2015, 2020) short-interval
   exponential sum bound for `μ`;
3. `known_pilatte_decoupling`: Unconditional Pilatte (2023, `arXiv:2310.19357v3`) weighted
   Ihara–Bass, Schur inequality, and spectral decoupling;
4. `known_vk_zfr_and_nonpretentious`: Unconditional classical & Vinogradov–Korobov (1958)
   zero-free regions and uniform non-pretentiousness of `μ`;
5. `known_mirsky_1949`: Elementary Mirsky (1948/1949) squarefree 2-point correlation & `M_sqf > 285/1000`;
6. `known_rv23_acue_compression`: Rodgers–Vallabhaneni (2024) `ACUE~(N)` radial & discrete
   compression (explicitly demoted from Table A to Table B);
7. `known_vitali_besicovitch_cz_ccm_harper`: Vitali excision, 1D Besicovitch overlap `≤ 2`,
   1D Calderón–Zygmund cover, unconditional Hardy–Littlewood `k = 1` second moment, RH
   Carneiro–Chandee–Milinovich (2013) short-interval zero count, and uniform growing-`(C₁, k)`
   Harper bound on `B_L`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Topology NNReal ENNReal Matrix
open Complex Real Finset Filter MeasureTheory Set Matrix
open ZeroHardGapAH.ChowlaShell
open ZeroHardGapAH.ShortExpSum
open ZeroHardGapAH.PilatteDecoupling
open ZeroHardGapAH.PilatteWalks
open ZeroHardGapAH.PilatteTrace
open ZeroHardGapAH.NonPretentious
open ZeroHardGapAH.ParityLipschitz
open ZeroHardGapAH.PureAHBase
open ZeroHardGapAH.MergedClumps
open MultiscaleBulk.Bulk
open HardGapBarrier1.ShellLowerBound

namespace ZeroHardGapAH.KnownExternalInputs

noncomputable section

private lemma known_zerosIn_eq_raw (T₁ T₂ : ℝ) :
    Zeta23.zerosIn T₁ T₂ =
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂} := by
  ext ρ
  simp [Zeta23.zerosIn, Zeta23.IsNontrivialZero, and_assoc]

private lemma known_finsum_Ncount_eq_cast (T₁ T₂ : ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂},
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ)) =
      (Zeta23.Ncount T₁ T₂ : ℝ) := by
  rw [← known_zerosIn_eq_raw T₁ T₂,
    finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T₁ T₂),
    Nat.cast_sum]
  rfl

private lemma known_finsum_filter_zeros_eq (T : ℝ) (S : Set ℂ) (f : ℂ → ℝ) :
    (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} ∩ S,
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * f ρ) =
      ∑ ρ ∈ (zerosFinset T).filter (fun ρ => ρ ∈ S), (Zeta23.zeroMult ρ : ℝ) * f ρ := by
  have hfin : ({ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T} ∩ S).Finite := by
    rw [← known_zerosIn_eq_raw T (2 * T)]
    exact (Zeta23.zerosIn_finite T (2 * T)).inter_of_left S
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext ρ
  simp [zerosFinset, known_zerosIn_eq_raw, Set.Finite.mem_toFinset]

/-- **Table B.1 (Known External; Tao–Teräväinen 2025 Thm. 3.1(ii) & 2-Sided Shell Covariance):**
Unconditional logarithmically averaged & exceptional-set 2-point Möbius Chowla and simultaneous
2-sided sharp Plancherel shell covariance. -/
theorem known_tt25_chowla_shell_covariance :
    (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ} {h : ℕ}, X₀ ≤ X → 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ c →
        (1 / Real.log X) * ∫ N in Set.Icc (Real.sqrt X) X,
          |(1 / N) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| / N ≤
          C * (Real.log X) ^ (-c)) ∧
    (∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C * (Real.log X) ^ (-c) ∧
          ∀ {h : ℕ}, 1 ≤ h → (h : ℝ) ≤ (Real.log X) ^ c →
            ∀ {N : ℝ}, N ∈ Set.Icc (Real.sqrt X) X \ E →
              |(1 / N) * ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
                (ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + h) : ℝ)| ≤
                C * (Real.log X) ^ (-c)) ∧
    (∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {ω₁ ω₂ : ℝ},
              ω₁ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
              ω₂ ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
                ‖(((1 / T₀ : ℝ) : ℂ) * ∫ t : ℝ,
                    (fejerWindowShifted (t / T₀) : ℂ) *
                      shellPoly (Real.exp ω₁ * T₀ / (2 * Real.pi)) (2 * (Real.exp ω₁ * T₀ / (2 * Real.pi))) t *
                      starRingEnd ℂ (shellPoly (Real.exp ω₂ * T₀ / (2 * Real.pi)) (2 * (Real.exp ω₂ * T₀ / (2 * Real.pi))) t)) -
                  (((6 / Real.pi ^ 2) * max 0 (Real.log 2 - |ω₁ - ω₂|) : ℝ) : ℂ)‖ ≤
                  C' * (Real.log T₀) ^ (-c')) ∧
    (∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {ω : ℝ}, ω ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X)) →
              (1 / 3 : ℝ) ≤ shellEnergySmooth (Real.exp ω) T₀ ∧
              shellEnergySmooth (Real.exp ω) T₀ ≤ (1 / 2 : ℝ) ∧
              (1 / 6 : ℝ) ≤ shellEnergyUnweighted (Real.exp ω) T₀) ∧
    (∃ β c' C' X₀ : ℝ, 0 < β ∧ 0 < c' ∧ 0 < C' ∧ 16 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc (Real.sqrt X) X ∧
          (1 / Real.log X) * ∫ t in E, (1 : ℝ) / t ≤ C' * (Real.log X) ^ (-c') ∧
          ∀ {T₀ : ℝ}, T₀ ∈ Set.Icc (Real.sqrt X) X \ E →
            ∀ {R : ℕ} {ω : Fin R → ℝ},
              (∀ r : Fin R, ω r ∈ Set.Icc (2 : ℝ) (β * Real.log (Real.log X))) →
                |((1 / T₀) * ∫ t : ℝ,
                    fejerWindowShifted (t / T₀) *
                      ‖∑ r : Fin R, shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀ t‖ ^ 2) -
                  (6 / Real.pi ^ 2) * ∑ r : Fin R, ∑ s : Fin R, shellInnerProd 1 2 (fun _ => 1) (ω r) (ω s)| ≤
                  C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c') ∧
                ((∀ r s : Fin R, r ≠ s → Real.log (2 / 1) ≤ |ω r - ω s|) →
                  |((1 / T₀) * ∫ t : ℝ,
                      fejerWindowShifted (t / T₀) *
                        ‖∑ r : Fin R, shellPolyWeight 1 2 (fun _ => 1) (ω r) T₀ t‖ ^ 2) -
                    (6 / Real.pi ^ 2) * ∑ r : Fin R, shellInnerProd 1 2 (fun _ => 1) (ω r) (ω r)| ≤
                    C' * (R : ℝ) ^ 2 * (Real.log T₀) ^ (-c'))) :=
  b22_tt25_chowla_master_bundle

/-- **Table B.2 (Known External; Matomäki–Radziwiłł–Tao 2015/2020 Short-Interval Exponential Sum):**
Unconditional quantitative short-interval exponential sum bound for `μ`. -/
theorem known_mrt15_short_exp_sum :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 16 ≤ X₀ ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ 1 / 100 →
        ∀ X : ℝ, X₀ ≤ X →
          ∀ N' : ℝ, X ^ (4 / 10 : ℝ) ≤ N' → N' ≤ X →
            ∀ M : ℕ, Real.exp ((Real.log X) ^ ((1 - ε₁) / 10)) ≤ (M : ℝ) →
              (M : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 10 : ℝ)) →
              ∀ α : ℝ,
                (1 / N') * ∑ n ∈ Finset.Ioc ⌊N'⌋₊ ⌊2 * N'⌋₊,
                  ‖((1 / (M : ℝ) : ℝ) : ℂ) * ∑ m ∈ Finset.Icc (n + 1) (n + M),
                    (ArithmeticFunction.moebius m : ℂ) * Complex.exp (2 * Real.pi * Complex.I * α * (m : ℂ))‖ ≤
                  C * (Real.log X) ^ (-c) :=
  tt25_short_exp_sum_mu

/-- **Table B.3 (Known External; Pilatte 2023 & Tao–Teräväinen 2025 Thm. 3.3 Decoupling):**
Unconditional weighted Ihara–Bass, Schur's inequality, spectral tail/radius, and real/complex
Pilatte decoupling. -/
theorem known_pilatte_decoupling :
    (∀ {I : Finset ℤ} {E : Finset (ℤ × ℤ)},
        (∀ e ∈ E, e.1 ∈ I ∧ e.2 ∈ I) →
        (∀ e ∈ E, (e.2, e.1) ∈ E) → (∀ e ∈ E, e.1 ≠ e.2) →
        ∀ {w : ℤ → ℤ → ℝ}, (∀ x y, w x y = w y x) →
        (∀ x y, (x, y) ∉ E → w x y = 0) →
        ∀ {u : ℝ}, (∀ e ∈ E, 1 - u ^ 2 * w e.1 e.2 ^ 2 ≠ 0) →
          (1 - u • nbMatrixK E w).det =
            (∏ e ∈ posEdges E, (1 - u ^ 2 * w e.1 e.2 ^ 2)) *
              (1 - u • adjMatrixK I w + u ^ 2 • (iharaD I w u - iharaO I w u)).det)
    ∧ ((∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
          (M.charpoly.roots.map (fun z => ‖z‖ ^ 2)).sum ≤ (Matrix.trace (Mᴴ * M)).re)
      ∧ (∀ {ε₁ : ℝ} {H J J' : ℕ}, 0 < ε₁ → ε₁ ≤ 1 / 2000 →
          Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) → 1 ≤ J →
          (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) → 1 ≤ J' →
          ∀ {idx : Fin J' → Fin J}, StrictMono idx →
          ∀ {V_bd : ℝ}, pilatteVMax ε₁ H J ≤ V_bd →
          ∀ {c : ℕ → ℝ}, (∀ d, |c d| ≤ 1) →
          ∀ {a b : ℤ}, Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ) →
            let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
            let Y : Set ℤ := typicalSetYL P (pilatteL ε₁ H)
            let M_Y := nbMatrix (primeDirEdges P (Finset.Icc a b)) (centeredWeight c P Y (Finset.Icc a b))
            let R : ℝ := Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2)
            (((Finset.Icc a b).filter (fun n => n ∉ Y)).card : ℝ) ≤
              (pilatteH0 ε₁ H) ^ (-(1 / 3 : ℝ)) * ((Finset.Icc a b).card : ℝ) ∧
            ((((M_Y.map Complex.ofReal).charpoly.roots.filter (fun z => R ≤ ‖z‖)).card : ℝ) ≤
              ((Finset.Icc a b).card : ℝ) / (H : ℝ) ^ 3)))
    ∧ (∀ {ε₁ : ℝ} {H J J' : ℕ}, 0 < ε₁ → ε₁ ≤ 1 / 2000 →
        Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) → 1 ≤ J →
        (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) → 1 ≤ J' →
        ∀ {idx : Fin J' → Fin J}, StrictMono idx →
        ∀ {c : ℕ → ℝ}, (∀ d, |c d| ≤ 1) →
        ∀ {a b : ℤ}, Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ) →
          let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
          let V₀ : ℝ := pilatteVMax ε₁ H J
          let I := Finset.Icc a b
          ∃ X : Finset ℤ, ∃ hX : X ⊆ I,
            (((I \ X).card : ℝ) ≤ 7 * Real.exp (-((J' : ℝ) * V₀) / 3) * (I.card : ℝ)) ∧
            ∀ j, |(isHermitian_submatrix (adjMatrix_centeredWeight_isHermitian c P Set.univ I)
              (fun x : {x // x ∈ X} => (⟨x.1, hX x.2⟩ : {x // x ∈ I}))).eigenvalues₀ j| ≤
              2 * Real.exp (12 * (J' : ℝ)) * V₀ ^ ((J' : ℝ) / 2))
    ∧ ((∀ {ε₁ : ℝ} {H J J' : ℕ}, 0 < ε₁ → ε₁ ≤ 1 / 2000 →
          Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) → 1 ≤ J →
          (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) → 1 ≤ J' →
          ∀ {idx : Fin J' → Fin J}, StrictMono idx →
          ∀ {V_bd : ℝ}, pilatteVMax ε₁ H J ≤ V_bd →
          ∀ {c : ℕ → ℝ}, (∀ d, |c d| ≤ 1) →
          ∀ {g : ℤ → ℝ}, (∀ n, |g n| ≤ 1) →
          ∀ (b_res : ℕ → ℤ) {σ : ℤ}, (σ = 1 ∨ σ = -1) →
          ∀ {a b : ℤ}, Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ) →
            let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
            |∑ d ∈ primeProducts P, c d *
              ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
                ∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n| ≤
              2 * Real.exp (12 * (J' : ℝ)) * V_bd ^ ((J' : ℝ) / 2) * ((Finset.Icc a b).card : ℝ))
      ∧ (∀ {ε₁ : ℝ} {H J J' : ℕ}, 0 < ε₁ → ε₁ ≤ Real.exp (-1201) →
          Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) → 1 ≤ J →
          (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) → 1 ≤ J' →
          ∀ {idx : Fin J' → Fin J}, StrictMono idx →
          ∀ {V_bd : ℝ}, pilatteVMax ε₁ H J ≤ V_bd →
          ∀ {c : ℕ → ℝ}, (∀ d, |c d| ≤ 1) →
          ∀ {g : ℤ → ℝ}, (∀ n, |g n| ≤ 1) →
          ∀ (b_res : ℕ → ℤ) {σ : ℤ}, (σ = 1 ∨ σ = -1) →
          ∀ {a b : ℤ}, Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ) →
            let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
            |∑ d ∈ primeProducts P, c d *
              ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
                ∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n| ≤
              2 * V_bd ^ ((51 / 100 : ℝ) * (J' : ℝ)) * ((Finset.Icc a b).card : ℝ))
      ∧ (∀ {ε₁ : ℝ} {H J J' : ℕ}, 0 < ε₁ → ε₁ ≤ Real.exp (-1201) →
          Real.exp (Real.exp (1000 / ε₁ ^ 2)) ≤ (H : ℝ) → 1 ≤ J →
          (J : ℝ) ≤ ε₁ ^ 2 * Real.log (Real.log (H : ℝ)) → 1 ≤ J' →
          ∀ {idx : Fin J' → Fin J}, StrictMono idx →
          ∀ {V_bd : ℝ}, pilatteVMax ε₁ H J ≤ V_bd →
          ∀ {c : ℕ → ℝ}, (∀ d, |c d| ≤ 1) →
          ∀ {g : ℤ → ℂ}, (∀ n, ‖g n‖ ≤ 1) →
          ∀ (b_res : ℕ → ℤ) {σ : ℤ}, (σ = 1 ∨ σ = -1) →
          ∀ {a b : ℤ}, Real.exp ((Real.log (H : ℝ)) ^ (201 / 100 : ℝ)) ≤ ((Finset.Icc a b).card : ℝ) →
            let P : Fin J' → Finset ℕ := fun k => pilattePrimeSet ε₁ H J (idx k).1
            ‖∑ d ∈ primeProducts P, (c d : ℂ) *
              ∑ n ∈ Finset.Icc a b, g n * g (n + σ * (d : ℤ)) *
                ((∏ k : Fin J', centeredShiftFactor (dPrime P (d : ℤ) k) (b_res (dPrime P (d : ℤ) k)) n : ℝ) : ℂ)‖ ≤
              12 * V_bd ^ ((51 / 100 : ℝ) * (J' : ℝ)) * ((Finset.Icc a b).card : ℝ))) :=
  b22_tt25_decoupling_master_bundle

/-- **Table B.4 (Known Classical; Vinogradov–Korobov 1958 ZFR & Uniform Non-Pretentiousness of `μ`):**
Unconditional classical & Vinogradov–Korobov zero-free regions for `L(s, χ)` and uniform
non-pretentiousness of `μ`. -/
theorem known_vk_zfr_and_nonpretentious :
    (∃ c_cl : ℝ, 0 < c_cl ∧ c_cl ≤ 1 / 4 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {σ t : ℝ},
        5 ≤ |t| →
        1 - c_cl / Real.log (((q : ℝ) + 2) * (|t| + 2)) ≤ σ →
        χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
    (∃ c_vk : ℝ, 0 < c_vk ∧ c_vk ≤ 1 / 4 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {σ t : ℝ},
        Real.exp 100 ≤ |t| →
        (q : ℝ) ≤ (Real.log (|t| + 2)) ^ (1 / 25 : ℝ) →
        1 - c_vk / ((Real.log (|t| + 2)) ^ (2 / 3 : ℝ) *
          (Real.log (Real.log (|t| + 2))) ^ (1 / 3 : ℝ)) ≤ σ →
        χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0) ∧
    (∃ c₀ C₀ C₁ X₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < C₁ ∧ 16 ≤ X₀ ∧
      (∀ X : ℝ, X₀ ≤ X →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ (1 / 125 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
            c₀ * Real.log (Real.log X) - C₀ ≤
              pretentiousDistSq (fun n => (ArithmeticFunction.moebius n : ℂ))
                (fun n => χ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)) X) ∧
      (∀ X : ℝ, X₀ ≤ X →
        Real.exp (-muUniformM X (X ^ 2) ((Real.log X) ^ (1 / 125 : ℝ))) ≤
          C₁ * (Real.log X) ^ (-c₀))) :=
  ⟨classical_LFunction_zfr, vk_LFunction_zfr, b22_tt25_nonpretentious_master_bundle⟩

/-- **Table B.5 (Known Classical; Mirsky 1948/1949 Elementary Squarefree 2-Point Correlation):**
Quantitative `O(X^{-1/3} log X)` squarefree pair correlation and certified `M_sqf > 285/1000`. -/
theorem known_mirsky_1949 :
    (∀ {h X : ℕ}, Squarefree h → 8 ≤ X → h ≤ X →
      |sqfPairSum X h / (X : ℝ) - mirskyP2| ≤
        (39 + 12 * Real.log (X : ℝ)) * ((X : ℝ) ^ (-(1 / 3 : ℝ)))) ∧
    (285 / 1000 : ℝ) < M_sqf :=
  ⟨fun hsqf hX8 hXh => mirsky_sqf_pair_explicit_cube_root_bound hsqf hX8 hXh,
   M_sqf_gt_285_div_1000⟩

/-- **Table B.6 (Known External; Rodgers–Vallabhaneni 2024 `ACUE~(N)` Compression — Demoted to Table B):**
Circle-averaged radial negative-moment compression, Gram determinant `det G_N = (2N)^N`, and exact
discrete residue expectation `(N + 1) / (2 N) ∈ (1/2, 1)`. -/
theorem known_rv23_acue_compression :
    ∀ {N : ℕ} {r : ℝ}, 2 ≤ N → 0 < r → r < 1 →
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
      ∧ ((N : ℝ) + 1) / (2 * (N : ℝ)) < 1 :=
  b22_parity_and_lipschitz_master_bundle.2.2.2.2

/-- **Table B.7 (Known Classical/External; Vitali, Besicovitch, CZ, Hardy–Littlewood, CCM, Harper):**
Vitali disjoint excision, 1D Besicovitch overlap `≤ 2`, 1D Calderón–Zygmund cover, unconditional
Hardy–Littlewood `k = 1` second moment, RH Carneiro–Chandee–Milinovich (2013) short-interval zero
count, and uniform growing-`(C₁, k)` Harper bound on `B_L`. -/
theorem known_vitali_besicovitch_cz_ccm_harper :
    (∀ (E : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ E, 1 ≤ m γ) →
      ∀ {τ gap : ℝ}, 0 < τ → 0 ≤ gap →
        ∃ comps : List (ℝ × ℝ),
          (∀ I ∈ comps, I.1 ≤ I.2) ∧
          comps.Pairwise (fun a b => a.2 + gap < b.1) ∧
          (∀ u : ℝ, hlExceeds E m τ u → ∃ I ∈ comps, u ∈ Set.Icc I.1 I.2) ∧
          comps.length ≤ E.card ∧
          (comps.map (fun I => I.2 - I.1)).sum ≤ 3 * totalBadMass E m / τ + gap * (E.card : ℝ) ∧
          MeasureTheory.volume (⋃ I ∈ comps, Set.Icc I.1 I.2) ≤
            ENNReal.ofReal (3 * totalBadMass E m / τ + gap * (E.card : ℝ))) ∧
    (∀ S : Finset (ℝ × ℝ), ∃ B : Finset (ℝ × ℝ), B ⊆ S ∧
      (⋃ I ∈ B, Set.Icc I.1 I.2) = (⋃ I ∈ S, Set.Icc I.1 I.2) ∧
      ∀ x : ℝ, (B.filter (fun I => x ∈ Set.Icc I.1 I.2)).card ≤ 2) ∧
    (∀ (Z : Finset ℝ) (m : ℝ → ℕ), (∀ γ ∈ Z, 1 ≤ m γ) →
      ∀ {T M₀ : ℝ}, 2 * Real.pi < T → 0 < M₀ →
        ∃ (boxes rawComps : List (ℝ × ℝ)),
          rawComps.Pairwise (fun a b => a.2 ≤ b.1) ∧
          (∀ u : ℝ, u ∈ czSuperlevel Z m (alpha0 T) M₀ ↔ ∃ C ∈ rawComps, C.1 < u ∧ u < C.2) ∧
          (∀ I ∈ boxes, 1 ≤ unfoldedWidth T I.1 I.2) ∧
          boxes.Pairwise (fun a b => a.2 < b.1) ∧
          czSuperlevel Z m (alpha0 T) M₀ ⊆ ⋃ I ∈ boxes, Set.Ioo I.1 I.2 ∧
          (boxes.map (fun I => unfoldedWidth T I.1 I.2)).sum ≤
            3 * (rawComps.map (fun C => unfoldedWidth T C.1 C.2)).sum ∧
          (∀ I ∈ boxes,
            M₀ / 6 ≤ badMassOpen Z m I.1 I.2 / unfoldedWidth T I.1 I.2 ∧
            (∀ γ ∈ Z, Real.pi / ((M₀ + 1) * L_T T) ≤ |I.1 - γ|) ∧
            (∀ γ ∈ Z, Real.pi / ((M₀ + 1) * L_T T) ≤ |I.2 - γ|) ∧
            IsBoundaryDensityBounded Z m (alpha0 T) M₀ I.1 ∧
            IsBoundaryDensityBounded Z m (alpha0 T) M₀ I.2) ∧
          IsBLDOutside Z m (alpha0 T) M₀ boxes ∧
          (∀ (Zg E : Finset ℝ) {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → 18 / δ ≤ M₀ →
            Z ⊆ Zg ∪ E → (∀ γ ∈ Zg, m γ = 1) →
            (∀ γ₁ ∈ Zg, ∀ γ₂ ∈ Zg, γ₁ < γ₂ → δ * alpha0 T ≤ γ₂ - γ₁) →
            ∀ I ∈ boxes, (1 / 2 : ℝ) * badMassOpen Z m I.1 I.2 ≤ badMassOpen E m I.1 I.2)) ∧
    (∀ {T σ : ℝ}, 10 ≤ T → 0 ≤ σ → σ ≤ 2 →
      (1 / T) * ∫ t in T..(2 * T),
        ‖riemannZeta (((1 / 2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤ 350 * Real.log T) ∧
    (∃ T₀ C_CCM : ℝ, 1000 ≤ T₀ ∧ 0 < C_CCM ∧
      ∀ (_hRH : RiemannHypothesis) {T t h : ℝ},
        T₀ ≤ T → T / 2 ≤ t → t ≤ 3 * T → 0 ≤ h → h ≤ 1 →
        let zerosI : Set ℂ :=
          {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ t < ρ.im ∧ ρ.im ≤ t + h}
        let NcountI : ℝ := ∑ᶠ ρ ∈ zerosI, ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
        |NcountI - (h / (2 * Real.pi)) * L_T T| ≤ C_CCM * (L_T T / L_2 T)) ∧
    (∀ (_hRH : RiemannHypothesis) {K_max : ℝ}, (1 / 2 : ℝ) ≤ K_max →
      ∃ A_Har T₀ : ℝ, 0 < A_Har ∧ 1000 ≤ T₀ ∧
        ∀ {T k C₀ C₁ : ℝ}, T₀ ≤ T → 1 / 2 ≤ k → k ≤ K_max → 1 ≤ C₀ →
          2 ≤ C₁ → C₁ ≤ L_2 T / 4 →
          let zeros : Set ℂ :=
            {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T}
          ∑ᶠ ρ ∈ zeros ∩ B_L T C₀ C₁,
            ((analyticOrderAt riemannZeta ρ).toNat : ℝ) * ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
            C₀ ^ k * Real.exp (A_Har * C₁ ^ (2 * k) * (Real.log C₁) ^ 8) *
              T * (L_T T) ^ ((k - 1) ^ 2)) := by
  refine ⟨fun E m hm {_ _} hτ hgap => hl_vitali_disjoint_excision E m hm hτ hgap,
    fun S => besicovitch_1d_overlap_le_two S,
    fun Z m hm {_ _} hT hM₀ => cz_besicovitch_nudge_merge_theorem Z m hm hT hM₀,
    fun hT hσ0 hσ2 => hardy_littlewood_second_moment_le hT hσ0 hσ2,
    ?_,
    fun hRH {K_max} hKm => ?_⟩
  · obtain ⟨T₀, C_CCM, hT₀, hC, hbd⟩ := rh_ccm_short_interval_zero_count
    refine ⟨T₀, C_CCM, hT₀, hC, fun hRH {T t h} hT htlo hthi hh0 hh1 => ?_⟩
    simpa only [known_finsum_Ncount_eq_cast] using hbd hRH hT htlo hthi hh0 hh1
  · obtain ⟨A_Har, T₀, hA, hT₀, hbd⟩ := f153_uniform_growing_C1_bound hRH hKm
    refine ⟨A_Har, T₀, hA, hT₀, fun {T k C₀ C₁} hT hk1 hk2 hC₀ hC₁1 hC₁2 => ?_⟩
    have hJ := (hbd hT hk1 hk2 hC₀ hC₁1 hC₁2).2
    simpa only [known_finsum_filter_zeros_eq, J_neg_subset] using hJ

end

end ZeroHardGapAH.KnownExternalInputs
