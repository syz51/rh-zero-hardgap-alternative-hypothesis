/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.RationalMVT.RatSteinhaus
import MicroWindow.RationalMVT.RatLG_Sigma3_Part1
import HardGapBarrier1.LandauGonek.T3A_GonekFormula
import HardGapBarrier1.T1_Defs

/-!
# companion Theorem 3(2) — Prime-Power Shift `ratShift` & RH Zero-Sum Expansion

Pure-Mathlib algebraic expansion and prime-power shift identities supporting `RatLG.lean`:
1. `ratShift`: prime-power shift sum `∑_{q ≤ X₁ X₂, IsPrimePow q} (Λ q / √q) Re(∑_{r₂ = q r₁} c_{r₁} conj(c_{r₂}))`.
2. `ratShift_eq_prime_pow_sum`: equivalence with the `(p, k)` sum `log p / p^{k/2}`.
3. `ratShift_eq_steinhaus_sum`: exact Steinhaus representation `E_r[|Ĥ|² · Re(X(p)^k)]` (Wave 2 bridge).
4. `ratShift_eq_ordered_vonMangoldtReal`: equivalence with the ordered `vonMangoldtReal` sum.
5. `norm_ratPoly_sq_of_re_half` & `ratPoly_sq_expand_of_RH`: exact RH expansion of
   `∑_{T < γ ≤ 2T} m_ρ |H(γ)|²`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Classical
open Complex Real Finset

namespace MicroWindow.RationalMVT

noncomputable section

/-! ## 1. Prime-Power Shift `ratShift` & Equivalences -/

/-- Prime-power shift `Re (∑_{r₂ = q r₁, IsPrimePow q} c_{r₁} conj(c_{r₂}) Λ(q) / √q)`. -/
def ratShift (X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) : ℝ :=
  ∑ q ∈ (Finset.Icc 2 (X₁ * X₂)).filter IsPrimePow,
    (Λ q / Real.sqrt (q : ℝ)) *
      (∑ r₁ ∈ ratSet X₁ X₂, ∑ r₂ ∈ ratSet X₁ X₂,
        if r₂.1 * r₁.2 = q * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0).re

/-- Equivalence of `ratShift` with the explicit `(p, k)` prime-power double sum
`∑_{p ≤ X₁ X₂} ∑_{1 ≤ k ≤ log_p(X₁ X₂)} (log p / p^{k/2}) Re(∑_{r₂ = p^k r₁} c_{r₁} conj(c_{r₂}))`. -/
lemma ratShift_eq_prime_pow_sum (X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) :
    ratShift X₁ X₂ c =
      ∑ p ∈ (Finset.Icc 2 (X₁ * X₂)).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 1 (Nat.log p (X₁ * X₂)),
          (Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2)) *
            (∑ r₁ ∈ ratSet X₁ X₂, ∑ r₂ ∈ ratSet X₁ X₂,
              if r₂.1 * r₁.2 = p ^ k * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0).re := by
  unfold ratShift
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun q _ => ⟨q.minFac, q.factorization q.minFac⟩) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hqI, hpp⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, hqX⟩ := Finset.mem_Icc.mp hqI
    obtain ⟨p, k, hp, hk0, hpk⟩ := (isPrimePow_nat_iff q).mp hpp
    have hmf : q.minFac = p := by
      rw [← hpk, HardGapBarrier1.LandauGonek.minFac_prime_pow hp (by omega)]
    have hfac : q.factorization p = k := by rw [← hpk, hp.factorization_pow]; simp
    have hp_le : p ≤ X₁ * X₂ := (Nat.le_self_pow (by omega) p).trans (hpk ▸ hqX)
    have hk_le : k ≤ Nat.log p (X₁ * X₂) := Nat.le_log_of_pow_le hp.one_lt (hpk ▸ hqX)
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, hmf, hfac]
    exact ⟨⟨⟨hp.two_le, hp_le⟩, hp⟩, by omega, hk_le⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨p₁, k₁, hp₁, hk₁, hpk₁⟩ := (isPrimePow_nat_iff q₁).mp (Finset.mem_filter.mp hq₁).2
    obtain ⟨p₂, k₂, hp₂, hk₂, hpk₂⟩ := (isPrimePow_nat_iff q₂).mp (Finset.mem_filter.mp hq₂).2
    have hmf₁ : q₁.minFac = p₁ := by
      rw [← hpk₁, HardGapBarrier1.LandauGonek.minFac_prime_pow hp₁ (by omega)]
    have hmf₂ : q₂.minFac = p₂ := by
      rw [← hpk₂, HardGapBarrier1.LandauGonek.minFac_prime_pow hp₂ (by omega)]
    have hfac₁ : q₁.factorization p₁ = k₁ := by rw [← hpk₁, hp₁.factorization_pow]; simp
    have hfac₂ : q₂.factorization p₂ = k₂ := by rw [← hpk₂, hp₂.factorization_pow]; simp
    simp only [hmf₁, hmf₂, hfac₁, hfac₂, Sigma.mk.injEq, heq_eq_eq] at heq
    rw [← hpk₁, ← hpk₂, heq.1, heq.2]
  · intro ⟨p, k⟩ hpk
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hpk
    obtain ⟨⟨⟨_, _⟩, hp⟩, hk1, hk_le⟩ := hpk
    have hX0 : X₁ * X₂ ≠ 0 := by
      intro h0; rw [h0, Nat.log_zero_right] at hk_le; omega
    have hpow_le : p ^ k ≤ X₁ * X₂ :=
      (Nat.pow_le_pow_right hp.one_lt.le hk_le).trans (Nat.pow_log_le_self p hX0)
    have hpow_ge2 : 2 ≤ p ^ k := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    have hpp : IsPrimePow (p ^ k) := hp.isPrimePow.pow (by omega)
    refine ⟨p ^ k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpow_ge2, hpow_le⟩, hpp⟩, ?_⟩
    have hmf : (p ^ k).minFac = p := HardGapBarrier1.LandauGonek.minFac_prime_pow hp (by omega)
    have hfac : (p ^ k).factorization p = k := by rw [hp.factorization_pow]; simp
    simp only [hmf, hfac]
  · intro q hq
    obtain ⟨p, k, hp, hk0, hpk⟩ := (isPrimePow_nat_iff q).mp (Finset.mem_filter.mp hq).2
    have hmf : q.minFac = p := by
      rw [← hpk, HardGapBarrier1.LandauGonek.minFac_prime_pow hp (by omega)]
    have hfac : q.factorization p = k := by rw [← hpk, hp.factorization_pow]; simp
    simp only [hmf, hfac]
    have hlam : Λ q = Real.log (p : ℝ) := by
      rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hsqrt : Real.sqrt (q : ℝ) = (p : ℝ) ^ ((k : ℝ) / 2) := by
      rw [← hpk, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) k,
        ← Real.rpow_mul (Nat.cast_nonneg p)]
      congr 1; ring
    rw [hlam, hsqrt, ← hpk]

/-- **Steinhaus Representation of `ratShift` (Wave 2 `SeamAB` bridge):**
For any `max X₁ X₂ ≤ M`, `ratShift X₁ X₂ c` equals the prime-power sum over `p ∈ primesUpTo (max X₁ X₂)`
of Steinhaus correlations `E_r[|Ĥ|² · Re(X(p)^k)]`. -/
theorem ratShift_eq_steinhaus_sum {M X₁ X₂ : ℕ} (hM : max X₁ X₂ ≤ M) (c : ℕ × ℕ → ℂ) :
    ratShift X₁ X₂ c =
      ∑ p ∈ (primesUpTo (max X₁ X₂)).attach,
        ∑ k ∈ Finset.Icc 1 (Nat.log p.1 (X₁ * X₂)),
          (Real.log (p.1 : ℝ) / (p.1 : ℝ) ^ ((k : ℝ) / 2)) *
            ∫ ω : SteinhausSpace M,
              ‖steinhausRatPoly M X₁ X₂ c ω‖ ^ 2 *
                (fourier (k : ℤ) (ω ⟨p.1, mem_primesUpTo.mpr
                  ⟨(mem_primesUpTo.mp p.2).1.trans hM, (mem_primesUpTo.mp p.2).2⟩⟩)).re
              ∂(steinhausMeasure M) := by
  by_cases h0 : X₁ = 0 ∨ X₂ = 0
  · have hR : ratSet X₁ X₂ = ∅ := by
      ext r; simp only [mem_ratSet, Finset.notMem_empty, iff_false]
      rcases h0 with rfl | rfl <;> omega
    have hpoly : ∀ ω : SteinhausSpace M, steinhausRatPoly M X₁ X₂ c ω = 0 := fun ω => by
      simp [steinhausRatPoly, hR]
    simp [ratShift, hR, hpoly]
  · push Not at h0
    have hX₁ : 1 ≤ X₁ := Nat.pos_of_ne_zero h0.1
    have hX₂ : 1 ≤ X₂ := Nat.pos_of_ne_zero h0.2
    have hmax_le : max X₁ X₂ ≤ X₁ * X₂ :=
      max_le (Nat.le_mul_of_pos_right X₁ hX₂) (Nat.le_mul_of_pos_left X₂ hX₁)
    rw [ratShift_eq_prime_pow_sum]
    have hsub : primesUpTo (max X₁ X₂) ⊆ (Finset.Icc 2 (X₁ * X₂)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hp_le, hp_pr⟩ := mem_primesUpTo.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, hp_le.trans hmax_le⟩, hp_pr⟩
    have hdrop : ∑ p ∈ (Finset.Icc 2 (X₁ * X₂)).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 1 (Nat.log p (X₁ * X₂)),
            (Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2)) *
              (∑ r₁ ∈ ratSet X₁ X₂, ∑ r₂ ∈ ratSet X₁ X₂,
                if r₂.1 * r₁.2 = p ^ k * (r₁.1 * r₂.2) then
                  c r₁ * starRingEnd ℂ (c r₂) else 0).re =
        ∑ p ∈ primesUpTo (max X₁ X₂),
          ∑ k ∈ Finset.Icc 1 (Nat.log p (X₁ * X₂)),
            (Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2)) *
              (∑ r₁ ∈ ratSet X₁ X₂, ∑ r₂ ∈ ratSet X₁ X₂,
                if r₂.1 * r₁.2 = p ^ k * (r₁.1 * r₂.2) then
                  c r₁ * starRingEnd ℂ (c r₂) else 0).re := by
      refine (Finset.sum_subset hsub fun p hp hpnot => ?_).symm
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_gt : max X₁ X₂ < p := by
        by_contra hle; push Not at hle
        exact hpnot (mem_primesUpTo.mpr ⟨hle, hp_pr⟩)
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hzero : (∑ r₁ ∈ ratSet X₁ X₂, ∑ r₂ ∈ ratSet X₁ X₂,
          if r₂.1 * r₁.2 = p ^ k * (r₁.1 * r₂.2) then
            c r₁ * starRingEnd ℂ (c r₂) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r₁ hr₁ => Finset.sum_eq_zero fun r₂ hr₂ => ?_
        refine ite_eq_right_iff.mpr fun heq => False.elim ?_
        have hdvd_pow : p ∣ p ^ k := dvd_pow_self p (by omega)
        have hdvd : p ∣ r₂.1 * r₁.2 := by
          rw [heq]; exact dvd_mul_of_dvd_left hdvd_pow _
        rcases hp_pr.dvd_mul.mp hdvd with h1 | h2
        · have := Nat.le_of_dvd (ratSet_pos_fst hr₂) h1
          have := ratSet_le_fst hr₂
          omega
        · have := Nat.le_of_dvd (ratSet_pos_snd hr₁) h2
          have := ratSet_le_snd hr₁
          omega
      rw [hzero, Complex.zero_re, mul_zero]
    rw [hdrop, ← Finset.sum_attach (primesUpTo (max X₁ X₂))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
    have hpM : p.1 ∈ primesUpTo M :=
      mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp p.2).1.trans hM, (mem_primesUpTo.mp p.2).2⟩
    rw [steinhaus_prime_power_shift hM c hpM k]

/-- Equivalence of `ratShift` with the ordered `vonMangoldtReal` off-diagonal sum. -/
lemma ratShift_eq_ordered_vonMangoldtReal (X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) :
    (∑ r₁ ∈ ratSet X₁ X₂,
      ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
          (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) : ℂ)).re =
      ratShift X₁ X₂ c := by
  set R := ratSet X₁ X₂
  set Q := (Finset.Icc 2 (X₁ * X₂)).filter IsPrimePow
  rw [Complex.re_sum]
  have hrew : ∀ r₁ ∈ R,
      (∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
          (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) : ℂ)).re =
      ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) /
          Real.sqrt (ratVal r₂ / ratVal r₁)) * (c r₁ * starRingEnd ℂ (c r₂)).re := fun r₁ _ => by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have hmul : (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
          (HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) : ℂ) =
        ((HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) /
          Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ) * (c r₁ * starRingEnd ℂ (c r₂)) := by
      rw [Complex.ofReal_div]; ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [Finset.sum_congr rfl hrew]
  unfold ratShift
  have hrhs_swap : ∑ q ∈ Q, (Λ q / Real.sqrt (q : ℝ)) *
        (∑ r₁ ∈ R, ∑ r₂ ∈ R,
          if r₂.1 * r₁.2 = q * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0).re =
      ∑ r₁ ∈ R, ∑ r₂ ∈ R, ∑ q ∈ Q,
        if r₂.1 * r₁.2 = q * (r₁.1 * r₂.2) then
          (Λ q / Real.sqrt (q : ℝ)) * (c r₁ * starRingEnd ℂ (c r₂)).re
        else 0 := by
    have h1 : ∀ q ∈ Q, (Λ q / Real.sqrt (q : ℝ)) *
          (∑ r₁ ∈ R, ∑ r₂ ∈ R,
            if r₂.1 * r₁.2 = q * (r₁.1 * r₂.2) then c r₁ * starRingEnd ℂ (c r₂) else 0).re =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R,
          if r₂.1 * r₁.2 = q * (r₁.1 * r₂.2) then
            (Λ q / Real.sqrt (q : ℝ)) * (c r₁ * starRingEnd ℂ (c r₂)).re
          else 0 := fun q _ => by
      simp_rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
  rw [hrhs_swap]
  refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
  have hB_pos : 0 < r₁.1 * r₂.2 := Nat.mul_pos (ratSet_pos_fst hr₁) (ratSet_pos_snd hr₂)
  have hB_R : (0 : ℝ) < ((r₁.1 * r₂.2 : ℕ) : ℝ) := Nat.cast_pos.mpr hB_pos
  by_cases hlt : r₁.1 * r₂.2 < r₂.1 * r₁.2
  · simp only [hlt, ↓reduceIte]
    by_cases hdvd : (r₁.1 * r₂.2) ∣ (r₂.1 * r₁.2)
    · set q₀ := (r₂.1 * r₁.2) / (r₁.1 * r₂.2)
      have hq₀_mul : q₀ * (r₁.1 * r₂.2) = r₂.1 * r₁.2 := by
        rw [mul_comm]; exact Nat.mul_div_cancel' hdvd
      have hq₀_ge2 : 2 ≤ q₀ := by
        by_contra hlt2; push Not at hlt2
        have : q₀ * (r₁.1 * r₂.2) ≤ 1 * (r₁.1 * r₂.2) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hq₀_le : q₀ ≤ X₁ * X₂ := by
        have h1 : r₂.1 * r₁.2 ≤ X₁ * X₂ := Nat.mul_le_mul (ratSet_le_fst hr₂) (ratSet_le_snd hr₁)
        have h2 : q₀ ≤ q₀ * (r₁.1 * r₂.2) := Nat.le_mul_of_pos_right _ hB_pos
        omega
      have hrat_eq : ratVal r₂ / ratVal r₁ = (q₀ : ℝ) := by
        rw [ratVal_div_eq hr₁ hr₂, ← hq₀_mul, Nat.cast_mul, mul_div_cancel_right₀ _ hB_R.ne']
      rw [hrat_eq, HardGapBarrier1.LandauGonek.vonMangoldtReal_natCast]
      by_cases hpp : IsPrimePow q₀
      · have hq₀Q : q₀ ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq₀_ge2, hq₀_le⟩, hpp⟩
        symm
        rw [Finset.sum_eq_single q₀]
        · simp [hq₀_mul]
        · intro q _ hne
          have : r₂.1 * r₁.2 ≠ q * (r₁.1 * r₂.2) := fun heq =>
            hne (Nat.eq_of_mul_eq_mul_right hB_pos (heq.symm.trans hq₀_mul.symm))
          simp [this]
        · intro h; exact absurd hq₀Q h
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_div, zero_mul]
        symm
        refine Finset.sum_eq_zero fun q hq => ?_
        have hne : r₂.1 * r₁.2 ≠ q * (r₁.1 * r₂.2) := fun heq => by
          have hqq₀ : q = q₀ := Nat.eq_of_mul_eq_mul_right hB_pos (heq.symm.trans hq₀_mul.symm)
          exact hpp (hqq₀ ▸ (Finset.mem_filter.mp hq).2)
        simp [hne]
    · have hvm0 : HardGapBarrier1.LandauGonek.vonMangoldtReal (ratVal r₂ / ratVal r₁) = 0 := by
        apply HardGapBarrier1.LandauGonek.vonMangoldtReal_of_not_nat
        intro k hk
        rw [ratVal_div_eq hr₁ hr₂] at hk
        have hmul_r : ((r₂.1 * r₁.2 : ℕ) : ℝ) = (k : ℝ) * ((r₁.1 * r₂.2 : ℕ) : ℝ) := by
          have := (div_eq_iff hB_R.ne').mp hk.symm; linarith
        have hmul_n : r₂.1 * r₁.2 = k * (r₁.1 * r₂.2) := by exact_mod_cast hmul_r
        exact hdvd ⟨k, by linarith⟩
      rw [hvm0, zero_div, zero_mul]
      symm
      refine Finset.sum_eq_zero fun q _ => ?_
      have hne : r₂.1 * r₁.2 ≠ q * (r₁.1 * r₂.2) := fun heq => hdvd ⟨q, by linarith⟩
      simp [hne]
  · simp only [hlt, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hne : r₂.1 * r₁.2 ≠ q * (r₁.1 * r₂.2) := by
      intro heq
      have : r₁.1 * r₂.2 < q * (r₁.1 * r₂.2) := by nlinarith
      omega
    simp [hne]

/-! ## 2. Exact Expansion of `∑_{T < γ ≤ 2T} m_ρ |H(γ)|²` under `RiemannHypothesis` -/

/-- Pointwise expansion of `‖ratPoly X₁ X₂ c ρ.im‖²` when `ρ.re = 1 / 2`. -/
lemma norm_ratPoly_sq_of_re_half (X₁ X₂ : ℕ) (c : ℕ × ℕ → ℂ) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2 =
      ratDiag X₁ X₂ c +
      2 * (∑ r₁ ∈ ratSet X₁ X₂,
        ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
            HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁) ρ).re := by
  set R := ratSet X₁ X₂
  set f : ℕ × ℕ → ℂ := fun r => c r * ((ratVal r : ℂ) ^ (-(ρ.im : ℂ) * Complex.I))
  have hterm : ∀ r₁ ∈ R, ∀ r₂ ∈ R,
      f r₁ * starRingEnd ℂ (f r₂) =
        (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
          HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁) ρ := fun r₁ hr₁ r₂ hr₂ => by
    have h1 := ratVal_pos hr₁
    have h2 := ratVal_pos hr₂
    have hy := div_pos h2 h1
    have hsq_pos : 0 < Real.sqrt (ratVal r₂ / ratVal r₁) := Real.sqrt_pos.mpr hy
    have hsq_ne : ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hρ]
      · simp
    have hxpow_eq : HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁) ρ =
        ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ) *
          Complex.exp (((ρ.im * Real.log (ratVal r₂ / ratVal r₁) : ℝ) : ℂ) * Complex.I) := by
      unfold HardGapBarrier1.LandauGonek.xPow
      conv_lhs => rw [hρ_eq]
      rw [add_mul, Complex.exp_add]
      congr 1
      · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, Complex.ofReal_exp]
        congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have hcpow : ((ratVal r₁ : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)) *
          starRingEnd ℂ ((ratVal r₂ : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)) =
        Complex.exp (((ρ.im * Real.log (ratVal r₂ / ratVal r₁) : ℝ) : ℂ) * Complex.I) := by
      rw [ratVal_cpow_neg_mul_I_eq_exp h1 ρ.im, ratVal_cpow_neg_mul_I_eq_exp h2 ρ.im,
        ← Complex.exp_conj]
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, neg_neg]
      rw [← Complex.exp_add, Real.log_div h2.ne' h1.ne']
      congr 1; push_cast; ring
    dsimp only [f]
    rw [map_mul, hxpow_eq]
    calc c r₁ * (ratVal r₁ : ℂ) ^ (-(ρ.im : ℂ) * Complex.I) *
            (starRingEnd ℂ (c r₂) * starRingEnd ℂ ((ratVal r₂ : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)))
        = c r₁ * starRingEnd ℂ (c r₂) *
            (((ratVal r₁ : ℂ) ^ (-(ρ.im : ℂ) * Complex.I)) *
              starRingEnd ℂ ((ratVal r₂ : ℂ) ^ (-(ρ.im : ℂ) * Complex.I))) := by ring
      _ = c r₁ * starRingEnd ℂ (c r₂) *
            Complex.exp (((ρ.im * Real.log (ratVal r₂ / ratVal r₁) : ℝ) : ℂ) * Complex.I) := by rw [hcpow]
      _ = (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
            (((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ) *
              Complex.exp (((ρ.im * Real.log (ratVal r₂ / ratVal r₁) : ℝ) : ℂ) * Complex.I)) := by
          field_simp [hsq_ne]
  have hsq : (‖∑ r ∈ R, f r‖ ^ 2 : ℝ) = (∑ r₁ ∈ R, ∑ r₂ ∈ R, f r₁ * starRingEnd ℂ (f r₂)).re := by
    have hmul : (∑ r ∈ R, f r) * starRingEnd ℂ (∑ r ∈ R, f r) =
        ∑ r₁ ∈ R, ∑ r₂ ∈ R, f r₁ * starRingEnd ℂ (f r₂) := by
      rw [map_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    have hnorm := Complex.mul_conj (∑ r ∈ R, f r)
    rw [hmul] at hnorm
    have hre := congrArg Complex.re hnorm
    rw [Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
    exact hre.symm
  have hsplit : ∀ r₁ ∈ R,
      ∑ r₂ ∈ R, f r₁ * starRingEnd ℂ (f r₂) =
        f r₁ * starRingEnd ℂ (f r₁) +
        (∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2), f r₁ * starRingEnd ℂ (f r₂)) +
        (∑ r₂ ∈ R.filter (fun r₂ => r₂.1 * r₁.2 < r₁.1 * r₂.2), f r₁ * starRingEnd ℂ (f r₂)) := by
    intro r₁ hr₁
    have hpart : R = ({r₁} ∪ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2)) ∪
        R.filter (fun r₂ => r₂.1 * r₁.2 < r₁.1 * r₂.2) := by
      ext r₂
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · intro hr₂
        rcases lt_trichotomy (r₁.1 * r₂.2) (r₂.1 * r₁.2) with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hr₂, hlt⟩)
        · exact Or.inl (Or.inl ((coprime_cross_mul_eq_iff (ratSet_coprime hr₁) (ratSet_coprime hr₂)).mp heq).symm)
        · exact Or.inr ⟨hr₂, hgt⟩
      · rintro ((rfl | ⟨hr₂, _⟩) | ⟨hr₂, _⟩) <;> assumption
    have hd1 : Disjoint ({r₁} : Finset (ℕ × ℕ)) (R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_filter]; intro h; omega
    have hd2 : Disjoint ({r₁} ∪ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2))
        (R.filter (fun r₂ => r₂.1 * r₁.2 < r₁.1 * r₂.2)) := by
      rw [Finset.disjoint_left]
      intro r₂ h1 h2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at h1 h2
      rcases h1 with rfl | ⟨_, hlt⟩ <;> omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hswap : (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₂.1 * r₁.2 < r₁.1 * r₂.2), f r₁ * starRingEnd ℂ (f r₂)) =
      starRingEnd ℂ (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        f r₁ * starRingEnd ℂ (f r₂)) := by
    rw [map_sum]
    simp_rw [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      mul_comm (starRingEnd ℂ (f _)), Finset.sum_filter]
    exact Finset.sum_comm
  have hdiag : (∑ r₁ ∈ R, f r₁ * starRingEnd ℂ (f r₁)).re = ratDiag X₁ X₂ c := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
    rw [hterm r₁ hr₁ r₁ hr₁, div_self (ratVal_ne_zero hr₁), Real.sqrt_one,
      HardGapBarrier1.LandauGonek.xPow, Real.log_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, Complex.ofReal_one, div_one, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hoff : (∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2), f r₁ * starRingEnd ℂ (f r₂)) =
      ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
        (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
          HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁) ρ :=
    Finset.sum_congr rfl fun r₁ hr₁ => Finset.sum_congr rfl fun r₂ hr₂ =>
      hterm r₁ hr₁ r₂ (Finset.mem_filter.mp hr₂).1
  unfold ratPoly
  rw [hsq, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hswap, Complex.add_re, Complex.add_re, Complex.conj_re, hdiag, hoff]
  ring

/-- Exact zero-sum expansion of `∑_{T < γ ≤ 2T} m_ρ |H(γ)|²` under `RiemannHypothesis`. -/
theorem ratPoly_sq_expand_of_RH (hRH : RiemannHypothesis) (X₁ X₂ : ℕ) (T : ℝ) (c : ℕ × ℕ → ℂ) :
    ∑ ρ ∈ (Zeta23.zerosIn_finite T (2 * T)).toFinset,
        (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2 =
      (Zeta23.Ncount T (2 * T) : ℝ) * ratDiag X₁ X₂ c +
      2 * (∑ r₁ ∈ ratSet X₁ X₂,
        ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
            HardGapBarrier1.LandauGonek.zeroSum T (2 * T)
              (HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁))).re := by
  set Z := (Zeta23.zerosIn_finite T (2 * T)).toFinset
  have hN : (Zeta23.Ncount T (2 * T) : ℝ) = ∑ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) := by
    rw [Zeta23.Ncount, finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite T (2 * T))]
    push_cast; rfl
  have hexp : ∀ ρ ∈ Z, (Zeta23.zeroMult ρ : ℝ) * ‖ratPoly X₁ X₂ c ρ.im‖ ^ 2 =
      (Zeta23.zeroMult ρ : ℝ) * ratDiag X₁ X₂ c +
      2 * (∑ r₁ ∈ ratSet X₁ X₂,
        ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
          (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
            ((Zeta23.zeroMult ρ : ℂ) *
              HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁) ρ)).re := fun ρ hρ => by
    have hnt : Zeta23.IsNontrivialZero ρ := ((Zeta23.zerosIn_finite T (2 * T)).mem_toFinset.mp hρ).1
    have hre : ρ.re = 1 / 2 := HardGapBarrier1.riemannHypothesis_imp_nontrivialZero_re_half hRH ρ hnt
    rw [norm_ratPoly_sq_of_re_half X₁ X₂ c hre, mul_add]
    congr 1
    rw [← mul_assoc, mul_comm (Zeta23.zeroMult ρ : ℝ) 2, mul_assoc]
    congr 1
    have hpull : (Zeta23.zeroMult ρ : ℝ) *
        (∑ r₁ ∈ ratSet X₁ X₂,
          ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
            (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
              HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁) ρ).re =
        ((Zeta23.zeroMult ρ : ℂ) *
          ∑ r₁ ∈ ratSet X₁ X₂,
            ∑ r₂ ∈ (ratSet X₁ X₂).filter (fun r₂ => r₁.1 * r₂.2 < r₂.1 * r₁.2),
              (c r₁ * starRingEnd ℂ (c r₂) / ((Real.sqrt (ratVal r₂ / ratVal r₁) : ℝ) : ℂ)) *
                HardGapBarrier1.LandauGonek.xPow (ratVal r₂ / ratVal r₁) ρ).re := by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [hpull]; congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r₂ _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← hN, ← Finset.mul_sum]
  congr 2
  rw [← Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [HardGapBarrier1.LandauGonek.zeroSum_eq_sum, Finset.mul_sum]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `ratShift_eq_prime_pow_sum` instantiated at `X₁ = 3, X₂ = 2`. -/
example :
    ratShift 3 2 (fun _ => (1 : ℂ)) =
      ∑ p ∈ (Finset.Icc 2 (3 * 2)).filter Nat.Prime,
        ∑ k ∈ Finset.Icc 1 (Nat.log p (3 * 2)),
          (Real.log (p : ℝ) / (p : ℝ) ^ ((k : ℝ) / 2)) *
            (∑ r₁ ∈ ratSet 3 2, ∑ r₂ ∈ ratSet 3 2,
              if r₂.1 * r₁.2 = p ^ k * (r₁.1 * r₂.2) then (1 : ℂ) * starRingEnd ℂ (1 : ℂ) else 0).re :=
  ratShift_eq_prime_pow_sum 3 2 (fun _ => 1)

end MicroWindow.RationalMVT
