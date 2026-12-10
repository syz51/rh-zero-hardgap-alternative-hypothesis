/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import MicroWindow.LargeLambda.BFHProp51Eps
import Mathlib.Tactic

/-!
# companion Pillar B — Unified Multi-Block Envelope Bounds (`BFHProp51Env`)

100% pure-Mathlib (`Bucket B = 0`) unified bound on `multiblockEnv` covering simultaneously the
main active weights `(c_act, ε_act)` and every `m`-th prime-shift derivative envelope
`(Function.update c_act m (800 Δ_m^12), Function.update ε_act m (ε_der m))` for `1 ≤ ℓ ≤ j ≤ K`,
with `C_env, C_z` depending only on `(c, B_bd)` (100% independent of `κ₀` and `θ`).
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

private lemma bfh_env_prod_le {B_bd θ T lam K_m : ℝ} (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    (hlam_bd : |lam| ≤ 4 * (B_bd + 40)) (hKm : 1 ≤ K_m) (m_opt : Fin ℓ)
    (c_vec ε_vec : Fin ℓ → ℝ) (hc_nn : ∀ i, 0 ≤ c_vec i) (hε_nn : ∀ i, 0 ≤ ε_vec i)
    (hcrest : ∀ i : Fin ℓ, i.1 ≠ 0 →
      c_vec i ≤ if i = m_opt then K_m else 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2))
    (hεrest : ∀ i : Fin ℓ, i.1 ≠ 0 →
      ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) * ε_vec i ≤
        Real.exp (-(c_bfh (i.1 + 1) T) ^ 2)) :
    ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
        (c_vec i * Real.exp (2 * |lam| / bfhDelta T ℓ i) +
          ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) * ε_vec i) ≤
      K_m * Real.exp (12000 * (4 * (B_bd + 40) + 6)) := by
  have hfac : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
      c_vec i * Real.exp (2 * |lam| / bfhDelta T ℓ i) +
        ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) * ε_vec i ≤
      (if i = m_opt then K_m else 1) *
        Real.exp ((4 * (B_bd + 40) + 6) * (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ)) := fun i hi => by
    have hi0 : i.1 ≠ 0 := by intro h; exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hb_pos := beta_j_pos (j := i.1 + 1) hT
    have hc_pos := (c_bfh_pos_and_anti (i := i.1 + 1) le_rfl hT).1
    have hc_ge1 : 1 ≤ c_bfh (i.1 + 1) T := by
      have hlog := z_bfh_bounds hθ hθ1 hθ_gt hT (by omega : 1 ≤ i.1 + 1) (by have := i.2; omega)
      rw [← Real.exp_log hc_pos, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [hlog.1, hlog.2.1])
    have hΔ_eq : bfhDelta T ℓ i = 2 * c_bfh (i.1 + 1) T := by unfold bfhDelta; simp [hi0]
    have hinv_c : (c_bfh (i.1 + 1) T)⁻¹ = (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) := by
      unfold c_bfh; rw [← Real.rpow_neg hb_pos.le]; norm_num
    have h2lam : 2 * |lam| / bfhDelta T ℓ i = |lam| * (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) := by
      rw [hΔ_eq, ← hinv_c]; field_simp [hc_pos.ne']
    have hexp_inv : Real.exp (-(c_bfh (i.1 + 1) T) ^ 2) ≤ (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) := by
      rw [← hinv_c, Real.exp_neg, ← one_div, ← one_div]
      refine one_div_le_one_div_of_le hc_pos ?_
      have h1 : (c_bfh (i.1 + 1) T) ^ 2 ≤ Real.exp ((c_bfh (i.1 + 1) T) ^ 2) := by
        linarith [Real.add_one_le_exp ((c_bfh (i.1 + 1) T) ^ 2)]
      nlinarith only [hc_ge1, h1]
    have hε_le := hεrest i hi0
    have hc_le := hcrest i hi0
    split_ifs with him
    · simp only [him, ↓reduceIte] at hc_le
      have h1 : c_vec i * Real.exp (2 * |lam| / bfhDelta T ℓ i) +
          ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) * ε_vec i ≤
          K_m * (Real.exp (2 * |lam| / bfhDelta T ℓ i) + Real.exp (-(c_bfh (i.1 + 1) T) ^ 2)) := by
        rw [him]
        have ha := mul_le_mul_of_nonneg_right hc_le (Real.exp_pos (2 * |lam| / bfhDelta T ℓ m_opt)).le
        have hb : Real.exp (-(c_bfh (m_opt.1 + 1) T) ^ 2) ≤ K_m * Real.exp (-(c_bfh (m_opt.1 + 1) T) ^ 2) :=
          le_mul_of_one_le_left (Real.exp_pos _).le hKm
        rw [him] at hε_le
        linarith only [ha, hε_le, hb]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hKm]))
      have h2 := prod_factor_le_exp (a := 0) (b := 2 * |lam| / bfhDelta T ℓ i)
        (d := Real.exp (-(c_bfh (i.1 + 1) T) ^ 2)) le_rfl (by rw [h2lam]; positivity) (Real.exp_pos _).le
      rw [add_zero, one_mul] at h2
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      rw [h2lam]
      have h3 := mul_le_mul_of_nonneg_right hlam_bd (Real.rpow_nonneg hb_pos.le (1 / 90 : ℝ))
      linarith only [h3, hexp_inv, Real.rpow_nonneg hb_pos.le (1 / 90 : ℝ)]
    · simp only [him, ↓reduceIte] at hc_le
      rw [one_mul]
      have hΔ2 : -(bfhDelta T ℓ i) ^ 2 / 2 ≤ -(c_bfh (i.1 + 1) T) ^ 2 := by rw [hΔ_eq]; nlinarith [sq_nonneg (c_bfh (i.1 + 1) T)]
      have ha := mul_le_mul_of_nonneg_right hc_le (Real.exp_pos (2 * |lam| / bfhDelta T ℓ i)).le
      have h1 := prod_factor_le_exp (a := 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2))
        (b := 2 * |lam| / bfhDelta T ℓ i) (d := Real.exp (-(c_bfh (i.1 + 1) T) ^ 2))
        (by positivity) (by rw [h2lam]; positivity) (Real.exp_pos _).le
      refine (add_le_add ha hε_le).trans (h1.trans (Real.exp_le_exp.mpr ?_))
      rw [h2lam]
      have h2 : Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2) ≤ Real.exp (-(c_bfh (i.1 + 1) T) ^ 2) := Real.exp_le_exp.mpr hΔ2
      have h3 := mul_le_mul_of_nonneg_right hlam_bd (Real.rpow_nonneg hb_pos.le (1 / 90 : ℝ))
      linarith only [h2, h3, hexp_inv]
  have hprod_if : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (if i = m_opt then K_m else (1 : ℝ)) ≤ K_m := by
    by_cases hm : m_opt ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ)
    · rw [← Finset.mul_prod_erase _ _ hm]; simp only [↓reduceIte]
      have hrest1 : ∏ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ)).erase m_opt, (if i = m_opt then K_m else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [hrest1, mul_one]
    · have hall1 : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (if i = m_opt then K_m else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hne : i ≠ m_opt := fun h => by subst h; exact hm hi
          simp [hne]
      rw [hall1]; exact hKm
  have hsum_exp : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
      (4 * (B_bd + 40) + 6) * (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) ≤ 12000 * (4 * (B_bd + 40) + 6) := by
    rw [← Finset.mul_sum]
    have hmap : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 ℓ, (beta_j k T) ^ (1 / 90 : ℝ) := by
      have h1 : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) =
          ∑ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ)).image (fun i : Fin ℓ => i.1 + 1), (beta_j k T) ^ (1 / 90 : ℝ) := by
        rw [Finset.sum_image]; intro a _ b _ hab; exact Fin.ext (Nat.succ.inj hab)
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => Real.rpow_nonneg (beta_j_pos hT).le _)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := i.2; omega⟩
    have hgeo := sum_beta_j_rpow_le hT (by norm_num : (0 : ℝ) < 1 / 90) hℓ1
    have hden := rpow_one_sub_100_101_1_90_ge
    have hb_le1 : (beta_j ℓ T) ^ (1 / 90 : ℝ) ≤ 1 :=
      Real.rpow_le_one (beta_j_pos hT).le ((beta_j_le_theta hθ hθ_gt hT (hℓj.trans hjK)).trans (by linarith only [hθ1])) (by norm_num)
    have hsum12k : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ) ≤ 12000 := by
      have := (hmap.trans hgeo).trans (div_le_div₀ zero_le_one hb_le1 (by norm_num) hden)
      linarith only [this]
    nlinarith only [hsum12k, hB60]
  calc _ ≤ ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
          ((if i = m_opt then K_m else 1) * Real.exp ((4 * (B_bd + 40) + 6) * (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ))) :=
        Finset.prod_le_prod₀ (fun i _ => add_nonneg (mul_nonneg (hc_nn i) (Real.exp_pos _).le)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (hε_nn i))) hfac
    _ = (∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ), (if i = m_opt then K_m else (1 : ℝ))) *
          Real.exp (∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
            (4 * (B_bd + 40) + 6) * (beta_j (i.1 + 1) T) ^ (1 / 90 : ℝ)) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    _ ≤ K_m * Real.exp (12000 * (4 * (B_bd + 40) + 6)) :=
        mul_le_mul hprod_if (Real.exp_le_exp.mpr hsum_exp) (Real.exp_pos _).le (by linarith only [hKm])

/-- Master unified bound on `multiblockEnv` for both the active weights `(c_act, ε_act)` and any
single-block updated derivative weights `(Function.update c_act m K_m, Function.update ε_act m ε_der)`. -/
lemma bfh_multiblockEnv_unified_le {c B_bd θ T δ u₀ K_0 K_m : ℝ} (hc : 0 < c) (hB60 : 60 ≤ B_bd)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) (hθ_gt : beta0 T ≤ θ)
    (hT : Real.exp (Real.exp (Real.exp 200)) ≤ T)
    (hδ_lo : c / L_T T ≤ δ) (hδ_hi : δ * L_T T ≤ (L_2 T) ^ 13)
    {ℓ j : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓj : ℓ ≤ j) (hjK : j ≤ K_bfh θ T)
    (hu₀ : |u₀| ≤ (B_bd + 40) * L_2 T)
    (hK0 : 1 ≤ K_0) (hKm : 1 ≤ K_m) (m_opt : Fin ℓ)
    (hM3 : ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 3 ≤ (bfhAj c j T) ^ 2)
    (c_vec ε_vec : Fin ℓ → ℝ) (hc_nn : ∀ i, 0 ≤ c_vec i) (hε_nn : ∀ i, 0 ≤ ε_vec i)
    (hc0 : c_vec ⟨0, by omega⟩ ≤ K_0)
    (hε0 : ((bfhGridBox T B_bd ℓ ⟨0, by omega⟩).card : ℝ) * ε_vec ⟨0, by omega⟩ ≤ Real.exp (-10000 * L_2 T))
    (hcrest : ∀ i : Fin ℓ, i.1 ≠ 0 →
      c_vec i ≤ if i = m_opt then K_m else 1 + 5 * Real.exp (-(bfhDelta T ℓ i) ^ 2 / 2))
    (hεrest : ∀ i : Fin ℓ, i.1 ≠ 0 →
      ((bfhGridBox T B_bd ℓ i).card : ℝ) *
        Real.exp (|u₀ / bfhSigmaSq c T δ ℓ| * bfhUmax T B_bd ℓ i) * ε_vec i ≤
        Real.exp (-(c_bfh (i.1 + 1) T) ^ 2)) :
    let B_max := 1 / (10000 * (B_bd + 100))
    let σ₀ := Real.sqrt ((1 / 16 : ℝ) * L_delta δ)
    let σ := Real.sqrt (bfhSigmaSq c T δ ℓ)
    let C_prod := Real.exp (12000 * (4 * (B_bd + 40) + 6))
    let C_env := 4 * blkConstBE B_max * Real.exp (12 * (B_bd + 40) + 1) * C_prod
    let C_z := 64 * (B_bd + 40) ^ 3 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) +
      8 * (B_bd + 40) ^ 2 * bfhVarConst c
    multiblockEnv hℓ1 (bfhBlockS c B_bd T j ℓ) (fun _ => bfhV T δ j) (fun _ => bfhW T δ j)
        (bfhDelta T ℓ) (bfhUmax T B_bd ℓ) c_vec ε_vec (bfhGridBox T B_bd ℓ) B_max σ₀ σ u₀ ≤
      K_0 * K_m * C_env *
        ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2)) +
          Real.exp (-5000 * L_2 T)) := by
  intro B_max σ₀ σ C_prod C_env C_z
  obtain ⟨_, _, hL2_pos, hL3_ge200, hL2_huge, hL3_le, _, _, _, _, _, _⟩ := large_lambda_tower_L3 hT
  obtain ⟨hLδ_lo, _, _⟩ := bfh_L_delta_bounds hc hT hδ_lo hδ_hi
  have hLδ_ge : (1 / 2 : ℝ) * L_2 T ≤ L_delta δ := by
    have h1 : 26 * L_3 T ≤ L_3 T ^ 6 := by
      have h2 : (200 : ℝ) ^ 5 ≤ L_3 T ^ 5 := pow_le_pow_left₀ (by norm_num) hL3_ge200 5
      have h3 : L_3 T ^ 6 = L_3 T * L_3 T ^ 5 := by ring
      nlinarith only [h2, h3, hL3_ge200]
    linarith only [hLδ_lo, h1, hL3_le]
  have hLδ_pos : 0 < L_delta δ := by linarith only [hLδ_ge, hL2_pos]
  have hsig_ge : (1 / 2 : ℝ) * L_delta δ ≤ bfhSigmaSq c T δ ℓ := by
    unfold bfhSigmaSq; have := bfhVarConst_pos c; nlinarith [sq_nonneg (z_bfh ℓ T)]
  have hsig_pos : 0 < bfhSigmaSq c T δ ℓ := by linarith only [hsig_ge, hLδ_pos]
  have hσ_sq : σ ^ 2 = bfhSigmaSq c T δ ℓ := Real.sq_sqrt hsig_pos.le
  set lam := u₀ / σ ^ 2
  have hlam_eq : lam = u₀ / bfhSigmaSq c T δ ℓ := by dsimp only [lam]; rw [hσ_sq]
  have hlam_bd : |lam| ≤ 4 * (B_bd + 40) := by
    rw [hlam_eq, abs_div, abs_of_pos hsig_pos, div_le_iff₀ hsig_pos]
    have h1 : (1 / 4 : ℝ) * L_2 T ≤ bfhSigmaSq c T δ ℓ := by linarith only [hLδ_ge, hsig_ge]
    nlinarith only [hu₀, h1, hB60]
  have hprod_bound : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
        (c_vec i * Real.exp (2 * |lam| / bfhDelta T ℓ i) +
          ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) * ε_vec i) ≤
      K_m * C_prod :=
    bfh_env_prod_le hB60 hθ hθ1 hθ_gt hT hℓ1 hℓj hjK hlam_bd hKm m_opt c_vec ε_vec hc_nn hε_nn hcrest
      (fun i hi0 => by rw [hlam_eq]; exact hεrest i hi0)
  have hBE_ge1 : 1 ≤ blkConstBE B_max := by
    unfold blkConstBE
    have h1 : (1 : ℝ) ≤ max 1 (2 * B_max) := le_max_left _ _
    have h2 : (1 : ℝ) ≤ Real.sqrt Real.pi := by rw [Real.le_sqrt zero_le_one Real.pi_pos.le]; linarith [Real.pi_gt_three]
    have h3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [h3]
    calc (1 : ℝ) ≤ 3 * 9 * 1 * 1 := by norm_num
      _ ≤ 3 * Real.pi ^ 2 * max 1 (2 * B_max) * Real.sqrt Real.pi := by gcongr
  have hCenv_ge : C_prod ≤ C_env := by
    have hexp1 : 1 ≤ Real.exp (12 * (B_bd + 40) + 1) := Real.one_le_exp (by linarith only [hB60])
    have h4 : 1 ≤ 4 * blkConstBE B_max * Real.exp (12 * (B_bd + 40) + 1) := by nlinarith only [hBE_ge1, hexp1]
    exact le_mul_of_one_le_left (Real.exp_pos _).le h4
  have hCenv_nn : 0 ≤ C_env := (Real.exp_pos _).le.trans hCenv_ge
  unfold multiblockEnv
  have hterm2 : ((bfhGridBox T B_bd ℓ ⟨0, by omega⟩).card : ℝ) * ε_vec ⟨0, by omega⟩ *
        ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
          (c_vec i + ((bfhGridBox T B_bd ℓ i).card : ℝ) * ε_vec i) ≤
      K_0 * K_m * C_env * Real.exp (-5000 * L_2 T) := by
    have hprod2 : ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
          (c_vec i + ((bfhGridBox T B_bd ℓ i).card : ℝ) * ε_vec i) ≤ K_m * C_prod := by
      refine (Finset.prod_le_prod₀ (fun i _ => add_nonneg (hc_nn i) (mul_nonneg (Nat.cast_nonneg _) (hε_nn i)))
        fun i _ => ?_).trans hprod_bound
      have he1 : 1 ≤ Real.exp (2 * |lam| / bfhDelta T ℓ i) := Real.one_le_exp (by
        have hΔp : 0 < bfhDelta T ℓ i := by
          unfold bfhDelta; split_ifs; · positivity
          · have := (c_bfh_pos_and_anti (i := i.1 + 1) le_rfl hT).1; positivity
        positivity)
      have he2 : 1 ≤ Real.exp (|lam| * bfhUmax T B_bd ℓ i) := Real.one_le_exp (by
        have hUp : 0 ≤ bfhUmax T B_bd ℓ i := by
          unfold bfhUmax bfhUbd; split_ifs; · positivity
          · have := (c_bfh_pos_and_anti (i := i.1 + 1) le_rfl hT).1; positivity
        positivity)
      have h1 : c_vec i ≤ c_vec i * Real.exp (2 * |lam| / bfhDelta T ℓ i) := le_mul_of_one_le_right (hc_nn i) he1
      have h2 : ((bfhGridBox T B_bd ℓ i).card : ℝ) * ε_vec i ≤
          ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) * ε_vec i := by
        rw [mul_assoc, mul_comm (Real.exp _), ← mul_assoc]
        exact le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (hε_nn i)) he2
      linarith only [h1, h2]
    have h10k : Real.exp (-10000 * L_2 T) ≤ Real.exp (-5000 * L_2 T) := Real.exp_le_exp.mpr (by linarith only [hL2_pos])
    have hmul := mul_le_mul (hε0.trans h10k) hprod2
      (Finset.prod_nonneg fun i _ => add_nonneg (hc_nn i) (mul_nonneg (Nat.cast_nonneg _) (hε_nn i))) (Real.exp_pos _).le
    have hK0_ge : K_m * C_prod ≤ K_0 * K_m * C_env := by
      have h1 : K_m * C_prod ≤ K_m * C_env := mul_le_mul_of_nonneg_left hCenv_ge (by linarith only [hKm])
      exact h1.trans (by rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg (by linarith only [hKm]) hCenv_nn) hK0)
    exact hmul.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hK0_ge (Real.exp_pos _).le)
  have hterm1 : c_vec ⟨0, by omega⟩ *
        Real.exp (2 * |lam| + 2 * |lam| / bfhDelta T ℓ ⟨0, by omega⟩ + 2 * |lam| * B_max +
          |lam| ^ 3 / 2 * ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 3) *
        blkConstBE B_max * σ₀⁻¹ * Real.exp (-u₀ ^ 2 / (2 * σ ^ 2)) *
        (∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
          (c_vec i * Real.exp (2 * |lam| / bfhDelta T ℓ i) +
            ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) * ε_vec i)) ≤
      K_0 * K_m * C_env *
        ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2))) := by
    have hσ₀_inv : σ₀⁻¹ = 4 * (L_delta δ) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [σ₀]
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 16 : ℝ) = 1 / 4 by
        rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow, mul_inv, Real.rpow_neg hLδ_pos.le]; norm_num
    have hzj_le : z_bfh j T ≤ z_bfh ℓ T := by
      unfold z_bfh; exact Real.log_le_log (by have := beta_j_pos (j := j) hT; positivity)
        (one_div_le_one_div_of_le (beta_j_pos (j := ℓ) hT) (beta_j_mono hℓj hT))
    have hAj_sq : (bfhAj c j T) ^ 2 ≤ 2 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) * (1 + (z_bfh ℓ T) ^ 2) := by
      have hAj_le : bfhAj c j T ≤ (40 + 4 * |Real.log (1 / c)|) + 4 * z_bfh ℓ T := by unfold bfhAj; linarith only [hzj_le]
      have hAj_nn : 0 ≤ bfhAj c j T := by
        unfold bfhAj; linarith [abs_nonneg (Real.log (1 / c)), (z_bfh_bounds hθ hθ1 hθ_gt hT (hℓ1.trans hℓj) hjK).1]
      have h1 := pow_le_pow_left₀ hAj_nn hAj_le 2
      have hA := sq_nonneg (40 + 4 * |Real.log (1 / c)|); have hz2 := sq_nonneg (z_bfh ℓ T)
      nlinarith only [h1, sq_nonneg ((40 + 4 * |Real.log (1 / c)|) - 4 * z_bfh ℓ T), hA, hz2]
    have hlam3_M3 : |lam| ^ 3 / 2 * ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 3 ≤
        64 * (B_bd + 40) ^ 3 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) * (1 + (z_bfh ℓ T) ^ 2) := by
      have h1 : |lam| ^ 3 / 2 ≤ 32 * (B_bd + 40) ^ 3 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hlam_bd 3
        linarith only [this, show (4 * (B_bd + 40)) ^ 3 / 2 = 32 * (B_bd + 40) ^ 3 by ring]
      have h2 := mul_le_mul h1 (hM3.trans hAj_sq) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      linarith only [h2, show 32 * (B_bd + 40) ^ 3 * (2 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) * (1 + (z_bfh ℓ T) ^ 2)) =
        64 * (B_bd + 40) ^ 3 * ((40 + 4 * |Real.log (1 / c)|) ^ 2 + 16) * (1 + (z_bfh ℓ T) ^ 2) by ring]
    have hgauss : -u₀ ^ 2 / (2 * σ ^ 2) ≤ -u₀ ^ 2 / L_delta δ + 8 * (B_bd + 40) ^ 2 * bfhVarConst c * (1 + (z_bfh ℓ T) ^ 2) := by
      rw [hσ_sq]
      set B_v := 2 * bfhVarConst c * (1 + (z_bfh ℓ T) ^ 2)
      have hBv_nn : 0 ≤ B_v := by dsimp only [B_v]; have := bfhVarConst_pos c; positivity
      have h2sig : 2 * bfhSigmaSq c T δ ℓ = L_delta δ + B_v := by unfold bfhSigmaSq; dsimp only [B_v]; ring
      rw [h2sig]
      have hdiff : u₀ ^ 2 / L_delta δ - u₀ ^ 2 / (L_delta δ + B_v) =
          (u₀ / L_delta δ) ^ 2 * (B_v * (L_delta δ / (L_delta δ + B_v))) := by
        field_simp [hLδ_pos.ne', (by linarith only [hLδ_pos, hBv_nn] : L_delta δ + B_v ≠ 0)]; ring
      have hrat : L_delta δ / (L_delta δ + B_v) ≤ 1 := (div_le_one (by linarith only [hLδ_pos, hBv_nn])).mpr (by linarith only [hBv_nn])
      have hu_rat : (u₀ / L_delta δ) ^ 2 ≤ 4 * (B_bd + 40) ^ 2 := by
        have h1 : |u₀ / L_delta δ| ≤ 2 * (B_bd + 40) := by
          rw [abs_div, abs_of_pos hLδ_pos, div_le_iff₀ hLδ_pos]; nlinarith only [hu₀, hLδ_ge, hB60]
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2; linarith only [h2, show (2 * (B_bd + 40)) ^ 2 = 4 * (B_bd + 40) ^ 2 by ring]
      have hle1 : (u₀ / L_delta δ) ^ 2 * (B_v * (L_delta δ / (L_delta δ + B_v))) ≤ 4 * (B_bd + 40) ^ 2 * B_v :=
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hBv_nn hrat) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hu_rat hBv_nn)
      have hle2 : u₀ ^ 2 / L_delta δ - u₀ ^ 2 / (L_delta δ + B_v) ≤ 4 * (B_bd + 40) ^ 2 * B_v := by linarith only [hdiff, hle1]
      have hBv_eq : 4 * (B_bd + 40) ^ 2 * B_v = 8 * (B_bd + 40) ^ 2 * bfhVarConst c * (1 + (z_bfh ℓ T) ^ 2) := by dsimp only [B_v]; ring
      have hneg : -u₀ ^ 2 / (L_delta δ + B_v) = -(u₀ ^ 2 / (L_delta δ + B_v)) := neg_div _ _
      have hneg2 : -u₀ ^ 2 / L_delta δ = -(u₀ ^ 2 / L_delta δ) := neg_div _ _
      linarith only [hle2, hBv_eq, hneg, hneg2]
    have hlin : 2 * |lam| + 2 * |lam| / bfhDelta T ℓ ⟨0, by omega⟩ + 2 * |lam| * B_max ≤ 12 * (B_bd + 40) + 1 := by
      have h2' : 2 * |lam| * B_max ≤ 1 := by
        dsimp only [B_max]; rw [mul_one_div, div_le_one (by positivity)]; linarith only [hlam_bd, hB60]
      have h1' : 2 * |lam| / bfhDelta T ℓ ⟨0, by omega⟩ ≤ |lam| := by
        have hΔ2 : 2 ≤ bfhDelta T ℓ ⟨0, by omega⟩ := by
          unfold bfhDelta; simp only [↓reduceIte]
          have : 1 ≤ Real.sqrt (L_2 T) := by rw [Real.le_sqrt zero_le_one hL2_pos.le]; linarith only [hL2_huge]
          linarith only [this]
        rw [div_le_iff₀ (by linarith only [hΔ2])]; nlinarith only [hΔ2, abs_nonneg lam]
      linarith only [hlam_bd, h1', h2']
    have hexp_all : Real.exp (2 * |lam| + 2 * |lam| / bfhDelta T ℓ ⟨0, by omega⟩ + 2 * |lam| * B_max +
          |lam| ^ 3 / 2 * ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 3) *
        Real.exp (-u₀ ^ 2 / (2 * σ ^ 2)) ≤
        Real.exp (12 * (B_bd + 40) + 1) * Real.exp (-u₀ ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_; dsimp only [C_z]; linarith only [hlin, hlam3_M3, hgauss]
    have hBE_nn := blkConstBE_nonneg B_max
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
        (c_vec i * Real.exp (2 * |lam| / bfhDelta T ℓ i) +
          ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) * ε_vec i) :=
      Finset.prod_nonneg fun i _ => add_nonneg (mul_nonneg (hc_nn i) (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (hε_nn i))
    have hc0_nn : 0 ≤ c_vec ⟨0, by omega⟩ := hc_nn ⟨0, by omega⟩
    rw [hσ₀_inv]
    calc _ = (c_vec ⟨0, by omega⟩ * (4 * blkConstBE B_max) * (L_delta δ) ^ (-(1 / 2 : ℝ))) *
            (Real.exp (2 * |lam| + 2 * |lam| / bfhDelta T ℓ ⟨0, by omega⟩ + 2 * |lam| * B_max +
              |lam| ^ 3 / 2 * ∑ i : Fin ℓ, ∑ p ∈ bfhBlockS c B_bd T j ℓ i, (‖bfhV T δ j p‖ + ‖bfhW T δ j p‖) ^ 3) *
              Real.exp (-u₀ ^ 2 / (2 * σ ^ 2))) *
            (∏ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin ℓ),
              (c_vec i * Real.exp (2 * |lam| / bfhDelta T ℓ i) +
                ((bfhGridBox T B_bd ℓ i).card : ℝ) * Real.exp (|lam| * bfhUmax T B_bd ℓ i) * ε_vec i)) := by ring
      _ ≤ (K_0 * (4 * blkConstBE B_max) * (L_delta δ) ^ (-(1 / 2 : ℝ))) *
            (Real.exp (12 * (B_bd + 40) + 1) * Real.exp (-u₀ ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2))) *
            (K_m * C_prod) := by
          refine mul_le_mul (mul_le_mul ?_ hexp_all (by positivity) (by positivity)) hprod_bound hprod_nn (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc0 (by positivity)) (by positivity)
      _ = K_0 * K_m * C_env *
            ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-u₀ ^ 2 / L_delta δ + C_z * (1 + (z_bfh ℓ T) ^ 2))) := by
          dsimp only [C_env]; ring
  linarith only [hterm1, hterm2]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `bfh_multiblockEnv_unified_le` applies concretely at `c = 1, B_bd = 60,
ℓ = j = 1, u₀ = 0, K_0 = K_m = 1, c_vec ≡ 1, ε_vec ≡ 0`. -/
example : ∃ θ₀ T₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 10 ∧ Real.exp (Real.exp (Real.exp 200)) ≤ T₀ ∧
    let B_max := 1 / (10000 * (60 + 100 : ℝ))
    let δ := 1 / L_T T₀
    let σ₀ := Real.sqrt ((1 / 16 : ℝ) * L_delta δ)
    let σ := Real.sqrt (bfhSigmaSq 1 T₀ δ 1)
    let C_prod := Real.exp (12000 * (4 * (60 + 40 : ℝ) + 6))
    let C_env := 4 * blkConstBE B_max * Real.exp (12 * (60 + 40 : ℝ) + 1) * C_prod
    let C_z := 64 * (60 + 40 : ℝ) ^ 3 * ((40 + 4 * |Real.log (1 / 1)|) ^ 2 + 16) +
      8 * (60 + 40 : ℝ) ^ 2 * bfhVarConst 1
    multiblockEnv (le_refl 1) (bfhBlockS 1 60 T₀ 1 1) (fun _ => bfhV T₀ δ 1) (fun _ => bfhW T₀ δ 1)
        (bfhDelta T₀ 1) (bfhUmax T₀ 60 1) (fun _ => 1) (fun _ => 0) (bfhGridBox T₀ 60 1) B_max σ₀ σ 0 ≤
      1 * 1 * C_env *
        ((L_delta δ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(0 : ℝ) ^ 2 / L_delta δ + C_z * (1 + (z_bfh 1 T₀) ^ 2)) +
          Real.exp (-5000 * L_2 T₀)) := by
  obtain ⟨θ₀, hθ0, hθ1, hlen⟩ := bfh_length_and_shift_bounds 1 60 one_pos le_rfl
  obtain ⟨T₀, hT200, hbd⟩ := hlen θ₀ hθ0 le_rfl
  obtain ⟨_, hLT_pos, _, _, hL2_huge, _, hL2_31, _, _, _, _, _⟩ := large_lambda_tower_L3 hT200
  have hδ_hi : (1 / L_T T₀) * L_T T₀ ≤ (L_2 T₀) ^ 13 := by
    rw [one_div_mul_cancel hLT_pos.ne']; exact one_le_pow₀ (by linarith only [hL2_huge])
  have hδ_ub : 1 / L_T T₀ ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by
      have h1 : (2 : ℝ) ≤ (L_2 T₀) ^ 31 :=
        (by norm_num : (2 : ℝ) ≤ 10 ^ 26).trans (hL2_huge.trans
          (by simpa using pow_le_pow_right₀ (by linarith only [hL2_huge] : (1 : ℝ) ≤ L_2 T₀) (by norm_num : 1 ≤ 31)))
      linarith only [h1, hL2_31])
  have hjK : 1 ≤ K_bfh θ₀ T₀ := by unfold K_bfh; omega
  obtain ⟨hθ_gt, hPcut_le, _⟩ := hbd le_rfl le_rfl hδ_hi hδ_ub le_rfl le_rfl hjK
  obtain ⟨_, _, hM3⟩ := bfh_coeff_and_small_bounds one_pos (by norm_num) hθ0 hθ1 hθ_gt hT200
    le_rfl hδ_hi hδ_ub le_rfl le_rfl hjK hPcut_le
  refine ⟨θ₀, T₀, hθ0, hθ1, hT200, ?_⟩
  exact bfh_multiblockEnv_unified_le (K_0 := 1) (K_m := 1) one_pos le_rfl hθ0 hθ1 hθ_gt hT200
    le_rfl hδ_hi le_rfl le_rfl hjK (by simp; positivity) le_rfl le_rfl ⟨0, by omega⟩ hM3
    (fun _ => 1) (fun _ => 0) (fun _ => zero_le_one) (fun _ => le_rfl) le_rfl
    (by simp; positivity) (fun i hi => by omega) (fun i hi => by omega)

end MicroWindow.LargeLambda
