/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
import Solution

/-!
# Standard-Axiom Audit (`VerifyAxioms.lean`)

Prints the exact axiom footprint of all three Table-A comparator-verified flagship theorems,
their five standalone and three full `Headline.lean` raw-Mathlib exports, and all seven strictly
segregated Table-B formalized classical/external prerequisite pillars (expected subset of
`{propext, Classical.choice, Quot.sound}`).
-/

-- Table A — Comparator-Verified Original Flagship Theorems (Shards 1–3)
#print axioms ZeroHardGapAH.Paper.thm1_zero_hardgap_tinybox_cp_and_merged_clumps
#print axioms ZeroHardGapAH.Paper.thm2_chowla_free_ah_and_shifted_harper_bal16
#print axioms ZeroHardGapAH.Paper.thm3_universal_w11_lipschitz_seal

-- Table A — Zero-Custom-Def Raw-Mathlib Headline Showcase (Standalone Projections + Full Re-Exports)
#print axioms ZeroHardGapAH.Headline.strict_pure_ah_eventually_false
#print axioms ZeroHardGapAH.Headline.zero_hardgap_strict_pure_ah_false
#print axioms ZeroHardGapAH.Headline.mirsky_strictly_exceeds_toeplitz
#print axioms ZeroHardGapAH.Headline.zero_hardgap_submicroscopic_I_neg
#print axioms ZeroHardGapAH.Headline.universal_w11_lipschitz_seal
#print axioms ZeroHardGapAH.Headline.headline_thm1_zero_hardgap_tinybox_cp_and_merged_clumps
#print axioms ZeroHardGapAH.Headline.headline_thm2_chowla_free_ah_and_shifted_harper_bal16
#print axioms ZeroHardGapAH.Headline.headline_thm3_universal_w11_lipschitz_seal

-- Table B — Formalized Known Classical & External Prerequisites (strictly excluded from Table A)
#print axioms ZeroHardGapAH.KnownExternalInputs.known_tt25_chowla_shell_covariance
#print axioms ZeroHardGapAH.KnownExternalInputs.known_mrt15_short_exp_sum
#print axioms ZeroHardGapAH.KnownExternalInputs.known_pilatte_decoupling
#print axioms ZeroHardGapAH.KnownExternalInputs.known_vk_zfr_and_nonpretentious
#print axioms ZeroHardGapAH.KnownExternalInputs.known_mirsky_1949
#print axioms ZeroHardGapAH.KnownExternalInputs.known_rv23_acue_compression
#print axioms ZeroHardGapAH.KnownExternalInputs.known_vitali_besicovitch_cz_ccm_harper
