# Lean 4 Formalization (`lean/`)

This directory contains the self-contained, pure-Mathlib Lean 4 formalization (`leanprover/lean4:v4.36.0`) accompanying the manuscript [`paper/rh-zero-hardgap-alternative-hypothesis.pdf`](../paper/rh-zero-hardgap-alternative-hypothesis.pdf).

## Where to Start Auditing (5-Minute Entry Points)

1. **[`Headline.lean`](Headline.lean):** Two-minute entry point opening with five standalone readable `theorem` projections (`strict_pure_ah_eventually_false`, `zero_hardgap_strict_pure_ah_false`, `mirsky_strictly_exceeds_toeplitz`, `zero_hardgap_submicroscopic_I_neg`, `universal_w11_lipschitz_seal`) whose full Mathlib types are visible inline, followed by all three full Table-A comparator re-exports (`Theorems 1.1–1.3`) and a simultaneous non-vacuity `example` witness.
2. **Proof-free Comparator Specifications (Table A only):**
   - [`StatementTinyBoxClumps.lean`](StatementTinyBoxClumps.lean) / [`SolutionTinyBoxClumps.lean`](SolutionTinyBoxClumps.lean) / [`comparator-tinybox-clumps.json`](comparator-tinybox-clumps.json) (**Theorem 1.1** — Zero-Hard-Gap Vitali bulk excision, perforated tiny-box Cauchy–Pompeiu, and Calderón–Zygmund merged-clump closure under RH alone);
   - [`StatementParityShiftedHarper.lean`](StatementParityShiftedHarper.lean) / [`SolutionParityShiftedHarper.lean`](SolutionParityShiftedHarper.lean) / [`comparator-parity-shifted-harper.json`](comparator-parity-shifted-harper.json) (**Theorem 1.2** — 100% Chowla-free rigid AH refutation via Mirsky squarefree parity & narrow-band Toeplitz UV compression, plus 4-regime Shifted-Harper & Gevrey $G^{\sigma}$ shell-energy closures under RH alone);
   - [`StatementLipschitzSeal.lean`](StatementLipschitzSeal.lean) / [`SolutionLipschitzSeal.lean`](SolutionLipschitzSeal.lean) / [`comparator-lipschitz-seal.json`](comparator-lipschitz-seal.json) (**Theorem 1.3** — unconditional universal $W^{1,1}$ $\gamma^{\ast} = 1/2$ regularity seal with explicit constant $2\sqrt{2}$ and exact micro-sawtooth negative Fourier mode $c_{-1}(a)$ for all $a \neq \pm 1$).
3. **[`ZeroHardGapAH/PaperDefs.lean`](ZeroHardGapAH/PaperDefs.lean):** Shared zero-local-import, proof-free statement-surface definitions.
4. **[`ZeroHardGapAH/KnownExternalInputs.lean`](ZeroHardGapAH/KnownExternalInputs.lean):** Strictly segregated Table-B formalized classical and external prerequisites (including Rodgers–Vallabhaneni 2024 $\widetilde{\mathrm{ACUE}}(N)$, excluded from Table A and comparator counts).
5. **[`VerifyAxioms.lean`](VerifyAxioms.lean):** Prints `#print axioms` across all Table-A and Table-B exports (standard Lean axioms `[propext, Classical.choice, Quot.sound]` only).
6. **[`INDEX.md`](INDEX.md)** and **[`DEPARTURES.md`](DEPARTURES.md):** 1-to-1 manuscript-to-Lean map (two-table Table A / Table B split) and complete representation audit (`Bucket B = 0`).

## Local Verification Commands

```bash
cd lean
lake exe cache get
lake build --wfail
lake env lean VerifyAxioms.lean
lake env leanchecker SolutionTinyBoxClumps
lake env leanchecker SolutionParityShiftedHarper
lake env leanchecker SolutionLipschitzSeal
lake env leanchecker Headline
lake env leanchecker Solution
```

## Third-Party Licensing and Attributions

See [`NOTICE`](NOTICE) and [`LICENSE-APACHE`](LICENSE-APACHE) for exact commits and Apache-2.0 attributions of all minimal transitive upstream prerequisites (`anthropics/formal-math`, `PrimeNumberTheoremAnd`, `openai/math`, `teorth/expdb`, `google-deepmind/formal-papers`, and `AxiomMath/RiemannJensen`).
