# Formalization Modeling Choices and Departures (`DEPARTURES.md`)

Every numbered flagship theorem in the manuscript (`Theorems 1.1–1.3`) is formalized end-to-end in Lean 4 (`leanprover/lean4:v4.36.0`) directly from standard Mathlib definitions (`riemannZeta`, `deriv riemannZeta`, `analyticOrderAt`, `finsum`, `ArithmeticFunction.moebius`, `Complex.Gammaℝ`, `MeasureTheory.integral`, `AbsolutelyContinuousOnInterval`, `Filter.Tendsto`), using only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Bucket A — Equivalent Mathlib Representation Choices

The following representation choices avoid unrelated infrastructure without weakening any mathematical statement or dropping any printed bound:

1. **Canonical `finsum` + `analyticOrderAt` zero sums:** Rather than exposing custom zero-sequence wrappers, all nontrivial-zero sets, multiplicity-weighted zero counts, separation hypotheses, and discrete horizontal shifted moments on the user-facing statement surface (`StatementTinyBoxClumps.lean`, `StatementParityShiftedHarper.lean`, `Headline.lean`) are written directly using `finsum` and `(analyticOrderAt riemannZeta ρ).toNat`. Private bridges inside `SolutionTinyBoxClumps.lean` convert to finite `Finset` sums via Mathlib's `finsum_mem_eq_finite_toFinset_sum` using the finiteness of critical-strip zeros in bounded vertical strips.
2. **Zero-Hard-Gap contour predicate `ZeroHardGapStrictPureAH`:** In Theorem 1.2(1), the Chowla-free rigid refutation is stated for the general perforated-box contour predicate `ZeroHardGapStrictPureAH` (`ZeroHardGapStrictPureAH → False`), accompanied by the explicit non-vacuity inclusion `(∀ T ≥ 12, StrictPureAH_Nbar 12 T) → ZeroHardGapStrictPureAH` showing that global rigid half-integer spacing in smooth-counting coordinates $\bar{N}(\gamma)$ satisfies the predicate with empty box list `boxes = []`.
3. **Genuine `MeasureTheory` $W^{1,1}$ formulation in Theorem 1.3:** Rather than restricting to $C^1$ strip extensions, Theorem 1.3 formulates $W^{1,1}$ regularity directly via Mathlib's `AbsolutelyContinuousOnInterval` along horizontal and vertical slices paired with almost-everywhere `HasDerivAt` and product-measure integrability (`IntegrableOn ... (volume.prod volume)`), enabling Fubini's theorem and the Fundamental Theorem of Calculus without smoothing proxies.
4. **Existential large-height thresholds and wall-shift constant (`T_ccm`, `X_1`, `X_0`, `C_w`):** Following standard analytic number theory conventions, effective height thresholds and uniform wall-shift constants are stated existentially with explicit lower floors (`1000`, `16`, `32`, `exp 10`, `exp 16`) rather than computing non-optimal numerical constants; all parameter dependencies match the manuscript quantifiers verbatim.

## Bucket B — Avoidable Statement Weakenings or Omitted Bounds

**None (`Bucket B = 0`).** Every numbered theorem, quantifier, strict inequality, asymptotic regime, and scope disclosure in the manuscript matches its Lean 4 specification 1-to-1 with zero avoidable weakenings and zero omitted Table 1 entries.
