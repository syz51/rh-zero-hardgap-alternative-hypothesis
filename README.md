# Refutation of Rigid Alternative-Hypothesis Zero Lattices and Smooth-Drift Shell Closures Under the Riemann Hypothesis

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25079658.svg)](https://doi.org/10.5281/zenodo.25079658) [![Hexagon](https://img.shields.io/badge/Hexagon-2612.01269-0969da.svg)](https://hexagonmath.org/2612.01269) [![Verification](https://github.com/syz51/rh-zero-hardgap-alternative-hypothesis/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/rh-zero-hardgap-alternative-hypothesis/actions/workflows/verify.yml) [![FLINT & PDF](https://github.com/syz51/rh-zero-hardgap-alternative-hypothesis/actions/workflows/verify-paper-flint.yml/badge.svg)](https://github.com/syz51/rh-zero-hardgap-alternative-hypothesis/actions/workflows/verify-paper-flint.yml) [![License: MIT / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2F%20Apache--2.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/rh-zero-hardgap-alternative-hypothesis.pdf)** · **Hexagon:** [`hexagon:2612.01269`](https://hexagonmath.org/2612.01269) · [Lean 4 Headline Showcase (`lean/Headline.lean`)](lean/Headline.lean) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/StatementTinyBoxClumps.lean`](lean/StatementTinyBoxClumps.lean)), and 65-/95-digit FLINT/Arb diagnostic suite.

---

## Mathematical Overview

Under the Riemann Hypothesis (RH), Montgomery's pair correlation theorem constrains normalized spacings of nontrivial zeros of $\zeta(s)$ only for test functions supported in $[-1, 1]$, leaving open both the rigid **Alternative Hypothesis** (Farmer–Gonek–Lee 2014; Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh 2024, 2025), in which consecutive normalized spacings lie in $\frac{1}{2}\mathbb{Z}$, and Baluyot's (2016) smoothly drifting half-integer zero lattices.

This paper refutes rigid zero-hard-gap Alternative-Hypothesis realizations (from any starting height $T_{\mathrm{start}} \ge 12$) under **RH alone** with zero Chowla input, establishes strict perforated-box and Gevrey perforated-strip shell-energy closures across four smooth-drift and clustering regimes — with **zero** global zero-spacing ("hard-gap"), simplicity, or bounded local zero-density hypotheses — and proves the unconditional $W^{1,1}$ analytic regularity barrier sealing non-Gevrey Lipschitz phase drifts. **Scope boundaries (Remark 1.4):** Theorem 1.2(1) refutes *rigid* ($\varepsilon_T = 0$) zero-hard-gap AH lattices and does not claim to refute the unconstrained Alternative Hypothesis past $|\alpha| = 1$, while Theorems 1.1(3)(d) and 1.2(2) establish *separate* strict perforated-box and Gevrey-strip shell-energy closures (assembling a single end-to-end smooth-drift contradiction additionally requires combining them with the horizontal cuts at $T_1, T_2$ and the micro-slab $0 < \alpha < \alpha_{\mathrm{box}}$). Letting $L_T = \log(T_0 / (2\pi))$ and $L_k = \log_k T_0$, we prove three flagship theorems (strictly listed in Table A of [`lean/INDEX.md`](lean/INDEX.md)):

### Theorem 1.1 — Zero-Hard-Gap Vitali Excision, Perforated Tiny-Box Cauchy–Pompeiu, and Calderón–Zygmund Merged Clumps (RH Alone)

Under **RH alone**, excising an arbitrary exceptional zero set $E$ (with zero spacing, simplicity, or local density assumptions) via Vitali 3-dilation produces a good bulk $\mathcal{G}(\lambda)$ carrying the sub-microscopic negative-moment bound $I_{-1}(\alpha; \mathcal{G}(\lambda)) \ll_{\delta,\lambda} \alpha^{-1}$ down to $\alpha \to 0^{+}$. On the perforated strip $\Omega \setminus \bigcup_j B_j$, a Cauchy–Pompeiu Green identity transfers phase drift into an area $\bar\partial$-integral while tiny excised boxes $B_j$ cancel $O(\eta^{-1})$ and $O(\eta)$ close-pair residue blowups identically to $O(\eta^2)$ continuously through exact double zeros. Coupled with Calderón–Zygmund / Besicovitch merged-clump excision and the roof bound $C_{\mathrm{roof}} = 2 + \pi/2$, the perforated-box Möbius shell energy drops strictly below the shell diagonal across separated ($\eta_e \le L_T^{-1} e^{-C L_2^{5/6} L_3}$), omniscient clustered ($\eta_e \le L_T^{-2} e^{-C L_2^{4/5} L_3^{4/5}}$; full energy at $L_T^{-4} e^{-C L_2^{4/5} L_3^{4/5}}$), and non-adaptive ($\eta_e \le L_T^{-1/4} e^{-C L_2^{2/3} L_3^2}$) regimes.

### Theorem 1.2 — Chowla-Free Rigid Alternative-Hypothesis Refutation and Shifted-Harper Smooth-Drift / Gevrey Closure (RH Alone)

1. **Completely Chowla-Free Refutation of Rigid Zero-Hard-Gap AH:** Using only $\mu(n) \equiv \mu^2(n) \pmod{2}$, Mirsky's elementary squarefree odd-parity variance floor $M_{\mathrm{sqf}} = \frac{6}{\pi^2} - \prod_p(1 - \frac{2}{p^2}) \approx 0.285293$, and a macro-band Plancherel + narrow-band Toeplitz UV upper bound $\frac{2}{\pi^2} \le C_{\mathrm{toep}}(2) = \frac{2}{\pi^2} + \frac{2\zeta(5)}{3\pi^2\zeta(10)} \approx 0.272615 < M_{\mathrm{sqf}}$, we prove an unbridged asymptotic refutation of rigid Zero-Hard-Gap Alternative-Hypothesis realizations (from any starting height $T_{\mathrm{start}} \ge 12$, unreachable by any finite check on low zeros) under **RH alone** with zero appeal to Tao (2016) or Tao–Teräväinen (2025).
2. **Smoothly Drifting, Decohered, and Gevrey $G^{\sigma}$ Shell-Energy Closures:** Combining unconditional two-sided Tao–Teräväinen (2025) shell covariance (with peer-reviewed Tao 2016 fixed $\omega$ fallback noted explicitly in the paper) with a continuous Shifted-Harper two-point negative-moment engine closes perforated-box and Gevrey perforated-strip shell energies strictly below the Möbius diagonal across non-adaptive $\eta_e = o((\beta L_2 / L_T)^{1/4})$, omniscient clustered $\eta_e = o(L_T^{-2} L_2^{-2})$, cross-box decohered full density-1 ($\eta_e = o(1)$ for $r_e \ll \sqrt{\beta L_2 / L_T}$), and Gevrey $G^{\sigma}$ ($\sigma > 1$) phase drifts up to $\psi = o(L_2 / L_3^{\sigma})$.

### Theorem 1.3 — Universal $W^{1,1}$ Regularity Seal at $\gamma^{\ast} = 1/2$ with Explicit Constant $2\sqrt{2}$ (Unconditional)

Unconditionally, every $W^{1,1}$ strip extension $F(\alpha, u)$ of the micro-sawtooth boundary phase at frequency $2\omega$ and Lipschitz slope $\psi$ with $\psi/\omega \le 1/(4\pi)$ satisfies the universal Fourier–Cauchy–Pompeiu lower bound

$$2\sqrt{2}\frac{\psi}{\sqrt{\omega}} \le \sqrt{\omega}\lVert e_{\mathrm{b}} \rVert_{L^2} + \sqrt{\omega}e^{-2\omega c_L}\lVert F(c_L, \cdot) \rVert_{L^2} + \sqrt{\frac{2}{e}}\mathcal{E}_{\bar\partial}(F),$$

sealing general non-Gevrey Lipschitz phase drifts sharply at exponent $\gamma^{\ast} = 1/2$ with explicit constant $2\sqrt{2}$ and sharp $\bar\partial$-weight $\sqrt{2/e}$ via the exact micro-sawtooth Fourier coefficient $c_{-1}(a) = -2 a \cos(\pi a / 2) / (\pi (1 - a^2))$.

---

## Companion Preprints in This Series

- **Hard-Gap Negative Moments & Adjoint Conservation:** [Zenodo `10.5281/zenodo.24965521`](https://doi.org/10.5281/zenodo.24965521) · [`PALOMAR-2026-12-10-000026`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000026&version=1)
- **Critical $k = 1/2$ Negative Moments Under RH:** [Zenodo `10.5281/zenodo.24990953`](https://doi.org/10.5281/zenodo.24990953) · [`PALOMAR-2026-12-09-000044`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000044&version=1)
- **Optimal-λ Multiscale Bulk & Shaved Harper Bounds:** [Zenodo `10.5281/zenodo.24996920`](https://doi.org/10.5281/zenodo.24996920)
- **Discontinuous Adaptive Block-Phase Coherence Length:** [Zenodo `10.5281/zenodo.25076608`](https://doi.org/10.5281/zenodo.25076608) · [`syz51/rh-omniscient-block-phase-ballot-bessel`](https://github.com/syz51/rh-omniscient-block-phase-ballot-bessel)

---

## Repository Structure & Multi-Kernel Verification

- **`paper/rh-zero-hardgap-alternative-hypothesis.{tex,pdf}`** & **`paper/references.bib`**: Complete `amsart` manuscript and verified bibliography (primary-source log in [`REFERENCES.md`](REFERENCES.md)).
- **`lean/`**: End-to-end Mathlib-closed Lean 4 library (`leanprover/lean4:v4.36.0`, zero `sorry` outside proof-free `Statement*.lean`, `Bucket B = 0` in [`lean/DEPARTURES.md`](lean/DEPARTURES.md), strict Table A vs. Table B split in [`lean/INDEX.md`](lean/INDEX.md)). Verified in `.github/workflows/verify.yml` across **five independent Lean kernels in three languages**:
  1. Official Lean 4 C++ kernel (`lake comparator` in Linux `bwrap` sandbox + `lake build --wfail` + `leanchecker` / `leanchecker-paranoid`),
  2. Rust `nanoda_bin` (inside sandboxed `lake comparator`),
  3. Rust `leanprover/con-ron` (`--verified`, Aeneas-verified),
  4. Lean `leanprover/con-leche` (`--verified`, formally verified consistency proof),
  5. Lean `digama0/lean4lean` (`--fresh` across all three Table-A `Solution*` shards).
- **`scripts/verify_flint.py`**: 65- and 95-digit FLINT/Arb ball-arithmetic diagnostic suite (`cd scripts && uv run python verify_flint.py`).

## Third-Party Licensing & Attributions

Original code is licensed under MIT ([`LICENSE`](LICENSE)); the manuscript PDF/LaTeX is licensed under CC-BY-4.0. Minimal transitive Lean 4 prerequisites under `lean/FormalMath/`, `lean/OpenAI/`, and `lean/PaperLib/` are distributed under Apache-2.0 ([`lean/LICENSE-APACHE`](lean/LICENSE-APACHE), [`lean/NOTICE`](lean/NOTICE)) with full attribution to `anthropics/formal-math`, `PrimeNumberTheoremAnd`, `openai/math` (`3344da59`, Apache-2.0), `teorth/expdb`, `google-deepmind/formal-papers`, and `AxiomMath/RiemannJensen`. For single-SPDX compatibility across Zenodo deposit metadata (`.zenodo.json` accepts a single top-level license identifier) and citation records, [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json) declare the primary code license `MIT`, while [`LICENSE`](LICENSE) records the complete MIT / CC-BY-4.0 / Apache-2.0 breakdown.

## Acknowledgments and Transparency Disclosure

The author is an independent researcher who built and ran the AI-assisted research and formal-verification workflow (Gemini 4 Neon via Antigravity) and takes sole responsibility for this release and its verification pipeline. Large-language-model agents carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across five independent Lean 4 kernels in three programming languages, whose exact theorem statements can be audited directly in the companion Lean 4 specification files (`lean/Headline.lean` and `lean/Statement*.lean`).
