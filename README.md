# Prime elements and factorization in the ring of effective periods

**Ali Reza Motavalli** · Independent research preprint

A later, separate paper, *Prime elements, bounded factorization, and infinite elasticity in the ring of effective motivic periods* ([Zenodo](https://doi.org/10.5281/zenodo.25316954), [GitHub](https://github.com/alirezmota-zo/motivic-periods-factorization)), proves corresponding statements for motivic periods from published results and cites this preprint as [17].

**Prime elements and factorization in the ring of effective periods** · 15 December 2026, revised 17 December 2026

[Read the paper](./Effective-Periods.pdf) · [LaTeX source](./Effective-Periods.tex) · [Zenodo record, version 3](https://doi.org/10.5281/zenodo.25311899) · [Download the Lean archive](https://github.com/alirezmota-zo/effective-periods/raw/0d267905b359914634e987a6f85da9341eaf33d7/Effective-Periods-Lean.zip)

The numerical theorem concerns the ring of effective Kontsevich–Zagier periods inside the complex numbers, before inverting the Tate period. It gives an element-wise bound on factorization lengths and proves primality of the prime logarithms, odd zeta values from ζ(3) onwards and the double zeta value $\sum_{0<r<s}r^{-3}s^{-5}$. The two presentations give prime-ideal and factorization laws for the algebras described in the paper. The paper states these results as conditional on its Hypothesis 2.1, the geometric inputs quoted from the unrefereed arithmetic tensor geometry series; the main item is a Mumford–Tate form of Grothendieck's period conjecture.

### Proof and verification

- [Proof archive](./Effective-Periods-Lean.zip) · [SHA-256 digests](./SHA256SUMS) · [Reproduction instructions](./proof/README.md)
- [Statement with Mathlib imports only](./proof/inspection/EffectivePeriods.lean) · [Proof](./proof/inspection/EffectiveProof.lean) · [Axiom reports](./proof/inspection/EffectiveProof.log)
- [Geometric comparison and inverse-period convention](./proof/inspection/PeriodOrbit.lean) · [Upstream diff](./proof/reproduction/upstream.diff) · [Source audit](./proof/reproduction/README.md)
- [Construction of the finite source](./proof/lean434/FiniteConclusion.lean) · [Original numerical target](./proof/lean434/FullConclusion.lean) · [Joint statement](./proof/lean434/ExactClosed.lean)

The full statement is `PeriodQuestion.numericalResults` and its proof is `PeriodQuestion.full`. For Goel’s [Open Question 7.3](https://hexagonmath.org/pdf/2612.01990v1#page=29) see `PeriodQuestion.result` and `PeriodQuestion.answer`. Neither proof has an additional hypothesis. Both axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

The proof uses Lean 4.34.1 and the [pinned arithmetic tensor geometry development](https://github.com/openai/math/tree/2c4c41bc28c6b9ea621a8ca587988cfff55c269c). The central input identifies a period locus with a Mumford–Tate torsor for a specified class of systems. The selected build uses 299 assembly declarations extracted from the upstream sources and nine documented edits. The archive contains source code, patches, checks and build records. External dependencies and compiled objects are excluded.

Kernel replay covered the local modules with compiled imports. This is a local verification record. It does not establish a separate clean rebuild of the entire dependency graph, Comparator verification of the monodromy theorem or external peer review. The group arguments in Sections 4–6 are a separate exposition of results reached by a matrix argument in Lean.

The [proof revision](https://github.com/alirezmota-zo/effective-periods/tree/0d267905b359914634e987a6f85da9341eaf33d7) records the source, archive and upstream diff. To typeset the article, run `pdflatex Effective-Periods.tex` twice.

### Contributions

Ali Reza Motavalli proposed the research programme, suggested avenues of investigation and examined the relevance of existing results to the proof. OpenAI’s ChatGPT developed the arguments, prepared the formalization and drafted the manuscript. This independent work carries no institutional endorsement. See the [third-party source notices](./proof/reproduction/THIRD-PARTY.md).
