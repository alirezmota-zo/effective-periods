# Independent selected source rebuild, 25 December 2026

This supplement records an independent fresh source build of the published
Effective-Periods-Lean.zip (git blob 801c4129f68554b8508e4966410d699d93276951,
SHA256 b29f62a8ff1ba83290e24e14e047697e35e592d2d65c6a66f96d677a4581fb31)
and pinned openai/math commit 2c4c41bc28c6b9ea621a8ca587988cfff55c269c.
The original proof archive and all mathematical proof sources remain unchanged.

Existing Lean 4.34.1 arm64 release commit
5045d0056413266e57c625dcd7c365b10e377c52 and existing compiled Mathlib
d13f23b723b8a846827a245b89c10fc7d3f11612 plus compiled dependencies were used.
No original upstream/local compiled objects were reused. The original
reproduction/check_inputs.py verified exact source identity and the nine
documented elaboration edits. Only that cumulative upstream.diff was applied.

The dependency-ordered upstream build used 12 independent one-thread Lean
workers, with original flags -j1 -DautoImplicit=false -DElab.async=false,
and completed all 3061/3061 modules, every exit status 0, in 1037.5 seconds.
In parallel up to four one-thread local workers built 497 selected and three
inspection modules (500/500), every exit status 0, elapsed 1026.2 seconds
including initial dependency waits. Both sets of sources and resulting object
hashes were independently rechecked. The TSVs give module, exit status,
seconds, SHA256 .olean and SHA256 exact compiled source, in completion order.
The per-module logs record compiler output; empty logs record successful
silent compilation. Warnings permitted as in original replay; no sorry or
sorryAx reports occurred in the successful runs. Every upstream
.olean.private and .olean.server was present. Fresh binary digest agreement
with the original records was 2890/3061 .olean, 2794/3061 private and
2892/3061 server; remaining modules were recompiled from exact source rather
than assuming identical compiled bytes.

The selected native checker was run separately on nine actual roots:
SelectedAssemblies, Assemble, PeriodOrbit, FiniteConclusion, FullConclusion,
PaperClosed, ExactClosed, EffectivePeriods, EffectiveProof. All nine exited 0.
The included RootAxioms.lean and log verify the actual ArchTheorem.assembled,
PeriodOrbit.comparison, PeriodOrbit.inverse_locus, NumericalBridge.hasFiniteSource,
PeriodQuestion.full and PeriodQuestion.answer declarations; all printed
transitive axioms are precisely propext, Classical.choice and Quot.sound.

This establishes independent reproduction of the published selected source
proof in the pinned formal environment, including actual comparison and
numerical theorem roots. It is not independent human peer review, a separate
Comparator challenge of the general monodromy theorem, independent verification
of external model fidelity, or a fresh source rebuild of Mathlib itself.
Not every upstream module underwent separate native-checker replay beyond
its fresh Lean source compilation.

For replication see the unchanged original proof archive's README and
reproduction/check_inputs.py. With the pinned compiler and compiled Mathlib on
LEAN_PATH, the original documented upstream patch and selected module graph
can be built in dependency order, then the selected and inspection modules.
The only editorial redaction in the new progress logs substitutes the local
absolute compiler path with a portable description; the exact source and
object receipt TSVs, source-check report, per-module compiler logs and native
replay logs are unmodified. No compiled objects or external dependencies are
included in this supplemental archive.

This is a verification and exposition refresh of the unrefereed preprint,
not a change to the mathematical theorem statements or an additional
mathematical result. The written polarization and ideal-extension proofs
are clarified; no Lean source is changed.

Supplement download: [Independent-Fresh-Replay-20261225.zip](Independent-Fresh-Replay-20261225.zip)

SHA-256: 161948d87619f5a473ecba29501154ec9959852a06cddd837cc51c6e5a141635
