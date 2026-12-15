# Reproducing the upstream changes

This directory accompanies the numerical theorem in Lean 4.34.1. The selected build uses [openai/math at commit 2c4c41bc28c6b9ea621a8ca587988cfff55c269c](https://github.com/openai/math/tree/2c4c41bc28c6b9ea621a8ca587988cfff55c269c) and [Mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). The latter revision comes from the upstream Lake manifest.

## Before compiling

From the unpacked proof package, give the checker the path to the **unmodified** upstream `lean` directory. It uses Python 3.10 or later, Git and temporary storage. It runs offline and leaves the supplied source files untouched. Use normal Python assertion settings.

```bash
set -euo pipefail
oai=/absolute/path/to/openai-math/lean
sha256sum --check --quiet SHA256SUMS
python3 -B reproduction/check_inputs.py "$oai"
```

The [recorded output](source-check.log) covers the following checks.

1. Compare Git blob identifiers for the upstream toolchain and Lake configuration. Verify the original source hashes and run the [cross-version statement comparison](../source-audit/check_sources.py).
2. Regenerate the assembly from the checkout. Compare every file with [the selected assembly](../reduced/selected/), including all 299 declarations, the list of imports and the source locations. The declarations are collected in a new local module. No upstream proof bundle is edited to obtain them.
3. Check SHA-256 digests of all 497 local source files in the selected theorem build against [the build record](../checks/lean434-hashes.tsv), including the two selected overrides.
4. Apply the cumulative diff to temporary copies. Compare the resulting inputs of all 3,061 upstream modules to [their recorded digests](../checks/upstream-hashes.tsv). Reverse the patch and check the nine original files again.

This procedure checks source identity. It does not recheck the proof or attest to the provenance of a binary. For compilation, axiom reports and kernel replay, follow the [package instructions](../README.md). The two sets of checks are separate.

## One cumulative patch

[upstream.diff](upstream.diff) is a unified Git diff from the pinned repository root. It changes nine files under `lean/OAI/NumberTheory/Transcendence` with 62 lines added and 11 removed. The [individual diffs](../patches/) are the same edits relative to the `lean` subdirectory. Apply just one form. To use the cumulative diff in a disposable checkout, replace the loop over individual patches in the main instructions with these commands, where `root` denotes the absolute path to this proof package.

```bash
git -C "$oai/.." apply --check "$root/reproduction/upstream.diff"
git -C "$oai/.." apply "$root/reproduction/upstream.diff"
```

The package includes the [module descriptions](../README.md), [module-level compiler record](../checks/upstream-build.log), [additional replays](../checks/supplementary/) and [source-reuse notices](THIRD-PARTY.md). The build used direct invocations of `lean -j1 -DautoImplicit=false -DElab.async=false` for the upstream modules and `lean -j1` for the local modules. The Lake recipe in the package is intended for reproduction with the upstream dependencies. It has not been tested end to end on a second machine.

The upstream [scope note, line 24](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/docs/382.md#L24) explains the limits of its Comparator statements. These checks use direct Lean compilation and kernel replay. They do not claim a Comparator challenge for the monodromy theorem.
