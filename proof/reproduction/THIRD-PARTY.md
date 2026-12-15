# Third-party source notices

## OpenAI mathematical proof artifacts

[openai/math](https://github.com/openai/math/tree/2c4c41bc28c6b9ea621a8ca587988cfff55c269c), commit `2c4c41bc28c6b9ea621a8ca587988cfff55c269c`, is distributed with the [Apache License, Version 2.0](openai-math-LICENSE.txt). The upstream [repository license](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/LICENSE) and [Lean directory license](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/LICENSE) have Git blob ID `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64`. The enclosed copy has the same identifier.

* The local [SelectedAssemblies module](../reduced/selected/SelectedAssemblies.lean) collects 299 original theorem declarations and their proofs from ten upstream modules. It changes the import list, selection and order. The [manifest](../reduced/selected/declarations.tsv) names the source module, source line, digest and proof provider for each declaration.
* The [cumulative diff](upstream.diff) and [individual patches](../patches/) reproduce the changes to nine upstream inputs made for this build. The modifications are local to this project. The original checkout can be compared with each patched input by SHA-256.
* The local Lean development also adapts upstream constructions, including the Hodge splitting, path shuffle identities and the signed word reversal formula. Relevant modules and source-audit tables give provenance. The formalization and accompanying manuscript are independent work and carry no institutional endorsement.

## Mathlib

The code in [LWEstimate.lean](../lean434/PeriodFactor/LWEstimate.lean) retains the notice of Yuyang Zhao, copyright 2022. It specializes an argument from [the Mathlib Lindemann–Weierstrass proof](https://github.com/leanprover-community/mathlib4/blob/d61feb76bb9a4990d4d8d068356951fb2b62c9ac/Mathlib/NumberTheory/Transcendental/Lindemann/Basic.lean). The source header records the modification, original revision and digest. An [Apache 2.0 license copy](../lean428/LICENSE) accompanies the comparison sources.

These notices identify third-party material. They do not assign a license to newly authored content.
