# Assembly references for the geometric witness

The input is a checkout of [OpenAI math](https://github.com/openai/math/tree/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI/NumberTheory/Transcendence) at revision `2c4c41bc28c6b9ea621a8ca587988cfff55c269c`. The GitHub file API returned the ten Git blob IDs in `blobs.tsv` at that revision. The file paths are relative to `lean/OAI/NumberTheory/Transcendence/`.

Run the following from this directory with Python 3.

```sh
python3 verify_assemblies.py /path/to/openai-math/lean --check
```

Omit `--check` to regenerate the outputs. The script verifies the Git blob IDs, then checks the generated source format, binding context, exact result type and theorem name for each of the 13 applications. It records the paths and line numbers in `statements.tsv`. The expressions in `AssemblyApplication.lean` take 13 explicit assumptions. Those in `Assemble.lean` use the 13 corresponding fully qualified theorem names from five imported modules.

The script follows references to other `.assembled` declarations. There are 299 distinct declarations and 600 argument occurrences across ten files. The graph has 587 distinct directed edges because some declarations are instantiated several times at different universes by the same caller. Each row in `dependencies.tsv` lists one declaration, its proof head, and the other declarations that occur as arguments. The table places each referenced declaration before its callers.

The source audit checks the structure of these applications. It does not inspect the mathematical proofs of the underlying assembly steps, infer their axiom dependencies, or run Lean. The two Lean files have different verification scopes. Compiling `AssemblyApplication.lean` checks the parameter types and argument order against `GeometryFromTheorems`. To check the actual closed term one must also compile `Assemble.lean` against the five full proof modules.
