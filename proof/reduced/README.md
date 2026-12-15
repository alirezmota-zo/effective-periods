# Reduced geometric assembly

The extractor targets the Lean tree of OpenAI/math at `2c4c41bc28c6b9ea621a8ca587988cfff55c269c`.
It reads the original bridge entry and produces a separate version that imports `SelectedAssemblies`.

```sh
python3 slice.py --oai /path/to/math/lean /path/to/original/Assemble.lean selected
```

The input entry must still have the original five bundle imports. Use a separate output directory.
The generated declarations have the upstream names, so the reduced assembly and original bundles must be kept out of each other's imports.

* `selected/SelectedAssemblies.lean` contains the 299 selected declarations, including the thirteen witnesses. Each declaration is copied from the source without editing its universes, statement or proof. The declarations appear after their prerequisites.
* `selected/Assemble.lean` retains the original geometric witness declaration and its axiom check.
* `selected/declarations.tsv` gives the upstream module, first line, SHA-256 of the declaration without the trailing newline, step name, provider module and provider line.
* `selected/sources.tsv` records SHA-256 digests of the pinned input sources. Account separately for any local proof patches.
* `selected/direct.txt` and `selected/build-order.txt` list the 211 immediate imports and 3,033 upstream modules of the selected assembly in source dependency order. The local project and its other upstream imports are separate.
* `selected/counts.txt` gives the import counts. The combined rows appear when the original bridge directory contains `GeometryFromTheorems.lean` and its local dependencies.

## Verification boundary

The extractor checks the pinned declaration format and verifies that every named proof argument is supplied by an earlier selected theorem. It locates the fully qualified assembly step in a direct import of each theorem's original bundle. It uses public import reachability to remove direct imports that other selected modules already expose.

The extractor performs source checks. The `selected` verification in the parent project separately compiled the generated declarations and checked `NumericalBridge.geometric_witness` together with the complete numerical theorem. The recorded import counts refer to these particular proof bodies. For the reproduction procedure see the parent README.
